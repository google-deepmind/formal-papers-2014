/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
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
public import Papers.arxiv_1401_2475.ClassicalHahnAndHardy
public import Papers.arxiv_1401_2475.MatrixLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Matrix Transformations on $h$ and $h_p$ (§4)

Formalizes Section 4 of Murat Kirişci's *"$p$-Hahn Sequence Space"* (`arXiv:1401.2475`), covering
Corollary 4.2, Theorem 4.3, Theorem 4.4, Corollary 4.5, and Corollary 4.6, including both the
sound triple matrix-class equalities `(c : h_p) = (c₀ : h_p) = (ℓ_∞ : h_p)` (`1 ≤ p < ∞`),
the repaired sharp characterizations of `(ℓ₁ : h)`, `(ℓ_∞ : h)`, and `(ℓ₁ : h_p)`, and Case-2
refutations of the paper's inaccurate matrix-class claims.

## Main declarations

* Corollary 4.2: `not_memMatrixClass_l1_h_iff_paper`,
  `memMatrixClass_l1_h_iff`, `matrixClass_c_h_eq_c0_h_eq_lInfty_h`,
  `not_memMatrixClass_c_h_iff_paper`, `memMatrixClass_lInfty_h_iff`.
* Theorem 4.3: `not_memMatrixClass_pHahn_mu_iff_aBar` (for linear sequence
  spaces `μ : Submodule ℂ (ℕ → ℂ)` and concretely at `ℓ_∞`, `c`, and `c₀`).
* Theorem 4.4: `not_memMatrixClass_mu_pHahn_imp_aTilde_h`,
  `not_memMatrixClass_aTilde_h_imp_mu_pHahn`, `not_memMatrixClass_pHahn_pHahn_imp_aTilde_h`,
  `not_memMatrixClass_aTilde_h_imp_pHahn_pHahn`.
* Corollary 4.5(i)–(iv): `not_memMatrixClass_pHahn_lInfty_iff_paper`,
  `not_memMatrixClass_pHahn_lInfty_iff_paper_pointwise`, `not_memMatrixClass_pHahn_c_iff_paper`,
  `not_memMatrixClass_pHahn_c0_iff_paper`, `not_memMatrixClass_pHahn_l1_iff_paper`.
* Corollary 4.6(i)–(ii): `not_memMatrixClass_l1_pHahn_iff_paper`, `memMatrixClass_l1_pHahn_iff`,
  `matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn`, `not_memMatrixClass_c_pHahn_iff_paper`.

## Source correspondence

* `main.tex`:
  - §4 L452–463: Corollary 4.2.
  - §4 L465–487: Theorem 4.3.
  - §4 L491–501: Theorem 4.4.
  - §4 L505–522: Corollary 4.5(i)–(iv).
  - §4 L524–535: Corollary 4.6(i)–(ii).

## Formalization Notes

* Corollary 4.2(i)–(ii), Theorem 4.3, Theorem 4.4, Corollary 4.5(i)–(iv), and Corollary 4.6(i)–(ii)
  contain irreparable characterization errors (missing null-column conditions `∀ k, A ⋅ k ∈ c₀`,
  treating the non-isomorphic spaces `h_p` and `h` as isomorphic for `1 < p`, treating the
  upper-triangular difference transform `M` as a triangle matrix, and using `ℓ₁`-type criteria in
  place of `ℓ_p`-type criteria). Each is formally refuted under all standing assumptions, and
  repaired characterizations are proved for `(ℓ₁ : h)`, `(ℓ_∞ : h)`, and `(ℓ₁ : h_p)`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1401_2475

open Filter Set Topology
open scoped ENNReal BigOperators
open SequenceSpace

/-! ### Section 0: Shared Matrix-Transform and Test-Witness Helpers -/

section Helpers

private lemma memMatrixClass_mono_left {A : ℕ → ℕ → ℂ} {X₁ X₂ Y : Set (ℕ → ℂ)}
    (hX : X₁ ⊆ X₂) (hA : MemMatrixClass A X₂ Y) : MemMatrixClass A X₁ Y := by
  have hA' := memMatrixClass_iff.1 hA
  exact memMatrixClass_iff.2 ⟨fun n ↦ betaDual_antitone hX (hA'.1 n), fun x hx ↦ hA'.2 x (hX hx)⟩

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

private lemma memMatrixClass_pHahn_iff_c0_and_aTilde_lp (p : ℝ) (A : ℕ → ℕ → ℂ)
    (X : Set (ℕ → ℂ)) :
    MemMatrixClass A X (pHahnSet p) ↔
      MemMatrixClass A X {y | MemC0Seq y} ∧ MemMatrixClass (aTilde A) X {y | MemLpSeq p y} := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    refine ⟨memMatrixClass_iff.2 ⟨hA'.1, fun x hx ↦
      ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 (hA'.2 x hx))).1⟩,
      memMatrixClass_iff.2 ⟨aTilde_mem_betaDual hA'.1, fun x hx ↦ ?_⟩⟩
    rw [Set.mem_ofPred_eq, ← mTransform_matrixTransform_eq_aTilde hA'.1 hx]
    exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 (hA'.2 x hx))).2
  · rintro ⟨hC0, hLp⟩
    have hC0' := memMatrixClass_iff.1 hC0
    refine memMatrixClass_iff.2 ⟨hC0'.1, fun x hx ↦ (mem_pHahnSet_iff p _).2 ?_⟩
    refine (memPHahn_def _ _).2 ⟨hC0'.2 x hx, ?_⟩
    rw [mTransform_matrixTransform_eq_aTilde hC0'.1 hx]
    exact (memMatrixClass_iff.1 hLp).2 x hx

private lemma aTilde_constUnitCol0_eq_zero :
    aTilde (fun _ : ℕ ↦ (unitSeq 0 : ℕ → ℂ)) = 0 := by
  ext n k
  simp [aTilde_apply]

private lemma matrixTransform_constUnitCol0_unitSeq :
    matrixTransform (fun _ : ℕ ↦ (unitSeq 0 : ℕ → ℂ)) (unitSeq 0) = constOneSeq := by
  ext n
  rw [matrixTransform_unitSeq]
  simp

private noncomputable def powerTestSeq (p : ℝ) (n : ℕ) : ℂ :=
  (((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / (2 * p)) : ℝ)

private lemma powerTestSeq_mem_pHahnSet {p : ℝ} (hp : 1 < p) : powerTestSeq p ∈ pHahnSet p := by
  let α : ℝ := (p + 1) / (2 * p)
  have hp0 : 0 < p := by linarith
  have hα_pos : 0 < α := by positivity
  have hneg_eq : -(p + 1) / (2 * p) = -α := by dsimp [α]; ring
  have hc0 : MemC0Seq (powerTestSeq p) := by
    rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-α)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hα_pos
    refine (hrpow.comp hnat).congr fun n ↦ ?_
    simp only [Function.comp_apply, powerTestSeq, Complex.norm_real, hneg_eq]
    exact (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm
  have hlp : MemLpSeq p (mTransform (powerTestSeq p)) := by
    rw [memLpSeq_def]
    have hexp : 1 < (p + 1) / 2 := by linarith
    have hps : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(p + 1) / 2) := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hexp)
      refine h.congr fun n ↦ ?_
      rw [show -(p + 1) / 2 = -((p + 1) / 2) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        Nat.cast_add, Nat.cast_one]
    refine (hps.mul_left (α ^ p)).of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun n ↦ ?_
    let a : ℝ := ((n + 1 : ℕ) : ℝ)
    let b : ℝ := ((n + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := by positivity
    have hab : a < b := by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self (n + 1)
    have hba1 : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc a b) := fun t ht ↦
      (Real.continuousAt_rpow_const t (-α)
        (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * t ^ (-α - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha_pos ht.1.le).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
      (fun t ↦ -α * t ^ (-α - 1)) hab hc hd
    have hdiff_eq : a ^ (-α) - b ^ (-α) = α * c ^ (-α - 1) := by
      rw [hba1, div_one] at hc_eq
      linarith
    have hc_le : c ^ (-α - 1) ≤ a ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos ha_pos hc_mem.1.le (by linarith)
    have hnorm_m : ‖mTransform (powerTestSeq p) n‖ ≤ α * a ^ (-α) := by
      rw [norm_mTransform_apply, forwardDiff_apply, powerTestSeq, powerTestSeq, hneg_eq,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by
          rw [show ((n + 1 + 1 : ℕ) : ℝ) = b from rfl,
            show ((n + 1 : ℕ) : ℝ) = a from rfl, hdiff_eq]
          exact mul_nonneg hα_pos.le (Real.rpow_nonneg (lt_trans ha_pos hc_mem.1).le _))]
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = b from rfl, show ((n + 1 : ℕ) : ℝ) = a from rfl, hdiff_eq]
      calc a * (α * c ^ (-α - 1))
          ≤ a * (α * a ^ (-α - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_le hα_pos.le) ha_pos.le
        _ = α * (a ^ (1 : ℝ) * a ^ (-α - 1)) := by rw [Real.rpow_one]; ring
        _ = α * a ^ (-α) := by
            rw [← Real.rpow_add ha_pos]
            ring_nf
    calc ‖mTransform (powerTestSeq p) n‖ ^ p
        ≤ (α * a ^ (-α)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm_m hp0.le
      _ = α ^ p * (a ^ (-α)) ^ p :=
          Real.mul_rpow hα_pos.le (Real.rpow_nonneg ha_pos.le _)
      _ = α ^ p * a ^ (-(p + 1) / 2) := by
          rw [← Real.rpow_mul ha_pos.le]
          congr 2
          dsimp [α]
          field_simp
  exact (mem_pHahnSet_iff p _).2 ((memPHahn_def _ _).2 ⟨hc0, hlp⟩)

private noncomputable def diagAlpha (p : ℝ) : ℕ → ℕ → ℂ :=
  fun n k ↦ if n = k then ((((n + 1 : ℕ) : ℝ) ^ ((3 * p + 1) / (4 * p)) : ℝ) : ℂ) else 0

private lemma diagAlpha_row_mem_betaDual (p : ℝ) (X : Set (ℕ → ℂ)) (n : ℕ) :
    diagAlpha p n ∈ betaDual X := by
  refine mem_betaDual_iff.2 fun x _ ↦ memCSSeq_of_eventually_zero (N := n) fun k hk ↦ ?_
  rw [diagAlpha, ite_eq_right (by omega), zero_mul]

private lemma aBar_diagAlpha_apply {p : ℝ} (hp : p ≠ 0) (n k : ℕ) :
    aBar (diagAlpha p) n k =
      if k ≤ n then ((((n + 1 : ℕ) : ℝ) ^ (-(p - 1) / (4 * p)) : ℝ) : ℂ) else 0 := by
  rw [aBar_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, tsum_eq_single (n - k)]
    · have hadd : k + (n - k) = n := Nat.add_sub_cancel' hkn
      rw [hadd, diagAlpha, ite_eq_left rfl, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
      refine congrArg Complex.ofReal ?_
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc (((n + 1 : ℕ) : ℝ) ^ ((3 * p + 1) / (4 * p))) / ((n + 1 : ℕ) : ℝ)
          = ((n + 1 : ℕ) : ℝ) ^ ((3 * p + 1) / (4 * p)) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ = ((n + 1 : ℕ) : ℝ) ^ ((3 * p + 1) / (4 * p) + (-1 : ℝ)) :=
            (Real.rpow_add hpos _ _).symm
        _ = ((n + 1 : ℕ) : ℝ) ^ (-(p - 1) / (4 * p)) := by
            congr 1
            field_simp
            ring
    · intro j hj
      have hne : n ≠ k + j := by omega
      rw [diagAlpha, ite_eq_right hne, zero_div]
  · rw [ite_eq_right hkn]
    calc ∑' j : ℕ, diagAlpha p n (k + j) / ((k + j + 1 : ℕ) : ℂ)
        = ∑' _j : ℕ, (0 : ℂ) := tsum_congr fun j ↦ by
            have hne : n ≠ k + j := by omega
            rw [diagAlpha, ite_eq_right hne, zero_div]
      _ = 0 := tsum_zero

private lemma norm_aBar_diagAlpha_le_one {p : ℝ} (hp : 1 < p) (n k : ℕ) :
    ‖aBar (diagAlpha p) n k‖ ≤ 1 := by
  have hp0 : p ≠ 0 := by linarith
  rw [aBar_diagAlpha_apply hp0]
  split_ifs with hkn
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    calc ((n + 1 : ℕ) : ℝ) ^ (-(p - 1) / (4 * p))
        ≤ ((n + 1 : ℕ) : ℝ) ^ (0 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) ?_
          have hden : 0 < 4 * p := by linarith
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      _ = 1 := Real.rpow_zero _
  · simp

private lemma bddAbove_aBar_diagAlpha {p : ℝ} (hp : 1 < p) :
    BddAbove (Set.range fun nk : ℕ × ℕ ↦
      ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), aBar (diagAlpha p) nk.1 v‖) := by
  refine ⟨1, Set.forall_mem_range.2 fun nk ↦ ?_⟩
  have hsum : ‖∑ v ∈ Finset.range (nk.2 + 1), aBar (diagAlpha p) nk.1 v‖ ≤
      ((nk.2 + 1 : ℕ) : ℝ) := by
    calc ‖∑ v ∈ Finset.range (nk.2 + 1), aBar (diagAlpha p) nk.1 v‖
        ≤ ∑ v ∈ Finset.range (nk.2 + 1), ‖aBar (diagAlpha p) nk.1 v‖ := norm_sum_le _ _
      _ ≤ ∑ _v ∈ Finset.range (nk.2 + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ norm_aBar_diagAlpha_le_one hp nk.1 v
      _ = ((nk.2 + 1 : ℕ) : ℝ) := by simp
  have hpos : (0 : ℝ) < ((nk.2 + 1 : ℕ) : ℝ) := by positivity
  calc ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), aBar (diagAlpha p) nk.1 v‖
      ≤ ((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ((nk.2 + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma aBar_diagAlpha_memC0Seq_col {p : ℝ} (hp : 1 < p) (k : ℕ) :
    MemC0Seq fun n ↦ aBar (diagAlpha p) n k := by
  rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
  have hα_pos : 0 < (p - 1) / (4 * p) := by positivity
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-((p - 1) / (4 * p)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα_pos).comp hnat
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [aBar_diagAlpha_apply (by linarith : p ≠ 0), ite_eq_left hkn, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show -((p - 1) / (4 * p)) = -(p - 1) / (4 * p) by ring]

private lemma aBar_diagAlpha_memMatrixClass_h_c0 {p : ℝ} (hp : 1 < p) :
    MemMatrixClass (aBar (diagAlpha p)) (pHahnSet 1) {x | MemC0Seq x} :=
  (memMatrixClass_h_c0_iff (aBar (diagAlpha p))).2
    ⟨bddAbove_aBar_diagAlpha hp, aBar_diagAlpha_memC0Seq_col hp⟩

private lemma aBar_diagAlpha_memMatrixClass_h_c {p : ℝ} (hp : 1 < p) :
    MemMatrixClass (aBar (diagAlpha p)) (pHahnSet 1) {x | MemConvergentSeq x} :=
  (memMatrixClass_h_c_iff (aBar (diagAlpha p))).2
    ⟨bddAbove_aBar_diagAlpha hp, fun k ↦ (aBar_diagAlpha_memC0Seq_col hp k).memConvergentSeq⟩

private lemma aBar_diagAlpha_memMatrixClass_h_lInfty {p : ℝ} (hp : 1 < p) :
    MemMatrixClass (aBar (diagAlpha p)) (pHahnSet 1) {x | MemLInftySeq x} :=
  (memMatrixClass_h_lInfty_iff (aBar (diagAlpha p))).2 (bddAbove_aBar_diagAlpha hp)

private lemma diagAlpha_not_memMatrixClass_pHahn_lInfty {p : ℝ} (hp : 1 < p) :
    ¬ MemMatrixClass (diagAlpha p) (pHahnSet p) {x | MemLInftySeq x} := by
  intro hA
  have hAx := (memMatrixClass_iff.1 hA).2 (powerTestSeq p) (powerTestSeq_mem_pHahnSet hp)
  obtain ⟨M, hM⟩ := (memLInftySeq_def _).1 hAx
  have hval (n : ℕ) : ‖matrixTransform (diagAlpha p) (powerTestSeq p) n‖ =
      ((n + 1 : ℕ) : ℝ) ^ ((p - 1) / (4 * p)) := by
    rw [matrixTransform_apply, seriesLim_of_eventually_zero (N := n) (fun k hk ↦ by
      rw [diagAlpha, ite_eq_right (by omega), zero_mul])]
    rw [Finset.sum_eq_single n]
    · rw [diagAlpha, ite_eq_left rfl, powerTestSeq, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_add hpos]
      congr 1
      have hp0 : p ≠ 0 := by linarith
      field_simp
      ring
    · intro k _ hkn
      rw [diagAlpha, ite_eq_right hkn.symm, zero_mul]
    · intro hn
      exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
  have hle (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ ((p - 1) / (4 * p)) ≤ M := by
    rw [← hval n]
    exact hM ⟨n, rfl⟩
  have he_pos : 0 < (p - 1) / (4 * p) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((max M 1) ^ (1 / ((p - 1) / (4 * p))))
  have hlt : max M 1 < ((n + 1 : ℕ) : ℝ) ^ ((p - 1) / (4 * p)) := by
    have h1 : (max M 1) ^ (1 / ((p - 1) / (4 * p))) < ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
      linarith
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (le_trans zero_le_one (le_max_right M 1)) _)
      h1 he_pos
    rwa [← Real.rpow_mul (le_trans zero_le_one (le_max_right M 1)),
      one_div_mul_cancel he_pos.ne', Real.rpow_one] at h2
  linarith [hle n, le_max_left M 1]

end Helpers

/-! ### Section 1: Corollary 4.2 -/

section Corollary42

/-- **Corollary 4.2(i) (Case-2 refutation)**: the paper's characterization of `(ℓ₁ : h)` omits
the null-column condition `∀ k, (a_{nk})_n ∈ c₀` (`A = fun _ ↦ unitSeq 0` has `aTilde A = 0`
but maps `unitSeq 0 ∈ ℓ₁` to `constOneSeq ∉ c₀`). -/
theorem not_memMatrixClass_l1_h_iff_paper :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A {x | MemL1Seq x} (pHahnSet 1) ↔
        (∀ k, Summable fun n ↦ ‖aTilde A n k‖) ∧
          BddAbove (Set.range fun k : ℕ ↦ ∑' n, ‖aTilde A n k‖)) := by
  intro h
  let A : ℕ → ℕ → ℂ := fun _ ↦ unitSeq 0
  have hrhs : (∀ k, Summable fun n ↦ ‖aTilde A n k‖) ∧
      BddAbove (Set.range fun k : ℕ ↦ ∑' n, ‖aTilde A n k‖) := by
    rw [aTilde_constUnitCol0_eq_zero]
    refine ⟨fun _ ↦ by simp,
      ⟨0, Set.forall_mem_range.2 fun _ ↦ by simp⟩⟩
  have hA := (h A).2 hrhs
  have hx := (memMatrixClass_iff.1 hA).2 (unitSeq 0) (memFinSeq_unitSeq 0).memL1Seq
  have hc0 : MemC0Seq (constOneSeq : ℕ → ℂ) := by
    rw [← matrixTransform_constUnitCol0_unitSeq]
    exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
  exact not_memC0Seq_constOneSeq hc0

/-- **Corollary 4.2(i) (repaired sharp characterization)**: `A ∈ (ℓ₁ : h)` if and only if every
column of `A` lies in `c₀`, every column of `aTilde A` is in `ℓ₁`, and
`sup_k ∑' n, ‖aTilde A n k‖ < ∞`. -/
theorem memMatrixClass_l1_h_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemL1Seq x} (pHahnSet 1) ↔
      (∀ k, MemC0Seq fun n ↦ A n k) ∧
        (∀ k, Summable fun n ↦ ‖aTilde A n k‖) ∧
        BddAbove (Set.range fun k : ℕ ↦ ∑' n, ‖aTilde A n k‖) := by
  rw [memMatrixClass_pHahn_iff_c0_and_aTilde_lp,
    show {y : ℕ → ℂ | MemLpSeq 1 y} = {y | MemL1Seq y} from
      Set.ext fun y ↦ memLpSeq_one_iff_memL1Seq y,
    memMatrixClass_l1_c0_iff, memMatrixClass_l1_l1_iff]
  constructor
  · rintro ⟨⟨_, hc0⟩, ⟨hsum, M, hM⟩⟩
    exact ⟨hc0, hsum, ⟨M, Set.forall_mem_range.2 hM⟩⟩
  · rintro ⟨hc0, hsum, M, hM⟩
    have hsum' (k : ℕ) : Summable fun n ↦ ‖mTransform (fun m ↦ A m k) n‖ :=
      (hsum k).congr fun n ↦ by rw [mTransform_apply, aTilde_apply]
    refine ⟨⟨⟨M, fun n k ↦ ?_⟩, hc0⟩, ⟨hsum, ⟨M, fun k ↦ hM ⟨k, rfl⟩⟩⟩⟩
    let col : PHahnSpace 1 le_rfl :=
      ⟨fun m ↦ A m k, hc0 k, (memLpSeq_one_iff_memL1Seq _).2 ((memL1Seq_def _).2 (hsum' k))⟩
    have hnorm_le := col.norm_apply_le n
    have hc1 : coordBoundConst 1 = 1 := by
      rw [coordBoundConst_def]
      split_ifs with hlt
      · exact (lt_irrefl 1 hlt).elim
      · rfl
    have hcol_norm : ‖col‖ = ∑' m, ‖aTilde A m k‖ := by
      rw [PHahnSpace.norm_def]
      simp only [Real.rpow_one, one_div, inv_one]
      exact tsum_congr fun m ↦ by
        change ‖mTransform (fun r ↦ A r k) m‖ = ‖aTilde A m k‖
        rw [mTransform_apply, aTilde_apply]
    calc ‖A n k‖ = ‖col n‖ := rfl
      _ ≤ coordBoundConst 1 * ‖col‖ := hnorm_le
      _ = ∑' m, ‖aTilde A m k‖ := by rw [hc1, one_mul, hcol_norm]
      _ ≤ M := hM ⟨k, rfl⟩

private lemma memMatrixClass_lInfty_h_of_colC0_of_aTilde_bound {A : ℕ → ℕ → ℂ}
    (hc0 : ∀ k, MemC0Seq fun n ↦ A n k) {M : ℝ}
    (hM : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, aTilde A n k‖ ≤ M) :
    MemMatrixClass A {x | MemLInftySeq x} (pHahnSet 1) := by
  have hM0 : 0 ≤ M := by simpa using hM ∅ ∅
  have hsum_diff (n : ℕ) (K : Finset ℕ) (m : ℕ) :
      (∑ k ∈ K, A n k) - ∑ k ∈ K, A (n + m) k =
        ∑ j ∈ Finset.range m,
          (∑ k ∈ K, aTilde A (n + j) k) / ((n + j + 1 : ℕ) : ℂ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep : (∑ k ∈ K, A (n + m) k) - ∑ k ∈ K, A (n + (m + 1)) k =
          (∑ k ∈ K, aTilde A (n + m) k) / ((n + m + 1 : ℕ) : ℂ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [aTilde_apply, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)),
          add_assoc]
      linear_combination hstep
  have hK_bound (n : ℕ) (K : Finset ℕ) :
      ‖∑ k ∈ K, A n k‖ ≤ M / ((n + 1 : ℕ) : ℝ) := by
    have htend : Tendsto (fun m : ℕ ↦ ‖(∑ k ∈ K, A n k) - ∑ k ∈ K, A (n + m) k‖) atTop
        (𝓝 ‖∑ k ∈ K, A n k‖) := by
      have h0 : Tendsto (fun m : ℕ ↦ ∑ k ∈ K, A (n + m) k) atTop (𝓝 0) := by
        have hz : (0 : ℂ) = ∑ _k ∈ K, (0 : ℂ) := by simp
        rw [hz]
        exact tendsto_finsetSum K fun k _ ↦
          ((memC0Seq_def _).1 (hc0 k)).comp
            (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
      simpa only [sub_zero] using ((tendsto_const_nhds (x := ∑ k ∈ K, A n k)).sub h0).norm
    refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
    rw [hsum_diff n K m]
    have hinj : Function.Injective (fun j : ℕ ↦ n + j) := add_right_injective n
    calc ‖∑ j ∈ Finset.range m, (∑ k ∈ K, aTilde A (n + j) k) / ((n + j + 1 : ℕ) : ℂ)‖
        ≤ ∑ j ∈ Finset.range m, ‖(∑ k ∈ K, aTilde A (n + j) k) / ((n + j + 1 : ℕ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m, ‖∑ k ∈ K, aTilde A (n + j) k‖ / ((n + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (Nat.le_add_right n j))
      _ = (∑ j ∈ Finset.range m, ‖∑ k ∈ K, aTilde A (n + j) k‖) / ((n + 1 : ℕ) : ℝ) :=
          (Finset.sum_div _ _ _).symm
      _ = (∑ r ∈ (Finset.range m).image (fun j ↦ n + j),
            ‖∑ k ∈ K, aTilde A r k‖) / ((n + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      _ ≤ M / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hM _ K) (Nat.cast_nonneg _)
  have hrow_bound (n : ℕ) (K : Finset ℕ) :
      ∑ k ∈ K, ‖A n k‖ ≤ 4 * (M / ((n + 1 : ℕ) : ℝ)) := by
    classical
    let K1 : Finset ℕ := K.filter fun k ↦ 0 ≤ (A n k).re
    let K2 : Finset ℕ := K.filter fun k ↦ (A n k).re < 0
    let K3 : Finset ℕ := K.filter fun k ↦ 0 ≤ (A n k).im
    let K4 : Finset ℕ := K.filter fun k ↦ (A n k).im < 0
    have hre_split : ∑ k ∈ K, |(A n k).re| =
        (∑ k ∈ K1, (A n k).re) - ∑ k ∈ K2, (A n k).re := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ (A n k).re)]
      have hpos : ∑ k ∈ K1, |(A n k).re| = ∑ k ∈ K1, (A n k).re :=
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.1 hk).2
      have hneg : ∑ k ∈ K.filter (fun k ↦ ¬0 ≤ (A n k).re), |(A n k).re| =
          -∑ k ∈ K2, (A n k).re := by
        have hflt : K.filter (fun k ↦ ¬0 ≤ (A n k).re) = K2 := by ext k; simp [K2]
        rw [hflt, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.1 hk).2
      rw [hpos, hneg, sub_eq_add_neg]
    have him_split : ∑ k ∈ K, |(A n k).im| =
        (∑ k ∈ K3, (A n k).im) - ∑ k ∈ K4, (A n k).im := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k ↦ 0 ≤ (A n k).im)]
      have hpos : ∑ k ∈ K3, |(A n k).im| = ∑ k ∈ K3, (A n k).im :=
        Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (Finset.mem_filter.1 hk).2
      have hneg : ∑ k ∈ K.filter (fun k ↦ ¬0 ≤ (A n k).im), |(A n k).im| =
          -∑ k ∈ K4, (A n k).im := by
        have hflt : K.filter (fun k ↦ ¬0 ≤ (A n k).im) = K4 := by ext k; simp [K4]
        rw [hflt, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.1 hk).2
      rw [hpos, hneg, sub_eq_add_neg]
    have hre1 : ∑ k ∈ K1, (A n k).re ≤ M / ((n + 1 : ℕ) : ℝ) := by
      rw [← Complex.re_sum]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hK_bound n K1))
    have hre2 : -(∑ k ∈ K2, (A n k).re) ≤ M / ((n + 1 : ℕ) : ℝ) := by
      rw [← Complex.re_sum]
      exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hK_bound n K2))
    have him3 : ∑ k ∈ K3, (A n k).im ≤ M / ((n + 1 : ℕ) : ℝ) := by
      rw [← Complex.im_sum]
      exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hK_bound n K3))
    have him4 : -(∑ k ∈ K4, (A n k).im) ≤ M / ((n + 1 : ℕ) : ℝ) := by
      rw [← Complex.im_sum]
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hK_bound n K4))
    have hnorm_sum : ∑ k ∈ K, ‖A n k‖ ≤
        (∑ k ∈ K, |(A n k).re|) + ∑ k ∈ K, |(A n k).im| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ Complex.norm_le_abs_re_add_abs_im (A n k)
    linarith
  have hrow_sum (n : ℕ) : Summable fun k ↦ ‖A n k‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (hrow_bound n)
  have hrow_tend : Tendsto (fun n : ℕ ↦ ∑' k, ‖A n k‖) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ ↦ 4 * (M / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hnat).const_mul 4
    refine squeeze_zero (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    exact Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ hrow_bound n (Finset.range N)
  rw [memMatrixClass_pHahn_iff_c0_and_aTilde_lp,
    show {y : ℕ → ℂ | MemLpSeq 1 y} = {y | MemL1Seq y} from
      Set.ext fun y ↦ memLpSeq_one_iff_memL1Seq y,
    memMatrixClass_lInfty_c0_iff, memMatrixClass_lInfty_l1_iff]
  exact ⟨⟨hrow_sum, hrow_tend⟩, M, hM⟩

/-- **Corollary 4.2(ii) (true triple equality)**: `(c : h) = (c₀ : h) = (ℓ_∞ : h)`. -/
theorem matrixClass_c_h_eq_c0_h_eq_lInfty_h :
    {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemConvergentSeq x} (pHahnSet 1)} =
      {A | MemMatrixClass A {x | MemC0Seq x} (pHahnSet 1)} ∧
    {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemC0Seq x} (pHahnSet 1)} =
      {A | MemMatrixClass A {x | MemLInftySeq x} (pHahnSet 1)} := by
  have hsub_c0_c : ({x : ℕ → ℂ | MemC0Seq x}) ⊆ {x | MemConvergentSeq x} :=
    fun _ hx ↦ hx.memConvergentSeq
  have hsub_c_inf : ({x : ℕ → ℂ | MemConvergentSeq x}) ⊆ {x | MemLInftySeq x} :=
    fun _ hx ↦ hx.memLInftySeq
  have hsub_c0_inf : ({x : ℕ → ℂ | MemC0Seq x}) ⊆ {x | MemLInftySeq x} :=
    hsub_c0_c.trans hsub_c_inf
  have hc0_to_inf : {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemC0Seq x} (pHahnSet 1)} ⊆
      {A | MemMatrixClass A {x | MemLInftySeq x} (pHahnSet 1)} := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    have hc0 : ∀ k, MemC0Seq fun n ↦ A n k := fun k ↦ by
      have hx := (memMatrixClass_iff.1 hA).2 (unitSeq k)
        (memFinSeq_unitSeq k).memL1Seq.memCSSeq.memC0Seq
      rw [matrixTransform_unitSeq] at hx
      exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
    have haTilde_c0_l1 : MemMatrixClass (aTilde A) {x | MemC0Seq x} {y | MemL1Seq y} := by
      have h := ((memMatrixClass_pHahn_iff_c0_and_aTilde_lp 1 A _).1 hA).2
      simpa only [show {y : ℕ → ℂ | MemLpSeq 1 y} = {y | MemL1Seq y} from
        Set.ext fun y ↦ memLpSeq_one_iff_memL1Seq y] using h
    obtain ⟨M, hM⟩ := (memMatrixClass_c0_l1_iff (aTilde A)).1 haTilde_c0_l1
    exact memMatrixClass_lInfty_h_of_colC0_of_aTilde_bound hc0 hM
  refine ⟨Set.Subset.antisymm (fun _ hA ↦ memMatrixClass_mono_left hsub_c0_c hA)
    (fun _ hA ↦ memMatrixClass_mono_left hsub_c_inf (hc0_to_inf hA)),
    Set.Subset.antisymm hc0_to_inf (fun _ hA ↦ memMatrixClass_mono_left hsub_c0_inf hA)⟩

/-- **Corollary 4.2(ii) (Case-2 refutation)**: the paper's characterization of
`(c : h) = (c₀ : h) = (ℓ_∞ : h)` omits the null-column condition `∀ k, (a_{nk})_n ∈ c₀`
(`A = fun _ ↦ unitSeq 0` has `aTilde A = 0` but maps `unitSeq 0 ∈ c` to `constOneSeq ∉ c₀`). -/
theorem not_memMatrixClass_c_h_iff_paper :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A {x | MemConvergentSeq x} (pHahnSet 1) ↔
        ∃ M : ℝ, ∀ K : Finset ℕ,
          Summable (fun n ↦ ‖∑ k ∈ K, aTilde A n k‖) ∧
          ∑' n, ‖∑ k ∈ K, aTilde A n k‖ ≤ M) := by
  intro h
  let A : ℕ → ℕ → ℂ := fun _ ↦ unitSeq 0
  have hrhs : ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun n ↦ ‖∑ k ∈ K, aTilde A n k‖) ∧ ∑' n, ‖∑ k ∈ K, aTilde A n k‖ ≤ M := by
    rw [aTilde_constUnitCol0_eq_zero]
    exact ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩
  have hA := (h A).2 hrhs
  have hx := (memMatrixClass_iff.1 hA).2 (unitSeq 0)
    (memFinSeq_unitSeq 0).memL1Seq.memCSSeq.memC0Seq.memConvergentSeq
  have hc0 : MemC0Seq (constOneSeq : ℕ → ℂ) := by
    rw [← matrixTransform_constUnitCol0_unitSeq]
    exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
  exact not_memC0Seq_constOneSeq hc0

/-- **Corollary 4.2(ii) (repaired sharp characterization)**: `A ∈ (ℓ_∞ : h)` (equivalently
`A ∈ (c : h)` or `(c₀ : h)`) if and only if every column of `A` tends to `0` and the finite
column-sum `ℓ₁`-blocks of `aTilde A` are uniformly bounded. -/
theorem memMatrixClass_lInfty_h_iff (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemLInftySeq x} (pHahnSet 1) ↔
      (∀ k, MemC0Seq fun n ↦ A n k) ∧
        ∃ M : ℝ, ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, aTilde A n k‖ ≤ M := by
  constructor
  · intro hA
    have hc0 : ∀ k, MemC0Seq fun n ↦ A n k := fun k ↦ by
      have hx := (memMatrixClass_iff.1 hA).2 (unitSeq k)
        (memFinSeq_unitSeq k).memL1Seq.memCSSeq.memC0Seq.memConvergentSeq.memLInftySeq
      rw [matrixTransform_unitSeq] at hx
      exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
    have haTilde_l1 : MemMatrixClass (aTilde A) {x | MemLInftySeq x} {y | MemL1Seq y} := by
      have h := ((memMatrixClass_pHahn_iff_c0_and_aTilde_lp 1 A _).1 hA).2
      simpa only [show {y : ℕ → ℂ | MemLpSeq 1 y} = {y | MemL1Seq y} from
        Set.ext fun y ↦ memLpSeq_one_iff_memL1Seq y] using h
    exact ⟨hc0, (memMatrixClass_lInfty_l1_iff (aTilde A)).1 haTilde_l1⟩
  · rintro ⟨hc0, M, hM⟩
    exact memMatrixClass_lInfty_h_of_colC0_of_aTilde_bound hc0 hM

end Corollary42

/-! ### Section 2: Theorem 4.3 -/

section Theorem43

/-- **Theorem 4.3 (Case-2 refutation)**: for every `1 < p`, the equivalence
`A ∈ (h_p : μ) ↔ (∀ n, A_n ∈ [h_p]^β) ∧ aBar A ∈ (h : μ)` fails for linear sequence spaces
`μ : Submodule ℂ (ℕ → ℂ)` (witnessed already at `μ = ℓ_∞`, `c`, and `c₀` by `diagAlpha p`). -/
theorem not_memMatrixClass_pHahn_mu_iff_aBar {p : ℝ} (hp : 1 < p) :
    ¬ ∀ (μ : Submodule ℂ (ℕ → ℂ)) (A : ℕ → ℕ → ℂ),
      (MemMatrixClass A (pHahnSet p) (μ : Set (ℕ → ℂ)) ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          MemMatrixClass (aBar A) (pHahnSet 1) (μ : Set (ℕ → ℂ))) := by
  intro h
  let lInftySub : Submodule ℂ (ℕ → ℂ) := LinearMap.range (lpToSeqLM ℂ ∞)
  have hlInfty_eq : (lInftySub : Set (ℕ → ℂ)) = {x | MemLInftySeq x} := by
    rw [LinearMap.coe_range, range_lpToSeqLM_infty ℂ]
  have hA := (h lInftySub (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), by
      rw [hlInfty_eq]; exact aBar_diagAlpha_memMatrixClass_h_lInfty hp⟩
  rw [hlInfty_eq] at hA
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp hA

/-- **Theorem 4.3 (concrete failure at `μ = c`)**: `diagAlpha p` refutes Theorem 4.3 at
`μ = {x | MemConvergentSeq x}` for all `1 < p`. -/
theorem not_memMatrixClass_pHahn_c_iff_aBar {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemConvergentSeq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          MemMatrixClass (aBar A) (pHahnSet 1) {x | MemConvergentSeq x}) := by
  intro h
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), aBar_diagAlpha_memMatrixClass_h_c hp⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp
    (memMatrixClass_iff.2 ⟨(memMatrixClass_iff.1 hA).1, fun x hx ↦
      ((memMatrixClass_iff.1 hA).2 x hx).memLInftySeq⟩)

/-- **Theorem 4.3 (concrete failure at `μ = c₀`)**: `diagAlpha p` refutes Theorem 4.3 at
`μ = {x | MemC0Seq x}` for all `1 < p`. -/
theorem not_memMatrixClass_pHahn_c0_iff_aBar {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemC0Seq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          MemMatrixClass (aBar A) (pHahnSet 1) {x | MemC0Seq x}) := by
  intro h
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), aBar_diagAlpha_memMatrixClass_h_c0 hp⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp
    (memMatrixClass_iff.2 ⟨(memMatrixClass_iff.1 hA).1, fun x hx ↦
      ((memMatrixClass_iff.1 hA).2 x hx).memConvergentSeq.memLInftySeq⟩)

end Theorem43

/-! ### Section 3: Theorem 4.4 -/

section Theorem44

/-- **Theorem 4.4 (concrete forward-implication failure at `μ = h_p`)**: for every `1 < p`,
`idMatrix ∈ (h_p : h_p)` while `aTilde idMatrix = mMatrix ∉ (h_p : h)`. -/
theorem not_memMatrixClass_pHahn_pHahn_imp_aTilde_h {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      MemMatrixClass A (pHahnSet p) (pHahnSet p) →
        MemMatrixClass (aTilde A) (pHahnSet p) (pHahnSet 1) := by
  intro h
  have hid_mem : MemMatrixClass idMatrix (pHahnSet p) (pHahnSet p) := by
    refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x _ ↦
      memCSSeq_of_eventually_zero (N := n) (fun k hk ↦ by
        rw [idMatrix_apply, ite_eq_right (by omega), zero_mul]),
      fun x hx ↦ by rwa [matrixTransform_idMatrix]⟩
  have hm_mem := h idMatrix hid_mem
  have haTilde_id : aTilde idMatrix = mMatrix := by
    ext n k
    rw [aTilde_apply, mMatrix_apply, idMatrix_apply, idMatrix_apply]
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne]
      by_cases hsucc : n + 1 = k
      · rw [ite_eq_left hsucc, ite_eq_left hsucc]; ring
      · rw [ite_eq_right hsucc, ite_eq_right hsucc]; ring
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ n + 1 = n)]; ring
    · rw [ite_eq_right hgt.ne', ite_eq_right hgt.ne',
        ite_eq_right (by omega : ¬ n + 1 = k), ite_eq_right (by omega : ¬ n + 1 = k)]; ring
  rw [haTilde_id] at hm_mem
  obtain ⟨x, hxp, hx1⟩ := Set.exists_of_ssubset (pHahnSet_ssubset_of_lt le_rfl hp)
  have hmx := (memMatrixClass_iff.1 hm_mem).2 x hxp
  rw [matrixTransform_mMatrix] at hmx
  have hml1 : MemL1Seq (mTransform x) := (pHahnSet_one_subset_l1_inter_intC0 hmx).1
  have hxc0 : MemC0Seq x := ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hxp)).1
  exact hx1 ((mem_pHahnSet_iff 1 x).2 ((memPHahn_def _ _).2
    ⟨hxc0, (memLpSeq_one_iff_memL1Seq _).2 hml1⟩))

/-- **Theorem 4.4 (forward-implication refutation)**: for every `1 < p`, `A ∈ (μ : h_p)` does
not imply `aTilde A ∈ (μ : h)` for all linear sequence spaces `μ : Submodule ℂ (ℕ → ℂ)`
(`μ = h_p`, `A = idMatrix` has `aTilde idMatrix = mMatrix`). -/
theorem not_memMatrixClass_mu_pHahn_imp_aTilde_h {p : ℝ} (hp : 1 < p) :
    ¬ ∀ (μ : Submodule ℂ (ℕ → ℂ)) (A : ℕ → ℕ → ℂ),
      MemMatrixClass A (μ : Set (ℕ → ℂ)) (pHahnSet p) →
        MemMatrixClass (aTilde A) (μ : Set (ℕ → ℂ)) (pHahnSet 1) := by
  intro h
  let hSub : Submodule ℂ (ℕ → ℂ) := LinearMap.range (PHahnSpace.toSeqLM p hp.le)
  have hh_eq : (hSub : Set (ℕ → ℂ)) = pHahnSet p := by
    rw [LinearMap.coe_range, PHahnSpace.range_toSeqLM]
  refine not_memMatrixClass_pHahn_pHahn_imp_aTilde_h hp fun A hA ↦ ?_
  have hm := h hSub A (by rwa [hh_eq])
  rwa [hh_eq] at hm

/-- **Theorem 4.4 (concrete converse-implication failure at `μ = h_p`)**: for every `1 ≤ p`,
`aTilde A ∈ (h_p : h)` does not imply `A ∈ (h_p : h_p)` (`A = fun _ ↦ unitSeq 0`). -/
theorem not_memMatrixClass_aTilde_h_imp_pHahn_pHahn {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      MemMatrixClass (aTilde A) (pHahnSet p) (pHahnSet 1) →
        MemMatrixClass A (pHahnSet p) (pHahnSet p) := by
  intro h
  let A : ℕ → ℕ → ℂ := fun _ ↦ unitSeq 0
  have h0_mem : MemMatrixClass (aTilde A) (pHahnSet p) (pHahnSet 1) := by
    rw [aTilde_constUnitCol0_eq_zero]
    refine memMatrixClass_iff.2 ⟨fun _ ↦ mem_betaDual_iff.2 fun _ _ ↦
      memCSSeq_of_eventually_zero (N := 0) (fun _ _ ↦ by simp),
      fun x _ ↦ by
        have hzero : matrixTransform (0 : ℕ → ℕ → ℂ) x = 0 := by
          ext n
          rw [matrixTransform_apply, seriesLim_of_eventually_zero (N := 0) fun _ _ ↦ by simp]
          simp
        rw [hzero]
        exact (mem_pHahnSet_iff 1 0).2 (memPHahn_zero zero_lt_one)⟩
  have hA := h A h0_mem
  have hu_mem : unitSeq 0 ∈ pHahnSet p :=
    (mem_pHahnSet_iff p _).2 (memPHahn_of_memFinSeq (by linarith) (memFinSeq_unitSeq 0))
  have hx := (memMatrixClass_iff.1 hA).2 (unitSeq 0) hu_mem
  have hc0 : MemC0Seq (constOneSeq : ℕ → ℂ) := by
    rw [← matrixTransform_constUnitCol0_unitSeq]
    exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
  exact not_memC0Seq_constOneSeq hc0

/-- **Theorem 4.4 (converse-implication refutation)**: for every `1 ≤ p`, `aTilde A ∈ (μ : h)`
does not imply `A ∈ (μ : h_p)` for all linear sequence spaces `μ : Submodule ℂ (ℕ → ℂ)`
(`μ = h_p`, `A = fun _ ↦ unitSeq 0`). -/
theorem not_memMatrixClass_aTilde_h_imp_mu_pHahn {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∀ (μ : Submodule ℂ (ℕ → ℂ)) (A : ℕ → ℕ → ℂ),
      MemMatrixClass (aTilde A) (μ : Set (ℕ → ℂ)) (pHahnSet 1) →
        MemMatrixClass A (μ : Set (ℕ → ℂ)) (pHahnSet p) := by
  intro h
  let hSub : Submodule ℂ (ℕ → ℂ) := LinearMap.range (PHahnSpace.toSeqLM p hp)
  have hh_eq : (hSub : Set (ℕ → ℂ)) = pHahnSet p := by
    rw [LinearMap.coe_range, PHahnSpace.range_toSeqLM]
  refine not_memMatrixClass_aTilde_h_imp_pHahn_pHahn hp fun A hA ↦ ?_
  have hm := h hSub A (by rwa [hh_eq])
  rwa [hh_eq] at hm

end Theorem44

/-! ### Section 4: Corollary 4.5(i)–(iv) -/

section Corollary45

private lemma bddAbove_aBar_diagAlpha_rpow {p : ℝ} (hp : 1 < p) :
    BddAbove (Set.range fun nk : ℕ × ℕ ↦
      (((nk.2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ v ∈ Finset.range (nk.2 + 1), aBar (diagAlpha p) nk.1 v‖) ^
        dualConj p) := by
  have hq0 : 0 ≤ dualConj p := (zero_lt_one.trans (one_lt_dualConj hp)).le
  obtain ⟨M, hM⟩ := bddAbove_aBar_diagAlpha hp
  refine ⟨max M 0 ^ dualConj p, Set.forall_mem_range.2 fun nk ↦ ?_⟩
  exact Real.rpow_le_rpow (by positivity) ((hM ⟨nk, rfl⟩).trans (le_max_left M 0)) hq0

/-- **Corollary 4.5(i) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(h_p : ℓ_∞)` via `aBar A` fails (`diagAlpha p` satisfies the RHS with `q`-norm bound `1`, yet
`diagAlpha p ∉ (h_p : ℓ_∞)`). -/
theorem not_memMatrixClass_pHahn_lInfty_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemLInftySeq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          BddAbove (Set.range fun nk : ℕ × ℕ ↦
            (((nk.2 + 1 : ℕ) : ℝ)⁻¹ *
              ‖∑ v ∈ Finset.range (nk.2 + 1), aBar A nk.1 v‖) ^ dualConj p)) := by
  intro h
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), bddAbove_aBar_diagAlpha_rpow hp⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp hA

/-- **Corollary 4.5(i) (pointwise-`n` reading refutation)**: for every `1 < p`, the literal
`∀ n, BddAbove (range k ↦ ...)` reading of `(4.5)(i)` also fails at `diagAlpha p`. -/
theorem not_memMatrixClass_pHahn_lInfty_iff_paper_pointwise {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemLInftySeq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          ∀ n, BddAbove (Set.range fun k : ℕ ↦
            (((k + 1 : ℕ) : ℝ)⁻¹ *
              ‖∑ v ∈ Finset.range (k + 1), aBar A n v‖) ^ dualConj p)) := by
  intro h
  obtain ⟨M, hM⟩ := bddAbove_aBar_diagAlpha_rpow hp
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), fun n ↦
      ⟨M, Set.forall_mem_range.2 fun k ↦ hM ⟨(n, k), rfl⟩⟩⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp hA

/-- **Corollary 4.5(ii) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(h_p : c)` via `aBar A` fails (`diagAlpha p` satisfies all RHS conditions, yet
`diagAlpha p ∉ (h_p : ℓ_∞)` and hence `diagAlpha p ∉ (h_p : c)`). -/
theorem not_memMatrixClass_pHahn_c_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemConvergentSeq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          BddAbove (Set.range fun nk : ℕ × ℕ ↦
            (((nk.2 + 1 : ℕ) : ℝ)⁻¹ *
              ‖∑ v ∈ Finset.range (nk.2 + 1), aBar A nk.1 v‖) ^ dualConj p) ∧
          ∀ k, MemConvergentSeq fun n ↦ aBar A n k) := by
  intro h
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), bddAbove_aBar_diagAlpha_rpow hp,
      fun k ↦ (aBar_diagAlpha_memC0Seq_col hp k).memConvergentSeq⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp
    (memMatrixClass_iff.2 ⟨(memMatrixClass_iff.1 hA).1, fun x hx ↦
      ((memMatrixClass_iff.1 hA).2 x hx).memLInftySeq⟩)

/-- **Corollary 4.5(iii) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(h_p : c₀)` via `aBar A` fails (`diagAlpha p` satisfies all RHS conditions, yet
`diagAlpha p ∉ (h_p : ℓ_∞)` and hence `diagAlpha p ∉ (h_p : c₀)`). -/
theorem not_memMatrixClass_pHahn_c0_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemC0Seq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          BddAbove (Set.range fun nk : ℕ × ℕ ↦
            (((nk.2 + 1 : ℕ) : ℝ)⁻¹ *
              ‖∑ v ∈ Finset.range (nk.2 + 1), aBar A nk.1 v‖) ^ dualConj p) ∧
          ∀ k, MemC0Seq fun n ↦ aBar A n k) := by
  intro h
  have hA := (h (diagAlpha p)).2
    ⟨diagAlpha_row_mem_betaDual p (pHahnSet p), bddAbove_aBar_diagAlpha_rpow hp,
      aBar_diagAlpha_memC0Seq_col hp⟩
  exact diagAlpha_not_memMatrixClass_pHahn_lInfty hp
    (memMatrixClass_iff.2 ⟨(memMatrixClass_iff.1 hA).1, fun x hx ↦
      ((memMatrixClass_iff.1 hA).2 x hx).memConvergentSeq.memLInftySeq⟩)

/-- **Corollary 4.5(iv) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(h_p : ℓ₁)` via `aBar A` fails (`idMatrix` satisfies all RHS conditions with `q = dualConj p > 1`,
yet `((n + 1)⁻¹) ∈ h_p` has `idMatrix x = x ∉ ℓ₁`). -/
theorem not_memMatrixClass_pHahn_l1_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A (pHahnSet p) {x | MemL1Seq x} ↔
        (∀ n, A n ∈ betaDual (pHahnSet p)) ∧
          (∀ k, Summable fun n ↦ ‖aBar A n k‖ ^ dualConj p) ∧
          BddAbove (Set.range fun k : ℕ ↦
            (((k + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p *
              ∑' n, ‖∑ v ∈ Finset.range (k + 1), aBar A n v‖ ^ dualConj p)) := by
  intro h
  let q : ℝ := dualConj p
  have hq : 1 < q := one_lt_dualConj hp
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have haBar_id (n k : ℕ) :
      aBar (idMatrix : ℕ → ℕ → ℂ) n k =
        if k ≤ n then (((n + 1 : ℕ) : ℂ)⁻¹) else 0 := by
    rw [aBar_apply]
    by_cases hkn : k ≤ n
    · rw [ite_eq_left hkn, tsum_eq_single (n - k)]
      · have hadd : k + (n - k) = n := Nat.add_sub_cancel' hkn
        rw [hadd, idMatrix_apply, ite_eq_left rfl, one_div]
      · intro j hj
        have hne : n ≠ k + j := by omega
        rw [idMatrix_apply, ite_eq_right hne, zero_div]
    · rw [ite_eq_right hkn]
      calc ∑' j : ℕ, (idMatrix : ℕ → ℕ → ℂ) n (k + j) / ((k + j + 1 : ℕ) : ℂ)
          = ∑' _j : ℕ, (0 : ℂ) := tsum_congr fun j ↦ by
              have hne : n ≠ k + j := by omega
              rw [idMatrix_apply, ite_eq_right hne, zero_div]
        _ = 0 := tsum_zero
  have hinv_q : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) ^ q := by
    have hps := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hq)
    refine hps.congr fun n ↦ ?_
    rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  have hrow : ∀ n, (idMatrix : ℕ → ℕ → ℂ) n ∈ betaDual (pHahnSet p) := fun n ↦
    mem_betaDual_iff.2 fun _ _ ↦ memCSSeq_of_eventually_zero (N := n)
      fun k hk ↦ by rw [idMatrix_apply, ite_eq_right (by omega), zero_mul]
  have hcol_q (k : ℕ) : Summable fun n ↦ ‖aBar (idMatrix : ℕ → ℕ → ℂ) n k‖ ^ q := by
    refine hinv_q.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) fun n ↦ ?_
    rw [haBar_id]
    split_ifs with hkn
    · rw [norm_inv, Complex.norm_natCast]
    · rw [norm_zero, Real.zero_rpow (by linarith)]
      exact Real.rpow_nonneg (by positivity) q
  have hsum_val (k n : ℕ) :
      ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v‖ ^ q =
        if n < k then 1 else ((k + 1 : ℕ) : ℝ) ^ q * (((n + 1 : ℕ) : ℝ)⁻¹) ^ q := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    by_cases hnk : n < k
    · rw [ite_eq_left hnk]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (k + 1) :=
        Finset.range_mono (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hnk))
      have heq : ∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v = 1 := by
        rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
          have hvn : ¬ v ≤ n := fun hle ↦ hv (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
          rw [haBar_id, ite_eq_right hvn])]
        rw [Finset.sum_congr rfl fun v hv ↦ by
          rw [haBar_id, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hv))]]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_inv_cancel₀ hne
      rw [heq, norm_one, Real.one_rpow]
    · have hkn : k ≤ n := not_lt.1 hnk
      rw [ite_eq_right hnk]
      have heq : ∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v =
          ((k + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ)⁻¹) := by
        rw [Finset.sum_congr rfl fun v hv ↦ by
          rw [haBar_id, ite_eq_left ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)).trans hkn)]]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [heq, norm_mul, Complex.norm_natCast, norm_inv, Complex.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  have hsum_term (k : ℕ) :
      Summable fun n ↦ ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v‖ ^ q := by
    refine (hinv_q.mul_left (((k + 1 : ℕ) : ℝ) ^ q)).of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) fun n ↦ ?_
    rw [hsum_val]
    split_ifs with hnk
    · have hkn_le : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hnk.le
      have hdiv : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact hkn_le
      calc (1 : ℝ) = (1 : ℝ) ^ q := Real.one_rpow q |>.symm
        _ ≤ (((k + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹)) ^ q :=
            Real.rpow_le_rpow zero_le_one hdiv hq0
        _ = ((k + 1 : ℕ) : ℝ) ^ q * (((n + 1 : ℕ) : ℝ)⁻¹) ^ q :=
            Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
    · exact le_rfl
  have hbdd : BddAbove (Set.range fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ)⁻¹) ^ q *
        ∑' n, ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v‖ ^ q) := by
    refine ⟨1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ q, Set.forall_mem_range.2 fun k ↦ ?_⟩
    have hsplit := ((hsum_term k).mul_left ((((k + 1 : ℕ) : ℝ)⁻¹) ^ q)).sum_add_tsum_nat_add k
    rw [← tsum_mul_left, ← hsplit]
    have hpref : ∑ n ∈ Finset.range k,
        (((k + 1 : ℕ) : ℝ)⁻¹) ^ q *
          ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v‖ ^ q ≤ 1 := by
      have heq : ∑ n ∈ Finset.range k,
          (((k + 1 : ℕ) : ℝ)⁻¹) ^ q *
            ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) n v‖ ^ q =
          (k : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
        rw [Finset.sum_congr rfl fun n hn ↦ by
          rw [hsum_val k n, ite_eq_left (Finset.mem_range.1 hn), mul_one]]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [heq]
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ q := by
        calc (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          _ = ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ q :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) hq.le
      have hcancel : ((k + 1 : ℕ) : ℝ) ^ q * (((k + 1 : ℕ) : ℝ)⁻¹) ^ q = 1 := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), Real.one_rpow]
      calc (k : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹) ^ q
          ≤ ((k + 1 : ℕ) : ℝ) ^ q * (((k + 1 : ℕ) : ℝ)⁻¹) ^ q :=
            mul_le_mul_of_nonneg_right hk1 (Real.rpow_nonneg (by positivity) q)
        _ = 1 := hcancel
    have htail : ∑' m : ℕ,
        (((k + 1 : ℕ) : ℝ)⁻¹) ^ q *
          ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) (m + k) v‖ ^ q ≤
        ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)⁻¹) ^ q := by
      have hcancel : (((k + 1 : ℕ) : ℝ)⁻¹) ^ q * ((k + 1 : ℕ) : ℝ) ^ q = 1 := by
        rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)), Real.one_rpow]
      have hfn (m : ℕ) :
          (((k + 1 : ℕ) : ℝ)⁻¹) ^ q *
            ‖∑ v ∈ Finset.range (k + 1), aBar (idMatrix : ℕ → ℕ → ℂ) (m + k) v‖ ^ q =
          (((m + k + 1 : ℕ) : ℝ)⁻¹) ^ q := by
        rw [hsum_val k (m + k), ite_eq_right (by omega), ← mul_assoc, hcancel, one_mul]
      simp_rw [hfn]
      have hsplit_q := hinv_q.sum_add_tsum_nat_add k
      have h0 : 0 ≤ ∑ n ∈ Finset.range k, (((n + 1 : ℕ) : ℝ)⁻¹) ^ q :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) q
      have hshift : (∑' m : ℕ, (((m + k + 1 : ℕ) : ℝ)⁻¹) ^ q) =
          ∑' m : ℕ, (((k + m + 1 : ℕ) : ℝ)⁻¹) ^ q :=
        tsum_congr fun m ↦ by simp only [add_comm m k]
      rw [hshift]
      linarith
    exact add_le_add hpref htail
  have hA := (h idMatrix).2 ⟨hrow, hcol_q, hbdd⟩
  let x : ℕ → ℂ := fun n ↦ (((n + 1 : ℕ) : ℂ)⁻¹)
  have hx_mem : x ∈ pHahnSet p := by
    refine (mem_pHahnSet_iff p x).2 ((memPHahn_def _ _).2 ⟨?_, ?_⟩)
    · rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact (tendsto_inv_atTop_zero.comp hnat).congr fun n ↦ by
        simp only [Function.comp_apply, x, norm_inv, Complex.norm_natCast]
    · rw [memLpSeq_def]
      have hm_eq (n : ℕ) : ‖mTransform x n‖ ^ p = 1 / ((n + 2 : ℕ) : ℝ) ^ p := by
        have h1 : mTransform x n = (((n + 2 : ℕ) : ℂ)⁻¹) := by
          rw [mTransform_apply]
          have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
          have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (n + 1))
          dsimp only [x]
          rw [show n + 1 + 1 = n + 2 by omega]
          field_simp
          push_cast
          ring
        rw [h1, norm_inv, Complex.norm_natCast, Real.inv_rpow (Nat.cast_nonneg _), one_div]
      simp_rw [hm_eq]
      exact (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_rpow.2 hp)
  have hx_l1 := (memMatrixClass_iff.1 hA).2 x hx_mem
  rw [matrixTransform_idMatrix, Set.mem_ofPred_eq, memL1Seq_def] at hx_l1
  have hharm : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).1 (hx_l1.congr fun n ↦ by
      dsimp only [x]
      rw [norm_inv, Complex.norm_natCast])
  exact Real.not_summable_natCast_inv hharm

end Corollary45

/-! ### Section 5: Corollary 4.6(i)–(ii) -/

section Corollary46

/-- **Corollary 4.6(i) (repaired sharp characterization)**: for `1 < p`, `A ∈ (ℓ₁ : h_p)` if and
only if every column of `A` tends to `0`, every column of `aTilde A` is in `ℓ_p`, and
`sup_k ∑' n, ‖aTilde A n k‖ ^ p < ∞`. -/
theorem memMatrixClass_l1_pHahn_iff {p : ℝ} (hp : 1 < p) (A : ℕ → ℕ → ℂ) :
    MemMatrixClass A {x | MemL1Seq x} (pHahnSet p) ↔
      (∀ k, MemC0Seq fun n ↦ A n k) ∧
        (∀ k, Summable fun n ↦ ‖aTilde A n k‖ ^ p) ∧
        BddAbove (Set.range fun k : ℕ ↦ ∑' n, ‖aTilde A n k‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  rw [memMatrixClass_pHahn_iff_c0_and_aTilde_lp, memMatrixClass_l1_c0_iff,
    memMatrixClass_l1_memLpSeq_iff hp.le]
  constructor
  · rintro ⟨⟨_, hc0⟩, ⟨hsum, hbdd⟩⟩
    exact ⟨hc0, hsum, hbdd⟩
  · rintro ⟨hc0, hsum, M, hM⟩
    have hM0 : 0 ≤ M :=
      (tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg (aTilde A n 0)) p).trans (hM ⟨0, rfl⟩)
    refine ⟨⟨⟨coordBoundConst p * M ^ (1 / p), fun n k ↦ ?_⟩, hc0⟩, ⟨hsum, M, hM⟩⟩
    have hsum' (k : ℕ) : Summable fun n ↦ ‖mTransform (fun m ↦ A m k) n‖ ^ p :=
      (hsum k).congr fun n ↦ by rw [mTransform_apply, aTilde_apply]
    let col : PHahnSpace p hp.le := ⟨fun m ↦ A m k, hc0 k, (memLpSeq_def _ _).2 (hsum' k)⟩
    have hcol_norm : ‖col‖ = (∑' m, ‖aTilde A m k‖ ^ p) ^ (1 / p) := by
      rw [PHahnSpace.norm_def]
      exact congrArg (· ^ (1 / p)) (tsum_congr fun m ↦ by
        change ‖mTransform (fun r ↦ A r k) m‖ ^ p = ‖aTilde A m k‖ ^ p
        rw [mTransform_apply, aTilde_apply])
    have hcol_le : ‖col‖ ≤ M ^ (1 / p) := by
      rw [hcol_norm]
      exact Real.rpow_le_rpow
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (hM ⟨k, rfl⟩) (by positivity)
    calc ‖A n k‖ = ‖col n‖ := rfl
      _ ≤ coordBoundConst p * ‖col‖ := col.norm_apply_le n
      _ ≤ coordBoundConst p * M ^ (1 / p) :=
          mul_le_mul_of_nonneg_left hcol_le (coordBoundConst_nonneg p)

/-- **Corollary 4.6(i) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(ℓ₁ : h_p)` fails (`A = fun _ ↦ unitSeq 0` has `aTilde A = 0`, yet `A ∉ (ℓ₁ : h_p)`). -/
theorem not_memMatrixClass_l1_pHahn_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A {x | MemL1Seq x} (pHahnSet p) ↔
        ∃ M : ℝ, ∀ K : Finset ℕ,
          Summable (fun k ↦ ‖∑ n ∈ K, aTilde A n k‖) ∧
          ∑' k, ‖∑ n ∈ K, aTilde A n k‖ ≤ M) := by
  intro h
  let A : ℕ → ℕ → ℂ := fun _ ↦ unitSeq 0
  have hrhs : ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun k ↦ ‖∑ n ∈ K, aTilde A n k‖) ∧ ∑' k, ‖∑ n ∈ K, aTilde A n k‖ ≤ M := by
    rw [aTilde_constUnitCol0_eq_zero]
    exact ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩
  have hA := (h A).2 hrhs
  have hc0 := ((memMatrixClass_l1_pHahn_iff hp A).1 hA).1 0
  have heq : (fun n ↦ A n 0) = constOneSeq := by
    ext n
    rw [constOneSeq_apply]
    simp [A, unitSeq_self]
  rw [heq] at hc0
  exact not_memC0Seq_constOneSeq hc0

/-- **Corollary 4.6(ii) (true triple equality)**: `(c : h_p) = (c₀ : h_p) = (ℓ_∞ : h_p)` for
every `1 < p`. -/
theorem matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn {p : ℝ} (hp : 1 < p) :
    {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemConvergentSeq x} (pHahnSet p)} =
      {A | MemMatrixClass A {x | MemC0Seq x} (pHahnSet p)} ∧
    {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemC0Seq x} (pHahnSet p)} =
      {A | MemMatrixClass A {x | MemLInftySeq x} (pHahnSet p)} := by
  have hsub_c0_c : ({x : ℕ → ℂ | MemC0Seq x}) ⊆ {x | MemConvergentSeq x} :=
    fun _ hx ↦ hx.memConvergentSeq
  have hsub_c_inf : ({x : ℕ → ℂ | MemConvergentSeq x}) ⊆ {x | MemLInftySeq x} :=
    fun _ hx ↦ hx.memLInftySeq
  have hsub_c0_inf : ({x : ℕ → ℂ | MemC0Seq x}) ⊆ {x | MemLInftySeq x} :=
    hsub_c0_c.trans hsub_c_inf
  have hc0_to_inf : {A : ℕ → ℕ → ℂ | MemMatrixClass A {x | MemC0Seq x} (pHahnSet p)} ⊆
      {A | MemMatrixClass A {x | MemLInftySeq x} (pHahnSet p)} := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    have hA_c0 : MemMatrixClass A {x | MemC0Seq x} {y | MemC0Seq y} :=
      ((memMatrixClass_pHahn_iff_c0_and_aTilde_lp p A _).1 hA).1
    have hrow_l1 : ∀ n, Summable fun k ↦ ‖A n k‖ :=
      ((hasBoundedRowL1_def A).1 ((memMatrixClass_c0_c0_iff A).1 hA_c0).1).1
    have haTilde_row_l1 (n : ℕ) : Summable fun k ↦ ‖aTilde A n k‖ := by
      refine (((hrow_l1 n).add (hrow_l1 (n + 1))).mul_left ((n + 1 : ℕ) : ℝ)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [aTilde_apply, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)
    have hrow_beta : ∀ n, A n ∈ betaDual {y | MemLInftySeq y} := fun n ↦
      (mem_betaDual_lInfty_iff (A n)).2 (hrow_l1 n)
    have hA' : MemMatrixClass A (Set.range (c0ToSeqLM ℂ))
        (Set.range (PHahnSpace.toSeqLM p hp.le)) := by
      rwa [range_c0ToSeqLM ℂ, PHahnSpace.range_toSeqLM p hp.le]
    let L := matrixTransformCLM (isBKSpace_c0 ℂ) (PHahnSpace.isBKSpace p hp.le) hA'
    have hp0 : 0 < p := by linarith
    let q : ℝ := dualConj p
    have hq : 1 < q := one_lt_dualConj hp
    have hpq : p.HolderConjugate q := holderConjugate_dualConj hp
    have hinv_q : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ)⁻¹) ^ q := by
      have hps := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hq)
      refine hps.congr fun m ↦ ?_
      rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    refine memMatrixClass_iff.2 ⟨hrow_beta, fun y hy ↦ (mem_pHahnSet_iff p _).2 ?_⟩
    obtain ⟨C, hC⟩ := (memLInftySeq_def y).1 hy
    have hC0 : 0 ≤ C := (norm_nonneg (y 0)).trans (hC ⟨0, rfl⟩)
    let yK : ℕ → ZeroAtInftyContinuousMap ℕ ℂ := fun K ↦
      ∑ k ∈ Finset.range K, ZeroAtInftyContinuousMap.single k (y k)
    have hyK_apply (K j : ℕ) : (yK K : ℕ → ℂ) j = if j < K then y j else 0 := by
      simp only [yK, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
        ZeroAtInftyContinuousMap.single_apply]
      by_cases hj : j < K
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro hmem; exact (hmem (Finset.mem_range.2 hj)).elim
      · rw [ite_eq_right hj, Finset.sum_eq_zero]
        intro k hk
        have hjk : j ≠ k := by have := Finset.mem_range.1 hk; omega
        simp [hjk]
    have hyK_norm (K : ℕ) : ‖yK K‖ ≤ C :=
      (ZeroAtInftyContinuousMap.norm_le hC0).2 fun j ↦ by
        rw [hyK_apply]
        split_ifs
        · exact hC ⟨j, rfl⟩
        · simpa only [norm_zero] using hC0
    have hL_bound (K : ℕ) : ‖L (yK K)‖ ≤ ‖L‖ * C :=
      (L.le_opNorm (yK K)).trans (mul_le_mul_of_nonneg_left (hyK_norm K) (norm_nonneg L))
    have hLyK_seq (K : ℕ) : (L (yK K) : ℕ → ℂ) = matrixTransform A (c0ToSeqLM ℂ (yK K)) := by
      ext n
      rw [← PHahnSpace.toSeqLM_apply p hp.le]
      exact congrFun
        (matrixTransformCLM_apply (isBKSpace_c0 ℂ) (PHahnSpace.isBKSpace p hp.le) hA' (yK K)) n
    have hLyK_coord (K n : ℕ) : (L (yK K) : ℕ → ℂ) n = ∑ k ∈ Finset.range K, A n k * y k := by
      rw [hLyK_seq K, matrixTransform_apply,
        seriesLim_of_eventually_zero (N := K) fun k hk ↦ by
          rw [c0ToSeqLM_apply, hyK_apply, ite_eq_right (by omega), mul_zero]]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ by
        rw [c0ToSeqLM_apply, hyK_apply, ite_eq_left (Finset.mem_range.1 hk)],
        c0ToSeqLM_apply, hyK_apply, ite_eq_right (lt_irrefl K), mul_zero, add_zero]
    have hLyK_m (K n : ℕ) :
        mTransform (L (yK K) : ℕ → ℂ) n = ∑ k ∈ Finset.range K, aTilde A n k * y k := by
      have hc0_yK : c0ToSeqLM ℂ (yK K) ∈ {z | MemC0Seq z} := by
        rw [← range_c0ToSeqLM ℂ]
        exact ⟨yK K, rfl⟩
      rw [hLyK_seq K, mTransform_matrixTransform_eq_aTilde (memMatrixClass_iff.1 hA_c0).1 hc0_yK,
        matrixTransform_apply,
        seriesLim_of_eventually_zero (N := K) fun k hk ↦ by
          rw [c0ToSeqLM_apply, hyK_apply, ite_eq_right (by omega), mul_zero]]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ by
        rw [c0ToSeqLM_apply, hyK_apply, ite_eq_left (Finset.mem_range.1 hk)],
        c0ToSeqLM_apply, hyK_apply, ite_eq_right (lt_irrefl K), mul_zero, add_zero]
    have hAy_sum (n : ℕ) : Summable fun k ↦ A n k * y k :=
      ((hrow_l1 n).mul_right C).of_norm_bounded fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg _)
    have haTilde_y_sum (n : ℕ) : Summable fun k ↦ aTilde A n k * y k :=
      ((haTilde_row_l1 n).mul_right C).of_norm_bounded fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg _)
    have hAy_tendsto (n : ℕ) :
        Tendsto (fun K ↦ (L (yK K) : ℕ → ℂ) n) atTop (𝓝 (matrixTransform A y n)) := by
      simp_rw [hLyK_coord]
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (hAy_sum n)]
      exact (hAy_sum n).hasSum.tendsto_sum_nat
    have haTilde_y_tendsto (n : ℕ) :
        Tendsto (fun K ↦ mTransform (L (yK K) : ℕ → ℂ) n) atTop
          (𝓝 (matrixTransform (aTilde A) y n)) := by
      simp_rw [hLyK_m]
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable (haTilde_y_sum n)]
      exact (haTilde_y_sum n).hasSum.tendsto_sum_nat
    have hc0_out : MemC0Seq (matrixTransform A y) := by
      rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      have hcoord_le (n K : ℕ) :
          ‖(L (yK K) : ℕ → ℂ) n‖ ≤
            (‖L‖ * C) * (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) := by
        have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
        let x : PHahnSpace p hp.le := L (yK K)
        have hinv : (PHahnSpace.toLpEquiv p hp.le).symm (PHahnSpace.toLpEquiv p hp.le x) = x :=
          (PHahnSpace.toLpEquiv p hp.le).left_inv x
        have hx_eq : x n = ∑' j, mTransform (x : ℕ → ℂ) (n + j) / ((n + j + 1 : ℕ) : ℂ) := by
          have h0 := congrFun (congrArg (fun z : PHahnSpace p hp.le ↦ (z : ℕ → ℂ)) hinv) n
          rw [PHahnSpace.toLpEquiv_symm_apply] at h0
          refine h0.symm.trans (tsum_congr fun j ↦ ?_)
          rw [PHahnSpace.toLpEquiv_apply]
        have hf_sum : Summable fun j ↦ ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p := by
          have hs := (memLpSeq_def _ _).1 x.memLp
          exact ((summable_nat_add_iff n).2 hs).congr fun j ↦ by rw [add_comm]
        have hg_sum : Summable fun j ↦ (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q := by
          exact ((summable_nat_add_iff n).2 hinv_q).congr fun j ↦ by rw [add_comm j n]
        have hho := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
          (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity) hf_sum hg_sum
        have hnorm_sum : Summable fun j ↦
            ‖mTransform (x : ℕ → ℂ) (n + j) / ((n + j + 1 : ℕ) : ℂ)‖ := by
          refine hho.1.congr fun j ↦ ?_
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        have hnorm_x : (∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p) ^ (1 / p) ≤ ‖x‖ := by
          have htail : ∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p ≤ ‖x‖ ^ p := by
            rw [PHahnSpace.norm_rpow_eq_tsum]
            have hs := (memLpSeq_def _ _).1 x.memLp
            have hsp := hs.sum_add_tsum_nat_add n
            have h0 : 0 ≤ ∑ j ∈ Finset.range n, ‖mTransform (x : ℕ → ℂ) j‖ ^ p :=
              Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
            have hsh : (∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p) =
                ∑' j, ‖mTransform (x : ℕ → ℂ) (j + n)‖ ^ p :=
              tsum_congr fun j ↦ by simp only [add_comm n j]
            linarith
          calc (∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p) ^ (1 / p)
              ≤ (‖x‖ ^ p) ^ (1 / p) :=
                Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
                  htail (by positivity)
            _ = ‖x‖ := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        calc ‖(L (yK K) : ℕ → ℂ) n‖
            = ‖∑' j, mTransform (x : ℕ → ℂ) (n + j) / ((n + j + 1 : ℕ) : ℂ)‖ := by
              change ‖x n‖ = _
              rw [hx_eq]
          _ ≤ ∑' j, ‖mTransform (x : ℕ → ℂ) (n + j) / ((n + j + 1 : ℕ) : ℂ)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ = ∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ * ((n + j + 1 : ℕ) : ℝ)⁻¹ :=
              tsum_congr fun j ↦ by rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          _ ≤ (∑' j, ‖mTransform (x : ℕ → ℂ) (n + j)‖ ^ p) ^ (1 / p) *
                (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) := hho.2
          _ ≤ ‖x‖ * (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) :=
              mul_le_mul_of_nonneg_right hnorm_x
                (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) q) _)
          _ ≤ (‖L‖ * C) * (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) :=
              mul_le_mul_of_nonneg_right (hL_bound K)
                (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) q) _)
      have hAy_le (n : ℕ) :
          ‖matrixTransform A y n‖ ≤
            (‖L‖ * C) * (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q) :=
        le_of_tendsto (hAy_tendsto n).norm (Eventually.of_forall (hcoord_le n))
      have htail_lim : Tendsto (fun n : ℕ ↦ ∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) atTop (𝓝 0) :=
        (tendsto_sum_nat_add fun m ↦ (((m + 1 : ℕ) : ℝ)⁻¹) ^ q).congr fun n ↦
          tsum_congr fun j ↦ by simp only [add_comm n j]
      have hrpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / q)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
      have hrpow_lim :
          Tendsto (fun n : ℕ ↦ (∑' j, (((n + j + 1 : ℕ) : ℝ)⁻¹) ^ q) ^ (1 / q))
            atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)] using
          hrpow_cont.tendsto.comp htail_lim
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hAy_le
        (by simpa only [mul_zero] using hrpow_lim.const_mul (‖L‖ * C))
    have hLp_out : MemLpSeq p (mTransform (matrixTransform A y)) := by
      rw [memLpSeq_def, mTransform_matrixTransform_eq_aTilde hrow_beta hy]
      refine summable_of_sum_range_le (c := (‖L‖ * C) ^ p)
        (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun N ↦ ?_
      have htend_N :
          Tendsto (fun K ↦ ∑ n ∈ Finset.range N, ‖mTransform (L (yK K) : ℕ → ℂ) n‖ ^ p)
            atTop (𝓝 (∑ n ∈ Finset.range N, ‖matrixTransform (aTilde A) y n‖ ^ p)) :=
        tendsto_finsetSum (Finset.range N) fun n _ ↦
          ((haTilde_y_tendsto n).norm).rpow_const (Or.inr hp0.le)
      refine le_of_tendsto htend_N (Eventually.of_forall fun K ↦ ?_)
      have hsum_L : Summable fun n ↦ ‖mTransform (L (yK K) : ℕ → ℂ) n‖ ^ p :=
        (memLpSeq_def _ _).1 (L (yK K)).memLp
      calc ∑ n ∈ Finset.range N, ‖mTransform (L (yK K) : ℕ → ℂ) n‖ ^ p
          ≤ ∑' n, ‖mTransform (L (yK K) : ℕ → ℂ) n‖ ^ p :=
            hsum_L.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
        _ = ‖L (yK K)‖ ^ p := (PHahnSpace.norm_rpow_eq_tsum (L (yK K))).symm
        _ ≤ (‖L‖ * C) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hL_bound K) hp0.le
    exact (memPHahn_def _ _).2 ⟨hc0_out, hLp_out⟩
  refine ⟨Set.Subset.antisymm (fun _ hA ↦ memMatrixClass_mono_left hsub_c0_c hA)
    (fun _ hA ↦ memMatrixClass_mono_left hsub_c_inf (hc0_to_inf hA)),
    Set.Subset.antisymm hc0_to_inf (fun _ hA ↦ memMatrixClass_mono_left hsub_c0_inf hA)⟩

/-- **Corollary 4.6(ii) (Case-2 refutation)**: for every `1 < p`, the paper's characterization of
`(c : h_p) = (c₀ : h_p) = (ℓ_∞ : h_p)` fails (`A = fun _ ↦ unitSeq 0` has `aTilde A = 0`, yet
`A ∉ (c : h_p)`). -/
theorem not_memMatrixClass_c_pHahn_iff_paper {p : ℝ} (hp : 1 < p) :
    ¬ ∀ A : ℕ → ℕ → ℂ,
      (MemMatrixClass A {x | MemConvergentSeq x} (pHahnSet p) ↔
        ∃ M : ℝ, ∀ K : Finset ℕ,
          Summable (fun n ↦ ‖∑ k ∈ K, aTilde A n k‖) ∧
          ∑' n, ‖∑ k ∈ K, aTilde A n k‖ ≤ M) := by
  intro h
  let A : ℕ → ℕ → ℂ := fun _ ↦ unitSeq 0
  have hrhs : ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun n ↦ ‖∑ k ∈ K, aTilde A n k‖) ∧ ∑' n, ‖∑ k ∈ K, aTilde A n k‖ ≤ M := by
    rw [aTilde_constUnitCol0_eq_zero]
    exact ⟨0, fun _ ↦ ⟨by simp, by simp⟩⟩
  have hA := (h A).2 hrhs
  have hA_inf : MemMatrixClass A {x | MemLInftySeq x} (pHahnSet p) := by
    have h1 := (matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn hp).1
    have h2 := (matrixClass_c_pHahn_eq_c0_pHahn_eq_lInfty_pHahn hp).2
    have hm : A ∈ {B | MemMatrixClass B {x | MemConvergentSeq x} (pHahnSet p)} := hA
    rw [h1, h2] at hm
    exact hm
  have hx := (memMatrixClass_iff.1 hA_inf).2 (unitSeq 0)
    (memFinSeq_unitSeq 0).memL1Seq.memCSSeq.memC0Seq.memConvergentSeq.memLInftySeq
  have hc0 : MemC0Seq (constOneSeq : ℕ → ℂ) := by
    rw [← matrixTransform_constUnitCol0_unitSeq]
    exact ((memPHahn_def _ _).1 ((mem_pHahnSet_iff _ _).1 hx)).1
  exact not_memC0Seq_constOneSeq hc0

end Corollary46

end Papers.arxiv_1401_2475
