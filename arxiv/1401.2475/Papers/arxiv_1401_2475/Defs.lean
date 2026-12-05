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

public import PaperLib.Analysis.SequenceSpace.FrechetShift
public import PaperLib.Analysis.SequenceSpace.Hahn
public import PaperLib.Analysis.SequenceSpace.LpMatrixClass
public import PaperLib.Analysis.SequenceSpace.SeriesDual

import Mathlib.Analysis.PSeries

/-!
# Definitions and Banach BK-Space Structure for the $p$-Hahn Space $h_p$

Core definitions, canonical carriers, algebraic/normed/BK-space/FK-space structures, and
standing-hypothesis non-vacuity checks for Murat Kirişci's paper *"$p$-Hahn Sequence Space"*
(`arXiv:1401.2475`), using 1-based shifted natural indices (`k ↦ n + 1` on `ℕ → ℂ`) aligned with
`SequenceSpace.GenHahnSpace`.

## Main declarations

* `mTransform`, `mMatrix`, `MemPHahn`, `pHahnSet`, `PHahnSpace`: the $M$-transform
  `(M x)_n = (n + 1)(x_n - x_{n+1})`, membership in $h_p$ ($1 \le p < \infty$), and the normed
  Banach BK-space / FK-space `PHahnSpace p hp`.
* `PHahnSpace.toLpEquiv`, `PHahnSpace.toSeqLM`, `PHahnSpace.isBKSpace`,
  `PHahnSpace.unitVec`, `PHahnSpace.seqSection`: isometric isomorphism $h_p \simeqₗᵢ \ell_p$,
  coordinate embedding, BK-space instance, canonical unit vectors, and coordinate sections.
* `IsADSpace`, `bBasis`, `bBasisVec`: $AD$-property predicate and basis vectors $b^{(k)}$.
* `intSpace`, `MemBVpSeq`, `MemBV0pSeq`, `sigmaInfty`, `dualConj`, `d1Set`, `d2Set`, `d3Set`,
  `fDual`, `aTilde`, `aBar`: derived sequence spaces, dual candidate sets, and transformed matrices.
* `nonvacuity_pHahnSpace`: joint non-vacuity of the standing hypotheses for all `1 < p`.

## Source correspondence

* `main.tex`:
  - §1 (L59–98): `intSpace`, `MemBVpSeq`, `MemBV0pSeq`, `IsADSpace`, `dualConj`.
  - §2 (L102–147, L215–222): `mTransform`, `mMatrix`, `MemPHahn`, `pHahnSet`, `PHahnSpace`,
    `bBasis`, `bBasisVec`.
  - §3 (L298–302, L360–392): `sigmaInfty`, `d1Set`, `d2Set`, `d3Set`, `fDual`.
  - §4 (L451–493): `aTilde`, `aBar`.

## Formalization Notes

* Line 59 defines $\mathbb{N} = \{0, 1, 2, \dots\}$ and line 74 sums from $0$, whereas lines
  60–64, 104, 131–137, 218–221, 308–312, 384, and 397 use 1-based weights $k$, $1/k$, and
  $x_{k-1}$. We formalize canonically with 1-based shifted indices `n ↦ n + 1` matching
  `SequenceSpace.GenHahnSpace`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_1401_2475

open SequenceSpace

/-! ### Section 1: The $M$-transform, $M$-matrix, and $p$-Hahn membership -/

/-- The weighted forward-difference transform `(M x)_n = (n + 1)(x_n - x_{n+1})` on `ℕ → ℂ`. -/
def mTransform (x : ℕ → ℂ) (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) * forwardDiff x n

theorem mTransform_def (x : ℕ → ℂ) :
    mTransform x = fun n ↦ ((n + 1 : ℕ) : ℂ) * forwardDiff x n := (rfl)

@[simp]
theorem mTransform_apply (x : ℕ → ℂ) (n : ℕ) :
    mTransform x n = ((n + 1 : ℕ) : ℂ) * (x n - x (n + 1)) := (rfl)

@[simp]
theorem mTransform_zero : mTransform 0 = 0 := by ext n; simp

@[simp]
theorem mTransform_neg (x : ℕ → ℂ) : mTransform (-x) = -mTransform x := by
  ext n; simp only [mTransform_apply, Pi.neg_apply]; ring

@[simp]
theorem mTransform_add (x y : ℕ → ℂ) : mTransform (x + y) = mTransform x + mTransform y := by
  ext n; simp only [mTransform_apply, Pi.add_apply]; ring

@[simp]
theorem mTransform_sub (x y : ℕ → ℂ) : mTransform (x - y) = mTransform x - mTransform y := by
  ext n; simp only [mTransform_apply, Pi.sub_apply]; ring

@[simp]
theorem mTransform_smul (c : ℂ) (x : ℕ → ℂ) : mTransform (c • x) = c • mTransform x := by
  ext n; simp only [mTransform_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem norm_mTransform_apply (x : ℕ → ℂ) (n : ℕ) :
    ‖mTransform x n‖ = ((n + 1 : ℕ) : ℝ) * ‖forwardDiff x n‖ := by
  rw [mTransform_apply, norm_mul, Complex.norm_natCast, forwardDiff_apply]

/-- The infinite matrix representation of `mTransform`: diagonal `n + 1`, superdiagonal `-(n + 1)`,
and `0` elsewhere. -/
def mMatrix : ℕ → ℕ → ℂ :=
  fun n k ↦ if n = k then ((n + 1 : ℕ) : ℂ) else if n + 1 = k then -((n + 1 : ℕ) : ℂ) else 0

theorem mMatrix_def : mMatrix =
    fun n k ↦ if n = k then ((n + 1 : ℕ) : ℂ) else if n + 1 = k then -((n + 1 : ℕ) : ℂ) else 0 :=
  (rfl)

@[simp]
theorem mMatrix_apply (n k : ℕ) : mMatrix n k =
    if n = k then ((n + 1 : ℕ) : ℂ) else if n + 1 = k then -((n + 1 : ℕ) : ℂ) else 0 :=
  (rfl)

/-- Applying `matrixTransform mMatrix` recovers `mTransform`. -/
@[simp]
theorem matrixTransform_mMatrix (x : ℕ → ℂ) : matrixTransform mMatrix x = mTransform x := by
  ext n
  rw [matrixTransform_apply, seriesLim_of_eventually_zero (N := n + 1) (fun k hk ↦ by
    rw [mMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [mTransform_apply, sub_eq_add_neg, mul_add]
    ring
  · intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    rw [mMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

/-- Membership in the $p$-Hahn sequence space $h_p$ (`1 ≤ p < ∞`): null sequences with
`mTransform x ∈ ℓ_p`. -/
def MemPHahn (p : ℝ) (x : ℕ → ℂ) : Prop := MemC0Seq x ∧ MemLpSeq p (mTransform x)

theorem memPHahn_def (p : ℝ) (x : ℕ → ℂ) :
    MemPHahn p x ↔ MemC0Seq x ∧ MemLpSeq p (mTransform x) := Iff.rfl

@[simp]
theorem memPHahn_iff (p : ℝ) (x : ℕ → ℂ) :
    MemPHahn p x ↔ MemC0Seq x ∧ MemLpSeq p (mTransform x) := Iff.rfl

/-- The set `h_p ⊆ ℕ → ℂ` of $p$-Hahn sequences. -/
def pHahnSet (p : ℝ) : Set (ℕ → ℂ) := {x | MemPHahn p x}

theorem pHahnSet_def (p : ℝ) : pHahnSet p = {x | MemPHahn p x} := (rfl)

@[simp]
theorem mem_pHahnSet_iff (p : ℝ) (x : ℕ → ℂ) : x ∈ pHahnSet p ↔ MemPHahn p x := Iff.rfl

/-- At `p = 1`, `MemPHahn 1 x` coincides with `SequenceSpace.MemGenHahn (fun n ↦ n + 1) x`. -/
theorem memPHahn_one_iff_memGenHahn (x : ℕ → ℂ) :
    MemPHahn 1 x ↔ MemGenHahn (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) x := by
  rw [memPHahn_def, memGenHahn_def, memLpSeq_one_iff_memL1Seq, memL1Seq_def]
  refine and_congr_right fun _ ↦ summable_congr fun n ↦ ?_
  rw [norm_mTransform_apply, Complex.norm_natCast]

theorem memPHahn_zero {p : ℝ} (hp : 0 < p) : MemPHahn p 0 :=
  ((memPHahn_def _ _).2 ⟨(memC0Seq_def _).2 tendsto_const_nhds,
    (memLpSeq_def _ _).2 <| by
      simpa only [mTransform_zero, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne'] using
        (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))⟩)

theorem MemPHahn.neg {p : ℝ} {x : ℕ → ℂ} (hx : MemPHahn p x) : MemPHahn p (-x) :=
  (memPHahn_def _ _).2
    ⟨(memC0Seq_def _).2 (by simpa only [neg_zero] using
        (show Tendsto (-x) atTop (𝓝 (-0)) from
          ((memC0Seq_def _).1 ((memPHahn_def _ _).1 hx).1).neg)),
      (memLpSeq_def _ _).2 <| by
        simpa only [mTransform_neg, Pi.neg_apply, norm_neg] using
          (memLpSeq_def _ _).1 ((memPHahn_def _ _).1 hx).2⟩

theorem MemPHahn.add {p : ℝ} (hp : 1 ≤ p) {x y : ℕ → ℂ}
    (hx : MemPHahn p x) (hy : MemPHahn p y) : MemPHahn p (x + y) := by
  rw [memPHahn_def] at hx hy ⊢
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hx0 : Tendsto (x + y) atTop (𝓝 (0 + 0)) :=
    ((memC0Seq_def _).1 hx.1).add ((memC0Seq_def _).1 hy.1)
  refine ⟨(memC0Seq_def _).2 (by simpa only [add_zero] using hx0),
    (memLpSeq_def _ _).2 ?_⟩
  have hsum : Summable fun n ↦ (2 : ℝ) ^ p * (‖mTransform x n‖ ^ p + ‖mTransform y n‖ ^ p) :=
    (((memLpSeq_def _ _).1 hx.2).add ((memLpSeq_def _ _).1 hy.2)).mul_left ((2 : ℝ) ^ p)
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [mTransform_add, Pi.add_apply]
  have hle : ‖mTransform x n + mTransform y n‖ ≤ 2 * max ‖mTransform x n‖ ‖mTransform y n‖ := by
    have h1 := norm_add_le (mTransform x n) (mTransform y n)
    linarith [le_max_left ‖mTransform x n‖ ‖mTransform y n‖,
      le_max_right ‖mTransform x n‖ ‖mTransform y n‖]
  calc ‖mTransform x n + mTransform y n‖ ^ p
      ≤ (2 * max ‖mTransform x n‖ ‖mTransform y n‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hle hp0
    _ = (2 : ℝ) ^ p * (max ‖mTransform x n‖ ‖mTransform y n‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
    _ ≤ (2 : ℝ) ^ p * (‖mTransform x n‖ ^ p + ‖mTransform y n‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖mTransform x n‖ ‖mTransform y n‖ with hxy | hyx
        · rw [max_eq_right hxy]
          linarith [Real.rpow_nonneg (norm_nonneg (mTransform x n)) p]
        · rw [max_eq_left hyx]
          linarith [Real.rpow_nonneg (norm_nonneg (mTransform y n)) p]

theorem MemPHahn.sub {p : ℝ} (hp : 1 ≤ p) {x y : ℕ → ℂ}
    (hx : MemPHahn p x) (hy : MemPHahn p y) : MemPHahn p (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hp hy.neg

theorem MemPHahn.smul {p : ℝ} (c : ℂ) {x : ℕ → ℂ} (hx : MemPHahn p x) :
    MemPHahn p (c • x) := by
  rw [memPHahn_def] at hx ⊢
  refine ⟨(memC0Seq_def _).2 (by simpa only [smul_zero] using
      (show Tendsto (c • x) atTop (𝓝 (c • 0)) from ((memC0Seq_def _).1 hx.1).const_smul c)),
    (memLpSeq_def _ _).2 ?_⟩
  have hfn : (fun n ↦ ‖mTransform (c • x) n‖ ^ p) = fun n ↦ ‖c‖ ^ p * ‖mTransform x n‖ ^ p := by
    ext n
    rw [mTransform_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [hfn]
  exact ((memLpSeq_def _ _).1 hx.2).mul_left (‖c‖ ^ p)

theorem memPHahn_of_memFinSeq {p : ℝ} (hp : 0 < p) {x : ℕ → ℂ} (hx : MemFinSeq x) :
    MemPHahn p x := by
  rw [memPHahn_def]
  refine ⟨hx.memL1Seq.memCSSeq.memC0Seq, (memLpSeq_def _ _).2 ?_⟩
  classical
  have hx' : (Function.support x).Finite := (memFinSeq_def _).1 hx
  have hsub : (Function.support fun n ↦ ‖mTransform x n‖ ^ p).Finite :=
    (hx'.union (hx'.preimage (add_left_injective 1).injOn)).subset fun n hn ↦ by
      rw [Function.mem_support] at hn
      by_contra hne
      simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hne
      exact hn (by simp [mTransform_apply, hne.1, hne.2, Real.zero_rpow hp.ne'])
  exact summable_of_ne_finset_zero (s := hsub.toFinset) fun n hn ↦ by
    by_contra hne
    exact hn (hsub.mem_toFinset.2 hne)

/-! ### Section 2: Conjugate exponent and forward/inverse $M$-transform helpers -/

/-- The Hölder conjugate exponent `q = p / (p - 1)` associated with `p`. -/
noncomputable def dualConj (p : ℝ) : ℝ := p / (p - 1)

theorem dualConj_def (p : ℝ) : dualConj p = p / (p - 1) := (rfl)

theorem one_lt_dualConj {p : ℝ} (hp : 1 < p) : 1 < dualConj p := by
  rw [dualConj_def, one_lt_div (by linarith)]
  linarith

theorem holderConjugate_dualConj {p : ℝ} (hp : 1 < p) : p.HolderConjugate (dualConj p) :=
  Real.holderConjugate_iff.2 ⟨hp, by
    rw [dualConj_def]
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring⟩

/-- `Fact (1 ≤ ENNReal.ofReal p)` derived from `1 ≤ p`. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

/-- The sequence `k ↦ (k + 1)⁻¹` belongs to `ℓ_{dualConj p}` whenever `1 < p`. -/
theorem inv_nat_succ_memℓp {p : ℝ} (hp : 1 < p) :
    Memℓp (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹)) (ENNReal.ofReal (dualConj p)) := by
  have hq : 1 < dualConj p := one_lt_dualConj hp
  have hq_pos : 0 < (ENNReal.ofReal (dualConj p)).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [memℓp_gen_iff hq_pos, ENNReal.toReal_ofReal (by linarith)]
  have hsum : Summable fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (dualConj p) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hq)
  refine hsum.congr fun k ↦ ?_
  rw [norm_inv, Complex.norm_natCast, Real.inv_rpow (Nat.cast_nonneg _), one_div]

private lemma summable_norm_div_succ_of_memℓp {p : ℝ} (hp : 1 ≤ p)
    (y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    Summable fun k : ℕ ↦ ‖y k / ((k + 1 : ℕ) : ℂ)‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  rcases hp.eq_or_lt with rfl | hp_gt
  · have hy : Summable fun k : ℕ ↦ ‖y k‖ := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (ENNReal.ofReal 1).toReal)).1 y.2
    refine hy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos k)
  · have hpq := holderConjugate_dualConj hp_gt
    have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal (dualConj p)).toReal := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (by linarith [hpq.symm.nonneg] : 0 ≤ dualConj p)] using hpq
    have : Fact (1 ≤ ENNReal.ofReal (dualConj p)) :=
      fact_one_le_ofReal (one_lt_dualConj hp_gt).le
    let w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (dualConj p)) := ⟨_, inv_nat_succ_memℓp hp_gt⟩
    simpa only [div_eq_mul_inv, norm_mul] using lp.summable_mul hpq' y w

/-- Uniform coordinate-evaluation constant `C_p = ‖((k + 1)⁻¹)‖_{ℓ_q}` for `1 < p` and `1` for
`p = 1`. -/
noncomputable def coordBoundConst (p : ℝ) : ℝ :=
  if h : 1 < p then
    have : Fact (1 ≤ ENNReal.ofReal (dualConj p)) :=
      fact_one_le_ofReal (one_lt_dualConj h).le
    ‖(⟨fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹), inv_nat_succ_memℓp h⟩ :
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (dualConj p)))‖
  else 1

theorem coordBoundConst_def (p : ℝ) : coordBoundConst p =
    if h : 1 < p then
      have : Fact (1 ≤ ENNReal.ofReal (dualConj p)) :=
        fact_one_le_ofReal (one_lt_dualConj h).le
      ‖(⟨fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹), inv_nat_succ_memℓp h⟩ :
        lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (dualConj p)))‖
    else 1 := (rfl)

theorem coordBoundConst_nonneg (p : ℝ) : 0 ≤ coordBoundConst p := by
  rw [coordBoundConst_def]
  split_ifs with h
  · have : Fact (1 ≤ ENNReal.ofReal (dualConj p)) :=
      fact_one_le_ofReal (one_lt_dualConj h).le
    exact norm_nonneg (⟨fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹), inv_nat_succ_memℓp h⟩ :
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (dualConj p)))
  · exact zero_le_one

private lemma summable_norm_forwardDiff_of_memPHahn {p : ℝ} (hp : 1 ≤ p)
    {x : ℕ → ℂ} (hx : MemPHahn p x) : Summable fun k : ℕ ↦ ‖forwardDiff x k‖ := by
  rw [memPHahn_def] at hx
  let y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
    ⟨mTransform x, memℓp_gen (by
      rw [ENNReal.toReal_ofReal (by linarith)]
      exact (memLpSeq_def _ _).1 hx.2)⟩
  refine (summable_norm_div_succ_of_memℓp hp y).congr fun k ↦ ?_
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  change ‖mTransform x k / ((k + 1 : ℕ) : ℂ)‖ = ‖forwardDiff x k‖
  rw [mTransform_def, mul_div_cancel_left₀ _ hne]

private lemma eq_tsum_forwardDiff_of_memPHahn {p : ℝ} (hp : 1 ≤ p)
    {x : ℕ → ℂ} (hx : MemPHahn p x) (n : ℕ) : x n = ∑' k, forwardDiff x (n + k) := by
  have hx' := (memPHahn_def _ _).1 hx
  have hsum : Summable fun k ↦ forwardDiff x (n + k) :=
    ((summable_nat_add_iff n).2 (summable_norm_forwardDiff_of_memPHahn hp hx).of_norm).congr
      fun k ↦ by rw [add_comm]
  have ht : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, forwardDiff x (n + k)) atTop (𝓝 (x n)) := by
    simp_rw [sum_forwardDiff_add_eq_sub]
    have hx0 : Tendsto (fun N ↦ x (n + N)) atTop (𝓝 0) :=
      ((memC0Seq_def _).1 hx'.1).comp
        (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ le_trans hN (Nat.le_add_left N n)⟩)
    simpa only [sub_zero] using (tendsto_const_nhds (x := x n)).sub hx0
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht).symm

/-! ### Section 3: The Banach BK-space `PHahnSpace p hp` -/

/-- The $p$-Hahn Banach BK-space $h_p$ (`1 ≤ p < ∞`), consisting of null sequences `x : ℕ → ℂ`
whose $M$-transform `(M x)_n = (n + 1)(x_n - x_{n+1})` lies in `ℓ_p`, normed by `‖M x‖_{ℓ_p}`. -/
@[ext]
structure PHahnSpace (p : ℝ) (hp : 1 ≤ p) where
  /-- The underlying scalar sequence `ℕ → ℂ`. -/
  toSeq : ℕ → ℂ
  /-- Null-sequence property `toSeq ∈ c₀`. -/
  memC0 : MemC0Seq toSeq
  /-- `p`-summability of `mTransform toSeq`. -/
  memLp : MemLpSeq p (mTransform toSeq)

namespace PHahnSpace

section AlgebraAndNorm

variable {p : ℝ} {hp : 1 ≤ p}

/-- Coercion viewing `x : PHahnSpace p hp` as a sequence `ℕ → ℂ`. -/
instance instCoeFun : CoeFun (PHahnSpace p hp) (fun _ ↦ ℕ → ℂ) := ⟨PHahnSpace.toSeq⟩

@[simp]
theorem coe_mk (f : ℕ → ℂ) (hf0 : MemC0Seq f) (hf1 : MemLpSeq p (mTransform f)) :
    ((⟨f, hf0, hf1⟩ : PHahnSpace p hp) : ℕ → ℂ) = f := (rfl)

/-- The `MemPHahn p` witness attached to every element of `PHahnSpace p hp`. -/
theorem memPHahn (x : PHahnSpace p hp) : MemPHahn p x :=
  (memPHahn_def _ _).2 ⟨x.memC0, x.memLp⟩

/-- Zero element of `PHahnSpace p hp`. -/
instance instZero : Zero (PHahnSpace p hp) :=
  ⟨⟨0, ((memPHahn_def p 0).1 (memPHahn_zero (by linarith))).1,
    ((memPHahn_def p 0).1 (memPHahn_zero (by linarith))).2⟩⟩

/-- Pointwise addition on `PHahnSpace p hp`. -/
instance instAdd : Add (PHahnSpace p hp) :=
  ⟨fun x y ↦ ⟨x + y, ((memPHahn_def _ _).1 (x.memPHahn.add hp y.memPHahn)).1,
    ((memPHahn_def _ _).1 (x.memPHahn.add hp y.memPHahn)).2⟩⟩

/-- Pointwise negation on `PHahnSpace p hp`. -/
instance instNeg : Neg (PHahnSpace p hp) :=
  ⟨fun x ↦ ⟨-x, ((memPHahn_def _ _).1 x.memPHahn.neg).1,
    ((memPHahn_def _ _).1 x.memPHahn.neg).2⟩⟩

/-- Pointwise subtraction on `PHahnSpace p hp`. -/
instance instSub : Sub (PHahnSpace p hp) :=
  ⟨fun x y ↦ ⟨x - y, ((memPHahn_def _ _).1 (x.memPHahn.sub hp y.memPHahn)).1,
    ((memPHahn_def _ _).1 (x.memPHahn.sub hp y.memPHahn)).2⟩⟩

/-- Scalar multiplication on `PHahnSpace p hp`. -/
instance instSMul : SMul ℂ (PHahnSpace p hp) :=
  ⟨fun c x ↦ ⟨c • x, ((memPHahn_def _ _).1 (x.memPHahn.smul c)).1,
    ((memPHahn_def _ _).1 (x.memPHahn.smul c)).2⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : PHahnSpace p hp) n = 0 := (rfl)
@[simp] theorem add_apply (x y : PHahnSpace p hp) (n : ℕ) : (x + y) n = x n + y n := (rfl)
@[simp] theorem neg_apply (x : PHahnSpace p hp) (n : ℕ) : (-x) n = -x n := (rfl)
@[simp] theorem sub_apply (x y : PHahnSpace p hp) (n : ℕ) : (x - y) n = x n - y n := (rfl)
@[simp] theorem smul_apply (c : ℂ) (x : PHahnSpace p hp) (n : ℕ) : (c • x) n = c * x n := (rfl)

/-- Additive commutative group structure on `PHahnSpace p hp`. -/
instance instAddCommGroup : AddCommGroup (PHahnSpace p hp) where
  add_assoc x y z := PHahnSpace.ext (funext fun n ↦ add_assoc (x n) (y n) (z n))
  zero_add x := PHahnSpace.ext (funext fun n ↦ zero_add (x n))
  add_zero x := PHahnSpace.ext (funext fun n ↦ add_zero (x n))
  add_comm x y := PHahnSpace.ext (funext fun n ↦ add_comm (x n) (y n))
  neg_add_cancel x := PHahnSpace.ext (funext fun n ↦ neg_add_cancel (x n))
  sub_eq_add_neg x y := PHahnSpace.ext (funext fun n ↦ sub_eq_add_neg (x n) (y n))
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ℂ`-module structure on `PHahnSpace p hp`. -/
instance instModule : Module ℂ (PHahnSpace p hp) where
  one_smul x := PHahnSpace.ext (funext fun n ↦ one_mul (x n))
  mul_smul a b x := PHahnSpace.ext (funext fun n ↦ mul_assoc a b (x n))
  smul_zero a := PHahnSpace.ext (funext fun _ ↦ mul_zero a)
  smul_add a x y := PHahnSpace.ext (funext fun n ↦ mul_add a (x n) (y n))
  add_smul a b x := PHahnSpace.ext (funext fun n ↦ add_mul a b (x n))
  zero_smul x := PHahnSpace.ext (funext fun n ↦ zero_mul (x n))

@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → PHahnSpace p hp) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private noncomputable def toLpRaw (x : PHahnSpace p hp) :
    lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  ⟨mTransform x, memℓp_gen (by
    rw [ENNReal.toReal_ofReal (by linarith)]
    exact (memLpSeq_def _ _).1 x.memLp)⟩

private lemma toLpRaw_apply (x : PHahnSpace p hp) (n : ℕ) : toLpRaw x n = mTransform x n := rfl

private lemma toLpRaw_injective : Function.Injective (toLpRaw (p := p) (hp := hp)) := by
  intro x y hxy
  ext n
  have hdiff : x n - y n = ∑' k, forwardDiff (x - y : ℕ → ℂ) (n + k) :=
    eq_tsum_forwardDiff_of_memPHahn hp (x.memPHahn.sub hp y.memPHahn) n
  have hzero : ∀ m, forwardDiff (x - y : ℕ → ℂ) m = 0 := fun m ↦ by
    have hM : mTransform x m = mTransform y m := by
      have := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ↦ z m) hxy
      simpa only [toLpRaw_apply] using this
    have hmul : ((m + 1 : ℕ) : ℂ) * forwardDiff (x - y : ℕ → ℂ) m = 0 := by
      have hm := congrFun (mTransform_sub x y) m
      rw [Pi.sub_apply, hM, sub_self] at hm
      simpa only [mTransform_apply, forwardDiff_apply] using hm
    exact (mul_eq_zero.1 hmul).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  have h0 : x n - y n = 0 := by
    rw [hdiff]
    simp_rw [hzero, tsum_zero]
  exact sub_eq_zero.1 h0

private lemma toLpRaw_add (x y : PHahnSpace p hp) :
    toLpRaw (x + y) = toLpRaw x + toLpRaw y := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  ext n
  rw [lp.coeFn_add, Pi.add_apply, toLpRaw_apply, toLpRaw_apply, toLpRaw_apply,
    show (⇑(x + y) : ℕ → ℂ) = ⇑x + ⇑y from funext (add_apply x y), mTransform_add, Pi.add_apply]

private lemma toLpRaw_neg (x : PHahnSpace p hp) : toLpRaw (-x) = -toLpRaw x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  ext n
  rw [lp.coeFn_neg, Pi.neg_apply, toLpRaw_apply, toLpRaw_apply,
    show (⇑(-x) : ℕ → ℂ) = -⇑x from funext (neg_apply x), mTransform_neg, Pi.neg_apply]

private lemma toLpRaw_smul (c : ℂ) (x : PHahnSpace p hp) :
    toLpRaw (c • x) = c • toLpRaw x := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  ext n
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toLpRaw_apply, toLpRaw_apply,
    show (⇑(c • x) : ℕ → ℂ) = c • ⇑x from funext (smul_apply c x),
    mTransform_smul, Pi.smul_apply, smul_eq_mul]

/-- The $p$-Hahn norm `‖x‖ = (∑' n, ‖mTransform x n‖ ^ p) ^ (1 / p)`. -/
noncomputable instance instNorm : Norm (PHahnSpace p hp) :=
  ⟨fun x ↦ (∑' n, ‖mTransform x n‖ ^ p) ^ (1 / p)⟩

theorem norm_def (x : PHahnSpace p hp) :
    ‖x‖ = (∑' n, ‖mTransform x n‖ ^ p) ^ (1 / p) := (rfl)

private lemma norm_eq_norm_toLpRaw (x : PHahnSpace p hp) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    ‖x‖ = ‖toLpRaw x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hp0 : 0 < (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [norm_def, lp.norm_eq_tsum_rpow hp0, ENNReal.toReal_ofReal (by linarith)]
  rfl

/-- Diamond-free `NormedAddCommGroup` structure on `PHahnSpace p hp`, induced isometrically from
`lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PHahnSpace p hp) where
  dist x y := ‖x - y‖
  edist x y := ENNReal.ofReal ‖x - y‖
  dist_self x := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [sub_self, norm_eq_norm_toLpRaw, show toLpRaw (0 : PHahnSpace p hp) = 0 from by
      ext n; simp [toLpRaw_apply], norm_zero]
  dist_comm x y := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [← neg_sub y x, norm_eq_norm_toLpRaw, norm_eq_norm_toLpRaw, toLpRaw_neg, norm_neg]
  dist_triangle x y z := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [show x - z = (x - y) + (y - z) by abel,
      norm_eq_norm_toLpRaw, norm_eq_norm_toLpRaw, norm_eq_norm_toLpRaw, toLpRaw_add]
    exact norm_add_le _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [norm_eq_norm_toLpRaw] at h
    have hxy : toLpRaw (x - y) = 0 := norm_eq_zero.1 h
    have hsub : toLpRaw x - toLpRaw y = 0 := by
      rwa [sub_eq_add_neg, toLpRaw_add, toLpRaw_neg, ← sub_eq_add_neg] at hxy
    exact toLpRaw_injective (sub_eq_zero.1 hsub)
  dist_eq x y := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [show x - y = -(-x + y) by abel, norm_eq_norm_toLpRaw, norm_eq_norm_toLpRaw,
      toLpRaw_neg, norm_neg]

/-- Diamond-free `NormedSpace ℂ` structure on `PHahnSpace p hp`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (PHahnSpace p hp) where
  norm_smul_le c x := by
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
    rw [norm_eq_norm_toLpRaw, norm_eq_norm_toLpRaw, toLpRaw_smul, norm_smul]

theorem norm_rpow_eq_tsum (x : PHahnSpace p hp) :
    ‖x‖ ^ p = ∑' n, ‖mTransform x n‖ ^ p := by
  have hp0 : 0 < p := by linarith
  rw [norm_def, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Uniform coordinate evaluation bound `‖x n‖ ≤ coordBoundConst p * ‖x‖` in
`PHahnSpace p hp`. -/
theorem norm_apply_le (x : PHahnSpace p hp) (n : ℕ) :
    ‖x n‖ ≤ coordBoundConst p * ‖x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  have hsum := summable_norm_div_succ_of_memℓp hp (toLpRaw x)
  have hsum_m : Summable fun k : ℕ ↦ ‖mTransform x k / ((k + 1 : ℕ) : ℂ)‖ :=
    hsum.congr fun k ↦ by rw [toLpRaw_apply]
  have htail : Summable fun k : ℕ ↦ ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖ :=
    ((summable_nat_add_iff n).2 hsum_m).congr fun k ↦ by rw [add_comm]
  have hx_eq : x n = ∑' k, mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ) := by
    rw [eq_tsum_forwardDiff_of_memPHahn hp x.memPHahn n]
    refine tsum_congr fun k ↦ ?_
    have hne : ((n + k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [mTransform_apply, forwardDiff_apply, mul_div_cancel_left₀ _ hne]
  have hle_sum : ‖x n‖ ≤ ∑' k, ‖mTransform x k / ((k + 1 : ℕ) : ℂ)‖ := by
    rw [hx_eq]
    refine (norm_tsum_le_tsum_norm htail).trans ?_
    have h1 := hsum_m.sum_add_tsum_nat_add n
    have h0 : 0 ≤ ∑ k ∈ Finset.range n, ‖mTransform x k / ((k + 1 : ℕ) : ℂ)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hshift : (∑' k, ‖mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)‖) =
        ∑' k, ‖mTransform x (k + n) / ((k + n + 1 : ℕ) : ℂ)‖ :=
      tsum_congr fun k ↦ by simp only [add_comm n k]
    linarith
  refine hle_sum.trans ?_
  rw [norm_eq_norm_toLpRaw, coordBoundConst_def]
  split_ifs with hgt
  · have hpq := holderConjugate_dualConj hgt
    have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal (dualConj p)).toReal := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
        ENNReal.toReal_ofReal (by linarith [hpq.symm.nonneg] : 0 ≤ dualConj p)] using hpq
    have : Fact (1 ≤ ENNReal.ofReal (dualConj p)) :=
      fact_one_le_ofReal (one_lt_dualConj hgt).le
    let w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal (dualConj p)) := ⟨_, inv_nat_succ_memℓp hgt⟩
    have hho := (lp.tsum_mul_le_mul_norm hpq' (toLpRaw x) w).2
    rw [mul_comm] at hho
    refine le_trans ?_ hho
    refine le_of_eq (tsum_congr fun k ↦ ?_)
    rw [← toLpRaw_apply, div_eq_mul_inv, norm_mul]
  · have hp1 : p = 1 := le_antisymm (not_lt.1 hgt) hp
    subst hp1
    rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.ofReal_one, ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hsum1 : Summable fun k : ℕ ↦ ‖(toLpRaw x) k‖ := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (ENNReal.ofReal 1).toReal)).1
        (toLpRaw x).2
    refine le_trans (le_of_eq (tsum_congr fun k ↦ by rw [← toLpRaw_apply]))
      (hsum.tsum_le_tsum (fun k ↦ ?_) hsum1)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos k)

end AlgebraAndNorm

section IsometryAndBK

variable (p : ℝ) (hp : 1 ≤ p)

/-- Canonical isometric linear equivalence `PHahnSpace p hp ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ofReal p)`,
sending `x ↦ mTransform x` with inverse `y ↦ (n ↦ ∑' k, y (n + k) / (n + k + 1))`. -/
noncomputable def toLpEquiv [Fact (1 ≤ ENNReal.ofReal p)] :
    PHahnSpace p hp ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := by
  have hsum_div (y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (n : ℕ) :
      Summable fun k ↦ y (n + k) / ((n + k + 1 : ℕ) : ℂ) :=
    (((summable_nat_add_iff n).2 (summable_norm_div_succ_of_memℓp hp y)).congr
      fun k ↦ by rw [add_comm]).of_norm
  have hmem (y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
      MemPHahn p (fun n ↦ ∑' k, y (n + k) / ((n + k + 1 : ℕ) : ℂ)) := by
    let z : ℕ → ℂ := fun n ↦ ∑' k, y (n + k) / ((n + k + 1 : ℕ) : ℂ)
    have htail_lim : Tendsto (fun n ↦ ∑' k, ‖y (n + k) / ((n + k + 1 : ℕ) : ℂ)‖) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun k ↦ ‖y k / ((k + 1 : ℕ) : ℂ)‖).congr
        fun n ↦ tsum_congr fun k ↦ by simp only [add_comm n k]
    have hz_c0 : MemC0Seq z := by
      rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_tsum_le_tsum_norm (hsum_div y n).norm) htail_lim
    refine (memPHahn_def _ _).2 ⟨hz_c0, (memLpSeq_def _ _).2 ?_⟩
    have hz_diff (n : ℕ) : mTransform z n = y n := by
      rw [mTransform_apply]
      dsimp only [z]
      rw [(hsum_div y n).tsum_eq_zero_add, add_zero]
      have hshift : (∑' k, y (n + (k + 1)) / ((n + (k + 1) + 1 : ℕ) : ℂ)) =
          ∑' k, y (n + 1 + k) / ((n + 1 + k + 1 : ℕ) : ℂ) :=
        tsum_congr fun k ↦ by rw [show n + (k + 1) = n + 1 + k by ring]
      rw [hshift, add_sub_cancel_right]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
    have hp0 : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (by linarith)]; linarith
    have hy_sum : Summable fun n ↦ ‖y n‖ ^ p := by
      simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using (memℓp_gen_iff hp0).1 y.2
    exact hy_sum.congr fun n ↦ by rw [hz_diff n]
  exact
    { toFun := toLpRaw
      invFun y := ⟨fun n ↦ ∑' k, y (n + k) / ((n + k + 1 : ℕ) : ℂ),
        ((memPHahn_def _ _).1 (hmem y)).1, ((memPHahn_def _ _).1 (hmem y)).2⟩
      left_inv x := by
        ext n
        change (∑' k, mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)) = x n
        have hfn : (fun k ↦ mTransform x (n + k) / ((n + k + 1 : ℕ) : ℂ)) =
            fun k ↦ forwardDiff x (n + k) := funext fun k ↦ by
          rw [mTransform_apply, forwardDiff_apply]
          exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
        rw [hfn, ← eq_tsum_forwardDiff_of_memPHahn hp x.memPHahn n]
      right_inv y := by
        ext n
        change mTransform (fun m ↦ ∑' k, y (m + k) / ((m + k + 1 : ℕ) : ℂ)) n = y n
        rw [mTransform_apply, (hsum_div y n).tsum_eq_zero_add, add_zero]
        have hshift : (∑' k, y (n + (k + 1)) / ((n + (k + 1) + 1 : ℕ) : ℂ)) =
            ∑' k, y (n + 1 + k) / ((n + 1 + k + 1 : ℕ) : ℂ) :=
          tsum_congr fun k ↦ by rw [show n + (k + 1) = n + 1 + k by ring]
        rw [hshift, add_sub_cancel_right]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
      map_add' := toLpRaw_add
      map_smul' := toLpRaw_smul
      norm_map' x := (norm_eq_norm_toLpRaw x).symm }

@[simp]
theorem toLpEquiv_apply [Fact (1 ≤ ENNReal.ofReal p)] (x : PHahnSpace p hp) (n : ℕ) :
    (toLpEquiv p hp x) n = mTransform x n := (rfl)

@[simp]
theorem toLpEquiv_symm_apply [Fact (1 ≤ ENNReal.ofReal p)]
    (y : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (n : ℕ) :
    (toLpEquiv p hp).symm y n = ∑' k, y (n + k) / ((n + k + 1 : ℕ) : ℂ) := (rfl)

/-- Completeness of `PHahnSpace p hp`, transported from `ℓ_p`. -/
instance instCompleteSpace : CompleteSpace (PHahnSpace p hp) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp
  exact (toLpEquiv p hp).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Canonical linear injection embedding `PHahnSpace p hp` into `ℕ → ℂ`. -/
def toSeqLM : PHahnSpace p hp →ₗ[ℂ] (ℕ → ℂ) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toSeqLM_apply (x : PHahnSpace p hp) (n : ℕ) : toSeqLM p hp x n = x n := (rfl)

theorem toSeqLM_injective : Function.Injective (toSeqLM p hp) :=
  fun _ _ h ↦ PHahnSpace.ext h

theorem range_toSeqLM : Set.range (toSeqLM p hp) = pHahnSet p := by
  ext x
  rw [Set.mem_range, mem_pHahnSet_iff, memPHahn_def]
  exact ⟨by rintro ⟨f, rfl⟩; exact ⟨f.memC0, f.memLp⟩,
    fun hx ↦ ⟨⟨x, hx.1, hx.2⟩, rfl⟩⟩

/-- `PHahnSpace p hp` is a BK-space under `toSeqLM p hp`. -/
theorem isBKSpace : IsBKSpace (toSeqLM p hp) where
  injective := toSeqLM_injective p hp
  continuous_coord k :=
    (LinearMap.mkContinuous ((LinearMap.proj k).comp (toSeqLM p hp)) (coordBoundConst p)
      fun x ↦ by
        change ‖toSeqLM p hp x k‖ ≤ coordBoundConst p * ‖x‖
        rw [toSeqLM_apply]
        exact x.norm_apply_le k).continuous

/-- Canonical `IsFrechetSequenceSpace` instance on `PHahnSpace p hp`. -/
noncomputable instance instIsFrechetSequenceSpace :
    IsFrechetSequenceSpace ℂ ℕ (PHahnSpace p hp) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := (isBKSpace p hp).coordCLM
  coord_injective x y h := (isBKSpace p hp).injective (funext fun k ↦ by
    have hk := congrFun h k
    simpa only [IsBKSpace.coordCLM_apply] using hk)

@[simp]
theorem seqCoord_apply (k : ℕ) (x : PHahnSpace p hp) : seqCoord ℂ ℕ k x = x k := by
  change (isBKSpace p hp).coordCLM k x = x k
  rw [IsBKSpace.coordCLM_apply, toSeqLM_apply]

/-- The `k`-th standard unit coordinate vector `e⁽ᵏ⁾` in `PHahnSpace p hp`. -/
def unitVec (k : ℕ) : PHahnSpace p hp :=
  ⟨unitSeq k, ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) (memFinSeq_unitSeq k))).1,
    ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) (memFinSeq_unitSeq k))).2⟩

@[simp]
theorem unitVec_apply (k n : ℕ) : unitVec p hp k n = unitSeq k n := (rfl)

@[simp]
theorem toSeqLM_unitVec (k : ℕ) : toSeqLM p hp (unitVec p hp k) = unitSeq k := (rfl)

/-- The `k`-th coordinate section `x^[k]` of `x : PHahnSpace p hp`, retaining indices `≤ k`. -/
def seqSection {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp) (k : ℕ) : PHahnSpace p hp :=
  have hfin : MemFinSeq (SequenceSpace.seqSection (x : ℕ → ℂ) k) := by
    rw [memFinSeq_def]
    exact (Set.finite_Iic k).subset fun j hj ↦ by
      by_contra hnot
      exact hj (seqSection_apply_of_gt (x : ℕ → ℂ) (Nat.lt_of_not_le hnot))
  ⟨SequenceSpace.seqSection x k,
    ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) hfin)).1,
    ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) hfin)).2⟩

@[simp]
theorem seqSection_apply {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp) (k n : ℕ) :
    x.seqSection k n = SequenceSpace.seqSection x k n := (rfl)

theorem seqSection_eq_sum_unitVec {p : ℝ} {hp : 1 ≤ p} (x : PHahnSpace p hp) (k : ℕ) :
    x.seqSection k = ∑ j ∈ Finset.range (k + 1), x j • unitVec p hp j := by
  ext n
  change SequenceSpace.seqSection x k n = (∑ j ∈ Finset.range (k + 1), x j • unitVec p hp j) n
  rw [finset_sum_apply]
  by_cases hnk : n ≤ k
  · rw [seqSection_apply_of_le _ hnk, Finset.sum_eq_single n]
    · simp [unitSeq_self]
    · intro j _ hjn; simp [unitSeq_ne hjn.symm]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))).elim
  · rw [seqSection_apply_of_gt _ (Nat.lt_of_not_le hnk), Finset.sum_eq_zero]
    intro j hj
    have hnj : n ≠ j := by have := Finset.mem_range.1 hj; omega
    simp [unitSeq_ne hnj]

end IsometryAndBK

end PHahnSpace

/-! ### Section 4: $AD$-space predicate and basis vectors $b^{(k)}$ -/

/-- A topological sequence space `(E, ι)` has the **AD-property** (*Abschnittsdichte*) if the
preimage of finitely supported sequences `φ` is dense in `E`. -/
def IsADSpace {𝕜 E : Type*} [TopologicalSpace E] [Zero 𝕜] (ι : E → (ℕ → 𝕜)) : Prop :=
  Dense {x : E | MemFinSeq (ι x)}

theorem isADSpace_def {𝕜 E : Type*} [TopologicalSpace E] [Zero 𝕜] (ι : E → (ℕ → 𝕜)) :
    IsADSpace ι ↔ Dense {x : E | MemFinSeq (ι x)} := Iff.rfl

@[simp]
theorem isADSpace_iff {𝕜 E : Type*} [TopologicalSpace E] [Zero 𝕜] (ι : E → (ℕ → 𝕜)) :
    IsADSpace ι ↔ Dense {x : E | MemFinSeq (ι x)} := Iff.rfl

/-- The `k`-th basis sequence `b^{(k)}_n = (k + 1)⁻¹` for `n ≤ k` and `0` for `n > k`. -/
noncomputable def bBasis (k n : ℕ) : ℂ := if n ≤ k then (((k + 1 : ℕ) : ℂ)⁻¹) else 0

theorem bBasis_def (k : ℕ) :
    bBasis k = fun n ↦ if n ≤ k then (((k + 1 : ℕ) : ℂ)⁻¹) else 0 := (rfl)

theorem bBasis_apply (k n : ℕ) :
    bBasis k n = if n ≤ k then (((k + 1 : ℕ) : ℂ)⁻¹) else 0 := (rfl)

@[simp]
theorem bBasis_apply_of_le {k n : ℕ} (h : n ≤ k) :
    bBasis k n = (((k + 1 : ℕ) : ℂ)⁻¹) := by
  rw [bBasis_apply, ite_eq_left_iff]
  intro hn
  exact (hn h).elim

@[simp]
theorem bBasis_apply_of_gt {k n : ℕ} (h : k < n) : bBasis k n = 0 := by
  rw [bBasis_apply, ite_eq_right_iff]
  intro hn
  exact (not_le.2 h hn).elim

theorem memFinSeq_bBasis (k : ℕ) : MemFinSeq (bBasis k) := by
  rw [memFinSeq_def]
  exact (Set.finite_Iic k).subset fun n hn ↦ by
    rw [Function.mem_support] at hn
    by_contra hnot
    exact hn (bBasis_apply_of_gt (Nat.lt_of_not_le hnot))

@[simp]
theorem mTransform_bBasis (k : ℕ) : mTransform (bBasis k) = unitSeq k := by
  ext n
  rw [mTransform_apply, unitSeq_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, bBasis_apply_of_le hlt.le, bBasis_apply_of_le hlt, sub_self, mul_zero]
  · rw [ite_eq_left rfl, bBasis_apply_of_le le_rfl, bBasis_apply_of_gt (Nat.lt_succ_self n),
      sub_zero, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))]
  · rw [ite_eq_right hgt.ne', bBasis_apply_of_gt hgt,
      bBasis_apply_of_gt (hgt.trans (Nat.lt_succ_self n)), sub_zero, mul_zero]

/-- The `k`-th basis vector `b^{(k)}` packaged inside `PHahnSpace p hp`. -/
noncomputable def bBasisVec (p : ℝ) (hp : 1 ≤ p) (k : ℕ) : PHahnSpace p hp :=
  ⟨bBasis k, ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) (memFinSeq_bBasis k))).1,
    ((memPHahn_def _ _).1 (memPHahn_of_memFinSeq (by linarith) (memFinSeq_bBasis k))).2⟩

@[simp]
theorem bBasisVec_apply (p : ℝ) (hp : 1 ≤ p) (k n : ℕ) :
    bBasisVec p hp k n = bBasis k n := (rfl)

@[simp]
theorem toSeqLM_bBasisVec (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    PHahnSpace.toSeqLM p hp (bBasisVec p hp k) = bBasis k := (rfl)

@[simp]
theorem toLpEquiv_bBasisVec (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (k : ℕ) :
    PHahnSpace.toLpEquiv p hp (bBasisVec p hp k) =
      lp.single (ENNReal.ofReal p) k (1 : ℂ) := by
  ext n
  rw [PHahnSpace.toLpEquiv_apply, show (⇑(bBasisVec p hp k) : ℕ → ℂ) = bBasis k from (rfl),
    mTransform_bBasis, unitSeq_apply, lp.single_apply, Pi.single_apply]

/-! ### Section 5: Derived sequence spaces, dual candidate sets, and matrix transforms -/

/-- The integrated/rescaled sequence space `∫ λ = {x : ℕ → ℂ | ((k + 1) x_k) ∈ λ}`. -/
def intSpace (X : Set (ℕ → ℂ)) : Set (ℕ → ℂ) :=
  {x | (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * x k) ∈ X}

theorem intSpace_def (X : Set (ℕ → ℂ)) :
    intSpace X = {x | (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * x k) ∈ X} := (rfl)

@[simp]
theorem mem_intSpace_iff (X : Set (ℕ → ℂ)) (x : ℕ → ℂ) :
    x ∈ intSpace X ↔ (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * x k) ∈ X := Iff.rfl

/-- Membership in the $p$-bounded variation space `bv^p`:
`∑_{k=0}^∞ |x_{k+1} - x_k|^p < ∞`. -/
def MemBVpSeq (p : ℝ) (x : ℕ → ℂ) : Prop := Summable fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ p

theorem memBVpSeq_def (p : ℝ) (x : ℕ → ℂ) :
    MemBVpSeq p x ↔ Summable fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ p := Iff.rfl

@[simp]
theorem memBVpSeq_iff (p : ℝ) (x : ℕ → ℂ) :
    MemBVpSeq p x ↔ Summable fun k : ℕ ↦ ‖x (k + 1) - x k‖ ^ p := Iff.rfl

theorem memBVpSeq_one_iff_memBVSeq (x : ℕ → ℂ) : MemBVpSeq 1 x ↔ MemBVSeq x := by
  rw [memBVpSeq_def, memBVSeq_iff_summable_norm_sub]
  simp only [Real.rpow_one]

/-- Membership in `bv₀^p = bv^p ∩ c₀`. -/
def MemBV0pSeq (p : ℝ) (x : ℕ → ℂ) : Prop := MemBVpSeq p x ∧ MemC0Seq x

theorem memBV0pSeq_def (p : ℝ) (x : ℕ → ℂ) :
    MemBV0pSeq p x ↔ MemBVpSeq p x ∧ MemC0Seq x := Iff.rfl

@[simp]
theorem memBV0pSeq_iff (p : ℝ) (x : ℕ → ℂ) :
    MemBV0pSeq p x ↔ MemBVpSeq p x ∧ MemC0Seq x := Iff.rfl

/-- The Cesàro bounded-partial-sum space `σ_∞ = {a | sup_n (n + 1)⁻¹ |∑_{k ≤ n} a_k| < ∞}`. -/
def sigmaInfty : Set (ℕ → ℂ) :=
  {a | BddAbove (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), a k‖)}

theorem sigmaInfty_def : sigmaInfty =
    {a | BddAbove (Set.range fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), a k‖)} := (rfl)

@[simp]
theorem mem_sigmaInfty_iff (a : ℕ → ℂ) : a ∈ sigmaInfty ↔
    BddAbove (Set.range fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), a k‖) :=
  Iff.rfl

/-- The claimed $\alpha$-dual candidate set `d₁` of the paper (Theorem 3.6, `q = dualConj p`). -/
def d1Set (p : ℝ) : Set (ℕ → ℂ) :=
  {a | ∃ M : ℝ, ∀ K : Finset ℕ,
    Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p) ∧
    ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p ≤ M}

theorem d1Set_def (p : ℝ) : d1Set p =
    {a | ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p) ∧
      ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p ≤ M} := (rfl)

@[simp]
theorem mem_d1Set_iff (p : ℝ) (a : ℕ → ℂ) : a ∈ d1Set p ↔
    ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p) ∧
      ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ^ dualConj p ≤ M := Iff.rfl

/-- The claimed $\alpha$-dual candidate set `d₂` for `h` in the paper (Theorem 3.6). -/
def d2Set : Set (ℕ → ℂ) :=
  {a | ∃ M : ℝ, ∀ K : Finset ℕ,
    Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖) ∧
    ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ≤ M}

theorem d2Set_def : d2Set =
    {a | ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖) ∧
      ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ≤ M} := (rfl)

@[simp]
theorem mem_d2Set_iff (a : ℕ → ℂ) : a ∈ d2Set ↔
    ∃ M : ℝ, ∀ K : Finset ℕ,
      Summable (fun k : ℕ ↦ ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖) ∧
      ∑' k : ℕ, ‖∑ n ∈ K, (((k + 1 : ℕ) : ℂ)⁻¹) * a n‖ ≤ M := Iff.rfl

/-- The claimed $\beta$-dual candidate set `d₃` in the paper (Theorem 3.7, `q = dualConj p`). -/
def d3Set (p : ℝ) : Set (ℕ → ℂ) :=
  {a | BddAbove (Set.range fun n : ℕ ↦
    (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p *
      ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p)}

theorem d3Set_def (p : ℝ) : d3Set p =
    {a | BddAbove (Set.range fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p *
        ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p)} := (rfl)

@[simp]
theorem mem_d3Set_iff (p : ℝ) (a : ℕ → ℂ) : a ∈ d3Set p ↔
    BddAbove (Set.range fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ)⁻¹) ^ dualConj p *
        ∑ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.Icc k n, a j‖ ^ dualConj p) := Iff.rfl

/-- The sequential dual (`f`-dual) `X^f = {(f (e k))_{k ∈ ℕ} : f ∈ E'}` of a topological
sequence space `(E, e)` where `e k` represents the `k`-th unit vector. -/
def fDual (E : Type*) [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E] (e : ℕ → E) :
    Set (ℕ → ℂ) :=
  {a | ∃ f : StrongDual ℂ E, ∀ k, f (e k) = a k}

theorem fDual_def (E : Type*) [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E] (e : ℕ → E) :
    fDual E e = {a | ∃ f : StrongDual ℂ E, ∀ k, f (e k) = a k} := (rfl)

@[simp]
theorem mem_fDual_iff {E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]
    (e : ℕ → E) (a : ℕ → ℂ) : a ∈ fDual E e ↔ ∃ f : StrongDual ℂ E, ∀ k, f (e k) = a k :=
  Iff.rfl

/-- The matrix transform `Ã_{nk} = (n + 1)(a_{nk} - a_{n+1, k})`. -/
def aTilde (A : ℕ → ℕ → ℂ) (n k : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) * (A n k - A (n + 1) k)

theorem aTilde_def (A : ℕ → ℕ → ℂ) :
    aTilde A = fun n k ↦ ((n + 1 : ℕ) : ℂ) * (A n k - A (n + 1) k) := (rfl)

@[simp]
theorem aTilde_apply (A : ℕ → ℕ → ℂ) (n k : ℕ) :
    aTilde A n k = ((n + 1 : ℕ) : ℂ) * (A n k - A (n + 1) k) := (rfl)

/-- The tail-weighted row sum matrix `Ā_{nk} = ∑_{j=k}^∞ a_{nj} / (j + 1)`. -/
noncomputable def aBar (A : ℕ → ℕ → ℂ) (n k : ℕ) : ℂ :=
  ∑' j : ℕ, A n (k + j) / ((k + j + 1 : ℕ) : ℂ)

theorem aBar_def (A : ℕ → ℕ → ℂ) :
    aBar A = fun n k ↦ ∑' j : ℕ, A n (k + j) / ((k + j + 1 : ℕ) : ℂ) := (rfl)

theorem aBar_apply (A : ℕ → ℕ → ℂ) (n k : ℕ) :
    aBar A n k = ∑' j : ℕ, A n (k + j) / ((k + j + 1 : ℕ) : ℂ) := (rfl)

/-! ### Section 6: Standing-hypothesis non-vacuity check -/

/-- Non-vacuity check: for every `1 < p`, `p` and `dualConj p` are Hölder conjugate exponents
with `1 < dualConj p`, and `PHahnSpace p (le_of_lt hp)` is a nontrivial complete Banach BK-space
witnessed by distinct basis vectors `bBasisVec p _ 0 ≠ bBasisVec p _ 1`. -/
theorem nonvacuity_pHahnSpace {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (dualConj p) ∧ 1 < dualConj p ∧
      bBasisVec p hp.le 0 ≠ bBasisVec p hp.le 1 ∧
      IsBKSpace (PHahnSpace.toSeqLM p hp.le) := by
  refine ⟨holderConjugate_dualConj hp, one_lt_dualConj hp, fun h ↦ ?_,
    PHahnSpace.isBKSpace p hp.le⟩
  have h1 := congrFun (congrArg (fun x : PHahnSpace p hp.le ↦ (x : ℕ → ℂ)) h) 1
  simp only [bBasisVec_apply, bBasis_apply_of_gt Nat.zero_lt_one,
    bBasis_apply_of_le le_rfl] at h1
  norm_num at h1

end Papers.arxiv_1401_2475
