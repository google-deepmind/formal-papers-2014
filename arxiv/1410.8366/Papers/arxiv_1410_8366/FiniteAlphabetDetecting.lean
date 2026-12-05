module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ralf Müller, Farokh
   Marvasti, "On Optimum Asymptotic Multiuser Efficiency of Randomly Spread CDMA",
   arXiv:1410.8366 (v1), https://arxiv.org/abs/1410.8366. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8366.DetectingMatrices

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Random Finite-Alphabet Detecting Matrices (Alishahi Lemma 3, Theorem 4, QPSK)

This module proves Alishahi et al. (`[12, Lemma 3]`, Eq. (74)), Theorem 4, its scaled form,
and the complex QPSK example (`rationalRank = 2`, threshold `ζ < 1`) from Section III of
Sedaghat, Müller, and Marvasti (`arXiv:1410.8366v1`).
-/

@[expose] public section

namespace Papers.arxiv_1410_8366

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal


private theorem prod_le_sum_pow_of_nonneg {d : ℕ} (hd : 1 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ u, 0 ≤ a u) :
    (∏ u : Fin d, a u) ≤ ∑ u : Fin d, (a u) ^ d := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := Finset.exists_max_image Finset.univ a hne
  have hle : ∀ u ∈ (Finset.univ : Finset (Fin d)), a u ≤ a u₀ :=
    fun u _ ↦ hu₀_max u (Finset.mem_univ u)
  calc
    (∏ u : Fin d, a u) ≤ ∏ _u : Fin d, a u₀ :=
      Finset.prod_le_prod₀ (fun u _ ↦ ha u) hle
    _ = (a u₀) ^ d := by simp [Finset.prod_const, Fintype.card_fin]
    _ ≤ ∑ u : Fin d, (a u) ^ d :=
      Finset.single_le_sum (fun u _ ↦ pow_nonneg (ha u) d) hu₀_mem

private theorem single_coord_binomial_inv_sqrt_pow_bound
    {E : Type*} [DecidableEq E]
    {S : Finset E} {p : E → ℝ} (hp_nn : ∀ x ∈ S, 0 ≤ p x)
    (hp_sum : ∑ x ∈ S, p x = 1)
    {P_pair : Finset E} (hP_sub : P_pair ⊆ S)
    {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ ∑ x ∈ P_pair, p x)
    (d j : ℕ) (hj : 1 ≤ j) :
    (∑ w ∈ Fintype.piFinset (fun _ : Fin j ↦ S),
      ((1 / Real.sqrt (((Finset.univ.filter fun r : Fin j ↦ w r ∈ P_pair).card : ℝ) + 1)) ^ d) *
        ∏ r : Fin j, p (w r)) ≤
      ((4 / q) ^ ((d : ℝ) / 2) + (d.factorial : ℝ) / (q / 4) ^ d) *
        (j : ℝ) ^ (-(d : ℝ) / 2) := by
  let words : Finset (Fin j → E) := Fintype.piFinset fun _ : Fin j ↦ S
  let cnt : (Fin j → E) → ℕ := fun w ↦
    (Finset.univ.filter fun r : Fin j ↦ w r ∈ P_pair).card
  let wt : (Fin j → E) → ℝ := fun w ↦ ∏ r : Fin j, p (w r)
  have hwt_nn : ∀ w ∈ words, 0 ≤ wt w := fun w hw ↦
    Finset.prod_nonneg fun r _ ↦ hp_nn (w r) ((Fintype.mem_piFinset.mp hw) r)
  have hwt_sum : ∑ w ∈ words, wt w = 1 := by
    have hpi := Finset.prod_univ_sum (t := fun _ : Fin j ↦ S) (f := fun _ x ↦ p x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp_sum, one_pow] at hpi
    exact hpi.symm
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  let highW := words.filter fun w ↦ (q / 4) * (j : ℝ) ≤ (cnt w : ℝ)
  let lowW := words.filter fun w ↦ ¬((q / 4) * (j : ℝ) ≤ (cnt w : ℝ))
  have hsplit := (Finset.sum_filter_add_sum_filter_not words
    (fun w ↦ (q / 4) * (j : ℝ) ≤ (cnt w : ℝ))
    (fun w ↦ ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) * wt w)).symm
  rw [hsplit]
  -- (A) High-count words: `cnt w ≥ (q / 4) * j`
  have hhigh_le :
      (∑ w ∈ highW, ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) * wt w) ≤
        (4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) := by
    have hfactor :
        ∀ w ∈ highW,
          (1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d ≤
            (4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) := by
      intro w hw
      have hge : (q / 4) * (j : ℝ) ≤ (cnt w : ℝ) + 1 :=
        le_trans (Finset.mem_filter.mp hw).2 (by linarith)
      have hinv :
          1 / Real.sqrt ((cnt w : ℝ) + 1) ≤ 1 / Real.sqrt ((q / 4) * (j : ℝ)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hge)
      have hpow := pow_le_pow_left₀ (by positivity) hinv d
      refine hpow.trans_eq ?_
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hj_pos.le,
        mul_inv, ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_neg hj_pos.le]
      have he1 : (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 := by ring
      rw [he1, neg_div]
    calc
      (∑ w ∈ highW, ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) * wt w) ≤
          ∑ w ∈ highW, ((4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2)) * wt w :=
        Finset.sum_le_sum fun w hw ↦
          mul_le_mul_of_nonneg_right (hfactor w hw) (hwt_nn w (Finset.mem_filter.mp hw).1)
      _ = ((4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2)) * ∑ w ∈ highW, wt w := by
        rw [← Finset.mul_sum]
      _ ≤ ((4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          (∑ w ∈ highW, wt w) ≤ ∑ w ∈ words, wt w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun w hw _ ↦ hwt_nn w hw
          _ = 1 := hwt_sum
      _ = (4 / q) ^ ((d : ℝ) / 2) * (j : ℝ) ^ (-(d : ℝ) / 2) := mul_one _
  -- (B) Low-count words: `cnt w < (q / 4) * j` via exponential tilt `e^{-cnt w}`
  have hlow_le :
      (∑ w ∈ lowW, ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) * wt w) ≤
        ((d.factorial : ℝ) / (q / 4) ^ d) * (j : ℝ) ^ (-(d : ℝ) / 2) := by
    have h1_le : ∀ w ∈ lowW, ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) ≤ 1 := by
      intro w _
      apply pow_le_one₀ (by positivity)
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), Real.le_sqrt zero_le_one (by positivity)]
      norm_num
    have htilt :
        ∀ w ∈ lowW,
          wt w ≤
            Real.exp ((q / 4) * (j : ℝ)) *
              ∏ r : Fin j, (p (w r) * if w r ∈ P_pair then Real.exp (-1) else 1) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_mem, hnot⟩
      have hlt : (cnt w : ℝ) < (q / 4) * (j : ℝ) := not_le.mp hnot
      have hexp_cnt :
          Real.exp (-(cnt w : ℝ)) =
            ∏ r : Fin j, (if w r ∈ P_pair then Real.exp (-1) else (1 : ℝ)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          ← Real.exp_nsmul, nsmul_eq_mul]
        dsimp [cnt]
        ring_nf
      have hprod_split :
          (∏ r : Fin j, (p (w r) * if w r ∈ P_pair then Real.exp (-1) else 1)) =
            wt w * Real.exp (-(cnt w : ℝ)) := by
        rw [Finset.prod_mul_distrib, hexp_cnt]
      rw [hprod_split, ← mul_assoc, mul_comm (Real.exp _) (wt w), mul_assoc, ← Real.exp_add]
      have h1 : 1 ≤ Real.exp ((q / 4) * (j : ℝ) + -(cnt w : ℝ)) :=
        Real.one_le_exp_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_left h1 (hwt_nn w hw_mem)
    have h1D_mgf :
        (∑ x ∈ S, p x * (if x ∈ P_pair then Real.exp (-1) else 1)) ≤
          Real.exp (-(q / 2)) := by
      have hexp_m1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le zero_lt_two
          (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hrew :
          (∑ x ∈ S, p x * (if x ∈ P_pair then Real.exp (-1) else 1)) =
            (∑ x ∈ S, p x) - (1 - Real.exp (-1)) * ∑ x ∈ S.filter (· ∈ P_pair), p x := by
        have h2 := (Finset.sum_filter_add_sum_filter_not S (· ∈ P_pair) p).symm
        have h3 := (Finset.sum_filter_add_sum_filter_not S (· ∈ P_pair)
          (fun x ↦ p x * if x ∈ P_pair then Real.exp (-1) else 1)).symm
        rw [h3, h2]
        have hf1 :
            (∑ x ∈ S.filter (· ∈ P_pair), p x * if x ∈ P_pair then Real.exp (-1) else 1) =
              Real.exp (-1) * ∑ x ∈ S.filter (· ∈ P_pair), p x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hm := (Finset.mem_filter.mp hx).2
          simp [hm, mul_comm]
        have hf2 :
            (∑ x ∈ S.filter (fun x ↦ ¬x ∈ P_pair),
                p x * if x ∈ P_pair then Real.exp (-1) else 1) =
              ∑ x ∈ S.filter (fun x ↦ ¬x ∈ P_pair), p x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hm := (Finset.mem_filter.mp hx).2
          simp [hm]
        rw [hf1, hf2]
        ring
      have hflt_eq : S.filter (· ∈ P_pair) = P_pair := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx ↦ hP_sub hx
      rw [hrew, hp_sum, hflt_eq]
      have hq_sum_nn : 0 ≤ ∑ x ∈ P_pair, p x :=
        Finset.sum_nonneg fun x hx ↦ hp_nn x (hP_sub hx)
      have hsub_ge : (1 / 2) * q ≤ (1 - Real.exp (-1)) * ∑ x ∈ P_pair, p x :=
        mul_le_mul (by linarith) hq_le hq_pos.le (by linarith)
      calc
        1 - (1 - Real.exp (-1)) * ∑ x ∈ P_pair, p x ≤ 1 - (1 / 2) * q := by linarith
        _ ≤ Real.exp (-(q / 2)) := by
          have h := Real.add_one_le_exp (-(q / 2))
          linarith
    have hlow_sum :
        (∑ w ∈ lowW, wt w) ≤ Real.exp (-(q / 4) * (j : ℝ)) := by
      calc
        (∑ w ∈ lowW, wt w) ≤
            ∑ w ∈ lowW,
              Real.exp ((q / 4) * (j : ℝ)) *
                ∏ r : Fin j, (p (w r) * if w r ∈ P_pair then Real.exp (-1) else 1) :=
          Finset.sum_le_sum htilt
        _ = Real.exp ((q / 4) * (j : ℝ)) *
              ∑ w ∈ lowW,
                ∏ r : Fin j, (p (w r) * if w r ∈ P_pair then Real.exp (-1) else 1) := by
          rw [← Finset.mul_sum]
        _ ≤ Real.exp ((q / 4) * (j : ℝ)) *
              ∑ w ∈ words,
                ∏ r : Fin j, (p (w r) * if w r ∈ P_pair then Real.exp (-1) else 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w hw _ ↦ ?_
          refine Finset.prod_nonneg fun r _ ↦
            mul_nonneg (hp_nn _ ((Fintype.mem_piFinset.mp hw) r)) ?_
          split_ifs
          · exact (Real.exp_pos _).le
          · exact zero_le_one
        _ = Real.exp ((q / 4) * (j : ℝ)) *
              (∑ x ∈ S, p x * (if x ∈ P_pair then Real.exp (-1) else 1)) ^ j := by
          congr 1
          have hpi := Finset.prod_univ_sum (t := fun _ : Fin j ↦ S)
            (f := fun _ x ↦ p x * if x ∈ P_pair then Real.exp (-1) else 1)
          simpa [words, Finset.prod_const, Fintype.card_fin] using hpi.symm
        _ ≤ Real.exp ((q / 4) * (j : ℝ)) * (Real.exp (-(q / 2))) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          refine pow_le_pow_left₀ ?_ h1D_mgf j
          refine Finset.sum_nonneg fun x hx ↦ mul_nonneg (hp_nn x hx) ?_
          split_ifs
          · exact (Real.exp_pos _).le
          · exact zero_le_one
        _ = Real.exp (-(q / 4) * (j : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring
    -- Polynomial bound `exp(-c * j) ≤ (d! / c^d) * j^{-d/2}` for `c = q / 4 > 0`
    have hexp_poly :
        Real.exp (-(q / 4) * (j : ℝ)) ≤
          ((d.factorial : ℝ) / (q / 4) ^ d) * (j : ℝ) ^ (-(d : ℝ) / 2) := by
      let c : ℝ := q / 4
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hterm_le :
          (c * (j : ℝ)) ^ d / (d.factorial : ℝ) ≤ Real.exp (c * (j : ℝ)) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * (j : ℝ)) (d + 1)
        refine le_trans ?_ hsum
        exact Finset.single_le_sum
          (f := fun i : ℕ ↦ (c * (j : ℝ)) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_self d))
      have hpos_lhs : 0 < (c * (j : ℝ)) ^ d / (d.factorial : ℝ) := by positivity
      have hinv := one_div_le_one_div_of_le hpos_lhs hterm_le
      have hlhs :
          1 / Real.exp (c * (j : ℝ)) = Real.exp (-(q / 4) * (j : ℝ)) := by
        dsimp [c]
        rw [one_div, ← Real.exp_neg, neg_mul]
      have hrhs :
          1 / ((c * (j : ℝ)) ^ d / (d.factorial : ℝ)) =
            ((d.factorial : ℝ) / (q / 4) ^ d) * (j : ℝ) ^ (-(d : ℝ)) := by
        dsimp [c]
        rw [one_div_div, mul_pow, Real.rpow_neg hj_pos.le, Real.rpow_natCast]
        field_simp [hc_pos.ne', hj_pos.ne']
      rw [hlhs, hrhs] at hinv
      refine hinv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)
    calc
      (∑ w ∈ lowW, ((1 / Real.sqrt ((cnt w : ℝ) + 1)) ^ d) * wt w) ≤
          ∑ w ∈ lowW, 1 * wt w :=
        Finset.sum_le_sum fun w hw ↦
          mul_le_mul_of_nonneg_right (h1_le w hw) (hwt_nn w (Finset.mem_filter.mp hw).1)
      _ = ∑ w ∈ lowW, wt w := by simp
      _ ≤ Real.exp (-(q / 4) * (j : ℝ)) := hlow_sum
      _ ≤ ((d.factorial : ℝ) / (q / 4) ^ d) * (j : ℝ) ^ (-(d : ℝ) / 2) := hexp_poly
  linarith

/-- Unconditional combinatorial proof of Alishahi, Dashmiz, Pad, and Marvasti
(`[12, Lemma 3]`, Eq. (74) in `ITpaper2.tex`): for any finite symmetric set `S` in a
`ℚ`-vector space `E` and any symmetric non-degenerate distribution `ψ` supported on `S`, there
exists `C > 0` such that `P(∑_{r=1}^j X_r = 0) ≤ C * j^{-rationalRank(S) / 2}` for all `j ≥ 1`. -/
theorem alishahi_lemma_3
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableAdd₂ E]
    {S : Finset E} (hS : IsSymmetricFinset S)
    {ψ : Measure E} (hψ : IsSymmetricNonDegenerateDistOn S ψ) :
    ∃ C > 0, ∀ j : ℕ, 1 ≤ j →
      (((Measure.pi fun _ : Fin j ↦ ψ).map
        (fun row : Fin j → E ↦ ∑ r : Fin j, row r)) {0}).toReal ≤
        C * (j : ℝ) ^ (-(rationalRank S : ℝ) / 2) := by
  classical
  let _ : IsProbabilityMeasure ψ := ⟨hψ.prob_univ⟩
  let p : E → ℝ := fun x ↦ (ψ {x}).toReal
  have hp_nn : ∀ x : E, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
  have hp_pos : ∀ x ∈ S, 0 < p x := fun x hx ↦
    ENNReal.toReal_pos (hψ.atom_ne_zero x hx) (measure_ne_top ψ {x})
  have hp_symm : ∀ x : E, p (-x) = p x := fun x ↦ by dsimp [p]; rw [hψ.symm_singleton x]
  have hp_sum : ∑ x ∈ S, p x = 1 := by
    have huniv : ψ (S : Set E) = 1 := by
      have h := measure_add_measure_compl (s := (S : Set E)) (μ := ψ)
        (S.measurableSet)
      rw [hψ.compl_zero, add_zero, hψ.prob_univ] at h
      exact h
    rw [← MeasureTheory.sum_measure_singleton] at huniv
    have htr := congr_arg ENNReal.toReal huniv
    rwa [ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ψ {x}), ENNReal.toReal_one] at htr
  -- Discrete evaluation of `((Measure.pi fun _ : Fin j ↦ ψ).map sum) {0}`
  have hzero_prob_eq :
      ∀ j : ℕ,
        (((Measure.pi fun _ : Fin j ↦ ψ).map
          (fun row : Fin j → E ↦ ∑ r : Fin j, row r)) {0}).toReal =
          ∑ w ∈ (Fintype.piFinset fun _ : Fin j ↦ S).filter (fun w ↦ ∑ r : Fin j, w r = 0),
            ∏ r : Fin j, p (w r) := by
    intro j
    let Pj : Measure (Fin j → E) := Measure.pi fun _ : Fin j ↦ ψ
    let words : Finset (Fin j → E) := Fintype.piFinset fun _ : Fin j ↦ S
    let zeroWords : Finset (Fin j → E) := words.filter fun w ↦ ∑ r : Fin j, w r = 0
    have hsum_meas : Measurable (fun row : Fin j → E ↦ ∑ r : Fin j, row r) :=
      Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
    have hwords_compl : Pj (words : Set (Fin j → E))ᶜ = 0 := by
      have hsub :
          (words : Set (Fin j → E))ᶜ ⊆
            ⋃ r : Fin j, (fun w : Fin j → E ↦ w r) ⁻¹' (S : Set E)ᶜ := by
        intro w hw
        simp only [Set.mem_compl_iff, Finset.mem_coe, words, Fintype.mem_piFinset, not_forall] at hw
        rcases hw with ⟨r, hr⟩
        exact Set.mem_iUnion.mpr ⟨r, hr⟩
      refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun r ↦ ?_)
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin j ↦ ψ) r
      exact (hmp.measure_preimage S.measurableSet.compl.nullMeasurableSet).trans hψ.compl_zero
    have hmap_eq' :
        (Pj.map (fun row : Fin j → E ↦ ∑ r : Fin j, row r)) {0} = Pj (zeroWords : Set _) := by
      rw [Measure.map_apply hsum_meas (measurableSet_singleton 0)]
      let pre0 : Set (Fin j → E) := (fun row : Fin j → E ↦ ∑ r : Fin j, row r) ⁻¹' {0}
      have hpre_inter : pre0 ∩ (words : Set _) = (zeroWords : Set _) := by
        ext w
        simp only [Set.mem_inter_iff, pre0, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_coe, zeroWords, Finset.mem_filter, and_comm]
      apply le_antisymm
      · calc
          Pj pre0 ≤ Pj (pre0 ∩ (words : Set _)) + Pj (pre0 \ (words : Set _)) :=
            measure_le_inter_add_sdiff Pj _ _
          _ = Pj (zeroWords : Set _) := by
            have hnull : Pj (pre0 \ (words : Set _)) = 0 :=
              measure_mono_null (fun _ hx ↦ hx.2) hwords_compl
            rw [hpre_inter, hnull, add_zero]
      · rw [← hpre_inter]
        exact measure_mono Set.inter_subset_left
    rw [hmap_eq', ← MeasureTheory.sum_measure_singleton]
    have hsing :
        ∀ w : Fin j → E, Pj {w} = ENNReal.ofReal (∏ r : Fin j, p (w r)) := by
      intro w
      rw [Measure.pi_singleton (fun _ : Fin j ↦ ψ) w]
      have hfac : ∀ r : Fin j, ψ {w r} = ENNReal.ofReal (p (w r)) := fun r ↦
        (ENNReal.ofReal_toReal (measure_ne_top ψ {w r})).symm
      simp_rw [hfac]
      exact (ENNReal.ofReal_prod_of_nonneg fun r _ ↦ hp_nn (w r)).symm
    simp_rw [hsing]
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ ↦ hp_nn (w r))
  -- Split on `d = rationalRank S`
  let d : ℕ := rationalRank S
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · refine ⟨1, zero_lt_one, fun j _ ↦ ?_⟩
    have hd_eq : (rationalRank S : ℝ) = 0 := by exact_mod_cast hd0
    rw [hd_eq, neg_zero, zero_div, Real.rpow_zero, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · obtain ⟨B, hBsub, hBind, hBcard, _⟩ := rationalRank_eq_max_linearIndependent_card S
    let eB : Fin d ≃ B :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
    let b : Fin d → E := fun u ↦ (eB u).1
    have hb_mem : ∀ u : Fin d, b u ∈ S := fun u ↦ hBsub (eB u).2
    have hb_neg_mem : ∀ u : Fin d, -b u ∈ S := fun u ↦ hS (b u) (hb_mem u)
    have hb_ind : LinearIndependent ℚ b := (linearIndependent_equiv eB).mpr hBind
    have hb_inj : Function.Injective b := hb_ind.injective
    have hb_ne_neg : ∀ u v : Fin d, b u ≠ -b v := by
      intro u v heq
      have hlin := Fintype.linearIndependent_iff.mp hb_ind
        (fun i : Fin d ↦ (if i = u then (1 : ℚ) else 0) + (if i = v then (1 : ℚ) else 0))
      have hsum0 :
          (∑ i : Fin d,
            ((if i = u then (1 : ℚ) else 0) + (if i = v then (1 : ℚ) else 0)) • b i) = 0 := by
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [heq, neg_add_cancel]
      have hu0 := hlin hsum0 u
      by_cases huv : u = v
      · subst huv; norm_num at hu0
      · simp [huv] at hu0
    -- Minimum pair mass `q > 0` across `u : Fin d`
    have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    let q : ℝ := Finset.univ.inf' huniv_ne (fun u : Fin d ↦ 2 * p (b u))
    have hq_pos : 0 < q := by
      rw [Finset.lt_inf'_iff]
      intro u _
      exact mul_pos zero_lt_two (hp_pos (b u) (hb_mem u))
    have hq_le_pair :
        ∀ u : Fin d, q ≤ ∑ x ∈ ({b u, -b u} : Finset E), p x := by
      intro u
      have hne : b u ≠ -b u := hb_ne_neg u u
      rw [Finset.sum_pair hne, hp_symm (b u), ← two_mul]
      exact Finset.inf'_le _ (Finset.mem_univ u)
    let C₁ : ℝ := (4 / q) ^ ((d : ℝ) / 2) + (d.factorial : ℝ) / (q / 4) ^ d
    refine ⟨(d : ℝ) * C₁, by positivity, fun j hj ↦ ?_⟩
    rw [hzero_prob_eq j]
    -- Unsigned skeleton `skel : E → E`
    classical
    let skel : E → E := fun x ↦ if h : ∃ u : Fin d, x = -b u then b h.choose else x
    have hskel_b : ∀ u : Fin d, skel (b u) = b u := by
      intro u
      dsimp [skel]
      split_ifs with h
      · rcases h with ⟨v, hv⟩
        exact False.elim (hb_ne_neg u v hv)
      · rfl
    have hskel_neg_b : ∀ u : Fin d, skel (-b u) = b u := by
      intro u
      have hex : ∃ v : Fin d, -b u = -b v := ⟨u, rfl⟩
      simp only [skel, hex, ↓reduceDIte]
      congr 1
      exact hb_inj (neg_inj.mp hex.choose_spec).symm
    have hskel_mem : ∀ x ∈ S, skel x ∈ S := by
      intro x hx
      dsimp [skel]
      split_ifs with h
      · exact hb_mem h.choose
      · exact hx
    have hp_skel : ∀ x : E, p (skel x) = p x := by
      intro x
      dsimp [skel]
      split_ifs with h
      · have hspec := h.choose_spec
        conv_rhs => rw [hspec]
        exact (hp_symm (b h.choose)).symm
      · rfl
    have hpre_bu :
        ∀ u : Fin d, S.filter (fun x ↦ skel x = b u) = ({b u, -b u} : Finset E) := by
      intro u
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsx⟩
        dsimp [skel] at hsx
        split_ifs at hsx with h
        · right; rw [h.choose_spec, hb_inj hsx]
        · left; exact hsx
      · rintro (rfl | rfl)
        · exact ⟨hb_mem u, hskel_b u⟩
        · exact ⟨hb_neg_mem u, hskel_neg_b u⟩
    have hpre_other :
        ∀ x₀ ∈ S, (∀ u : Fin d, skel x₀ ≠ b u) →
          S.filter (fun x ↦ skel x = skel x₀) = {x₀} := by
      intro x₀ hx₀ hnot_b
      have hx₀_self : skel x₀ = x₀ := by
        dsimp [skel]
        split_ifs with h
        · exact False.elim (hnot_b h.choose (by simp only [skel, h, ↓reduceDIte]))
        · rfl
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsx⟩
        rw [hx₀_self] at hsx
        dsimp [skel] at hsx
        split_ifs at hsx with h
        · exfalso
          exact hnot_b h.choose (hx₀_self.trans hsx.symm)
        · exact hsx
      · rintro rfl
        exact ⟨hx₀, rfl⟩
    -- Fiberwise bound on `words = S^j`
    let words : Finset (Fin j → E) := Fintype.piFinset fun _ : Fin j ↦ S
    let zeroWords : Finset (Fin j → E) := words.filter fun w ↦ ∑ r : Fin j, w r = 0
    let skelMap : (Fin j → E) → (Fin j → E) := fun w r ↦ skel (w r)
    have hmaps_words : ∀ w ∈ words, skelMap w ∈ words := by
      intro w hw
      rw [Fintype.mem_piFinset] at hw ⊢
      exact fun r ↦ hskel_mem (w r) (hw r)
    have hmaps_zero : ∀ w ∈ zeroWords, skelMap w ∈ words :=
      fun w hw ↦ hmaps_words w (Finset.mem_filter.mp hw).1
    let cntPair : Fin d → (Fin j → E) → ℕ := fun u w ↦
      (Finset.univ.filter fun r : Fin j ↦ w r ∈ ({b u, -b u} : Finset E)).card
    have hcnt_skel :
        ∀ (u : Fin d) (w : Fin j → E), w ∈ words →
          cntPair u w = (Finset.univ.filter fun r : Fin j ↦ skel (w r) = b u).card := by
      intro u w hw
      dsimp [cntPair]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hwr : w r ∈ S := (Fintype.mem_piFinset.mp hw) r
      have hmem_iff := Finset.ext_iff.mp (hpre_bu u) (w r)
      simp only [Finset.mem_filter] at hmem_iff
      exact ⟨fun hm ↦ (hmem_iff.mpr hm).2, fun hs ↦ hmem_iff.mp ⟨hwr, hs⟩⟩
    -- Fiber inequality for each fixed `y ∈ words`
    have hfiber_bound :
        ∀ y ∈ words,
          (∑ w ∈ zeroWords.filter (fun w ↦ skelMap w = y), ∏ r : Fin j, p (w r)) ≤
            ∑ w ∈ words.filter (fun w ↦ skelMap w = y),
              (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * ∏ r : Fin j, p (w r) := by
      intro y _
      let fib : Finset (Fin j → E) := words.filter fun w ↦ skelMap w = y
      let zfib : Finset (Fin j → E) := zeroWords.filter fun w ↦ skelMap w = y
      have hzfib_eq : zfib = fib.filter fun w ↦ ∑ r : Fin j, w r = 0 := by
        ext w
        simp only [zfib, fib, zeroWords, Finset.mem_filter]
        tauto
      by_cases hz_ne : zfib.Nonempty
      · rcases hz_ne with ⟨w₀, hw₀_z⟩
        rw [hzfib_eq] at hw₀_z
        rcases Finset.mem_filter.mp hw₀_z with ⟨hw₀_fib, hw₀_sum⟩
        rcases Finset.mem_filter.mp hw₀_fib with ⟨hw₀_words, hw₀_y⟩
        let I : Fin d → Finset (Fin j) := fun u ↦
          Finset.univ.filter fun r : Fin j ↦ y r = b u
        have hI_disj :
            Set.PairwiseDisjoint ((Finset.univ : Finset (Fin d)) : Set (Fin d)) I := by
          intro u₁ _ u₂ _ hne
          refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          exact hb_inj (h1.symm.trans h2)
        -- Identify `fib` with `Fintype.piFinset (fun r ↦ S.filter (skel · = y r))`
        have hfib_pi :
            fib = Fintype.piFinset fun r : Fin j ↦ S.filter (fun x ↦ skel x = y r) := by
          ext w
          simp only [fib, words, Finset.mem_filter, Fintype.mem_piFinset, skelMap, funext_iff]
          exact forall_and.symm
        have hfib_card : fib.card = ∏ u : Fin d, 2 ^ (I u).card := by
          rw [hfib_pi, Fintype.card_piFinset]
          let Uall : Finset (Fin j) := Finset.univ.biUnion I
          have hsplit_prod := (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Uall)
            (fun r : Fin j ↦ (S.filter (fun x ↦ skel x = y r)).card)).symm
          rw [hsplit_prod]
          have hU_eq : Finset.univ.filter (· ∈ Uall) = Uall := by ext r; simp
          have hrest1 :
              (∏ r ∈ Finset.univ.filter (fun r ↦ ¬r ∈ Uall),
                (S.filter (fun x ↦ skel x = y r)).card) = 1 := by
            refine Finset.prod_eq_one fun r hr ↦ ?_
            have hnotU : r ∉ Uall := (Finset.mem_filter.mp hr).2
            have hyr : y r = skel (w₀ r) := (congr_fun hw₀_y r).symm
            have hnot_b : ∀ u : Fin d, skel (w₀ r) ≠ b u := by
              intro u heq
              apply hnotU
              rw [Finset.mem_biUnion]
              exact ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hyr.trans heq⟩⟩
            rw [hyr, hpre_other (w₀ r) ((Fintype.mem_piFinset.mp hw₀_words) r) hnot_b,
              Finset.card_singleton]
          rw [hU_eq, hrest1, mul_one, Finset.prod_biUnion hI_disj]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          have h2card :
              ∀ r ∈ I u, (S.filter (fun x ↦ skel x = y r)).card = 2 := by
            intro r hr
            rw [(Finset.mem_filter.mp hr).2, hpre_bu u, Finset.card_pair (hb_ne_neg u u)]
          rw [Finset.prod_congr rfl h2card, Finset.prod_const]
        -- Injection of `zfib` into `∏ u, powersetCard (posSet u w₀).card (I u)`
        let posSet : Fin d → (Fin j → E) → Finset (Fin j) := fun u w ↦
          (I u).filter fun r ↦ w r = b u
        have hfib_outside :
            ∀ w ∈ fib, ∀ r : Fin j, r ∉ Finset.univ.biUnion I → w r = y r := by
          intro w hw r hnotU
          rcases Finset.mem_filter.mp hw with ⟨hw_words, hwy⟩
          have hyr : skel (w r) = y r := congr_fun hwy r
          have hy0 : y r = skel (w₀ r) := (congr_fun hw₀_y r).symm
          have hnot_b : ∀ u : Fin d, skel (w₀ r) ≠ b u := by
            intro u heq
            apply hnotU
            rw [Finset.mem_biUnion]
            exact ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hy0.trans heq⟩⟩
          have hmem_pre : w r ∈ S.filter (fun x ↦ skel x = skel (w₀ r)) :=
            Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hw_words) r, hyr.trans hy0⟩
          rw [hpre_other (w₀ r) ((Fintype.mem_piFinset.mp hw₀_words) r) hnot_b,
            Finset.mem_singleton] at hmem_pre
          have hw₀_self : w₀ r = y r := by
            have hself : skel (w₀ r) = w₀ r := by
              dsimp [skel]
              split_ifs with h
              · exfalso
                exact hnot_b h.choose (by simp only [skel, h, ↓reduceDIte])
              · rfl
            exact hself.symm.trans hy0.symm
          rw [hmem_pre, hw₀_self]
        have hfib_on_I :
            ∀ w ∈ fib, ∀ (u : Fin d), ∀ r ∈ I u, w r = b u ∨ w r = -b u := by
          intro w hw u r hr
          rcases Finset.mem_filter.mp hw with ⟨hw_words, hwy⟩
          have hm : w r ∈ S.filter (fun x ↦ skel x = b u) :=
            Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hw_words) r,
              (congr_fun hwy r).trans (Finset.mem_filter.mp hr).2⟩
          rw [hpre_bu u, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm
        have hpos_inj : Set.InjOn (fun w (u : Fin d) ↦ posSet u w) (fib : Set _) := by
          intro w₁ hw₁ w₂ hw₂ heq
          ext r
          by_cases hrU : r ∈ Finset.univ.biUnion I
          · rcases Finset.mem_biUnion.mp hrU with ⟨u, _, hru⟩
            have h12 := Finset.ext_iff.mp (congr_fun heq u) r
            simp only [posSet, Finset.mem_filter, hru, true_and] at h12
            rcases hfib_on_I w₁ hw₁ u r hru with h1 | h1 <;>
              rcases hfib_on_I w₂ hw₂ u r hru with h2 | h2
            · rw [h1, h2]
            · exfalso; exact hb_ne_neg u u ((h12.mp h1).symm.trans h2)
            · exfalso; exact hb_ne_neg u u ((h12.mpr h2).symm.trans h1)
            · rw [h1, h2]
          · rw [hfib_outside w₁ hw₁ r hrU, hfib_outside w₂ hw₂ r hrU]
        -- Sum on `I u` equals `(2 * posSet.card - I.card) • b u`
        have hsum_I :
            ∀ w ∈ fib, ∀ u : Fin d,
              ∑ r ∈ I u, w r =
                ((2 * ((posSet u w).card : ℚ) - ((I u).card : ℚ))) • b u := by
          intro w hw u
          have hsp := (Finset.sum_filter_add_sum_filter_not (I u) (fun r ↦ w r = b u) w).symm
          rw [hsp]
          have hs1 : ∑ r ∈ (I u).filter (fun r ↦ w r = b u), w r =
              ((posSet u w).card : ℚ) • b u := by
            have hc : ∀ r ∈ (I u).filter (fun r ↦ w r = b u), w r = b u :=
              fun r hr ↦ (Finset.mem_filter.mp hr).2
            rw [Finset.sum_congr rfl hc, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
          have hs2 : ∑ r ∈ (I u).filter (fun r ↦ ¬w r = b u), w r =
              -((((I u).filter (fun r ↦ ¬w r = b u)).card : ℚ) • b u) := by
            have hc : ∀ r ∈ (I u).filter (fun r ↦ ¬w r = b u), w r = -b u := by
              intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hru, hne⟩
              exact (hfib_on_I w hw u r hru).resolve_left hne
            rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_neg, ← Nat.cast_smul_eq_nsmul ℚ]
          have hcard_add :
              (posSet u w).card + ((I u).filter (fun r ↦ ¬w r = b u)).card = (I u).card :=
            Finset.card_filter_add_card_filter_not _
          have hcard_q :
              (((I u).filter (fun r ↦ ¬w r = b u)).card : ℚ) =
                ((I u).card : ℚ) - ((posSet u w).card : ℚ) := by
            have hq : ((posSet u w).card : ℚ) +
                (((I u).filter (fun r ↦ ¬w r = b u)).card : ℚ) = ((I u).card : ℚ) := by
              exact_mod_cast hcard_add
            linarith
          rw [hs1, hs2, hcard_q, sub_smul]
          module
        have hpos_card_eq :
            ∀ w ∈ zfib, ∀ u : Fin d, (posSet u w).card = (posSet u w₀).card := by
          intro w hw
          rw [hzfib_eq] at hw
          rcases Finset.mem_filter.mp hw with ⟨hw_fib, hw_sum⟩
          let Uall : Finset (Fin j) := Finset.univ.biUnion I
          have hsplit_w := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Uall) w).symm
          have hsplit_w0 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Uall) w₀).symm
          have hout_eq :
              (∑ r ∈ Finset.univ.filter (fun r ↦ ¬r ∈ Uall), w r) =
                ∑ r ∈ Finset.univ.filter (fun r ↦ ¬r ∈ Uall), w₀ r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hnotU := (Finset.mem_filter.mp hr).2
            rw [hfib_outside w hw_fib r hnotU, hfib_outside w₀ hw₀_fib r hnotU]
          have hU_eq : Finset.univ.filter (· ∈ Uall) = Uall := by ext r; simp
          have hdiff0 : (∑ r ∈ Uall, w r) - (∑ r ∈ Uall, w₀ r) = 0 := by
            have hsub : (∑ r : Fin j, w r) - (∑ r : Fin j, w₀ r) = 0 := by
              rw [hw_sum, hw₀_sum, sub_self]
            rw [hsplit_w, hsplit_w0, hU_eq, hout_eq, add_sub_add_right_eq_sub] at hsub
            exact hsub
          rw [Finset.sum_biUnion hI_disj, Finset.sum_biUnion hI_disj,
            ← Finset.sum_sub_distrib] at hdiff0
          have hcomb0 :
              (∑ u : Fin d,
                (2 * ((posSet u w).card : ℚ) - 2 * ((posSet u w₀).card : ℚ)) • b u) = 0 := by
            rw [← hdiff0]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [hsum_I w hw_fib u, hsum_I w₀ hw₀_fib u]
            module
          intro u
          have hu0 := Fintype.linearIndependent_iff.mp hb_ind _ hcomb0 u
          have hq_eq : ((posSet u w).card : ℚ) = ((posSet u w₀).card : ℚ) := by linarith
          exact_mod_cast hq_eq
        -- Cardinality bound on `zfib`
        let targetPi : Finset (Fin d → Finset (Fin j)) :=
          Fintype.piFinset fun u : Fin d ↦ Finset.powersetCard (posSet u w₀).card (I u)
        have hzfib_card :
            zfib.card ≤ ∏ u : Fin d, (I u).card.choose (posSet u w₀).card := by
          have hmaps_t :
              ∀ w ∈ zfib, (fun u : Fin d ↦ posSet u w) ∈ targetPi := by
            intro w hw
            rw [Fintype.mem_piFinset]
            intro u
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.filter_subset _ _, hpos_card_eq w hw u⟩
          have hinj_z : Set.InjOn (fun w (u : Fin d) ↦ posSet u w) (zfib : Set _) :=
            hpos_inj.mono fun w hw ↦ (Finset.mem_filter.mp (hzfib_eq ▸ hw)).1
          calc
            zfib.card ≤ targetPi.card := Finset.card_le_card_of_injOn _ hmaps_t hinj_z
            _ = ∏ u : Fin d, (I u).card.choose (posSet u w₀).card := by
              simp [targetPi, Fintype.card_piFinset, Finset.card_powersetCard]
        -- Constant weight & count across `fib`
        have hwt_fib : ∀ w ∈ fib, (∏ r : Fin j, p (w r)) = ∏ r : Fin j, p (y r) := by
          intro w hw
          have hwy := (Finset.mem_filter.mp hw).2
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hwyr : skel (w r) = y r := congr_fun hwy r
          rw [← hp_skel (w r), hwyr]
        have hcnt_fib : ∀ w ∈ fib, ∀ u : Fin d, cntPair u w = (I u).card := by
          intro w hw u
          rcases Finset.mem_filter.mp hw with ⟨hw_words, hwy⟩
          rw [hcnt_skel u w hw_words]
          congr 1
          ext r
          have hwyr : skel (w r) = y r := congr_fun hwy r
          simp [I, hwyr]
        have hwt_zfib : ∀ w ∈ zfib, (∏ r : Fin j, p (w r)) = ∏ r : Fin j, p (y r) :=
          fun w hw ↦ hwt_fib w (Finset.mem_filter.mp (hzfib_eq ▸ hw)).1
        have hratio :
            (zfib.card : ℝ) ≤
              (∏ u : Fin d, 1 / Real.sqrt (((I u).card : ℝ) + 1)) * (fib.card : ℝ) := by
          have hcard_real :
              (zfib.card : ℝ) ≤
                ∏ u : Fin d, (((I u).card.choose (posSet u w₀).card : ℕ) : ℝ) := by
            exact_mod_cast hzfib_card
          have hfib_real : (fib.card : ℝ) = ∏ u : Fin d, (2 : ℝ) ^ (I u).card := by
            exact_mod_cast hfib_card
          have hpos2 : (0 : ℝ) < ∏ u : Fin d, (2 : ℝ) ^ (I u).card :=
            Finset.prod_pos fun _ _ ↦ by positivity
          rw [hfib_real, ← div_le_iff₀ hpos2]
          calc
            (zfib.card : ℝ) / (∏ u : Fin d, (2 : ℝ) ^ (I u).card) ≤
                (∏ u : Fin d, (((I u).card.choose (posSet u w₀).card : ℕ) : ℝ)) /
                  (∏ u : Fin d, (2 : ℝ) ^ (I u).card) :=
              div_le_div_of_nonneg_right hcard_real hpos2.le
            _ = ∏ u : Fin d,
                  (((I u).card.choose (posSet u w₀).card : ℕ) : ℝ) / (2 : ℝ) ^ (I u).card := by
              rw [← Finset.prod_div_distrib]
            _ ≤ ∏ u : Fin d, 1 / Real.sqrt (((I u).card : ℝ) + 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u _ ↦
                choose_div_two_pow_le_inv_sqrt_succ (I u).card (posSet u w₀).card
        -- Multiply `hratio` by `∏ r, p (y r) ≥ 0`
        have hpy_nn : 0 ≤ ∏ r : Fin j, p (y r) := Finset.prod_nonneg fun r _ ↦ hp_nn (y r)
        have hfib_rhs :
            ∀ w ∈ fib,
              (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * (∏ r : Fin j, p (w r)) =
                (∏ u : Fin d, 1 / Real.sqrt (((I u).card : ℝ) + 1)) * (∏ r : Fin j, p (y r)) := by
          intro w hw
          rw [hwt_fib w hw]
          congr 1
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [hcnt_fib w hw u]
        calc
          (∑ w ∈ zfib, ∏ r : Fin j, p (w r)) =
              (zfib.card : ℝ) * ∏ r : Fin j, p (y r) := by
            rw [Finset.sum_congr rfl hwt_zfib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((∏ u : Fin d, 1 / Real.sqrt (((I u).card : ℝ) + 1)) * (fib.card : ℝ)) *
                ∏ r : Fin j, p (y r) :=
            mul_le_mul_of_nonneg_right hratio hpy_nn
          _ = (fib.card : ℝ) *
                ((∏ u : Fin d, 1 / Real.sqrt (((I u).card : ℝ) + 1)) *
                  ∏ r : Fin j, p (y r)) := by ring
          _ = ∑ w ∈ fib,
                (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * ∏ r : Fin j, p (w r) := by
            rw [Finset.sum_congr rfl hfib_rhs, Finset.sum_const, nsmul_eq_mul]
      · change (∑ w ∈ zfib, ∏ r : Fin j, p (w r)) ≤
            ∑ w ∈ fib,
              (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * ∏ r : Fin j, p (w r)
        rw [Finset.not_nonempty_iff_eq_empty.mp hz_ne, Finset.sum_empty]
        refine Finset.sum_nonneg fun w _ ↦ mul_nonneg ?_ (Finset.prod_nonneg fun r _ ↦ hp_nn (w r))
        exact Finset.prod_nonneg fun _ _ ↦ by positivity
    -- Sum `hfiber_bound` over all `y ∈ words` and decouple coordinates via AM-GM/maximum
    have htotal_zero :
        (∑ w ∈ zeroWords, ∏ r : Fin j, p (w r)) ≤
          ∑ w ∈ words,
            (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * ∏ r : Fin j, p (w r) := by
      have hlhs := (Finset.sum_fiberwise_of_maps_to hmaps_zero
        (fun w ↦ ∏ r : Fin j, p (w r))).symm
      have hrhs := (Finset.sum_fiberwise_of_maps_to hmaps_words
        (fun w ↦ (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) *
          ∏ r : Fin j, p (w r))).symm
      rw [hlhs, hrhs]
      exact Finset.sum_le_sum hfiber_bound
    have hdecouple :
        (∑ w ∈ words,
            (∏ u : Fin d, 1 / Real.sqrt ((cntPair u w : ℝ) + 1)) * ∏ r : Fin j, p (w r)) ≤
          ∑ u : Fin d,
            ∑ w ∈ words,
              ((1 / Real.sqrt ((cntPair u w : ℝ) + 1)) ^ d) * ∏ r : Fin j, p (w r) := by
      rw [← Finset.sum_comm]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (prod_le_sum_pow_of_nonneg hd_pos fun _ ↦ by positivity)
        (Finset.prod_nonneg fun r _ ↦ hp_nn (w r))
    have hcoord_each :
        ∀ u : Fin d,
          (∑ w ∈ words,
              ((1 / Real.sqrt ((cntPair u w : ℝ) + 1)) ^ d) * ∏ r : Fin j, p (w r)) ≤
            C₁ * (j : ℝ) ^ (-(d : ℝ) / 2) := by
      intro u
      have hsub_u : ({b u, -b u} : Finset E) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hb_mem u
        · rw [Finset.mem_singleton.mp hx']
          exact hb_neg_mem u
      exact single_coord_binomial_inv_sqrt_pow_bound (fun x _ ↦ hp_nn x) hp_sum hsub_u
        hq_pos (hq_le_pair u) d j hj
    calc
      (∑ w ∈ zeroWords, ∏ r : Fin j, p (w r)) ≤
          ∑ u : Fin d,
            ∑ w ∈ words,
              ((1 / Real.sqrt ((cntPair u w : ℝ) + 1)) ^ d) * ∏ r : Fin j, p (w r) :=
        htotal_zero.trans hdecouple
      _ ≤ ∑ _u : Fin d, C₁ * (j : ℝ) ^ (-(d : ℝ) / 2) :=
        Finset.sum_le_sum fun u _ ↦ hcoord_each u
      _ = ((d : ℝ) * C₁) * (j : ℝ) ^ (-(rationalRank S : ℝ) / 2) := by
        simp [d, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### Theorem 4 and complex QPSK example -/

/-- Predicate that a random `N × K` matrix over `F` has i.i.d. entries with distribution `ψ`. -/
def IsIIDFiniteAlphabetSpreading {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) {N K : ℕ} (H : Ω → Matrix (Fin N) (Fin K) F) (ψ : Measure F) : Prop :=
  iIndepFun (fun (p : Fin N × Fin K) (ω : Ω) ↦ H ω p.1 p.2) P ∧
    ∀ (i : Fin N) (j : Fin K), HasLaw (fun ω ↦ H ω i j) ψ P

theorem isIIDFiniteAlphabetSpreading_rademacher_pi (N K : ℕ) :
    IsIIDFiniteAlphabetSpreading
      (Measure.pi fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ ω (i, j))
      TauCeti.Probability.rademacherMeasure := by
  refine ⟨iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable), fun i j ↦ ?_⟩
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure) (i, j)
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

theorem isIIDFiniteAlphabetSpreading_rademacher_neg_pi (N K : ℕ) :
    IsIIDFiniteAlphabetSpreading
      (Measure.pi fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure)
      (fun ω : Fin N × Fin K → ℝ ↦ Matrix.of fun i j ↦ -ω (i, j))
      TauCeti.Probability.rademacherMeasure := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · exact (iIndepFun_pi
      (μ := fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ : Fin N × Fin K ↦ fun x : ℝ ↦ -x) (fun _ ↦ measurable_neg)
  · have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure) (i, j)
    refine ⟨hmp.measurable.neg.aemeasurable, ?_⟩
    have hf : (fun ω : Fin N × Fin K → ℝ ↦ -ω (i, j)) =
        (fun x : ℝ ↦ -x) ∘ Function.eval (i, j) := rfl
    change (Measure.pi fun _ : Fin N × Fin K ↦ TauCeti.Probability.rademacherMeasure).map
      (fun ω ↦ -ω (i, j)) = _
    rw [hf, ← Measure.map_map measurable_neg hmp.measurable, hmp.map_eq,
      TauCeti.Probability.rademacherMeasure_map_neg]

private noncomputable def realSignToField {F : Type*} [Field F] (t : ℝ) : F :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  if t = 1 then 1 else if t = -1 then -1 else 0

@[simp]
private theorem realSignToField_one {F : Type*} [Field F] :
    realSignToField (1 : ℝ) = (1 : F) := by
  simp [realSignToField]

@[simp]
private theorem realSignToField_neg_one {F : Type*} [Field F] :
    realSignToField (-1 : ℝ) = (-1 : F) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [realSignToField, hne]

@[simp]
private theorem realSignToField_zero {F : Type*} [Field F] :
    realSignToField (0 : ℝ) = (0 : F) := by
  have h1 : (0 : ℝ) ≠ 1 := by norm_num
  have hm1 : (0 : ℝ) ≠ -1 := by norm_num
  simp [realSignToField, h1, hm1]

private theorem hasLaw_mulVec_ternary_over_field
    {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableNeg F]
    {N K m : ℕ} {H : Ω → Matrix (Fin N) (Fin K) F} {ψ : Measure F}
    {S : Finset F} (hψ : IsSymmetricNonDegenerateDistOn S ψ)
    (hH : IsIIDFiniteAlphabetSpreading P H ψ)
    {x : Fin K → ℝ} (hx : x ∈ ternaryVectorsOfWeight K m) :
    HasLaw (fun ω ↦ (H ω).mulVec fun k ↦ realSignToField (x k))
      (Measure.pi fun _ : Fin N ↦
        (Measure.pi fun _ : Fin m ↦ ψ).map (fun row : Fin m → F ↦ ∑ r : Fin m, row r)) P := by
  classical
  let _ : IsProbabilityMeasure ψ := ⟨hψ.prob_univ⟩
  let _ : IsProbabilityMeasure P := hH.1.isProbabilityMeasure
  have hψ_neg : ψ.map (fun z : F ↦ -z) = ψ := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA]
    have hA_eq :
        ∀ B : Set F, MeasurableSet B → ψ B = ∑ s ∈ S.filter (· ∈ B), ψ {s} := by
      intro B _
      have hcoe : B ∩ (S : Set F) = ((S.filter (· ∈ B) : Finset F) : Set F) := by
        ext z; simp [and_comm]
      rw [MeasureTheory.sum_measure_singleton, ← hcoe]
      apply le_antisymm
      · calc
          ψ B ≤ ψ (B ∩ (S : Set F)) + ψ (B \ (S : Set F)) := measure_le_inter_add_sdiff ψ _ _
          _ = ψ (B ∩ (S : Set F)) := by
            have hnull : ψ (B \ (S : Set F)) = 0 :=
              measure_mono_null (fun _ hx ↦ hx.2) hψ.compl_zero
            rw [hnull, add_zero]
      · exact measure_mono Set.inter_subset_left
    have hS_symm_auto : ∀ z ∈ S, -z ∈ S := by
      intro z hz
      by_contra hnot
      have hle : ψ {-z} ≤ ψ (S : Set F)ᶜ := measure_mono (Set.singleton_subset_iff.mpr hnot)
      rw [hψ.compl_zero, nonpos_iff_eq_zero, hψ.symm_singleton z] at hle
      exact hψ.atom_ne_zero z hz hle
    rw [hA_eq ((fun z : F ↦ -z) ⁻¹' A) (measurable_neg hA), hA_eq A hA]
    let negE : S ≃ S :=
      { toFun := fun a ↦ ⟨-a.1, hS_symm_auto a.1 a.2⟩
        invFun := fun a ↦ ⟨-a.1, hS_symm_auto a.1 a.2⟩
        left_inv := fun a ↦ Subtype.ext (neg_neg a.1)
        right_inv := fun a ↦ Subtype.ext (neg_neg a.1) }
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_attach S, ← Finset.sum_attach S]
    simp_rw [← Finset.univ_eq_attach]
    rw [← Equiv.sum_comp negE]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [negE]
    simp [neg_neg, hψ.symm_singleton a.1]
  rcases mem_ternaryVectorsOfWeight.mp hx with ⟨hx_ter, hx_wt⟩
  let supp : Finset (Fin K) :=
    @Finset.filter (Fin K) (fun k ↦ x k ≠ 0) (Classical.decPred _) Finset.univ
  have hcard : supp.card = m := by simpa [supp, errorWeight_def] using hx_wt
  let e : Fin m ≃ supp := (supp.equivFinOfCardEq hcard).symm
  let φ : Fin N × Fin m → Fin N × Fin K := fun q ↦ (q.1, (e q.2).1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨ℓ₁, r₁⟩ ⟨ℓ₂, r₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.1 (e.injective (Subtype.ext h.2))
  have hind_sub : iIndepFun (fun q : Fin N × Fin m ↦ fun ω ↦ H ω (φ q).1 (φ q).2) P :=
    hH.1.precomp hφ_inj
  let g : Fin N × Fin m → F → F := fun q z ↦ if x (e q.2).1 = 1 then z else -z
  have hg_meas : ∀ q, Measurable (g q) := by
    intro q
    dsimp [g]
    split_ifs
    · exact measurable_id
    · exact measurable_neg
  have hind_Z :
      iIndepFun (fun q : Fin N × Fin m ↦ fun ω ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    hind_sub.comp g hg_meas
  have hZ_law :
      ∀ q : Fin N × Fin m, HasLaw (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) ψ P := by
    intro q
    have hmem : (e q.2).1 ∈ supp := (e q.2).2
    have hne0 : x (e q.2).1 ≠ 0 := by
      let _ : DecidablePred (fun k : Fin K ↦ x k ≠ 0) := Classical.decPred _
      exact (Finset.mem_filter.mp hmem).2
    have hbase := hH.2 (φ q).1 (φ q).2
    rcases hx_ter (e q.2).1 with hsign | hsign | hsign
    · refine ⟨(hg_meas q).comp_aemeasurable hbase.aemeasurable, ?_⟩
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      have hfun :
          (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) =
            (fun z : F ↦ -z) ∘ (fun ω ↦ H ω (φ q).1 (φ q).2) := by
        ext ω
        dsimp [g]
        simp [hsign, hne1]
      rw [hfun,
        ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hbase.aemeasurable,
        hbase.map_eq, hψ_neg]
    · exact False.elim (hne0 hsign)
    · refine ⟨(hg_meas q).comp_aemeasurable hbase.aemeasurable, ?_⟩
      have hfun :
          (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) = fun ω ↦ H ω (φ q).1 (φ q).2 := by
        ext ω
        dsimp [g]
        simp [hsign]
      rw [hfun, hbase.map_eq]
  have hZ_aemeas : ∀ q : Fin N × Fin m, AEMeasurable (fun ω ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    fun q ↦ (hZ_law q).aemeasurable
  have hmap_flat :
      P.map (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) =
        Measure.pi fun _ : Fin N × Fin m ↦ ψ := by
    rw [hind_Z.map_fun_eq_pi_map hZ_aemeas]
    simp_rw [(hZ_law _).map_eq]
  let sumMap : (Fin N → Fin m → F) → (Fin N → F) := fun Y ℓ ↦ ∑ r : Fin m, Y ℓ r
  have hsum_meas : Measurable sumMap :=
    Measurable.of_eval fun ℓ ↦
      Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_pi_apply r).comp (measurable_pi_apply ℓ)
  let curryMap : (Fin N × Fin m → F) → (Fin N → Fin m → F) := fun M ℓ r ↦ M (ℓ, r)
  have hcurry_mp := measurePreserving_curry_pi_generic N m ψ
  have hmulVec_eq :
      (fun ω ↦ (H ω).mulVec fun k ↦ realSignToField (x k)) =
        (sumMap ∘ curryMap) ∘ (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) := by
    ext ω ℓ
    change ∑ k : Fin K, H ω ℓ k * realSignToField (x k) =
      ∑ r : Fin m, g (ℓ, r) (H ω ℓ (e r).1)
    let _ : DecidablePred (fun k : Fin K ↦ x k ≠ 0) := Classical.decPred _
    have hfilter_sum :
        ∑ k : Fin K, H ω ℓ k * realSignToField (x k) =
          ∑ k ∈ supp, H ω ℓ k * realSignToField (x k) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ supp) fun k _ hk ↦ ?_
      have hk0 : x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hk0, realSignToField_zero, mul_zero]
    rw [hfilter_sum, ← Finset.sum_attach supp, ← Finset.univ_eq_attach,
      ← e.sum_comp (fun a : supp ↦ H ω ℓ a.1 * realSignToField (x a.1))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hne0 : x (e r).1 ≠ 0 := (Finset.mem_filter.mp (e r).2).2
    dsimp [g]
    rcases hx_ter (e r).1 with hs | hs | hs
    · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hs, hne1]
    · exact False.elim (hne0 hs)
    · simp [hs]
  have htuple_aemeas :
      AEMeasurable (fun ω (q : Fin N × Fin m) ↦ g q (H ω (φ q).1 (φ q).2)) P :=
    AEMeasurable.of_eval hZ_aemeas
  refine ⟨?_, ?_⟩
  · rw [hmulVec_eq]
    exact (hsum_meas.comp hcurry_mp.measurable).comp_aemeasurable htuple_aemeas
  · rw [hmulVec_eq,
      ← AEMeasurable.map_map_of_aemeasurable (hsum_meas.comp hcurry_mp.measurable).aemeasurable
        htuple_aemeas,
      hmap_flat, ← Measure.map_map hsum_meas hcurry_mp.measurable, hcurry_mp.map_eq]
    have hpi_map := Measure.pi_map_pi
      (μ := fun _ : Fin N ↦ Measure.pi fun _ : Fin m ↦ ψ)
      (f := fun _ (row : Fin m → F) ↦ ∑ r : Fin m, row r)
      (fun _ ↦ (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r).aemeasurable)
    simpa [sumMap] using hpi_map

/-- Theorem 4: Let `S` be a finite symmetric subset of a characteristic-zero
field `F` (such as `ℝ` or `ℂ`) and `ψ` a zero-mean symmetric non-degenerate probability distribution
supported on `S`. If `H_K` is an `N(K) × K` matrix with i.i.d. entries distributed as `ψ` and
`ζ = K / (N(K) log_3 K)` is kept bounded strictly below `rationalRank(S) / 2` as `K, N(K) → ∞`,
then almost surely eventually `H_K` is a detecting matrix for every binary alphabet `{a, b}`
(`a ≠ b`). -/
theorem theorem_4
    {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Field F] [CharZero F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableNeg F]
    {S : Finset F} (hS : IsSymmetricFinset S)
    {ψ : Measure F} (hψ : IsSymmetricNonDegenerateDistOn S ψ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) F}
    (hH : ∀ K : ℕ, IsIIDFiniteAlphabetSpreading P (H K) ψ)
    (hζ : ∃ ζ₀ < (rationalRank S : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, ∀ a b : F, a ≠ b →
      IsDetectingMatrix (H K ω) ({a, b} : Set F) := by
  classical
  let _ : IsProbabilityMeasure ψ := ⟨hψ.prob_univ⟩
  let _ : IsProbabilityMeasure P := (hH 0).1.isProbabilityMeasure
  -- Notice `hζ` implies `0 < rationalRank S` since `loadingFactorLog3 K (N K) > 0` for large `K`
  rcases hζ with ⟨ζ₀, hζ₀_lt, hζ₀_ev⟩
  have hN1 : ∀ᶠ K in atTop, 1 ≤ N K := hN.eventually (eventually_ge_atTop 1)
  obtain ⟨Kw, hKw2, hNw1, hζw⟩ := ((eventually_ge_atTop 2).and (hN1.and hζ₀_ev)).exists
  have hζ₀_pos : 0 < ζ₀ := lt_of_lt_of_le (loadingFactorLog3_pos hKw2 hNw1) hζw
  have hd_pos_real : 0 < (rationalRank S : ℝ) := by linarith
  have hd1 : 1 ≤ rationalRank S := by
    by_contra h0
    have hzero : rationalRank S = 0 := by omega
    rw [hzero, Nat.cast_zero] at hd_pos_real
    exact lt_irrefl 0 hd_pos_real
  -- Obtain a nonzero atom `a₀ ∈ S` from `ψ {0} < 1`
  have hex_nz : ∃ a₀ ∈ S, a₀ ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hsub0 : (S : Set F) ⊆ ({0} : Set F) := fun z hz ↦ Set.mem_singleton_iff.mpr (hall0 z hz)
    have huniv1 : ψ (S : Set F) = 1 := by
      have h := measure_add_measure_compl (s := (S : Set F)) (μ := ψ) S.measurableSet
      rw [hψ.compl_zero, add_zero, hψ.prob_univ] at h
      exact h
    have hle1 : (1 : ℝ≥0∞) ≤ ψ {0} := huniv1 ▸ measure_mono hsub0
    exact not_lt_of_ge hle1 hψ.zero_lt_one
  rcases hex_nz with ⟨a₀, ha₀_mem, ha₀_ne⟩
  let pa₀ : ℝ := (ψ {a₀}).toReal
  have hpa₀_pos : 0 < pa₀ :=
    ENNReal.toReal_pos (hψ.atom_ne_zero a₀ ha₀_mem) (measure_ne_top ψ {a₀})
  have hpa₀_le1 : pa₀ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  -- Alishahi Lemma 3 constant `C > 0`
  obtain ⟨C, hC_pos, halishahi⟩ := alishahi_lemma_3 hS hψ
  -- Uniform strict-contraction bound `ρ₂ < 1` for all weights `m ≥ 1`
  let M₀ : ℕ := Nat.ceil ((2 * C) ^ (2 / (rationalRank S : ℝ))) + 2
  let ρ₂ : ℝ := max (1 / 2) (1 - pa₀ ^ M₀)
  have hρ₂0 : 0 ≤ ρ₂ := le_trans (by norm_num) (le_max_left _ _)
  have hρ₂1 : ρ₂ < 1 := max_lt (by norm_num) (by linarith [pow_pos hpa₀_pos M₀])
  let rowZeroProb : ℕ → ℝ := fun m ↦
    (((Measure.pi fun _ : Fin m ↦ ψ).map
      (fun row : Fin m → F ↦ ∑ r : Fin m, row r)) {0}).toReal
  have hrow_le_rho : ∀ m : ℕ, 1 ≤ m → rowZeroProb m ≤ ρ₂ := by
    intro m hm1
    by_cases hm_big : M₀ ≤ m
    · refine (halishahi m hm1).trans (le_trans ?_ (le_max_left _ _))
      have hm_gt : (2 * C) ^ (2 / (rationalRank S : ℝ)) ≤ (m : ℝ) := by
        have hc : (Nat.ceil ((2 * C) ^ (2 / (rationalRank S : ℝ))) : ℝ) ≤ m := by
          exact_mod_cast (by omega : Nat.ceil ((2 * C) ^ (2 / (rationalRank S : ℝ))) ≤ m)
        exact (Nat.le_ceil _).trans hc
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hrp := Real.rpow_le_rpow (by positivity) hm_gt
        (by positivity : 0 ≤ (rationalRank S : ℝ) / 2)
      rw [← Real.rpow_mul (by positivity),
        div_mul_div_cancel₀ (by positivity : (rationalRank S : ℝ) ≠ 0),
        div_self two_ne_zero, Real.rpow_one] at hrp
      have hinv := one_div_le_one_div_of_le (by positivity) hrp
      have hrpow_neg :
          (m : ℝ) ^ (-(rationalRank S : ℝ) / 2) = 1 / (m : ℝ) ^ ((rationalRank S : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hm_pos.le, one_div]
      rw [hrpow_neg]
      have hmul := mul_le_mul_of_nonneg_left hinv hC_pos.le
      have hc2 : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC_pos.ne']
      linarith
    · -- For `1 ≤ m < M₀`, the constant word `(a₀, ..., a₀)` has nonzero sum `m • a₀ ≠ 0`
      refine le_trans ?_ (le_max_right _ _)
      let constA : Fin m → F := fun _ ↦ a₀
      have hsum_ne : (∑ _r : Fin m, a₀) ≠ 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha₀_ne
      let sumFn : (Fin m → F) → F := fun row ↦ ∑ r : Fin m, row r
      have hsum_meas : Measurable sumFn :=
        Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r
      have hdisj : Disjoint (sumFn ⁻¹' ({0} : Set F)) ({constA} : Set (Fin m → F)) :=
        Set.disjoint_singleton_right.mpr hsum_ne
      let Pm : Measure (Fin m → F) := Measure.pi fun _ : Fin m ↦ ψ
      have hle_one :
          Pm (sumFn ⁻¹' {0}) + Pm {constA} ≤ 1 := by
        rw [← measure_union hdisj (measurableSet_singleton constA)]
        exact prob_le_one
      have hsing_a : Pm {constA} = ENNReal.ofReal (pa₀ ^ m) := by
        rw [Measure.pi_singleton (fun _ : Fin m ↦ ψ) constA]
        simp only [constA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow hpa₀_pos.le]
        congr 1
        exact (ENNReal.ofReal_toReal (measure_ne_top ψ {a₀})).symm
      have hmap0 : (Pm.map sumFn) {0} = Pm (sumFn ⁻¹' {0}) :=
        Measure.map_apply hsum_meas (measurableSet_singleton 0)
      have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle_one
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hsing_a, ENNReal.toReal_ofReal (pow_nonneg hpa₀_pos.le m), ENNReal.toReal_one,
        ← hmap0] at htr
      have hpow_mono : pa₀ ^ M₀ ≤ pa₀ ^ m :=
        pow_le_pow_of_le_one hpa₀_pos.le hpa₀_le1 (by omega)
      dsimp [rowZeroProb, Pm, sumFn] at htr ⊢
      linarith
  -- Weight-1 single-entry zero probability `ρ₁ = (ψ {0}).toReal < 1`
  let ρ₁ : ℝ := (ψ {0}).toReal
  have hρ₁0 : 0 ≤ ρ₁ := ENNReal.toReal_nonneg
  have hρ₁1 : ρ₁ < 1 :=
    (ENNReal.toReal_lt_toReal (measure_ne_top ψ {0}) ENNReal.one_ne_top).mpr
      (by simpa using hψ.zero_lt_one)
  have hrow1_eq : rowZeroProb 1 = ρ₁ := by
    dsimp [rowZeroProb, ρ₁]
    congr 1
    have hsum1 :
        (fun row : Fin 1 → F ↦ ∑ r : Fin 1, row r) = Function.eval (0 : Fin 1) := by
      ext row
      simp
    rw [hsum1, (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ ψ) 0).map_eq]
  -- Bad event at size `K`: nonzero ternary vector in the kernel of `H K ω`
  let badEvent : ∀ K : ℕ, Set Ω := fun K ↦
    ⋃ x ∈ nonzeroTernaryErrorVectors K,
      {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}
  let U : ℕ → ℝ := fun K ↦ (P (badEvent K)).toReal
  have hU0 : ∀ K, 0 ≤ U K := fun _ ↦ ENNReal.toReal_nonneg
  have hU_ev :
      ∀ᶠ K in atTop,
        U K ≤ 2 * (K : ℝ) * ρ₁ ^ (N K) +
          ∑ m ∈ Finset.Icc 2 K,
            (K.choose m : ℝ) * (2 : ℝ) ^ m * 1 *
              min (ρ₂ ^ (N K))
                ((C * (m : ℝ) ^ (-((rationalRank S : ℝ) / 2))) ^ (N K)) := by
    filter_upwards [eventually_ge_atTop 1, hN1] with K hK1 _
    simp only [mul_one]
    have hub_enn :
        P (badEvent K) ≤
          ∑ x ∈ nonzeroTernaryErrorVectors K,
            P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0} :=
      measure_biUnion_finset_le _ _
    have hub_real :
        U K ≤ ∑ x ∈ nonzeroTernaryErrorVectors K,
          (P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal := by
      calc
        U K ≤ (∑ x ∈ nonzeroTernaryErrorVectors K,
            P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hub_enn
        _ = ∑ x ∈ nonzeroTernaryErrorVectors K,
            (P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    -- Exact `N`-th power formula `(rowZeroProb m) ^ (N K)` for `x ∈ ternaryVectorsOfWeight K m`
    have hprob_vec_zero :
        ∀ (m : ℕ), ∀ x ∈ ternaryVectorsOfWeight K m,
          (P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal =
            (rowZeroProb m) ^ (N K) := by
      intro m x hx
      have hlaw := hasLaw_mulVec_ternary_over_field hψ (hH K) hx
      have hset :
          {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0} =
            (fun ω ↦ (H K ω).mulVec (fun k ↦ realSignToField (x k))) ⁻¹'
              ({0} : Set (Fin (N K) → F)) :=
        rfl
      rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq, Measure.pi_singleton]
      simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      rfl
    rw [nonzeroTernaryErrorVectors_eq_biUnion_Icc K, Finset.sum_biUnion] at hub_real
    · have hins : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)] at hub_real
      have hm1_eq :
          (∑ x ∈ ternaryVectorsOfWeight K 1,
            (P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal) =
            2 * (K : ℝ) * ρ₁ ^ (N K) := by
        rw [Finset.sum_congr rfl (hprob_vec_zero 1), Finset.sum_const,
          card_ternaryVectorsOfWeight, Nat.choose_one_right, pow_one, hrow1_eq, nsmul_eq_mul]
        push_cast
        ring
      have hm2_le :
          ∀ m ∈ Finset.Icc 2 K,
            (∑ x ∈ ternaryVectorsOfWeight K m,
              (P {ω | (H K ω).mulVec (fun k ↦ realSignToField (x k)) = 0}).toReal) ≤
              (K.choose m : ℝ) * (2 : ℝ) ^ m *
                min (ρ₂ ^ (N K))
                  ((C * (m : ℝ) ^ (-((rationalRank S : ℝ) / 2))) ^ (N K)) := by
        intro m hm
        have hm1 : 1 ≤ m := le_trans (by omega : 1 ≤ 2) (Finset.mem_Icc.mp hm).1
        rw [Finset.sum_congr rfl (hprob_vec_zero m), Finset.sum_const,
          card_ternaryVectorsOfWeight, nsmul_eq_mul]
        push_cast
        refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
        · exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hrow_le_rho m hm1) (N K)
        · have hal := halishahi m hm1
          rw [neg_div] at hal
          exact pow_le_pow_left₀ ENNReal.toReal_nonneg hal (N K)
      linarith [Finset.sum_le_sum hm2_le]
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rw [← (mem_ternaryVectorsOfWeight.mp hx₁).2, (mem_ternaryVectorsOfWeight.mp hx₂).2]
  have hsum_real := summable_two_range_union_bound (α := (rationalRank S : ℝ))
    hN ⟨ζ₀, hζ₀_lt, hζ₀_ev⟩ hU0 zero_le_two hρ₁0 hρ₁1 zero_le_one hρ₂0 hρ₂1 hC_pos hU_ev
  have htsum_ne : (∑' K : ℕ, P (badEvent K)) ≠ ⊤ := by
    have heq : (fun K : ℕ ↦ P (badEvent K)) = fun K : ℕ ↦ ENNReal.ofReal (U K) := by
      ext K
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hU0 hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  filter_upwards [hω] with K hnot_bad a b hab
  rw [isDetectingMatrix_pair_iff_ternary (H K ω) hab]
  intro xF hxF hmul0
  by_contra hne0
  let xR : Fin K → ℝ := fun k ↦ if xF k = 1 then 1 else if xF k = -1 then -1 else 0
  have hxR_cast : (fun k : Fin K ↦ realSignToField (xR k)) = xF := by
    ext k
    dsimp [xR]
    rcases hxF k with h | h | h
    · have hne1 : (-1 : F) ≠ 1 := by norm_num
      simp [h, hne1]
    · have hne1 : (0 : F) ≠ 1 := zero_ne_one
      have hnem1 : (0 : F) ≠ -1 := by norm_num
      simp [h, hne1, hnem1]
    · simp [h]
  have hxR_mem : xR ∈ nonzeroTernaryErrorVectors K := by
    rw [mem_nonzeroTernaryErrorVectors]
    refine ⟨fun k ↦ by dsimp [xR]; split_ifs <;> simp, ?_⟩
    intro hxR0
    apply hne0
    rw [← hxR_cast, hxR0]
    ext k
    simp
  apply hnot_bad
  simp only [badEvent, Set.mem_iUnion]
  exact ⟨xR, hxR_mem, by rwa [hxR_cast]⟩

/-- Scaled form of Theorem 4 allowing deterministic nonzero normalization `s K • H K ω` (such as
`1 / √(N K)` or `1 / √(2 N K)`). -/
theorem theorem_4_scaled
    {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Field F] [CharZero F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableNeg F]
    {S : Finset F} (hS : IsSymmetricFinset S)
    {ψ : Measure F} (hψ : IsSymmetricNonDegenerateDistOn S ψ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {H : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) F}
    (hH : ∀ K : ℕ, IsIIDFiniteAlphabetSpreading P (H K) ψ)
    {s : ℕ → F} (hs : ∀ᶠ K in atTop, s K ≠ 0)
    (hζ : ∃ ζ₀ < (rationalRank S : ℝ) / 2, ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, ∀ a b : F, a ≠ b →
      IsDetectingMatrix (s K • H K ω) ({a, b} : Set F) := by
  filter_upwards [theorem_4 hS hψ hN hH hζ] with ω hω
  filter_upwards [hω, hs] with K hdet hsK a b hab
  exact (isDetectingMatrix_smul_iff (H K ω) _ hsK).mpr (hdet a b hab)

/-! ### Complex QPSK alphabet `{± 1 ± I}` (`rationalRank = 2`, threshold `ζ < 1`) -/

/-- Unnormalized complex QPSK alphabet `{1 + I, 1 - I, -1 + I, -1 - I} ⊂ ℂ` (Section III,
paragraph following the proof of Theorem 4). -/
noncomputable def qpskAlphabet : Finset ℂ :=
  {1 + Complex.I, 1 - Complex.I, -1 + Complex.I, -1 - Complex.I}

theorem card_qpskAlphabet : qpskAlphabet.card = 4 := by
  have h12 : (1 + Complex.I : ℂ) ≠ 1 - Complex.I := by
    intro h; have hi := congr_arg Complex.im h; simp at hi; linarith
  have h13 : (1 + Complex.I : ℂ) ≠ -1 + Complex.I := by
    intro h; have hr := congr_arg Complex.re h; simp at hr; linarith
  have h14 : (1 + Complex.I : ℂ) ≠ -1 - Complex.I := by
    intro h; have hr := congr_arg Complex.re h; simp at hr; linarith
  have h23 : (1 - Complex.I : ℂ) ≠ -1 + Complex.I := by
    intro h; have hr := congr_arg Complex.re h; simp at hr; linarith
  have h24 : (1 - Complex.I : ℂ) ≠ -1 - Complex.I := by
    intro h; have hr := congr_arg Complex.re h; simp at hr; linarith
  have h34 : (-1 + Complex.I : ℂ) ≠ -1 - Complex.I := by
    intro h; have hi := congr_arg Complex.im h; simp at hi; linarith
  unfold qpskAlphabet
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

theorem isSymmetricFinset_qpskAlphabet : IsSymmetricFinset qpskAlphabet := by
  intro z hz
  simp only [qpskAlphabet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · right; right; right; ring
  · right; right; left; ring
  · right; left; ring
  · left; ring

/-- The QPSK alphabet `{± 1 ± I}` has rational rank `2` over `ℚ`, yielding the detecting-matrix
threshold `ζ < rationalRank(qpskAlphabet) / 2 = 1` noted after Theorem 4. -/
theorem rationalRank_qpskAlphabet : rationalRank qpskAlphabet = 2 := by
  apply le_antisymm
  · -- Span over `ℚ` is contained in `Submodule.span ℚ (B2 : Set ℂ)` for `B2 = {1, I}`
    let B2 : Finset ℂ := {(1 : ℂ), Complex.I}
    have hsub :
        Submodule.span ℚ (qpskAlphabet : Set ℂ) ≤
          Submodule.span ℚ (B2 : Set ℂ) := by
      rw [Submodule.span_le]
      intro z hz
      simp only [Finset.mem_coe, qpskAlphabet, Finset.mem_insert, Finset.mem_singleton] at hz
      have h1 : (1 : ℂ) ∈ Submodule.span ℚ (B2 : Set ℂ) :=
        Submodule.subset_span (by simp [B2])
      have hI : Complex.I ∈ Submodule.span ℚ (B2 : Set ℂ) :=
        Submodule.subset_span (by simp [B2])
      rcases hz with rfl | rfl | rfl | rfl
      · exact add_mem h1 hI
      · exact sub_mem h1 hI
      · exact add_mem (neg_mem h1) hI
      · exact sub_mem (neg_mem h1) hI
    calc
      rationalRank qpskAlphabet ≤
          Module.finrank ℚ (Submodule.span ℚ (B2 : Set ℂ)) :=
        Submodule.finrank_mono hsub
      _ ≤ B2.card := by simpa using finrank_span_le_card (R := ℚ) (s := (B2 : Set ℂ))
      _ ≤ 2 := Finset.card_insert_le _ _
  · -- `{1 + I, 1 - I}` is `ℚ`-linearly independent inside `qpskAlphabet`
    let v : Fin 2 → ℂ := ![1 + Complex.I, 1 - Complex.I]
    have hv_ind : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hcast : ∀ q : ℚ, (q : ℚ) • (1 : ℂ) = ((q : ℝ) : ℂ) ∧
          (q : ℚ) • Complex.I = ((q : ℝ) : ℂ) * Complex.I := by
        intro q
        simp [Rat.smul_def]
      have hre : (g 0 : ℝ) + (g 1 : ℝ) = 0 := by
        have hr := congr_arg Complex.re hg
        simp [Rat.smul_def] at hr
        linarith
      have him : (g 0 : ℝ) - (g 1 : ℝ) = 0 := by
        have hi := congr_arg Complex.im hg
        simp [Rat.smul_def] at hi
        linarith
      have hg0 : (g 0 : ℝ) = 0 := by linarith
      have hg1 : (g 1 : ℝ) = 0 := by linarith
      intro i
      fin_cases i
      · exact Rat.cast_injective (α := ℝ) (by simpa using hg0)
      · exact Rat.cast_injective (α := ℝ) (by simpa using hg1)
    have hrange_sub : Set.range v ⊆ (qpskAlphabet : Set ℂ) := by
      rintro z ⟨i, rfl⟩
      fin_cases i <;> simp [v, qpskAlphabet]
    have hcard_span : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 2 := by
      rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
    rw [← hcard_span, rationalRank_def]
    exact Submodule.finrank_mono (Submodule.span_mono hrange_sub)

/-- QPSK corollary (Section III, paragraph after Theorem 4): for normalized i.i.d. QPSK spreading
with entries uniform on `{± 1 / √(2 N(K)) ± I / √(2 N(K))}`, `H_K` is almost surely eventually a
detecting matrix for every binary alphabet `{a, b} ⊂ ℂ` whenever `ζ = K / (N(K) log_3 K)` stays
bounded strictly below `1`. -/
theorem ae_eventually_isDetectingMatrix_qpsk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : Measure ℂ} (hψ : IsSymmetricNonDegenerateDistOn qpskAlphabet ψ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {G : ∀ K : ℕ, Ω → Matrix (Fin (N K)) (Fin K) ℂ}
    (hG : ∀ K : ℕ, IsIIDFiniteAlphabetSpreading P (G K) ψ)
    (hζ : ∃ ζ₀ < (1 : ℝ), ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ K in atTop, ∀ a b : ℂ, a ≠ b →
      IsDetectingMatrix (((1 / (Real.sqrt (2 * (N K : ℝ)) : ℂ)) • G K ω)) ({a, b} : Set ℂ) := by
  have hζ' :
      ∃ ζ₀ < (rationalRank qpskAlphabet : ℝ) / 2,
        ∀ᶠ K in atTop, loadingFactorLog3 K (N K) ≤ ζ₀ := by
    rcases hζ with ⟨ζ₀, hlt, hev⟩
    refine ⟨ζ₀, ?_, hev⟩
    rw [rationalRank_qpskAlphabet]
    norm_num
    exact hlt
  have hs : ∀ᶠ K in atTop, (1 / (Real.sqrt (2 * (N K : ℝ)) : ℂ)) ≠ 0 := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with K hNK1
    have hpos : 0 < Real.sqrt (2 * (N K : ℝ)) := by
      apply Real.sqrt_pos.mpr
      have hNpos : (0 : ℝ) < N K := by exact_mod_cast hNK1
      positivity
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  exact theorem_4_scaled isSymmetricFinset_qpskAlphabet hψ hN hG hs hζ'

end Papers.arxiv_1410_8366
