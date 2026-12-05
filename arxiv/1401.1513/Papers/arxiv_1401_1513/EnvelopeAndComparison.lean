module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim G. Seddik, "On the Stability of
   Random Multiple Access with Feedback Exploitation and Queue Priority", arXiv:1401.1513 (v1),
   https://arxiv.org/abs/1401.1513. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_1513.SystemModel
public import Papers.arxiv_1401_1513.StabilityRegionNecessity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn

/-!
# Stability Region Envelope and Scheme Comparison (Theorem 3.4 & Section III-C)

This module formalizes Theorem 3.4 and the stability-region comparisons of
Section III-C (Eqs. (15)–(16), Fig. 6) of Seddik (2014), `arXiv:1401.1513v1`.

## Main declarations

* `Papers.«arxiv-1401.1513».overallBoundary_zero`, `overallBoundary_one_third`,
  `overallBoundary_one`, `overallBoundary_pos`, `overallBoundary_lt_one`,
  `overallBoundary_strictAntiOn`, `overallBoundary_strictAntiOn_Ioo`,
  `overallBoundary_continuous`: analytical properties of the closed-form stability envelope
  $\lambda_2^*(\lambda_1)$.
* `Papers.«arxiv-1401.1513».dom1StableParams_imp_lt_overallBoundary`,
  `mem_priorityStabilityRegion_of_lt_overallBoundary`,
  `overallStabilityRegion_eq_setOf_lt_overallBoundary`,
  `mem_overallStabilityRegion_iff_lt_overallBoundary`: Dominant System 1 envelope and exact set
  characterization $\mathcal{R} = \{(\lambda_1, \lambda_2) \in (0, 1)^2 \mid \lambda_2 <
  \lambda_2^*(\lambda_1)\}$.
* `Papers.«arxiv-1401.1513».dom2StableParams_imp_lt_overallBoundary`,
  `exists_dom2StableParams_of_lt_overallBoundary`,
  `dom2StabilityUnion_eq_setOf_lt_overallBoundary`: Dominant System 2 envelope achievability and
  exact equality (`paper.tex:309`).
* `Papers.«arxiv-1401.1513».theorem1_overallStabilityRegion`: full Markov-chain Theorem 3.4,
  establishing irreducibility, aperiodicity, and ambient positive recurrence of
  `origKernel` on `origCommunicatingClass` for $\lambda_2 < \lambda_2^*(\lambda_1)$ and
  transience of `origKernel` at `initTwoQueueState` for all $(p_1, p_2) \in [0, 1]^2$ whenever
  $\lambda_2 > \lambda_2^*(\lambda_1)$.
* `Papers.«arxiv-1401.1513».conventionalRARegion_nonempty`,
  `conventionalRARegion_subset_overallStabilityRegion`,
  `conventionalRARegion_ssubset_overallStabilityRegion`,
  `overallStabilityRegion_subset_tdmaStabilityRegion`,
  `overallStabilityRegion_ssubset_tdmaStabilityRegion`: Section III-C strict inclusions
  $\mathcal{R}_{\mathrm{RA}} \subset \mathcal{R} \subset \mathcal{R}_{\mathrm{TD}}$ with explicit
  separation witnesses $(1/4, 3/8)$ and $(1/4, 2/3)$.
* `Papers.«arxiv-1401.1513».exists_nontrivial_theorem1_achievable`,
  `exists_nontrivial_theorem1_converse`: unconditional non-degenerate Markov-chain witnesses for
  Theorem 3.4 achievability and converse.

## Source correspondence

In `paper.tex` (`arXiv:1401.1513v1`):
* Theorem 3.4 (Eqs. (10)–(14), `paper.tex:260-310`):
  `overallStabilityRegion_eq_setOf_lt_overallBoundary`,
  `exists_dom2StableParams_of_lt_overallBoundary`,
  `dom2StabilityUnion_eq_setOf_lt_overallBoundary`, and `theorem1_overallStabilityRegion`.
* Section III-C (Eqs. (15)–(16), Fig. 6, `paper.tex:324-340`):
  `sq_one_sub_sqrt_lt_overallBoundary`, `overallBoundary_lt_one_sub`,
  `conventionalRARegion_ssubset_overallStabilityRegion`, and
  `overallStabilityRegion_ssubset_tdmaStabilityRegion`.
-/

@[expose] public section

namespace Papers.arxiv_1401_1513

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped unitInterval

/-! ### 1. Properties of the closed-form stability boundary `overallBoundary` -/

/-- Endpoint value $\lambda_2^*(0) = 1$. -/
@[simp]
theorem overallBoundary_zero : overallBoundary 0 = 1 := by
  rw [overallBoundary_of_le (by norm_num)]
  norm_num

/-- Transition-point value $\lambda_2^*(1/3) = 1/3$. -/
theorem overallBoundary_one_third : overallBoundary (1 / 3) = 1 / 3 := by
  rw [overallBoundary_of_le le_rfl]
  norm_num

/-- Endpoint value $\lambda_2^*(1) = 0$. -/
@[simp]
theorem overallBoundary_one : overallBoundary 1 = 0 := by
  rw [overallBoundary_of_gt (by norm_num)]
  norm_num

/-- Positivity of `overallBoundary` on `(0, 1)`. -/
theorem overallBoundary_pos {lam1 : ℝ} (hl1 : lam1 ∈ Set.Ioo 0 1) :
    0 < overallBoundary lam1 := by
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]; linarith
  · rw [overallBoundary_of_gt hgt]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hl1.2)) (by linarith [hl1.1])

/-- Upper bound `overallBoundary lam1 < 1` on `(0, 1)`. -/
theorem overallBoundary_lt_one {lam1 : ℝ} (hl1 : lam1 ∈ Set.Ioo 0 1) :
    overallBoundary lam1 < 1 := by
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]; linarith [hl1.1]
  · rw [overallBoundary_of_gt hgt, div_lt_one (by linarith [hl1.1])]
    nlinarith [hl1.2]

/-- `overallBoundary` is strictly decreasing on `[0, 1]`. -/
theorem overallBoundary_strictAntiOn : StrictAntiOn overallBoundary (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 3) with hy_le | hy_gt
  · rw [overallBoundary_of_le (hxy.le.trans hy_le), overallBoundary_of_le hy_le]
    linarith
  · rcases le_or_gt x (1 / 3) with hx_le | hx_gt
    · have h1 : overallBoundary (1 / 3) ≤ overallBoundary x := by
        rw [overallBoundary_one_third, overallBoundary_of_le hx_le]
        linarith
      have h2 : overallBoundary y < overallBoundary (1 / 3) := by
        rw [overallBoundary_of_gt hy_gt, overallBoundary_one_third,
          div_lt_div_iff₀ (by linarith [hy.1]) (by norm_num)]
        nlinarith [hy.2]
      exact h2.trans_le h1
    · rw [overallBoundary_of_gt hx_gt, overallBoundary_of_gt hy_gt,
        div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
      have hprod : x * y < 1 := by nlinarith [hx.2, hy.2]
      have hdiff : (1 - y) ^ 2 * (4 * x) - (1 - x) ^ 2 * (4 * y) =
          4 * (x - y) * (1 - x * y) := by ring
      nlinarith

/-- `overallBoundary` is strictly decreasing on `(0, 1)`. -/
theorem overallBoundary_strictAntiOn_Ioo : StrictAntiOn overallBoundary (Set.Ioo 0 1) :=
  overallBoundary_strictAntiOn.mono Set.Ioo_subset_Icc_self

/-- `overallBoundary` is continuous on `ℝ`. -/
theorem overallBoundary_continuous : Continuous overallBoundary := by
  have hcont_left : ContinuousOn (fun x : ℝ ↦ 1 - 2 * x) (Set.Iic (1 / 3)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hcont_right : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ 2 / (4 * x)) (Set.Ici (1 / 3)) := by
    refine ContinuousOn.div ((continuous_const.sub continuous_id).pow 2).continuousOn
      (continuous_const.mul continuous_id).continuousOn fun x hx ↦ ?_
    have hx' : 1 / 3 ≤ x := hx
    linarith
  have hglued : Continuous fun x : ℝ ↦
      if x ≤ 1 / 3 then 1 - 2 * x else (1 - x) ^ 2 / (4 * x) :=
    continuous_if_le continuous_id continuous_const hcont_left hcont_right (by norm_num)
  have heq : overallBoundary = fun x : ℝ ↦
      if x ≤ 1 / 3 then 1 - 2 * x else (1 - x) ^ 2 / (4 * x) :=
    funext overallBoundary_def
  rwa [heq]

/-! ### 2. Theorem 3.4: Envelope characterization of `overallStabilityRegion` -/

/-- Any `(lam1, lam2) ∈ (0, 1)^2` satisfying the Dominant System 1 stability inequalities for some
`(p1, p2) ∈ [0, 1]^2` lies strictly below `overallBoundary lam1`. -/
theorem dom1StableParams_imp_lt_overallBoundary {p1 p2 lam1 lam2 : ℝ}
    (hp2 : p2 ∈ Set.Icc 0 1) (hdom1 : dom1StableParams p1 p2 lam1 lam2) :
    lam2 < overallBoundary lam1 := by
  refine lt_of_lt_of_le hdom1.2 ?_
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]
    have hid : (1 - 2 * lam1) - p2 * (1 - lam1 - lam1 * p2) =
        (1 - p2) * (1 - lam1 * (2 + p2)) := by ring
    have h1 : 0 ≤ 1 - p2 := sub_nonneg.mpr hp2.2
    have h2 : 0 ≤ 1 - lam1 * (2 + p2) := by nlinarith [hp2.1, hp2.2]
    linarith [mul_nonneg h1 h2]
  · rw [overallBoundary_of_gt hgt]
    have hpos : 0 < 4 * lam1 := by linarith
    have hsq : 0 ≤ (1 - lam1 - 2 * lam1 * p2) ^ 2 := sq_nonneg _
    have hnum : p2 * (1 - lam1 - lam1 * p2) * (4 * lam1) ≤ (1 - lam1) ^ 2 := by
      have hid : (1 - lam1) ^ 2 - p2 * (1 - lam1 - lam1 * p2) * (4 * lam1) =
          (1 - lam1 - 2 * lam1 * p2) ^ 2 := by ring
      linarith
    exact (le_div_iff₀ hpos).mpr hnum

/-- Any `(lam1, lam2) ∈ (0, 1)^2` satisfying the Dominant System 2 stability inequalities for some
`(p1, p2) ∈ [0, 1]^2` lies strictly below `overallBoundary lam1`. -/
theorem dom2StableParams_imp_lt_overallBoundary {p1 p2 lam1 lam2 : ℝ}
    (hp1 : p1 ∈ Set.Icc 0 1) (hp2 : p2 ∈ Set.Icc 0 1)
    (hl1 : lam1 ∈ Set.Ioo 0 1) (hl2 : lam2 ∈ Set.Ioo 0 1)
    (hdom2 : dom2StableParams p1 p2 lam1 lam2) :
    lam2 < overallBoundary lam1 := by
  obtain ⟨h2_bound, h1_bound⟩ := hdom2
  have hp1_ne_zero : p1 ≠ 0 := by
    intro h0
    rw [h0] at h1_bound
    norm_num at h1_bound
    linarith [hl1.1]
  have hp1_ne_one : p1 ≠ 1 := by
    intro h1
    rw [h1] at h2_bound
    norm_num at h2_bound
    linarith [hl2.1]
  have hp1_pos : 0 < p1 := lt_of_le_of_ne hp1.1 (Ne.symm hp1_ne_zero)
  have hp1_lt_one : p1 < 1 := lt_of_le_of_ne hp1.2 hp1_ne_one
  have h1mp1 : 0 < 1 - p1 := sub_pos.mpr hp1_lt_one
  have h1pp1 : 0 < 1 + p1 := by linarith
  have h1pp1p2 : 0 < 1 + p1 * p2 := by nlinarith [hp2.1]
  have hp1sq : 0 < p1 ^ 2 := sq_pos_of_pos hp1_pos
  have hlam2_le_one : lam2 < (1 - p1) / (1 + p1) := by
    refine lt_of_lt_of_le h2_bound ?_
    rw [div_le_div_iff₀ h1pp1p2 h1pp1]
    have hid : (1 - p1) * (1 + p1 * p2) - p2 * (1 - p1) * (1 + p1) =
        (1 - p1) * (1 - p2) := by ring
    nlinarith [hp2.2]
  have hlam2_le_quad : lam2 < (1 - p1) * (p1 - lam1) / p1 ^ 2 := by
    rw [lt_div_iff₀ h1mp1] at h1_bound
    rw [lt_div_iff₀ hp1sq]
    linarith [show p1 * (1 - p1 - lam2 * p1) = (1 - p1) * p1 - lam2 * p1 ^ 2 by ring,
      show lam1 * (1 - p1) = (1 - p1) * lam1 by ring,
      show (1 - p1) * (p1 - lam1) = (1 - p1) * p1 - (1 - p1) * lam1 by ring]
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]
    rcases le_or_gt (lam1 * (1 + p1)) p1 with hbranch | hbranch
    · refine lt_of_lt_of_le hlam2_le_one ?_
      rw [div_le_iff₀ h1pp1]
      linarith
    · refine lt_of_lt_of_le hlam2_le_quad ?_
      rw [div_le_iff₀ hp1sq]
      have h2p1 : 2 * p1 < 1 := by nlinarith
      have hid : (1 - 2 * lam1) * p1 ^ 2 - (1 - p1) * (p1 - lam1) =
          (1 - 2 * p1) * (lam1 * (1 + p1) - p1) := by ring
      nlinarith
  · rw [overallBoundary_of_gt hgt]
    refine lt_of_lt_of_le hlam2_le_quad ?_
    rw [div_le_div_iff₀ hp1sq (by linarith [hl1.1])]
    have hid : (1 - lam1) ^ 2 * p1 ^ 2 - 4 * lam1 * ((1 - p1) * (p1 - lam1)) =
        ((1 + lam1) * p1 - 2 * lam1) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 + lam1) * p1 - 2 * lam1)]

/-- Dominant System 2 envelope achievability (`paper.tex:309`): every `(lam1, lam2) ∈ (0, 1)^2`
with `lam2 < overallBoundary lam1` satisfies `dom2StableParams p1 p2 lam1 lam2` for `p2 = 1` and
`p1 = if lam1 ≤ 1 / 3 then lam1 / (1 - lam1) else 2 * lam1 / (1 + lam1)`. -/
theorem exists_dom2StableParams_of_lt_overallBoundary {lam1 lam2 : ℝ}
    (hl1 : lam1 ∈ Set.Ioo 0 1) (_hl2 : lam2 ∈ Set.Ioo 0 1)
    (hlt : lam2 < overallBoundary lam1) :
    ∃ p1 p2 : ℝ, p1 ∈ Set.Ioo 0 1 ∧ p2 ∈ Set.Icc 0 1 ∧ dom2StableParams p1 p2 lam1 lam2 := by
  refine ⟨if lam1 ≤ 1 / 3 then lam1 / (1 - lam1) else 2 * lam1 / (1 + lam1), 1, ?_,
    ⟨zero_le_one, le_rfl⟩, ?_⟩
  · split_ifs with hle
    · have h1ml : 0 < 1 - lam1 := sub_pos.mpr hl1.2
      exact ⟨div_pos hl1.1 h1ml, (div_lt_one h1ml).mpr (by linarith)⟩
    · have h1pl : 0 < 1 + lam1 := by linarith [hl1.1]
      exact ⟨div_pos (by linarith [hl1.1]) h1pl, (div_lt_one h1pl).mpr (by linarith [hl1.2])⟩
  · split_ifs with hle
    · rw [overallBoundary_of_le hle] at hlt
      have h1ml_pos : 0 < 1 - lam1 := sub_pos.mpr hl1.2
      have h2l_pos : 0 < 1 - 2 * lam1 := by linarith
      have hp1_sub : 1 - lam1 / (1 - lam1) = (1 - 2 * lam1) / (1 - lam1) := by
        field_simp [h1ml_pos.ne']
        ring
      have hp1_add : 1 + (lam1 / (1 - lam1)) * 1 = 1 / (1 - lam1) := by
        field_simp [h1ml_pos.ne']
        ring
      rw [dom2StableParams_iff]
      refine ⟨?_, ?_⟩
      · rw [hp1_sub, hp1_add]
        have heq : (1 : ℝ) * ((1 - 2 * lam1) / (1 - lam1)) / (1 / (1 - lam1)) =
            1 - 2 * lam1 := by
          field_simp [h1ml_pos.ne']
        rwa [heq]
      · have hdiff : (lam1 / (1 - lam1)) * (1 - lam1 / (1 - lam1) - lam2 * (lam1 / (1 - lam1))) /
            (1 - lam1 / (1 - lam1)) - lam1 =
            lam1 ^ 2 * (1 - 2 * lam1 - lam2) / ((1 - 2 * lam1) * (1 - lam1)) := by
          rw [hp1_sub]
          field_simp [h1ml_pos.ne', h2l_pos.ne', show 1 - lam1 * 2 ≠ 0 by linarith]
          ring
        have hpos : 0 < lam1 ^ 2 * (1 - 2 * lam1 - lam2) / ((1 - 2 * lam1) * (1 - lam1)) :=
          div_pos (mul_pos (sq_pos_of_pos hl1.1) (by linarith)) (mul_pos h2l_pos h1ml_pos)
        linarith
    · push Not at hle
      rw [overallBoundary_of_gt hle] at hlt
      have h1pl : 0 < 1 + lam1 := by linarith [hl1.1]
      have h1ml : 0 < 1 - lam1 := sub_pos.mpr hl1.2
      have h3l : 0 < 1 + 3 * lam1 := by linarith [hl1.1]
      have hp1_sub : 1 - 2 * lam1 / (1 + lam1) = (1 - lam1) / (1 + lam1) := by
        field_simp [h1pl.ne']
        ring
      have hp1_add : 1 + (2 * lam1 / (1 + lam1)) * 1 = (1 + 3 * lam1) / (1 + lam1) := by
        field_simp [h1pl.ne']
        ring
      rw [dom2StableParams_iff]
      refine ⟨?_, ?_⟩
      · have hdiff : (1 : ℝ) * (1 - 2 * lam1 / (1 + lam1)) /
            (1 + (2 * lam1 / (1 + lam1)) * 1) - (1 - lam1) ^ 2 / (4 * lam1) =
            (1 - lam1) * (3 * lam1 - 1) * (1 + lam1) / (4 * lam1 * (1 + 3 * lam1)) := by
          rw [hp1_sub, hp1_add]
          field_simp [h1pl.ne', hl1.1.ne', h3l.ne']
          ring
        have hpos : 0 < (1 - lam1) * (3 * lam1 - 1) * (1 + lam1) /
            (4 * lam1 * (1 + 3 * lam1)) :=
          div_pos (mul_pos (mul_pos h1ml (by linarith)) h1pl)
            (mul_pos (by linarith [hl1.1]) h3l)
        linarith
      · have hdiff : (2 * lam1 / (1 + lam1)) * (1 - 2 * lam1 / (1 + lam1) -
            lam2 * (2 * lam1 / (1 + lam1))) / (1 - 2 * lam1 / (1 + lam1)) - lam1 =
            lam1 * ((1 - lam1) ^ 2 - 4 * lam1 * lam2) / ((1 + lam1) * (1 - lam1)) := by
          rw [hp1_sub]
          field_simp [h1pl.ne', h1ml.ne']
          ring
        have hlt_mul : 4 * lam1 * lam2 < (1 - lam1) ^ 2 := by
          have h := (lt_div_iff₀ (by linarith [hl1.1] : 0 < 4 * lam1)).mp hlt
          linarith [mul_comm lam2 (4 * lam1)]
        have hpos : 0 < lam1 * ((1 - lam1) ^ 2 - 4 * lam1 * lam2) /
            ((1 + lam1) * (1 - lam1)) :=
          div_pos (mul_pos hl1.1 (by linarith)) (mul_pos h1pl h1ml)
        linarith

/-- Exact characterization of the Dominant System 2 stability union over `(p1, p2) ∈ [0, 1]^2`
(`paper.tex:309`). -/
theorem dom2StabilityUnion_eq_setOf_lt_overallBoundary :
    (⋃ p1 ∈ Set.Icc (0 : ℝ) 1, ⋃ p2 ∈ Set.Icc (0 : ℝ) 1,
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 1 ∧ q.2 ∈ Set.Ioo 0 1 ∧
        dom2StableParams p1 p2 q.1 q.2}) =
      {q : ℝ × ℝ | q.1 ∈ Set.Ioo 0 1 ∧ q.2 ∈ Set.Ioo 0 1 ∧
        q.2 < overallBoundary q.1} := by
  ext ⟨lam1, lam2⟩
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨p1, hp1, p2, hp2, hl1, hl2, hdom2⟩
    exact ⟨hl1, hl2, dom2StableParams_imp_lt_overallBoundary hp1 hp2 hl1 hl2 hdom2⟩
  · rintro ⟨hl1, hl2, hlt⟩
    obtain ⟨p1, p2, hp1, hp2, hdom2⟩ := exists_dom2StableParams_of_lt_overallBoundary hl1 hl2 hlt
    exact ⟨p1, Set.Ioo_subset_Icc_self hp1, p2, hp2, hl1, hl2, hdom2⟩

/-- Necessity direction of Theorem 3.4: every point in `overallStabilityRegion` satisfies
`lam2 < overallBoundary lam1`. -/
theorem lt_overallBoundary_of_mem_overallStabilityRegion {lam1 lam2 : ℝ}
    (hmem : (lam1, lam2) ∈ overallStabilityRegion) :
    lam2 < overallBoundary lam1 := by
  obtain ⟨p1, hp1, p2, hp2, hprod, hreg⟩ := mem_overallStabilityRegion_iff.mp hmem
  obtain ⟨hl1, hl2⟩ := mem_prod.mp hprod
  rcases hreg with hdom1 | hdom2
  · exact dom1StableParams_imp_lt_overallBoundary hp2 hdom1
  · exact dom2StableParams_imp_lt_overallBoundary hp1 hp2 hl1 hl2 hdom2

/-- Sufficiency direction of Theorem 3.4: every `(lam1, lam2) ∈ (0, 1)^2` with
`lam2 < overallBoundary lam1` belongs to
`priorityStabilityRegion 1 (min 1 ((1 - lam1) / (2 * lam1)))`. -/
theorem mem_priorityStabilityRegion_of_lt_overallBoundary {lam1 lam2 : ℝ}
    (hl1 : lam1 ∈ Set.Ioo 0 1) (hl2 : lam2 ∈ Set.Ioo 0 1)
    (hlt : lam2 < overallBoundary lam1) :
    (lam1, lam2) ∈ priorityStabilityRegion 1 (min 1 ((1 - lam1) / (2 * lam1))) := by
  refine mem_priorityStabilityRegion_iff.mpr ⟨hl1, hl2, Or.inl ?_⟩
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · have hopt : min 1 ((1 - lam1) / (2 * lam1)) = 1 := by
      refine min_eq_left ?_
      rw [le_div_iff₀ (by linarith [hl1.1])]
      linarith
    rw [hopt]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by norm_num)]
      linarith
    · rw [overallBoundary_of_le hle] at hlt
      linarith
  · have hopt : min 1 ((1 - lam1) / (2 * lam1)) = (1 - lam1) / (2 * lam1) := by
      refine min_eq_right (le_of_lt ?_)
      rw [div_lt_one (by linarith [hl1.1])]
      linarith
    rw [hopt]
    have h2l : 2 * lam1 ≠ 0 := by linarith [hl1.1]
    have h1pl : 0 < 1 + lam1 := by linarith [hl1.1]
    refine ⟨?_, ?_⟩
    · have hden : 1 + 1 * ((1 - lam1) / (2 * lam1)) = (1 + lam1) / (2 * lam1) := by
        field_simp [h2l]; ring
      rw [hden, lt_div_iff₀ (div_pos h1pl (by linarith [hl1.1]))]
      have hmul : lam1 * ((1 + lam1) / (2 * lam1)) = (1 + lam1) / 2 := by
        field_simp [h2l]
      rw [hmul]
      linarith [hl1.2]
    · rw [overallBoundary_of_gt hgt] at hlt
      have hval : ((1 - lam1) / (2 * lam1)) * (1 - lam1 - lam1 * ((1 - lam1) / (2 * lam1))) =
          (1 - lam1) ^ 2 / (4 * lam1) := by
        field_simp [h2l]; ring
      rwa [hval]

/-- Every `(lam1, lam2) ∈ (0, 1)^2` with `lam2 < overallBoundary lam1` belongs to
`overallStabilityRegion`. -/
theorem mem_overallStabilityRegion_of_lt_overallBoundary {lam1 lam2 : ℝ}
    (hl1 : lam1 ∈ Set.Ioo 0 1) (hl2 : lam2 ∈ Set.Ioo 0 1)
    (hlt : lam2 < overallBoundary lam1) :
    (lam1, lam2) ∈ overallStabilityRegion := by
  refine mem_overallStabilityRegion_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩,
    min 1 ((1 - lam1) / (2 * lam1)), ⟨?_, min_le_left _ _⟩,
    mem_priorityStabilityRegion_of_lt_overallBoundary hl1 hl2 hlt⟩
  exact le_min zero_le_one (div_nonneg (sub_nonneg.mpr hl1.2.le) (by linarith [hl1.1]))

/-- **Theorem 3.4 (Eqs. (10)–(11)):** The overall stability region of the random-access protocol
with priority is $\mathcal{R} = \{(\lambda_1, \lambda_2) \in (0, 1)^2 \mid \lambda_2 <
\lambda_2^*(\lambda_1)\}$. -/
theorem overallStabilityRegion_eq_setOf_lt_overallBoundary :
    overallStabilityRegion =
      {lam ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 | lam.2 < overallBoundary lam.1} := by
  ext ⟨lam1, lam2⟩
  simp only [mem_ofPred_eq, mem_prod]
  refine ⟨fun hmem ↦ ?_, fun ⟨⟨hl1, hl2⟩, hlt⟩ ↦
    mem_overallStabilityRegion_of_lt_overallBoundary hl1 hl2 hlt⟩
  have hlt := lt_overallBoundary_of_mem_overallStabilityRegion hmem
  obtain ⟨_, _, _, _, hprod, _⟩ := mem_overallStabilityRegion_iff.mp hmem
  exact ⟨mem_prod.mp hprod, hlt⟩

/-- Pointwise membership equivalence for `overallStabilityRegion`. -/
@[simp]
theorem mem_overallStabilityRegion_iff_lt_overallBoundary {lam1 lam2 : ℝ} :
    (lam1, lam2) ∈ overallStabilityRegion ↔
      lam1 ∈ Set.Ioo 0 1 ∧ lam2 ∈ Set.Ioo 0 1 ∧ lam2 < overallBoundary lam1 := by
  rw [overallStabilityRegion_eq_setOf_lt_overallBoundary]
  simp [and_assoc]

/-- **Theorem 3.4 (full Markov-chain characterization):** for valid arrival rates
$(\lambda_1, \lambda_2) \in (0, 1)^2$:
1. *Achievability*: whenever $\lambda_2 < \lambda_2^*(\lambda_1)$, there exist access
   probabilities $(p_1, p_2) \in (0, 1]^2$ such that `origKernel` restricted to
   `origCommunicatingClass` is irreducible and aperiodic, and every state in
   `origCommunicatingClass` is positive recurrent for `origKernel`.
2. *Converse*: whenever $\lambda_2 > \lambda_2^*(\lambda_1)$, for every choice of access
   probabilities $(p_1, p_2) \in [0, 1]^2$, `initTwoQueueState` is transient for `origKernel`. -/
theorem theorem1_overallStabilityRegion
    {lam1 lam2 : unitInterval}
    (hl1 : (lam1 : ℝ) ∈ Set.Ioo 0 1) (hl2 : (lam2 : ℝ) ∈ Set.Ioo 0 1) :
    ((lam2 : ℝ) < overallBoundary lam1 →
      ∃ p1 p2 : unitInterval, 0 < (p1 : ℝ) ∧ 0 < (p2 : ℝ) ∧
        Kernel.IsIrreducible Measure.count
          ((origKernel lam1 lam2 p1 p2).subtype
            ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
            initTwoQueueState)).IsAperiodic ∧
        ∀ s ∈ origCommunicatingClass lam1 lam2 p1 p2,
          (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent s) ∧
    (overallBoundary lam1 < (lam2 : ℝ) →
      ∀ p1 p2 : unitInterval, (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState) := by
  refine ⟨fun hlt ↦ ?_, fun hgt p1 p2 ↦ ?_⟩
  · have hp2_pos : 0 < min (1 : ℝ) ((1 - (lam1 : ℝ)) / (2 * (lam1 : ℝ))) :=
      lt_min zero_lt_one (div_pos (sub_pos.mpr hl1.2) (by linarith [hl1.1]))
    let p1 : unitInterval := 1
    let p2 : unitInterval :=
      ⟨min 1 ((1 - (lam1 : ℝ)) / (2 * (lam1 : ℝ))), hp2_pos.le, min_le_left _ _⟩
    have hp1 : 0 < (p1 : ℝ) := zero_lt_one
    have hp2 : 0 < (p2 : ℝ) := hp2_pos
    have hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 :=
      mem_priorityStabilityRegion_of_lt_overallBoundary hl1 hl2 hlt
    obtain ⟨hirr, haper, hpos, _⟩ := lemma3_priorityStabilityRegion hl1 hl2 hp1 hp2
    exact ⟨p1, p2, hp1, hp2, hirr, haper, hpos hmem⟩
  · by_cases hp0 : (p1 : ℝ) = 0 ∨ (p2 : ℝ) = 0
    · exact isTransient_initTwoQueueState_of_p1_zero_or_p2_zero hl1 hl2 hp0
    · push Not at hp0
      have hp1 : 0 < (p1 : ℝ) := lt_of_le_of_ne p1.2.1 (Ne.symm hp0.1)
      have hp2 : 0 < (p2 : ℝ) := lt_of_le_of_ne p2.2.1 (Ne.symm hp0.2)
      have hS_closed : IsClosed {q : ℝ × ℝ | q.2 ≤ overallBoundary q.1} :=
        isClosed_le continuous_snd (overallBoundary_continuous.comp continuous_fst)
      have hsub : priorityStabilityRegion p1 p2 ⊆ {q : ℝ × ℝ | q.2 ≤ overallBoundary q.1} := by
        intro q hq
        have hmem_all : q ∈ overallStabilityRegion :=
          mem_overallStabilityRegion_iff.mpr ⟨p1, p1.2, p2, p2.2, hq⟩
        exact (lt_overallBoundary_of_mem_overallStabilityRegion hmem_all).le
      have hcl_sub : closure (priorityStabilityRegion p1 p2) ⊆
          {q : ℝ × ℝ | q.2 ≤ overallBoundary q.1} :=
        hS_closed.closure_subset_iff.mpr hsub
      have hnot : ((lam1 : ℝ), (lam2 : ℝ)) ∉ closure (priorityStabilityRegion p1 p2) := by
        intro hmem_cl
        have hle : (lam2 : ℝ) ≤ overallBoundary lam1 := hcl_sub hmem_cl
        linarith
      exact isTransient_initTwoQueueState_of_not_mem_closure_priorityStabilityRegion
        hl1 hl2 hp1 hp2 hnot

/-! ### 3. Section III-C: Strict comparison with conventional RA and TDMA -/

/-- Unconditional non-emptiness witness for `conventionalRARegion` at `(1/16, 1/16)`. -/
theorem conventionalRARegion_nonempty : conventionalRARegion.Nonempty := by
  refine ⟨((1 / 16 : ℝ), (1 / 16 : ℝ)), mem_conventionalRARegion_iff.mpr
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  have hs : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- On `(0, 1)`, the conventional random-access boundary $(1 - \sqrt{\lambda_1})^2$ lies strictly
below `overallBoundary lam1`. -/
theorem sq_one_sub_sqrt_lt_overallBoundary {lam1 : ℝ} (hl1 : lam1 ∈ Set.Ioo 0 1) :
    (1 - Real.sqrt lam1) ^ 2 < overallBoundary lam1 := by
  set s : ℝ := Real.sqrt lam1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hl1.1
  have hs_lt_one : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hl1.1.le hl1.2
  have hs_sq : s ^ 2 = lam1 := Real.sq_sqrt hl1.1.le
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]
    have hs_lt_two_thirds : s < 2 / 3 := by
      have hsq_lt : s ^ 2 < (2 / 3 : ℝ) ^ 2 := by linarith
      nlinarith
    have hid : (1 - 2 * lam1) - (1 - s) ^ 2 = s * (2 - 3 * s) := by
      calc (1 - 2 * lam1) - (1 - s) ^ 2
          = (1 - 2 * s ^ 2) - (1 - s) ^ 2 := by rw [hs_sq]
        _ = s * (2 - 3 * s) := by ring
    nlinarith
  · rw [overallBoundary_of_gt hgt, lt_div_iff₀ (by linarith [hl1.1])]
    have hid : (1 - lam1) ^ 2 - (1 - s) ^ 2 * (4 * lam1) =
        (1 - s) ^ 3 * (1 + 3 * s) := by
      calc (1 - lam1) ^ 2 - (1 - s) ^ 2 * (4 * lam1)
          = (1 - s ^ 2) ^ 2 - (1 - s) ^ 2 * (4 * s ^ 2) := by rw [hs_sq]
        _ = (1 - s) ^ 3 * (1 + 3 * s) := by ring
    have hpos1 : 0 < (1 - s) ^ 3 := pow_pos (sub_pos.mpr hs_lt_one) 3
    have hpos2 : 0 < 1 + 3 * s := by linarith
    nlinarith

/-- On `(0, 1)`, `overallBoundary lam1` lies strictly below the TDMA boundary $1 - \lambda_1$. -/
theorem overallBoundary_lt_one_sub {lam1 : ℝ} (hl1 : lam1 ∈ Set.Ioo 0 1) :
    overallBoundary lam1 < 1 - lam1 := by
  rcases le_or_gt lam1 (1 / 3) with hle | hgt
  · rw [overallBoundary_of_le hle]; linarith [hl1.1]
  · rw [overallBoundary_of_gt hgt, div_lt_iff₀ (by linarith [hl1.1])]
    have hid : (1 - lam1) * (4 * lam1) - (1 - lam1) ^ 2 =
        (1 - lam1) * (5 * lam1 - 1) := by ring
    nlinarith [hl1.2]

/-- The stability region of conventional random access is contained in `overallStabilityRegion`. -/
theorem conventionalRARegion_subset_overallStabilityRegion :
    conventionalRARegion ⊆ overallStabilityRegion := by
  intro ⟨lam1, lam2⟩ hmem
  obtain ⟨hl1, hl2, hsum⟩ := mem_conventionalRARegion_iff.mp hmem
  have hsqrt2_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hl2.1
  have hsqrt2 : Real.sqrt lam2 < 1 - Real.sqrt lam1 := by linarith
  have hlam2_lt : lam2 < (1 - Real.sqrt lam1) ^ 2 := by
    calc lam2 = (Real.sqrt lam2) ^ 2 := (Real.sq_sqrt hl2.1.le).symm
      _ < (1 - Real.sqrt lam1) ^ 2 := by
          refine sq_lt_sq.mpr ?_
          rw [abs_of_pos hsqrt2_pos, abs_of_pos (by linarith)]
          exact hsqrt2
  exact mem_overallStabilityRegion_iff_lt_overallBoundary.mpr
    ⟨hl1, hl2, hlam2_lt.trans (sq_one_sub_sqrt_lt_overallBoundary hl1)⟩

/-- **Section III-C strict inclusion (lower):** `conventionalRARegion ⊂ overallStabilityRegion`,
witnessed by $(\lambda_1, \lambda_2) = (1/4, 3/8)$. -/
theorem conventionalRARegion_ssubset_overallStabilityRegion :
    conventionalRARegion ⊂ overallStabilityRegion := by
  refine ⟨conventionalRARegion_subset_overallStabilityRegion, fun hsub ↦ ?_⟩
  have hin : ((1 / 4 : ℝ), (3 / 8 : ℝ)) ∈ overallStabilityRegion := by
    refine mem_overallStabilityRegion_iff_lt_overallBoundary.mpr ⟨by norm_num, by norm_num, ?_⟩
    rw [overallBoundary_of_le (by norm_num)]
    norm_num
  have hnot : ((1 / 4 : ℝ), (3 / 8 : ℝ)) ∉ conventionalRARegion := by
    rw [mem_conventionalRARegion_iff]
    rintro ⟨_, _, hlt⟩
    have hs1 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hs2 : (1 / 2 : ℝ) < Real.sqrt (3 / 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact hnot (hsub hin)

/-- `overallStabilityRegion` is contained in the genie-aided TDMA stability region. -/
theorem overallStabilityRegion_subset_tdmaStabilityRegion :
    overallStabilityRegion ⊆ tdmaStabilityRegion := by
  intro ⟨lam1, lam2⟩ hmem
  obtain ⟨hl1, hl2, hlt⟩ := mem_overallStabilityRegion_iff_lt_overallBoundary.mp hmem
  exact mem_tdmaStabilityRegion_iff.mpr
    ⟨hl1, hl2, by linarith [overallBoundary_lt_one_sub hl1]⟩

/-- **Section III-C strict inclusion (upper):** `overallStabilityRegion ⊂ tdmaStabilityRegion`,
witnessed by $(\lambda_1, \lambda_2) = (1/4, 2/3)$. -/
theorem overallStabilityRegion_ssubset_tdmaStabilityRegion :
    overallStabilityRegion ⊂ tdmaStabilityRegion := by
  refine ⟨overallStabilityRegion_subset_tdmaStabilityRegion, fun hsub ↦ ?_⟩
  have hin : ((1 / 4 : ℝ), (2 / 3 : ℝ)) ∈ tdmaStabilityRegion := by
    rw [mem_tdmaStabilityRegion_iff]
    norm_num
  have hnot : ((1 / 4 : ℝ), (2 / 3 : ℝ)) ∉ overallStabilityRegion := by
    rw [mem_overallStabilityRegion_iff_lt_overallBoundary]
    rintro ⟨_, _, hlt⟩
    rw [overallBoundary_of_le (by norm_num)] at hlt
    norm_num at hlt
  exact hnot (hsub hin)

/-! ### 4. Unconditional non-degenerate Markov-chain witnesses for Theorem 3.4 -/

/-- Unconditional non-degenerate witness for Theorem 3.4 achievability at
$(\lambda_1, \lambda_2) = (1/4, 3/8) \in \mathcal{R} \setminus \mathcal{R}_{\mathrm{RA}}$ and
$(p_1, p_2) = (1, 1)$: `origKernel` restricted to `origCommunicatingClass` is irreducible and
aperiodic, and `origKernel` is ambient positive recurrent at `initTwoQueueState` and at
`⟨1, 1, .firstTx⟩`. -/
theorem exists_nontrivial_theorem1_achievable :
    ∃ lam1 lam2 p1 p2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < (p1 : ℝ) ∧
      0 < (p2 : ℝ) ∧
      (lam2 : ℝ) < overallBoundary lam1 ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∈ overallStabilityRegion \ conventionalRARegion ∧
      Kernel.IsIrreducible Measure.count
        ((origKernel lam1 lam2 p1 p2).subtype
          ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass initTwoQueueState)) ∧
      ((origKernel lam1 lam2 p1 p2).subtype
        ((origKernel lam1 lam2 p1 p2).measurableSet_communicatingClass
          initTwoQueueState)).IsAperiodic ∧
      (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent initTwoQueueState ∧
      (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ origCommunicatingClass lam1 lam2 p1 p2 ∧
      (origKernel lam1 lam2 p1 p2).IsPositiveRecurrent ⟨1, 1, .firstTx⟩ := by
  let lam1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨3 / 8, by norm_num, by norm_num⟩
  let p1 : unitInterval := 1
  let p2 : unitInterval := 1
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hp1 : 0 < (p1 : ℝ) := zero_lt_one
  have hp2 : 0 < (p2 : ℝ) := zero_lt_one
  have hlt : (lam2 : ℝ) < overallBoundary lam1 := by
    rw [overallBoundary_of_le (by norm_num [lam1])]
    norm_num [lam1, lam2]
  have hin_all : ((lam1 : ℝ), (lam2 : ℝ)) ∈ overallStabilityRegion :=
    mem_overallStabilityRegion_iff_lt_overallBoundary.mpr ⟨hl1, hl2, hlt⟩
  have hnot_ra : ((lam1 : ℝ), (lam2 : ℝ)) ∉ conventionalRARegion := by
    rw [mem_conventionalRARegion_iff]
    rintro ⟨_, _, hsum⟩
    have hs1 : (1 / 2 : ℝ) = Real.sqrt (lam1 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num [lam1]
    have hs2 : (1 / 2 : ℝ) < Real.sqrt (lam2 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [lam2])
    linarith
  have hmem : ((lam1 : ℝ), (lam2 : ℝ)) ∈ priorityStabilityRegion p1 p2 := by
    rw [mem_priorityStabilityRegion_iff]
    refine ⟨hl1, hl2, Or.inl ?_⟩
    rw [dom1StableParams_iff]
    constructor <;> norm_num [lam1, lam2, p1, p2]
  obtain ⟨hirr, haper, hpos, _⟩ := lemma3_priorityStabilityRegion hl1 hl2 hp1 hp2
  have hpos_all := hpos hmem
  have hinit : initTwoQueueState ∈ origCommunicatingClass lam1 lam2 p1 p2 :=
    (Kernel.mem_communicatingClass_iff _ _).mpr (Kernel.Communicates.refl _)
  have hs_mem : (⟨1, 1, .firstTx⟩ : TwoQueueState) ∈ origCommunicatingClass lam1 lam2 p1 p2 := by
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    exact ⟨reaches_diag_origKernel hl1 hl2 hp1 hp2 1,
      reaches_initTwoQueueState_origKernel hl1 hl2 hp1 hp2 ⟨1, 1, .firstTx⟩⟩
  exact ⟨lam1, lam2, p1, p2, hl1, hl2, hp1, hp2, hlt, ⟨hin_all, hnot_ra⟩, hirr, haper,
    hpos_all initTwoQueueState hinit, hs_mem, hpos_all ⟨1, 1, .firstTx⟩ hs_mem⟩

/-- Unconditional non-degenerate witness for the Theorem 3.4 converse at
$(\lambda_1, \lambda_2) = (1/4, 2/3) \in \mathcal{R}_{\mathrm{TD}}$ (strictly above
`overallBoundary`): `initTwoQueueState` is transient for `origKernel` for every choice of
$(p_1, p_2) \in [0, 1]^2$. -/
theorem exists_nontrivial_theorem1_converse :
    ∃ lam1 lam2 : unitInterval,
      (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      overallBoundary lam1 < (lam2 : ℝ) ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∈ tdmaStabilityRegion ∧
      ((lam1 : ℝ), (lam2 : ℝ)) ∉ overallStabilityRegion ∧
      ∀ p1 p2 : unitInterval, (origKernel lam1 lam2 p1 p2).IsTransient initTwoQueueState := by
  let lam1 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let lam2 : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have hl1 : (lam1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam1], by norm_num [lam1]⟩
  have hl2 : (lam2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [lam2], by norm_num [lam2]⟩
  have hgt : overallBoundary lam1 < (lam2 : ℝ) := by
    rw [overallBoundary_of_le (by norm_num [lam1])]
    norm_num [lam1, lam2]
  have htdma : ((lam1 : ℝ), (lam2 : ℝ)) ∈ tdmaStabilityRegion := by
    rw [mem_tdmaStabilityRegion_iff]
    norm_num [lam1, lam2]
  have hnot_all : ((lam1 : ℝ), (lam2 : ℝ)) ∉ overallStabilityRegion := by
    rw [mem_overallStabilityRegion_iff_lt_overallBoundary]
    rintro ⟨_, _, hlt⟩
    linarith
  exact ⟨lam1, lam2, hl1, hl2, hgt, htdma, hnot_all,
    (theorem1_overallStabilityRegion hl1 hl2).2 hgt⟩

end Papers.arxiv_1401_1513
