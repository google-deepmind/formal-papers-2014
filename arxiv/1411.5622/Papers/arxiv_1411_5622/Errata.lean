module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Richard I. Avery,
   "Fractional-order boundary value problem with Sturm-Liouville boundary conditions",
   arXiv:1411.5622v1, https://arxiv.org/abs/1411.5622v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1411_5622.ConformableCalculus
public import Papers.arxiv_1411_5622.GreenBounds

/-!
# Statement Discrepancies and Sharp Repairs for `arXiv:1411.5622v1`

This module formalizes concrete counterexamples and sharp repaired statements for three
compiled-source discrepancies in Douglas R. Anderson and Richard I. Avery,
*Fractional-order boundary value problem with Sturm-Liouville boundary conditions*
(`arXiv:1411.5622v1`, `main.tex`), under standard Lean axioms.

## Main declarations

* `erratum_theorem2_2_strict_bound_conjugate_counterexample`,
  `erratum_theorem2_2_strict_bound_positive_diag_counterexample`,
  `erratum_theorem2_2_strict_bound_repair`:
  counterexamples at `(t, s) = (0, 0)` showing equality rather than strict inequality `<` in
  `g₁(t) G(s, s) ≤ G(t, s)` on `[0, 1] × [0, 1]`, together with the sharp repair (`≤` on
  `[0, 1] × [0, 1]` and `<` on `(0, 1) × (0, 1)`).
* `erratum_theorem2_2_splitPoint_left_endpoint_counterexample`,
  `erratum_theorem2_2_splitPoint_repair`:
  right-focal counterexample (`η = 0`, `n = 3`) showing `r = 1 / n ∉ (1 / n, 1 - 1 / n]`,
  together with the repaired containment `r ∈ [1 / n, 1 - 1 / n]` (and `r ∈ (1 / n, 1 - 1 / n]`
  when `0 < η`).
* `erratum_theorem4_1_integral_prefactor_counterexample`,
  `erratum_theorem4_1_integral_prefactor_repair`:
  counterexample at `α = 1 / 2, β = 1` and exact evaluation restoring the missing leading
  `1 / α` prefactor in `(1 - (3 / 4) ^ α) ∫_{1/4}^{3/4} G(s, s) d_β s`.

## Source correspondence

* `main.tex` (`arXiv:1411.5622v1`):
  * Theorem 2.2, Eq. (2.6) (`\label{Gbds2}`, line 216):
    `erratum_theorem2_2_strict_bound_conjugate_counterexample`,
    `erratum_theorem2_2_strict_bound_positive_diag_counterexample`,
    `erratum_theorem2_2_strict_bound_repair`.
  * Theorem 2.2, Eq. (2.10) (`\label{rgendef}`, line 234):
    `erratum_theorem2_2_splitPoint_left_endpoint_counterexample`,
    `erratum_theorem2_2_splitPoint_repair`.
  * Theorem 4.1 (`\label{app}`, lines 491--494):
    `erratum_theorem4_1_integral_prefactor_counterexample`,
    `erratum_theorem4_1_integral_prefactor_repair`.
-/

public section

namespace Papers.arxiv_1411_5622

open MeasureTheory Set

/-! ### 1. Boundary Equality in the Global Lower Green's Function Bound -/

/-- Boundary equality counterexample to strict global lower inequality for conjugate parameters
`α = 1`, `γ = 1`, `δ = 0`, `η = 1`, `ζ = 0` at `(t, s) = (0, 0) ∈ [0, 1] × [0, 1]`: both
`greenLowerProfile1 1 1 0 1 0 0 * greensKernel 1 1 0 1 0 0 0` and `greensKernel 1 1 0 1 0 0 0`
equal `0`, so strict inequality `<` fails at the boundary. -/
theorem erratum_theorem2_2_strict_bound_conjugate_counterexample :
    0 < slDenom 1 1 0 1 0 ∧
      (0 : ℝ) ∈ Icc 0 1 ∧
      ¬ (greenLowerProfile1 1 1 0 1 0 0 * greensKernel 1 1 0 1 0 0 0 <
        greensKernel 1 1 0 1 0 0 0) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp [slDenom_apply]
  · simp [greenLowerProfile1_apply, greensKernel_diag, slDenom_apply]

/-- Boundary equality counterexample to strict global lower inequality with strictly positive
diagonal `G(0, 0) = 1 > 0` for `α = 1`, `γ = 0`, `δ = 1`, `η = 1`, `ζ = 0` at
`(t, s) = (0, 0) ∈ [0, 1] × [0, 1]`: both
`greenLowerProfile1 1 0 1 1 0 0 * greensKernel 1 0 1 1 0 0 0` and `greensKernel 1 0 1 1 0 0 0`
equal `1`, so strict inequality `<` fails. -/
theorem erratum_theorem2_2_strict_bound_positive_diag_counterexample :
    0 < slDenom 1 0 1 1 0 ∧
      (0 : ℝ) ∈ Icc 0 1 ∧
      greenLowerProfile1 1 0 1 1 0 0 * greensKernel 1 0 1 1 0 0 0 = 1 ∧
      greensKernel 1 0 1 1 0 0 0 = 1 ∧
      ¬ (greenLowerProfile1 1 0 1 1 0 0 * greensKernel 1 0 1 1 0 0 0 <
        greensKernel 1 0 1 1 0 0 0) := by
  have hd : slDenom 1 0 1 1 0 = 1 := by simp [slDenom_apply]
  have hg : greenLowerProfile1 1 0 1 1 0 0 = 1 := by simp [greenLowerProfile1_apply]
  have hG : greensKernel 1 0 1 1 0 0 0 = 1 := by simp [greensKernel_diag]
  refine ⟨by linarith, by norm_num, ?_, hG, ?_⟩
  · rw [hg, hG, mul_one]
  · rw [hg, hG, mul_one]
    exact lt_irrefl 1

/-- Repaired global lower and upper bounds for `G(t, s)`: non-strict bounds
`g₁(t) * G(s, s) ≤ G(t, s) ≤ G(s, s)` hold on `[0, 1] × [0, 1]`, while strict lower inequality
`g₁(t) * G(s, s) < G(t, s)` holds on the open interior `(0, 1) × (0, 1)`. -/
theorem erratum_theorem2_2_strict_bound_repair {α γ δ η ζ t s : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) :
    (t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      greenLowerProfile1 α γ δ η ζ t * greensKernel α γ δ η ζ s s ≤
        greensKernel α γ δ η ζ t s ∧
      greensKernel α γ δ η ζ t s ≤ greensKernel α γ δ η ζ s s) ∧
    (t ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
      greenLowerProfile1 α γ δ η ζ t * greensKernel α γ δ η ζ s s <
        greensKernel α γ δ η ζ t s) :=
  ⟨fun ht hs ↦ greensKernel_bounds_Icc hα hγ hδ hη hζ hd ht hs,
   fun ht hs ↦ greensKernel_strict_lower_Ioo hα hγ hδ hη hζ hd ht hs⟩

/-! ### 2. Left-Endpoint Inclusion for the Split Point `r` When `η = 0` -/

/-- Left-endpoint counterexample for the split point `r` when `η = 0`: for right-focal parameters
`α = 1`, `γ = 1`, `δ = 0`, `η = 0`, `ζ = 1` and `n = 3`, `greenSplitPoint 1 1 0 0 1 3 = 1 / 3`,
which does not belong to the half-open interval `(1 / 3, 1 - 1 / 3]`. -/
theorem erratum_theorem2_2_splitPoint_left_endpoint_counterexample :
    0 < slDenom 1 1 0 0 1 ∧
      greenSplitPoint 1 1 0 0 1 3 = 1 / 3 ∧
      greenSplitPoint 1 1 0 0 1 3 ∉ Ioc (1 / (3 : ℝ)) (1 - 1 / (3 : ℝ)) := by
  have hd : 0 < slDenom 1 1 0 0 1 := by simp [slDenom_apply]
  have hr : greenSplitPoint 1 1 0 0 1 3 = 1 / 3 := by
    simp only [greenSplitPoint_apply]
    norm_num
  refine ⟨hd, hr, ?_⟩
  rw [hr]
  simp

/-- Repaired interval containment for the split point `r`: for all admissible Sturm-Liouville
parameters and `n ≥ 3`, `greenSplitPoint α γ δ η ζ n ∈ [1 / n, 1 - 1 / n]`, and when `0 < η` it
lies strictly above the left endpoint in `(1 / n, 1 - 1 / n]`. -/
theorem erratum_theorem2_2_splitPoint_repair {α γ δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) :
    greenSplitPoint α γ δ η ζ n ∈ Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) ∧
    (0 < η → greenSplitPoint α γ δ η ζ n ∈ Ioc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) :=
  ⟨greenSplitPoint_mem_Icc hα hγ hδ hη hζ hd hn,
   fun hη_pos ↦ greenSplitPoint_mem_Ioc_of_eta_pos hα hγ hδ hη_pos hζ hd hn⟩

/-! ### 3. Omitted `1 / α` Prefactor in the Conjugate Diagonal Integral -/

/-- Exact closed-form evaluation of `(1 - (3 / 4) ^ α) * ∫_{1/4}^{3/4} G(s, s) d_β s` for the
conjugate Green's kernel `G(s, s) = (1 / α) s ^ α (1 - s ^ α)` with `0 < α` and `0 < β`, restoring
the leading `1 / α` prefactor omitted when `α ≠ 1`. -/
theorem erratum_theorem4_1_integral_prefactor_repair {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (1 - (3 / 4 : ℝ) ^ α) * betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) =
      (1 - (3 / 4 : ℝ) ^ α) * (1 / α) *
        ((3 / 4 : ℝ) ^ (α + β) * (1 / (α + β) - (3 / 4 : ℝ) ^ α / (2 * α + β)) -
          (1 / 4 : ℝ) ^ (α + β) * (1 / (α + β) - (1 / 4 : ℝ) ^ α / (2 * α + β))) := by
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h34 : (0 : ℝ) < 3 / 4 := by norm_num
  have hsub : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have hcongr :
      betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) =
        betaIntegral β (fun s ↦ (1 / α) * (s ^ α - s ^ (2 * α))) (1 / 4) (3 / 4) := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hsub] at hs
    have hs_pos : 0 < s := lt_trans h14 hs.1
    rw [conjugateGreensKernel_diag]
    have hpow : s ^ α * s ^ α = s ^ (2 * α) := by
      rw [← Real.rpow_add hs_pos, two_mul]
    congr 1
    calc (1 / α) * s ^ α * (1 - s ^ α)
        = (1 / α) * (s ^ α - s ^ α * s ^ α) := by ring
      _ = (1 / α) * (s ^ α - s ^ (2 * α)) := by rw [hpow]
  have hint1 : BetaIntegrable β (fun s ↦ s ^ α) (1 / 4) (3 / 4) := by
    refine betaIntegrable_of_continuousOn_Icc hβ hsub ?_
    exact ContinuousOn.rpow_const continuousOn_id (fun s hs ↦ Or.inl (lt_of_lt_of_le h14 hs.1).ne')
  have hint2 : BetaIntegrable β (fun s ↦ s ^ (2 * α)) (1 / 4) (3 / 4) := by
    refine betaIntegrable_of_continuousOn_Icc hβ hsub ?_
    exact ContinuousOn.rpow_const continuousOn_id (fun s hs ↦ Or.inl (lt_of_lt_of_le h14 hs.1).ne')
  have heval :
      betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) =
        (1 / α) *
          (((3 / 4 : ℝ) ^ (α + β) - (1 / 4 : ℝ) ^ (α + β)) / (α + β) -
            ((3 / 4 : ℝ) ^ (2 * α + β) - (1 / 4 : ℝ) ^ (2 * α + β)) / (2 * α + β)) := by
    rw [hcongr, betaIntegral_const_mul, betaIntegral_sub hint1 hint2,
      betaIntegral_rpow_Icc h14.le hsub (by linarith),
      betaIntegral_rpow_Icc h14.le hsub (by linarith)]
  have h34_split : (3 / 4 : ℝ) ^ (2 * α + β) = (3 / 4 : ℝ) ^ (α + β) * (3 / 4 : ℝ) ^ α := by
    rw [← Real.rpow_add h34]
    ring_nf
  have h14_split : (1 / 4 : ℝ) ^ (2 * α + β) = (1 / 4 : ℝ) ^ (α + β) * (1 / 4 : ℝ) ^ α := by
    rw [← Real.rpow_add h14]
    ring_nf
  rw [heval, h34_split, h14_split]
  ring

/-- Parameter counterexample at `α = 1 / 2 ∈ (0, 1]` and `β = 1 ∈ (0, 1]` showing that omitting
the leading `1 / α` prefactor yields a strictly unequal value for
`(1 - (3 / 4) ^ α) * ∫_{1/4}^{3/4} G(s, s) d_β s`. -/
theorem erratum_theorem4_1_integral_prefactor_counterexample :
    (1 / 2 : ℝ) ∈ Ioc 0 1 ∧
      (1 : ℝ) ∈ Ioc 0 1 ∧
      (1 - (3 / 4 : ℝ) ^ (1 / 2 : ℝ)) *
          betaIntegral 1 (fun s ↦ conjugateGreensKernel (1 / 2) s s) (1 / 4) (3 / 4) ≠
        (1 - (3 / 4 : ℝ) ^ (1 / 2 : ℝ)) *
          ((3 / 4 : ℝ) ^ (1 / 2 + 1 : ℝ) *
              (1 / (1 / 2 + 1 : ℝ) - (3 / 4 : ℝ) ^ (1 / 2 : ℝ) / (2 * (1 / 2) + 1)) -
            (1 / 4 : ℝ) ^ (1 / 2 + 1 : ℝ) *
              (1 / (1 / 2 + 1 : ℝ) - (1 / 4 : ℝ) ^ (1 / 2 : ℝ) / (2 * (1 / 2) + 1))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have hsub : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have hrep := erratum_theorem4_1_integral_prefactor_repair hα hβ
  have h34_half_lt : (3 / 4 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
    calc (3 / 4 : ℝ) ^ (1 / 2 : ℝ) < (1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      _ = 1 := Real.one_rpow _
  have hfac_pos : 0 < 1 - (3 / 4 : ℝ) ^ (1 / 2 : ℝ) := sub_pos.mpr h34_half_lt
  let c : ℝ := (1 / 2 : ℝ) * (1 - (3 / 4 : ℝ) ^ (1 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  have hint_const : BetaIntegrable 1 (fun _ : ℝ ↦ c) (1 / 4) (3 / 4) :=
    betaIntegrable_of_continuousOn_Icc hβ hsub continuousOn_const
  have hint_diag :
      BetaIntegrable 1 (fun s ↦ conjugateGreensKernel (1 / 2) s s) (1 / 4) (3 / 4) := by
    refine betaIntegrable_of_continuousOn_Icc hβ hsub ?_
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) (Icc (1 / 4) (3 / 4)) :=
      ContinuousOn.rpow_const continuousOn_id (fun s hs ↦ Or.inl (lt_of_lt_of_le h14 hs.1).ne')
    have hmul :
        ContinuousOn (fun s : ℝ ↦ (1 / (1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) * (1 - s ^ (1 / 2 : ℝ)))
          (Icc (1 / 4) (3 / 4)) :=
      (continuousOn_const.mul hcont).mul (continuousOn_const.sub hcont)
    refine hmul.congr fun s _ ↦ ?_
    rw [conjugateGreensKernel_diag]
  have hpt : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4 : ℝ), c ≤ conjugateGreensKernel (1 / 2) s s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le h14 hs.1
    have hs_lo : (1 / 4 : ℝ) ≤ s ^ (1 / 2 : ℝ) := by
      have h1 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (1 / 4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge h14 (by norm_num) (by norm_num)
      exact le_trans h1 (Real.rpow_le_rpow h14.le hs.1 hα.le)
    have hs_hi : s ^ (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hs_pos.le hs.2 hα.le
    rw [conjugateGreensKernel_diag]
    have hhalf : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hhalf]
    dsimp only [c]
    nlinarith
  have hmono :
      betaIntegral 1 (fun _ : ℝ ↦ c) (1 / 4) (3 / 4) ≤
        betaIntegral 1 (fun s ↦ conjugateGreensKernel (1 / 2) s s) (1 / 4) (3 / 4) :=
    betaIntegral_mono_on h14.le hsub hint_const hint_diag hpt
  have hconst_val :
      betaIntegral 1 (fun _ : ℝ ↦ c) (1 / 4) (3 / 4) = c * (1 / 2) := by
    have heq :
        betaIntegral 1 (fun _ : ℝ ↦ c) (1 / 4) (3 / 4) =
          c * betaIntegral 1 (fun s : ℝ ↦ s ^ (0 : ℝ)) (1 / 4) (3 / 4) := by
      rw [← betaIntegral_const_mul]
      simp
    rw [heq, betaIntegral_rpow_Icc h14.le hsub (by norm_num)]
    norm_num
  have hint_pos :
      0 < betaIntegral 1 (fun s ↦ conjugateGreensKernel (1 / 2) s s) (1 / 4) (3 / 4) := by
    linarith
  have hlhs_pos :
      0 < (1 - (3 / 4 : ℝ) ^ (1 / 2 : ℝ)) *
        betaIntegral 1 (fun s ↦ conjugateGreensKernel (1 / 2) s s) (1 / 4) (3 / 4) :=
    mul_pos hfac_pos hint_pos
  have hinv : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [hinv] at hrep
  linarith

end Papers.arxiv_1411_5622
