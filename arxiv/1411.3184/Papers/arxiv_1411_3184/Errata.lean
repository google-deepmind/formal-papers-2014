/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ALzaki Fadlallah, "Linear elliptic system
   with nonlinear boundary conditions without Landesman-Lazer conditions", arXiv:1411.3184 (v1),
   https://arxiv.org/abs/1411.3184. Original paper copyright (c) 2014 ALzaki Fadlallah, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_3184.Defs

import PaperLib.Analysis.EllipticBoundarySystems.NeumannBoundedness
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Formal Counterexamples for the Section 2 Potential-Matrix Scope

This module proves, under standard Lean axioms, two machine-checked counterexamples on the smooth
planar unit disk $\Omega = B(0, 1) \subseteq \mathbb{R}^2$ clarifying the scope of $A(x)$ in
Section 2 of ALzaki Fadlallah (`arXiv:1411.3184v1`, lines 43, 68--72, 209--241, 288):

* `Papers.«arxiv-1411.3184».not_exists_weakSolution_posSemidef_counterexample`: for smooth positive
  semidefinite $A(x) = \mathrm{diag}(1, 0)$ (failing `(A2)`), there exist $g, \varphi$ satisfying
  `(G1)`, `(G3)`, and `(G4)` ($\deg(\varphi) = 2$) with **no** weak solution for $h = 0$.
* `Papers.«arxiv-1411.3184».coercive_neumann_nonzero_mean_solvable`: for coercive $A(x) = I_1$
  satisfying `(A1)` and `(A2)`, constant datum $h \equiv 1$ has $P h \neq 0$ yet $L u = h$ ($g = 0$)
  admits a unique weak solution, and $\ker L = \{0\}$. See `Papers/arxiv-1411.3184/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix NNReal

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev surfMeas2 (Ω : Opens E2) : Measure E2 := euclideanSurfaceMeasure (Ω : Set E2)
private abbrev tr2 {Ω : Opens E2} (hΩ : IsBoundedLipschitzDomain (Ω : Set E2)) :=
  frontierTraceEuclidL zero_lt_two hΩ
private abbrev diag10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

section PosSemidefCounterexample

private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma toLp2_eq_smul_single (a b : ℝ) : (WithLp.toLp 2 ![a, b] : E2) =
    a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp

private lemma contDiff_proj2 (i : Fin 2) : ContDiff ℝ ∞ (fun z : E2 ↦ z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff

private def counterPhi (z : E2) : E2 := WithLp.toLp 2 ![2 * z 0 * z 1, z 1 ^ 2 - z 0 ^ 2]
private def counterNumer (M : ℝ) (w : E2) : E2 :=
  WithLp.toLp 2 ![2 * w 0 * w 1, w 1 ^ 2 + M - w 0 ^ 2]
private def counterG (M : ℝ) (w : E2) : E2 := (1 + M + ‖w‖ ^ 2)⁻¹ • counterNumer M w

private lemma norm_counterPhi (z : E2) : ‖counterPhi z‖ = ‖z‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), norm_sq_fin2, norm_sq_fin2]
  dsimp only [counterPhi]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma contDiff_counterPhi : ContDiff ℝ ∞ counterPhi := by
  rw [show counterPhi = fun z ↦ (2 * z 0 * z 1) • EuclideanSpace.single 0 1 +
      (z 1 ^ 2 - z 0 ^ 2) • EuclideanSpace.single 1 1 from funext fun _ ↦ toLp2_eq_smul_single _ _]
  exact (((contDiff_const.mul (contDiff_proj2 0)).mul (contDiff_proj2 1)).smul contDiff_const).add
    ((((contDiff_proj2 1).pow 2).sub ((contDiff_proj2 0).pow 2)).smul contDiff_const)

private lemma norm_counterNumer_sq (M : ℝ) (w : E2) :
    ‖counterNumer M w‖ ^ 2 = (‖w‖ ^ 2 - M) ^ 2 + 4 * M * w 1 ^ 2 := by
  rw [norm_sq_fin2, norm_sq_fin2]; dsimp only [counterNumer]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma norm_counterG_le_one {M : ℝ} (hM : 0 ≤ M) (w : E2) : ‖counterG M w‖ ≤ 1 := by
  have hden_pos : 0 < 1 + M + ‖w‖ ^ 2 := by positivity
  have hnum_le : ‖counterNumer M w‖ ≤ 1 + M + ‖w‖ ^ 2 := le_of_sq_le_sq
    (by rw [norm_counterNumer_sq, norm_sq_fin2]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    hden_pos.le
  dsimp only [counterG]
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_le_iff₀ hden_pos,
    mul_one]

private lemma satisfiesG1_counterG {M : ℝ} (hM : 0 ≤ M) : SatisfiesG1 (counterG M) := by
  rw [satisfiesG1_iff]
  have hden_pos : ∀ w : E2, 0 < 1 + M + ‖w‖ ^ 2 := fun _ ↦ by positivity
  have hg_cd : ContDiff ℝ ∞ (counterG M) := by
    rw [show counterG M = fun w ↦ (1 + M + (w 0 ^ 2 + w 1 ^ 2))⁻¹ •
        ((2 * w 0 * w 1) • EuclideanSpace.single 0 1 +
          (w 1 ^ 2 + M - w 0 ^ 2) • EuclideanSpace.single 1 1) from funext fun w ↦ by
      dsimp only [counterG, counterNumer]; rw [norm_sq_fin2 w, toLp2_eq_smul_single]]
    refine ((contDiff_const.add (((contDiff_proj2 0).pow 2).add ((contDiff_proj2 1).pow 2))).inv
      fun w ↦ ?_).smul
      ((((contDiff_const.mul (contDiff_proj2 0)).mul (contDiff_proj2 1)).smul contDiff_const).add
        (((((contDiff_proj2 1).pow 2).add contDiff_const).sub
          ((contDiff_proj2 0).pow 2)).smul contDiff_const))
    have h := hden_pos w; rw [norm_sq_fin2] at h; exact h.ne'
  refine ⟨hg_cd.of_le (by norm_num), ⟨1, norm_counterG_le_one hM⟩,
    Real.sqrt (M + 1), fun w hw hg0 ↦ ?_⟩
  have hsq_ge : M + 1 ≤ ‖w‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2; rwa [Real.sq_sqrt (by positivity)] at h1
  have hnum_pos : 0 < ‖counterNumer M w‖ ^ 2 := by
    rw [norm_counterNumer_sq]; nlinarith [sq_nonneg (w 1)]
  rcases smul_eq_zero.mp hg0 with hinv0 | hnum0
  · exact (inv_ne_zero (hden_pos w).ne') hinv0
  · rw [hnum0, norm_zero, zero_pow two_ne_zero] at hnum_pos; exact lt_irrefl 0 hnum_pos

private lemma norm_unit_sub_unit_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u c : E} (hu : u ≠ 0) (hc : c ≠ 0) : ‖‖u‖⁻¹ • u - ‖c‖⁻¹ • c‖ ≤ 2 * ‖u - c‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hdecomp : ‖u‖⁻¹ • u - ‖c‖⁻¹ • c =
      ‖u‖⁻¹ • (u - c) + (‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c) := by
    rw [smul_sub, smul_smul, show ‖u‖⁻¹ * (‖c‖ - ‖u‖) * ‖c‖⁻¹ = ‖u‖⁻¹ - ‖c‖⁻¹ by
      field_simp [hu_pos.ne', hc_pos.ne'], sub_smul]; abel
  have h1 : ‖‖u‖⁻¹ • (u - c)‖ = ‖u - c‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c)‖ ≤ ‖u - c‖ / ‖u‖ := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_pos.ne', mul_one,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hu_pos, inv_mul_eq_div, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u c) hu_pos.le
  exact (hdecomp ▸ norm_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by ring))

private lemma satisfiesG3_counterG {M : ℝ} (hM : 0 < M) :
    SatisfiesG3 (counterG M) counterPhi := by
  rw [satisfiesG3_iff]; intro ε hε; refine ⟨2 * M / ε + M + 2, fun r hr z hz ↦ ?_⟩
  have h2M_pos : 0 < 2 * M / ε := by positivity
  have hr_pos : 0 < r := by linarith
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hrz_norm : ‖r • z‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hz_norm, mul_one]
  have hφz_norm : ‖counterPhi z‖ = 1 := by rw [norm_counterPhi, hz_norm, one_pow]
  have hgap : 2 * M / ε + 1 ≤ r ^ 2 - M := by nlinarith
  have hu_lb : r ^ 2 - M ≤ ‖counterNumer M (r • z)‖ := le_of_sq_le_sq
    (by rw [norm_counterNumer_sq, hrz_norm]; nlinarith [sq_nonneg ((r • z) 1)]) (norm_nonneg _)
  have hu_pos : 0 < ‖counterNumer M (r • z)‖ := by linarith
  have hunit_g : ‖counterG M (r • z)‖⁻¹ • counterG M (r • z) =
      ‖counterNumer M (r • z)‖⁻¹ • counterNumer M (r • z) := by
    let c : ℝ := (1 + M + ‖r • z‖ ^ 2)⁻¹
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    change ‖c • counterNumer M (r • z)‖⁻¹ • (c • counterNumer M (r • z)) = _
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_inv, smul_smul]
    congr 1; field_simp [hc_pos.ne', hu_pos.ne']
  have hunit_φ : ‖r ^ 2 • counterPhi z‖⁻¹ • (r ^ 2 • counterPhi z) = counterPhi z := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), hφz_norm, mul_one, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_smul]
  have hdiff_norm : ‖counterNumer M (r • z) - r ^ 2 • counterPhi z‖ = M := by
    rw [show counterNumer M (r • z) - r ^ 2 • counterPhi z = M • EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp [counterNumer, counterPhi] <;> ring,
      norm_smul, PiLp.norm_single, Real.norm_of_nonneg hM.le]; norm_num
  rw [hunit_g, ← hunit_φ]
  have hbd := norm_unit_sub_unit_le' (norm_ne_zero_iff.mp hu_pos.ne')
    (smul_ne_zero (pow_ne_zero 2 hr_pos.ne') (norm_ne_zero_iff.mp (by rw [hφz_norm]; norm_num)))
  rw [hdiff_norm] at hbd
  have hlt : 2 * M / (2 * M / ε + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : (2 * M / ε + 1) * ε = 2 * M + ε := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hε.ne']
    linarith
  exact hbd.trans_lt ((div_le_div₀ (by positivity) le_rfl (by positivity)
    (hgap.trans hu_lb)).trans_lt hlt)

private lemma hasFDerivAt_counterPhi_of_fst_zero {x : E2} (hx0 : x 0 = 0) :
    HasFDerivAt counterPhi ((2 * x 1) • ContinuousLinearMap.id ℝ E2) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp_rw [show ∀ h : E2, counterPhi (x + h) - counterPhi x -
      ((2 * x 1) • ContinuousLinearMap.id ℝ E2) h = counterPhi h from fun h ↦ by
    ext i; fin_cases i <;> simp [counterPhi, hx0] <;> ring]
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E2) hc] with h hh
  rw [mem_ball_zero_iff] at hh; rw [norm_counterPhi, sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma satisfiesG4_counterPhi : SatisfiesG4 counterPhi := by
  have hcont : ContinuousOn counterPhi (sphere (0 : E2) 1) :=
    contDiff_counterPhi.continuous.continuousOn
  have hmap : MapsTo counterPhi (sphere (0 : E2) 1) (sphere (0 : E2) 1) := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [norm_counterPhi, hz, one_pow]
  rw [satisfiesG4_iff_sphereDegree hcont hmap,
    ← BrouwerDegree.brouwerDegree_radial_eq_sphereDegree counterPhi hcont hmap zero_lt_one]
  let φ_rad : E2 → E2 := fun w ↦ ‖w‖ • counterPhi (‖w‖⁻¹ • w)
  have hrad_cont : ContinuousOn φ_rad (closure (ball (0 : E2) 1)) := fun w _ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw0 : w = 0
    · subst hw0
      rw [ContinuousAt, show φ_rad 0 = 0 by simp [φ_rad], tendsto_iff_norm_sub_tendsto_zero]
      have hn : ∀ y : E2, ‖φ_rad y - 0‖ = ‖y‖ := fun y ↦ by
        rw [sub_zero]; by_cases hy : y = 0
        · simp [φ_rad, hy]
        · have hS : ‖y‖⁻¹ • y ∈ sphere (0 : E2) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
          rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.mp (hmap hS), mul_one]
      simpa only [hn, norm_zero] using continuous_norm.tendsto (0 : E2)
    · exact continuous_norm.continuousAt.smul (contDiff_counterPhi.continuous.continuousAt.comp
        ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw0)).smul continuousAt_id))
  have hdeg_eq1 : brouwerDegree φ_rad (ball 0 1) 0 = brouwerDegree counterPhi (ball 0 1) 0 := by
    refine brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball hrad_cont
      contDiff_counterPhi.continuous.continuousOn fun t _ x hx heq ↦ ?_
    have hxS : x ∈ sphere (0 : E2) 1 := frontier_ball_subset_sphere hx
    have hrad_x : φ_rad x = counterPhi x := by
      dsimp only [φ_rad]; rw [mem_sphere_zero_iff_norm.mp hxS, inv_one, one_smul, one_smul]
    rw [hrad_x, ← add_smul, sub_add_cancel, one_smul] at heq
    have hφx : ‖counterPhi x‖ = 1 := mem_sphere_zero_iff_norm.mp (hmap hxS)
    rw [heq, norm_zero] at hφx; norm_num at hφx
  let q : E2 := WithLp.toLp 2 ![0, 1 / 4]
  have hq_norm : ‖q‖ = 1 / 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg q) (by norm_num), norm_sq_fin2]; dsimp [q]; norm_num
  have hdeg_eq2 :
      brouwerDegree counterPhi (ball 0 1) 0 = brouwerDegree counterPhi (ball 0 1) q := by
    rw [← brouwerDegree_sub_const counterPhi (ball 0 1) q]
    refine brouwerDegree_eq_of_norm_sub_lt isOpen_ball isBounded_ball
      contDiff_counterPhi.continuous.continuousOn
      (contDiff_counterPhi.continuous.sub continuous_const).continuousOn fun x hx ↦ ?_
    have hφx : ‖counterPhi x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hmap (frontier_ball_subset_sphere hx))
    rw [show (counterPhi x - q) - counterPhi x = -q by abel, norm_neg, sub_zero, hq_norm, hφx]
    norm_num
  let w_pos : E2 := WithLp.toLp 2 ![0, 1 / 2]; let w_neg : E2 := WithLp.toLp 2 ![0, -(1 / 2)]
  have hw_ne : w_pos ≠ w_neg := fun h ↦ by
    have h1 := congrArg (fun v : E2 ↦ v 1) h; dsimp [w_pos, w_neg] at h1; norm_num at h1
  have hzeros_iff : ∀ x : E2, (x ∈ ball (0 : E2) 1 ∧ counterPhi x = q) ↔
      x = w_pos ∨ x = w_neg := fun x ↦ by
    constructor
    · rintro ⟨_, hφx⟩
      have h0 := congrArg (fun v : E2 ↦ v 0) hφx; have h1 := congrArg (fun v : E2 ↦ v 1) hφx
      dsimp only [counterPhi, q] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hx0 : x 0 = 0 := by
        rcases mul_eq_zero.mp h0 with h20 | hx1 <;> [linarith; nlinarith [sq_nonneg (x 0)]]
      rcases mul_eq_zero.mp (show (x 1 - 1 / 2) * (x 1 + 1 / 2) = 0 by nlinarith [h1, hx0])
        with hp | hn
      · left; ext i; fin_cases i <;> [exact hx0; (dsimp [w_pos]; linarith)]
      · right; ext i; fin_cases i <;> [exact hx0; (dsimp [w_neg]; linarith)]
    · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin2]
        dsimp [w_pos]; norm_num
      · ext i; fin_cases i <;> (dsimp [counterPhi, w_pos, q]; norm_num)
      · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin2]
        dsimp [w_neg]; norm_num
      · ext i; fin_cases i <;> (dsimp [counterPhi, w_neg, q]; norm_num)
  have hq_front : q ∉ counterPhi '' frontier (ball (0 : E2) 1) := by
    rintro ⟨x, hx, hφx⟩
    have hφ1 : ‖counterPhi x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hmap (frontier_ball_subset_sphere hx))
    rw [hφx, hq_norm] at hφ1; norm_num at hφ1
  let f' : E2 → E2 →L[ℝ] E2 := fun x ↦ (2 * x 1) • ContinuousLinearMap.id ℝ E2
  have hf'_det : ∀ x : E2, (f' x).det = (2 * x 1) ^ 2 := fun x ↦ by
    rw [ContinuousLinearMap.det, show (f' x).toLinearMap = (2 * x 1) • LinearMap.id by ext y; rfl,
      LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
  have hderiv : ∀ x ∈ ball (0 : E2) 1, counterPhi x = q → HasFDerivAt counterPhi (f' x) x :=
    fun x hx hφx ↦ by
      rcases (hzeros_iff x).mp ⟨hx, hφx⟩ with rfl | rfl <;>
        exact hasFDerivAt_counterPhi_of_fst_zero rfl
  have hdet_ne : ∀ x ∈ ball (0 : E2) 1, counterPhi x = q → (f' x).det ≠ 0 := fun x hx hφx ↦ by
    rw [hf'_det]
    rcases (hzeros_iff x).mp ⟨hx, hφx⟩ with rfl | rfl <;> (dsimp [w_pos, w_neg]; norm_num)
  have hdeg_val : brouwerDegree counterPhi (ball 0 1) q = 2 := by
    rw [brouwerDegree_eq_sum_sign_det isOpen_ball isBounded_ball
      contDiff_counterPhi.continuous.continuousOn hq_front hderiv hdet_ne]
    have hfinset : (finite_zeros_of_hasFDerivAt isOpen_ball isBounded_ball
        contDiff_counterPhi.continuous.continuousOn hq_front hderiv hdet_ne).toFinset =
        {w_pos, w_neg} := by
      ext x; simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]; exact hzeros_iff x
    rw [hfinset, Finset.sum_pair hw_ne, hf'_det w_pos, hf'_det w_neg]
    dsimp [w_pos, w_neg]; norm_num
  rw [hdeg_eq1, hdeg_eq2, hdeg_val]; decide

private lemma counterG_snd_ge {M : ℝ} (hM : 2 ≤ M) (w : E2) :
    1 / 5 - (12 / (5 * M)) * (w 0) ^ 2 ≤ counterG M w 1 := by
  have hM_pos : 0 < M := by linarith
  have hden_pos : 0 < 1 + M + w 0 ^ 2 + w 1 ^ 2 := by positivity
  rw [show counterG M w 1 = (w 1 ^ 2 + M - w 0 ^ 2) / (1 + M + w 0 ^ 2 + w 1 ^ 2) by
    dsimp only [counterG, counterNumer]; rw [norm_sq_fin2, PiLp.smul_apply, smul_eq_mul,
      inv_mul_eq_div]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring]
  by_cases hw0 : w 0 ^ 2 ≤ M / 2
  · have hnn : 0 ≤ (12 / (5 * M)) * w 0 ^ 2 := by positivity
    have hge : 1 / 5 ≤ (w 1 ^ 2 + M - w 0 ^ 2) / (1 + M + w 0 ^ 2 + w 1 ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith [sq_nonneg (w 1)]
    linarith
  · push Not at hw0
    have hm1 : (-1 : ℝ) ≤ (w 1 ^ 2 + M - w 0 ^ 2) / (1 + M + w 0 ^ 2 + w 1 ^ 2) := by
      rw [le_div_iff₀ hden_pos]; nlinarith [sq_nonneg (w 1)]
    have h2 := mul_lt_mul_of_pos_left (show M < 2 * w 0 ^ 2 by linarith)
      (by positivity : 0 < 12 / (5 * M))
    have hc : (12 / (5 * M)) * M = 12 / 5 := by field_simp [hM_pos.ne']
    linarith

private lemma abs_le_inv_mul_sq_add {K : ℝ} (hK : 0 < K) (y : ℝ) :
    |y| ≤ (2 * K)⁻¹ * y ^ 2 + K / 2 := by
  have h1 : 0 ≤ (2 * K)⁻¹ * (|y| - K) ^ 2 := by positivity
  have h2 : (2 * K)⁻¹ * (|y| - K) ^ 2 = (2 * K)⁻¹ * y ^ 2 + K / 2 - |y| := by
    rw [sub_sq, sq_abs]; field_simp [hK.ne']; ring
  linarith

private lemma le_of_le_half_add {a b : ℝ} (h : a ≤ (1 / 2) * a + b / 2) : a ≤ b := by linarith

private lemma integrable_sq_lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : Lp ℝ 2 μ) :
    Integrable (fun x ↦ ((w : α → ℝ) x) ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).norm.integrable_sq

private lemma integral_sq_lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : Lp ℝ 2 μ) :
    ∫ x, ((w : α → ℝ) x) ^ 2 ∂μ = ‖w‖ ^ 2 := by
  have hsq := L2.inner_def (𝕜 := ℝ) w w; rw [real_inner_self_eq_norm_sq] at hsq; rw [hsq]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma integral_abs_lp2_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (w : Lp ℝ 2 μ) {K : ℝ} (hK : 0 < K) :
    ∫ x, |(w : α → ℝ) x| ∂μ ≤ (2 * K)⁻¹ * ‖w‖ ^ 2 + (K / 2) * (μ univ).toReal := by
  have hsq := integrable_sq_lp2 w
  calc ∫ x, |(w : α → ℝ) x| ∂μ
      ≤ ∫ x, ((2 * K)⁻¹ * ((w : α → ℝ) x) ^ 2 + K / 2) ∂μ :=
        integral_mono (((Lp.memLp w).integrable one_le_two).abs)
          ((hsq.const_mul _).add (integrable_const _)) fun _ ↦ abs_le_inv_mul_sq_add hK _
    _ = (2 * K)⁻¹ * ‖w‖ ^ 2 + (K / 2) * (μ univ).toReal := by
        rw [integral_add (hsq.const_mul _) (integrable_const _), integral_const_mul,
          integral_sq_lp2, integral_const, Measure.real_def, smul_eq_mul]; ring

private lemma integral_const_sub_sq_lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (w : Lp ℝ 2 μ) (a b : ℝ) :
    ∫ x, (a - b * ((w : α → ℝ) x) ^ 2) ∂μ = a * (μ univ).toReal - b * ‖w‖ ^ 2 := by
  have hsq := integrable_sq_lp2 w
  rw [integral_sub (integrable_const a) (hsq.const_mul b), integral_const, integral_const_mul,
    integral_sq_lp2, Measure.real_def, smul_eq_mul, mul_comm (μ univ).toReal]

private lemma zero_fn_apply {α : Type*} {k : ℕ} (y : α) (i : Fin k) :
    (0 : α → EuclideanSpace ℝ (Fin k)) y i = 0 := by rw [Pi.zero_apply, PiLp.zero_apply]

private lemma neg_mul_le_abs {a b : ℝ} (ha : |a| ≤ 1) : (-a) * b ≤ |b| :=
  (le_abs_self _).trans (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg b) ha)

private def embedFirstH1 {Ω : Opens E2} (hfin : volume (Ω : Set E2) < ⊤)
    (w : W1p volume Ω 2) : SystemH1 Ω 2 := WithLp.toLp 2 ![w, constW1p hfin 0]

private lemma embedFirstH1_fst {Ω : Opens E2} (hfin : volume (Ω : Set E2) < ⊤)
    (w : W1p volume Ω 2) : embedFirstH1 hfin w 0 = w := by
  dsimp only [embedFirstH1]; simp only [Matrix.cons_val_zero]

private lemma embedFirstH1_snd {Ω : Opens E2} (hfin : volume (Ω : Set E2) < ⊤)
    (w : W1p volume Ω 2) : embedFirstH1 hfin w 1 = constW1p hfin 0 := by
  dsimp only [embedFirstH1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

private lemma diag10_lhs_embedFirst {Ω : Opens E2} (hfin : volume (Ω : Set E2) < ⊤)
    (u : SystemH1 Ω 2) :
    (∑ i : Fin 2, ⟪W1p.gradient (u i), W1p.gradient (embedFirstH1 hfin (u 0) i)⟫_ℝ) +
      (∫ x in (Ω : Set E2), ∑ i : Fin 2, ∑ j : Fin 2,
        diag10 i j * W1p.value (u j) x * W1p.value (embedFirstH1 hfin (u 0) i) x) = ‖u 0‖ ^ 2 := by
  have hg_sum : (∑ i : Fin 2, ⟪W1p.gradient (u i), W1p.gradient (embedFirstH1 hfin (u 0) i)⟫_ℝ) =
      ‖W1p.gradient (u 0)‖ ^ 2 := by
    rw [Fin.sum_univ_two, embedFirstH1_fst, embedFirstH1_snd, gradient_constW1p, inner_zero_right,
      add_zero, real_inner_self_eq_norm_sq]
  have hv_sum : (∫ x in (Ω : Set E2), ∑ i : Fin 2, ∑ j : Fin 2,
      diag10 i j * W1p.value (u j) x * W1p.value (embedFirstH1 hfin (u 0) i) x) =
      ‖W1p.value (u 0)‖ ^ 2 := by
    rw [← integral_sq_lp2 (W1p.value (u 0))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [diag10]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, embedFirstH1_fst,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ zero_ne_one,
      Matrix.diagonal_apply_ne _ one_ne_zero, Matrix.diagonal_apply_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hg_sum, hv_sum, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm]

private lemma norm_clm_sq_le {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : E) :
    ‖T x‖ ^ 2 ≤ (‖T‖ ^ 2 + 1) * ‖x‖ ^ 2 :=
  (((pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2).trans_eq (mul_pow _ _ 2)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))

private lemma diag10_rhs_embedFirst {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) (hfin : volume (Ω : Set E2) < ⊤)
    (M : ℝ) (u : SystemH1 Ω 2) :
    ∫ x, ∑ i : Fin 2,
      ((0 : E2 → E2) x i - counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) i) *
        (tr2 hΩ_lip (embedFirstH1 hfin (u 0) i) : E2 → ℝ) x ∂surfMeas2 Ω =
      ∫ x, (-counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
        (tr2 hΩ_lip (u 0) : E2 → ℝ) x ∂surfMeas2 Ω := by
  have htr0 : (tr2 hΩ_lip (embedFirstH1 hfin (u 0) 1) : E2 → ℝ) =ᵐ[surfMeas2 Ω] fun _ ↦ 0 :=
    (frontierTraceEuclidL_constW1p_ae zero_lt_two hΩ_lip hfin 0).mono fun x hx ↦
      (congrArg (fun w : Lp ℝ 2 (surfMeas2 Ω) ↦ (w : E2 → ℝ) x)
        (congrArg (tr2 hΩ_lip) (embedFirstH1_snd hfin (u 0)))).trans hx
  have htr_v0 : ∀ x : E2, (tr2 hΩ_lip (embedFirstH1 hfin (u 0) 0) : E2 → ℝ) x =
      (tr2 hΩ_lip (u 0) : E2 → ℝ) x := fun x ↦
    congrArg (fun w : Lp ℝ 2 (surfMeas2 Ω) ↦ (w : E2 → ℝ) x)
      (congrArg (tr2 hΩ_lip) (embedFirstH1_fst hfin (u 0)))
  refine integral_congr_ae (htr0.mono fun x hx ↦ ?_)
  have hs0 := congrArg₂ (· * ·)
    ((congrArg (· - _) (zero_fn_apply (k := 2) x 0)).trans
      (zero_sub (counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0))) (htr_v0 x)
  have hs1 : ((0 : E2 → E2) x 1 -
      counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1) *
      (tr2 hΩ_lip (embedFirstH1 hfin (u 0) 1) : E2 → ℝ) x = 0 :=
    (congrArg (_ * ·) hx).trans (mul_zero _)
  exact (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) hs0 hs1).trans (add_zero _))

private lemma algebraic_tr_sq_bound {K S nu0 nf0 : ℝ} (hK : 0 < K)
    (hf : nf0 ^ 2 ≤ K * nu0 ^ 2) (hu : nu0 ^ 2 ≤ (2 * K)⁻¹ * nf0 ^ 2 + (K / 2) * S) :
    nf0 ^ 2 ≤ K ^ 2 * S := by
  have h1 : (2 * K)⁻¹ * nf0 ^ 2 + (K / 2) * S ≤ (1 / 2) * nu0 ^ 2 + (K * S) / 2 :=
    (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _).trans_eq
      (by field_simp [hK.ne'])
  have h2 : nu0 ^ 2 ≤ K * S := le_of_le_half_add (hu.trans h1)
  exact (hf.trans (mul_le_mul_of_nonneg_left h2 hK.le)).trans_eq (by ring)

private lemma diag10_norm_tr_u0_sq_le {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) {M : ℝ} (hM_nn : 0 ≤ M) {u : SystemH1 Ω 2}
    (hu_sol : IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ diag10) (counterG M) 0 u) :
    ‖tr2 hΩ_lip (u 0)‖ ^ 2 ≤ (‖tr2 hΩ_lip‖ ^ 2 + 1) ^ 2 * (surfMeas2 Ω univ).toReal := by
  have hfin : volume (Ω : Set E2) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ_lip).1.measure_lt_top
  have hsurf_fin : IsFiniteMeasure (surfMeas2 Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ_lip
  have hK_pos : 0 < ‖tr2 hΩ_lip‖ ^ 2 + 1 := by positivity
  have hu := (isWeakEllipticNeumannSolution_iff zero_lt_two hΩ_lip
    (fun _ ↦ diag10) (counterG M) 0 u).mp hu_sol (embedFirstH1 hfin (u 0))
  have hg0_bd : ∀ w : E2, |counterG M w 0| ≤ 1 := fun w ↦ by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (counterG M w) 0).trans (norm_counterG_le_one hM_nn w)
  obtain ⟨f₀, hf₀_def⟩ : ∃ f₀ : Lp ℝ 2 (surfMeas2 Ω), f₀ = tr2 hΩ_lip (u 0) := ⟨_, rfl⟩
  have hprod_le : ∫ x, (-counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
        (f₀ : E2 → ℝ) x ∂surfMeas2 Ω ≤ ∫ x, |(f₀ : E2 → ℝ) x| ∂surfMeas2 Ω := by
    by_cases hint_p : Integrable
        (fun x ↦ (-counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
          (f₀ : E2 → ℝ) x) (surfMeas2 Ω)
    · exact integral_mono hint_p ((Lp.memLp f₀).integrable one_le_two).abs
        fun _ ↦ neg_mul_le_abs (hg0_bd _)
    · exact (integral_undef hint_p).trans_le (integral_nonneg fun _ ↦ abs_nonneg _)
  have hint_eq : ∫ x, (-counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
        (tr2 hΩ_lip (u 0) : E2 → ℝ) x ∂surfMeas2 Ω =
      ∫ x, (-counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
        (f₀ : E2 → ℝ) x ∂surfMeas2 Ω :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (_ * ·) (congrArg (fun w : Lp ℝ 2 (surfMeas2 Ω) ↦ (w : E2 → ℝ) x) hf₀_def.symm))
  have hu_le : ‖u 0‖ ^ 2 ≤ (2 * (‖tr2 hΩ_lip‖ ^ 2 + 1))⁻¹ * ‖f₀‖ ^ 2 +
      ((‖tr2 hΩ_lip‖ ^ 2 + 1) / 2) * (surfMeas2 Ω univ).toReal :=
    ((((diag10_lhs_embedFirst hfin u).symm.trans hu).trans
      (diag10_rhs_embedFirst hΩ_lip hfin M u)).trans hint_eq).le.trans
      (hprod_le.trans (integral_abs_lp2_le f₀ hK_pos))
  have hf_le : ‖f₀‖ ^ 2 ≤ (‖tr2 hΩ_lip‖ ^ 2 + 1) * ‖u 0‖ ^ 2 :=
    (congrArg (fun w ↦ ‖w‖ ^ 2) hf₀_def).trans_le (norm_clm_sq_le (tr2 hΩ_lip) (u 0))
  exact (congrArg (fun w ↦ ‖w‖ ^ 2) hf₀_def.symm).trans_le
    (algebraic_tr_sq_bound hK_pos hf_le hu_le)

private lemma diag10_snd_integral_zero {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) {M : ℝ} {u : SystemH1 Ω 2}
    (hu_sol : IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ diag10) (counterG M) 0 u) :
    ∫ x, counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1 ∂surfMeas2 Ω = 0 := by
  have hfin_vol : volume (Ω : Set E2) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ_lip).1.measure_lt_top
  let e₂ : E2 := WithLp.toLp 2 ![0, 1]
  have htest2 := (isWeakEllipticNeumannSolution_iff zero_lt_two hΩ_lip
    (fun _ ↦ diag10) (counterG M) 0 u).mp hu_sol (constSystemH1 hΩ_lip e₂)
  have hlhs2 : (∑ i : Fin 2, ⟪W1p.gradient (u i), W1p.gradient (constSystemH1 hΩ_lip e₂ i)⟫_ℝ) +
      (∫ x in (Ω : Set E2), ∑ i : Fin 2, ∑ j : Fin 2,
        diag10 i j * W1p.value (u j) x * W1p.value (constSystemH1 hΩ_lip e₂ i) x) = 0 := by
    have hg0 : (∑ i : Fin 2,
        ⟪W1p.gradient (u i), W1p.gradient (constSystemH1 hΩ_lip e₂ i)⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [constSystemH1_apply, gradient_constW1p, inner_zero_right]
    have hae0 : (W1p.value (constSystemH1 hΩ_lip e₂ 0) : E2 → ℝ) =ᵐ[volume.restrict (Ω : Set E2)]
        fun _ ↦ 0 := by rw [constSystemH1_apply]; exact value_constW1p_ae hfin_vol 0
    have hv0 : (∫ x in (Ω : Set E2), ∑ i : Fin 2, ∑ j : Fin 2,
        diag10 i j * W1p.value (u j) x * W1p.value (constSystemH1 hΩ_lip e₂ i) x) = 0 := by
      refine (integral_congr_ae (hae0.mono fun x hx ↦ ?_)).trans (integral_zero _ _)
      dsimp only [diag10]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hx, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ zero_ne_one, Matrix.diagonal_apply_ne _ one_ne_zero,
        Matrix.diagonal_apply_eq]
      simp -zeta only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hg0, hv0, add_zero]
  have htr_0 : (tr2 hΩ_lip (constSystemH1 hΩ_lip e₂ 0) : E2 → ℝ) =ᵐ[surfMeas2 Ω] fun _ ↦ 0 := by
    rw [constSystemH1_apply]; exact frontierTraceEuclidL_constW1p_ae zero_lt_two hΩ_lip hfin_vol 0
  have htr_1 : (tr2 hΩ_lip (constSystemH1 hΩ_lip e₂ 1) : E2 → ℝ) =ᵐ[surfMeas2 Ω] fun _ ↦ 1 := by
    rw [constSystemH1_apply]; exact frontierTraceEuclidL_constW1p_ae zero_lt_two hΩ_lip hfin_vol 1
  have hrhs2 : ∫ x, ∑ i : Fin 2, ((0 : E2 → E2) x i -
      counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) i) *
        (tr2 hΩ_lip (constSystemH1 hΩ_lip e₂ i) : E2 → ℝ) x ∂surfMeas2 Ω =
      -∫ x, counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1 ∂surfMeas2 Ω := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [htr_0, htr_1] with x hx0 hx1
    have ht0 : ((0 : E2 → E2) x 0 -
        counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) *
        (tr2 hΩ_lip (constSystemH1 hΩ_lip e₂ 0) : E2 → ℝ) x = 0 :=
      (congrArg (_ * ·) hx0).trans (mul_zero _)
    have ht1 : ((0 : E2 → E2) x 1 -
        counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1) *
        (tr2 hΩ_lip (constSystemH1 hΩ_lip e₂ 1) : E2 → ℝ) x =
        -counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1 :=
      (congrArg₂ (· * ·)
        ((congrArg (· - _) (zero_fn_apply x 1)).trans (zero_sub _)) hx1).trans (mul_one _)
    exact (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) ht0 ht1).trans (zero_add _))
  exact neg_eq_zero.mp (hrhs2.symm.trans (htest2.symm.trans hlhs2))

private lemma not_exists_sol_diag10 {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) (hne : (Ω : Set E2).Nonempty) :
    ∃ g φ : E2 → E2, SatisfiesG1 g ∧ SatisfiesG3 g φ ∧ SatisfiesG4 φ ∧
      ¬ ∃ u : SystemH1 Ω 2, IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip
        (fun _ ↦ diag10) g 0 u := by
  have hsurf_fin : IsFiniteMeasure (surfMeas2 Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ_lip
  have hσ_pos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ_lip hne
  have hσ_univ : surfMeas2 Ω univ = surfMeas2 Ω (frontier (Ω : Set E2)) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = (surfMeas2 Ω univ).toReal := ⟨_, rfl⟩
  have hS_pos : 0 < S := by
    rw [hS_def, hσ_univ]; exact ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = ‖tr2 hΩ_lip‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max 2 (96 * K ^ 2) := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := hM_def ▸ le_max_left _ _
  have hM96 : 96 * K ^ 2 ≤ M := hM_def ▸ le_max_right _ _
  have hM_pos : 0 < M := by linarith
  refine ⟨counterG M, counterPhi, satisfiesG1_counterG hM_pos.le, satisfiesG3_counterG hM_pos,
    satisfiesG4_counterPhi, fun ⟨u, hu_sol⟩ ↦ ?_⟩
  have htr_sq_le : ‖tr2 hΩ_lip (u 0)‖ ^ 2 ≤ K ^ 2 * S := by
    rw [hK_def, hS_def]; exact diag10_norm_tr_u0_sq_le hΩ_lip hM_pos.le hu_sol
  have hint_g1_zero := diag10_snd_integral_zero hΩ_lip hu_sol
  obtain ⟨f₀, hf₀_def⟩ : ∃ f₀ : Lp ℝ 2 (surfMeas2 Ω), f₀ = tr2 hΩ_lip (u 0) := ⟨_, rfl⟩
  have hw_meas : AEStronglyMeasurable
      (fun x ↦ systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) (surfMeas2 Ω) := by
    obtain ⟨f₁, hf₁_def⟩ : ∃ f₁ : Lp ℝ 2 (surfMeas2 Ω), f₁ = tr2 hΩ_lip (u 1) := ⟨_, rfl⟩
    rw [show (fun x ↦ systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) = fun x ↦
        (f₀ : E2 → ℝ) x • EuclideanSpace.single 0 1 + (f₁ : E2 → ℝ) x • EuclideanSpace.single 1 1
        from funext fun x ↦ by
      ext i; fin_cases i <;> simp [systemTraceEval_apply, systemTraceL_apply, hf₀_def, hf₁_def]]
    exact ((Lp.aestronglyMeasurable f₀).smul_const _).add
      ((Lp.aestronglyMeasurable f₁).smul_const _)
  obtain ⟨hg_cd, ⟨Mg, hMg⟩, _⟩ := satisfiesG1_iff.mp (satisfiesG1_counterG hM_pos.le)
  have hg1_int : Integrable
      (fun x ↦ counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1)
      (surfMeas2 Ω) :=
    Integrable.of_bound (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp
      hg_cd.continuous).comp_aestronglyMeasurable hw_meas) Mg
      (Eventually.of_forall fun _ ↦ (PiLp.norm_apply_le _ 1).trans (hMg _))
  have hint_ge : ∫ x, ((1 / 5 : ℝ) - (12 / (5 * M)) * ((f₀ : E2 → ℝ) x) ^ 2) ∂surfMeas2 Ω ≤
      ∫ x, counterG M (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 1 ∂surfMeas2 Ω :=
    integral_mono ((integrable_const _).sub ((integrable_sq_lp2 f₀).const_mul _)) hg1_int fun x ↦ by
      have h := counterG_snd_ge hM2 (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x)
      rwa [systemTraceEval_apply, systemTraceL_apply, ← hf₀_def] at h
  have hint_eval : ∫ x, ((1 / 5 : ℝ) - (12 / (5 * M)) * ((f₀ : E2 → ℝ) x) ^ 2) ∂surfMeas2 Ω =
      (1 / 5) * S - (12 / (5 * M)) * ‖f₀‖ ^ 2 := by rw [integral_const_sub_sq_lp2 f₀, ← hS_def]
  have hsmall : (12 / (5 * M)) * ‖f₀‖ ^ 2 ≤ (1 / 40) * S := by
    rw [hf₀_def]
    have h1 := mul_le_mul_of_nonneg_left htr_sq_le (by positivity : 0 ≤ 12 / (5 * M))
    have hdiv : (12 * K ^ 2 * S) / (5 * M) ≤ (1 / 40) * S := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [hM96, hS_pos]
    exact h1.trans (hdiv.trans_eq' (by ring))
  exact lt_irrefl (0 : ℝ) (((by positivity : (0 : ℝ) < (7 / 40) * S).trans_eq (by ring :
    (7 / 40) * S = (1 / 5) * S - (1 / 40) * S)).trans_le
    ((sub_le_sub_left hsmall _).trans (hint_eval.symm.le.trans (hint_ge.trans_eq hint_g1_zero))))

/-- **Counterexample 1 (refutes Theorem 2.1 when $A(x)$ is merely positive
semidefinite)**: on the smooth planar unit disk $\Omega = B(0, 1) \subseteq \mathbb{R}^2$, for the
smooth positive semidefinite matrix potential $A(x) = \mathrm{diag}(1, 0)$ (which fails `(A2)`),
there exist $g, \varphi : \mathbb{R}^2 \to \mathbb{R}^2$ satisfying `(G1)`, `(G3)`, and `(G4)` such
that the nonlinear Neumann system with zero boundary forcing $h = 0$ ($\bar{h} = 0$) has **no**
weak solution in $H^1(\Omega; \mathbb{R}^2)$. -/
theorem not_exists_weakSolution_posSemidef_counterexample :
    ∃ (hΩ_ck : IsBoundedCkHolderDomain 2 1 (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (g φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      HasPosSemidefPotential (fun _ ↦ Matrix.diagonal ![1, 0])
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ¬ HasCoerciveMatrixPotential (fun _ ↦ Matrix.diagonal ![1, 0])
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ i j : Fin 2, ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      SatisfiesG1 g ∧ SatisfiesG3 g φ ∧ SatisfiesG4 φ ∧
      ¬ ∃ u : SystemH1 ⟨ball 0 1, isOpen_ball⟩ 2,
        IsWeakEllipticNeumannSolution (Ω := ⟨ball 0 1, isOpen_ball⟩) zero_lt_two
          hΩ_ck.isBoundedLipschitzDomain (fun _ ↦ Matrix.diagonal ![1, 0]) g 0 u := by
  have hΩ_ck : IsBoundedCkHolderDomain 2 1 (ball (0 : E2) 1) :=
    isBoundedCkHolderDomain_ball (d := 2) (k := 2) (γ := 1) le_rfl one_le_two zero_le_one
      le_rfl zero_lt_one 0
  obtain ⟨g, φ, hg1, hg3, hg4, hno⟩ :=
    not_exists_sol_diag10 (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain
      (nonempty_ball.mpr zero_lt_one)
  have hpsd : HasPosSemidefPotential (fun _ ↦ diag10) (ball (0 : E2) 1) :=
    hasPosSemidefPotential_iff.mpr <| Eventually.of_forall fun _ ↦
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnot_coerc : ¬ HasCoerciveMatrixPotential (fun _ ↦ diag10) (ball (0 : E2) 1) := fun hco ↦ by
    obtain ⟨_, ⟨E, _, _, hE_pos, hE_pd⟩, _⟩ := hasCoerciveMatrixPotential_iff.mp hco
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hE_pos.ne'
    have hdiag := (hE_pd x₀ hx₀).diag_pos (i := 1)
    dsimp only [diag10] at hdiag; rw [Matrix.diagonal_apply_eq] at hdiag; norm_num at hdiag
  exact ⟨hΩ_ck, g, φ, (convex_ball 0 1).isPreconnected, hpsd, hnot_coerc,
    fun _ _ ↦ contDiff_const, hg1, hg3, hg4, hno⟩

end PosSemidefCounterexample

section CoerciveFredholmCounterexample

private lemma real_inner_apply' (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sub_sq_add_eq_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g₁ g₂ : E) (f₁ f₂ : F)
    (h : (⟪g₁, g₁⟫_ℝ + ⟪f₁, f₁⟫_ℝ) - 2 * (⟪g₁, g₂⟫_ℝ + ⟪f₁, f₂⟫_ℝ) +
      (⟪g₂, g₂⟫_ℝ + ⟪f₂, f₂⟫_ℝ) = 0) : f₁ = f₂ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  have h1 : ‖g₁ - g₂‖ ^ 2 + ‖f₁ - f₂‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_sub_sq_real]; linarith
  have hf0 : ‖f₁ - f₂‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖g₁ - g₂‖]) (sq_nonneg _)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hf0

private def helmholtzForm1 (Ω : Opens E2) : SystemH1 Ω 1 →L[ℝ] SystemH1 Ω 1 →L[ℝ] ℝ :=
  let π₀ := PiLp.proj 2 (fun _ : Fin 1 ↦ W1p volume Ω 2) 0
  ((innerSL ℝ).bilinearComp (W1p.gradientL.comp π₀) (W1p.gradientL.comp π₀)) +
    ((innerSL ℝ).bilinearComp (W1p.valueL.comp π₀) (W1p.valueL.comp π₀))

private lemma helmholtzForm1_inner (Ω : Opens E2) (u v : SystemH1 Ω 1) :
    helmholtzForm1 Ω u v =
      ⟪W1p.gradient (u 0), W1p.gradient (v 0)⟫_ℝ + ⟪W1p.value (u 0), W1p.value (v 0)⟫_ℝ := by
  dsimp only [helmholtzForm1]
  simp only [add_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, W1p.gradientL_apply, W1p.valueL_apply, innerSL_apply_apply]

private lemma helmholtzForm1_apply (Ω : Opens E2) (u v : SystemH1 Ω 1) :
    helmholtzForm1 Ω u v = (∑ i : Fin 1, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) +
      ∫ x in (Ω : Set E2), ∑ i : Fin 1, ∑ j : Fin 1,
        (1 : Matrix (Fin 1) (Fin 1) ℝ) i j * W1p.value (u j) x * W1p.value (v i) x := by
  rw [helmholtzForm1_inner, Fin.sum_univ_one]; congr 1; rw [L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [real_inner_apply', Fin.sum_univ_one, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]

private lemma helmholtzForm1_self (Ω : Opens E2) (u : SystemH1 Ω 1) :
    helmholtzForm1 Ω u u = ‖u‖ ^ 2 := by
  rw [helmholtzForm1_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    add_comm]

private lemma helmholtzForm1_symm (Ω : Opens E2) (u v : SystemH1 Ω 1) :
    helmholtzForm1 Ω u v = helmholtzForm1 Ω v u := by
  rw [helmholtzForm1_inner, helmholtzForm1_inner, real_inner_comm (W1p.gradient (v 0)),
    real_inner_comm (W1p.value (v 0))]

private lemma coercive_id1_potentials {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) (hvol_pos : 0 < volume (Ω : Set E2)) :
    HasCoerciveMatrixPotential (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Ω : Set E2) ∧
      HasDiagonalPotential (fun (_ : E2) (_ : Fin 1) ↦ (1 : ℝ)) (Ω : Set E2) ∧
      systemBoundaryMean hΩ_lip
        (constSystemBoundaryL2 zero_lt_two hΩ_lip (WithLp.toLp 2 ![1])) ≠ 0 := by
  have hfin_inst : IsFiniteMeasure (volume.restrict (Ω : Set E2)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBoundedLipschitzDomain_iff.mp hΩ_lip).1.measure_lt_top⟩
  refine ⟨hasCoerciveMatrixPotential_iff.mpr
      ⟨hasPosSemidefPotential_iff.mpr (Eventually.of_forall fun _ ↦ Matrix.PosSemidef.one),
        ⟨(Ω : Set E2), subset_rfl, Ω.isOpen.measurableSet, hvol_pos, fun _ _ ↦ Matrix.PosDef.one⟩,
        2, by norm_num, fun i j ↦ by
          fin_cases i; fin_cases j; rw [Matrix.one_apply_eq, ENNReal.ofReal_ofNat]
          exact memLp_const 1⟩,
    hasDiagonalPotential_iff.mpr fun _ ↦ ⟨fun _ _ ↦ zero_le_one,
      ⟨(Ω : Set E2), subset_rfl, Ω.isOpen.measurableSet, hvol_pos, fun _ _ ↦ one_pos⟩⟩, ?_⟩
  rw [constSystemBoundaryL2_eq_systemTraceL,
    systemBoundaryMean_systemTraceL_constSystemH1 zero_lt_two hΩ_lip
      (nonempty_of_measure_ne_zero hvol_pos.ne')]
  intro hc0; have h0 : (1 : ℝ) = 0 := congrArg (fun v : E1 ↦ v 0) hc0; norm_num at h0

private lemma toLp_one_apply : (WithLp.toLp 2 ![1] : E1) 0 = 1 := by
  simp only [Matrix.cons_val_zero]

private def boundaryOneForm {Ω : Opens E2} (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2))
    (h1_mem : MemLp (fun _ : E2 ↦ (1 : ℝ)) 2 (surfMeas2 Ω)) : StrongDual ℝ (SystemH1 Ω 1) :=
  (innerSL ℝ (h1_mem.toLp _)).comp
    ((tr2 hΩ_lip).comp (PiLp.proj 2 (fun _ : Fin 1 ↦ W1p volume Ω 2) 0))

private lemma boundaryOneForm_apply {Ω : Opens E2} (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2))
    (h1_mem : MemLp (fun _ : E2 ↦ (1 : ℝ)) 2 (surfMeas2 Ω)) (v : SystemH1 Ω 1) :
    boundaryOneForm hΩ_lip h1_mem v = ∫ x, 1 * (tr2 hΩ_lip (v 0) : E2 → ℝ) x ∂surfMeas2 Ω := by
  have h1 : boundaryOneForm hΩ_lip h1_mem v = ⟪h1_mem.toLp _, tr2 hΩ_lip (v 0)⟫_ℝ := rfl
  rw [h1, L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae (h1_mem.coeFn_toLp.mono fun x hx ↦ ?_)
  exact (real_inner_apply' _ _).trans (congrArg (· * (tr2 hΩ_lip (v 0) : E2 → ℝ) x) hx)

private lemma coercive_id1_sol_iff {Ω : Opens E2} (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2))
    (h1_mem : MemLp (fun _ : E2 ↦ (1 : ℝ)) 2 (surfMeas2 Ω)) (u : SystemH1 Ω 1) :
    IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ 1) 0
      (fun _ ↦ WithLp.toLp 2 ![1]) u ↔
      ∀ v, helmholtzForm1 Ω u v = boundaryOneForm hΩ_lip h1_mem v := by
  rw [isWeakEllipticNeumannSolution_iff]; refine forall_congr' fun v ↦ ?_
  have hrhs_eq : (∫ x, ∑ i : Fin 1, ((fun _ : E2 ↦ (WithLp.toLp 2 ![1] : E1)) x i -
      (0 : E1 → E1) (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) i) *
        (tr2 hΩ_lip (v i) : E2 → ℝ) x ∂surfMeas2 Ω) = boundaryOneForm hΩ_lip h1_mem v := by
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
      (boundaryOneForm_apply hΩ_lip h1_mem v).symm
    have hsub : ((fun _ : E2 ↦ (WithLp.toLp 2 ![1] : E1)) x 0 -
        (0 : E1 → E1) (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) 0) = 1 :=
      (congrArg₂ (· - ·) toLp_one_apply (zero_fn_apply _ 0)).trans (sub_zero 1)
    exact (Fin.sum_univ_one _).trans (congrArg (· * (tr2 hΩ_lip (v 0) : E2 → ℝ) x) hsub)
  exact ⟨fun h ↦ (helmholtzForm1_apply Ω u v).trans (h.trans hrhs_eq),
    fun h ↦ (helmholtzForm1_apply Ω u v).symm.trans (h.trans hrhs_eq.symm)⟩

private lemma coercive_id1_unique_sol {Ω : Opens E2}
    (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2)) :
    ∃! u : SystemH1 Ω 1, IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ 1) 0
      (fun _ ↦ WithLp.toLp 2 ![1]) u := by
  have hB₁_coerc : IsCoercive (helmholtzForm1 Ω) :=
    ⟨1, zero_lt_one, fun u ↦ by rw [helmholtzForm1_self, one_mul, sq]⟩
  have hsurf_fin : IsFiniteMeasure (surfMeas2 Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ_lip
  have h1_mem : MemLp (fun _ : E2 ↦ (1 : ℝ)) 2 (surfMeas2 Ω) := memLp_const 1
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : SystemH1 Ω 1,
      ∀ v, helmholtzForm1 Ω u₁ v = boundaryOneForm hΩ_lip h1_mem v :=
    ⟨hB₁_coerc.solutionOfFunctional (boundaryOneForm hΩ_lip h1_mem),
      hB₁_coerc.apply_solutionOfFunctional_eq (boundaryOneForm hΩ_lip h1_mem)⟩
  refine ⟨u₁, (coercive_id1_sol_iff hΩ_lip h1_mem u₁).mpr hu₁, fun y hy ↦ ?_⟩
  have hy_eq := (coercive_id1_sol_iff hΩ_lip h1_mem y).mp hy
  have hv_eq : W1p.value (y 0) = W1p.value (u₁ 0) :=
    norm_sub_sq_add_eq_zero (W1p.gradient (y 0)) (W1p.gradient (u₁ 0))
      (W1p.value (y 0)) (W1p.value (u₁ 0)) (by
        have h_yy := (helmholtzForm1_inner Ω y y).symm.trans (hy_eq y)
        have h_yu := (helmholtzForm1_inner Ω y u₁).symm.trans (hy_eq u₁)
        have h_uu := (helmholtzForm1_inner Ω u₁ u₁).symm.trans (hu₁ u₁)
        have h_ly := ((helmholtzForm1_symm Ω y u₁).trans (hu₁ y)).symm.trans (hy_eq u₁)
        linarith)
  exact PiLp.ext fun i ↦ by fin_cases i; exact W1p.ext_value hv_eq

private lemma coercive_id1_kernel {Ω : Opens E2} (hΩ_lip : IsBoundedLipschitzDomain (Ω : Set E2))
    (hvol_pos : 0 < volume (Ω : Set E2)) :
    (∀ u : SystemH1 Ω 1, IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ 1) 0 0 u ↔
      u = 0) ∧ ¬ IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ 1) 0 0
      (constSystemH1 hΩ_lip (WithLp.toLp 2 ![1])) := by
  have hhom_rhs_zero : ∀ u v : SystemH1 Ω 1,
      ∫ x, ∑ i : Fin 1, ((0 : E2 → E1) x i -
        (0 : E1 → E1) (systemTraceEval (systemTraceL zero_lt_two hΩ_lip u) x) i) *
          (tr2 hΩ_lip (v i) : E2 → ℝ) x ∂surfMeas2 Ω = 0 := fun u v ↦
    (integral_congr_ae (Eventually.of_forall fun x ↦ (Fin.sum_univ_one _).trans
      ((congrArg (· * (tr2 hΩ_lip (v 0) : E2 → ℝ) x)
        ((congrArg₂ (· - ·) (zero_fn_apply x 0) (zero_fn_apply _ 0)).trans
          (sub_self (0 : ℝ)))).trans (zero_mul _)))).trans (integral_zero E2 ℝ)
  have hhom_iff : ∀ u : SystemH1 Ω 1,
      IsWeakEllipticNeumannSolution zero_lt_two hΩ_lip (fun _ ↦ 1) 0 0 u ↔ u = 0 := fun u ↦ by
    rw [isWeakEllipticNeumannSolution_iff]; refine ⟨fun hu ↦ ?_, fun hu v ↦ ?_⟩
    · have h0 := (helmholtzForm1_apply Ω u u).trans ((hu u).trans (hhom_rhs_zero u u))
      rwa [helmholtzForm1_self, sq_eq_zero_iff, norm_eq_zero] at h0
    · rw [hu, ← helmholtzForm1_apply Ω 0 v, map_zero, zero_apply]; exact (hhom_rhs_zero 0 v).symm
  refine ⟨hhom_iff, fun hc ↦ ?_⟩
  have hfin_vol : volume (Ω : Set E2) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ_lip).1.measure_lt_top
  have h0_comp : constSystemH1 hΩ_lip (WithLp.toLp 2 ![1]) 0 = (0 : SystemH1 Ω 1) 0 :=
    congrArg (fun u : SystemH1 Ω 1 ↦ u 0) ((hhom_iff _).mp hc)
  rw [constSystemH1_apply, PiLp.zero_apply, toLp_one_apply] at h0_comp
  have h0 : ‖constW1p hfin_vol (1 : ℝ)‖ ^ 2 = 0 := by rw [h0_comp, norm_zero, zero_pow two_ne_zero]
  have hpos_sq : 0 < ‖constW1p hfin_vol (1 : ℝ)‖ ^ 2 := by
    rw [norm_constW1p_sq, one_pow, one_mul]; exact ENNReal.toReal_pos hvol_pos.ne' hfin_vol.ne
  exact absurd h0 hpos_sq.ne'

/-- **Counterexample 2 (refutes `Lu = h ↔ Ph = 0` and `ker Q = Im P` under `(A1)` / `(A2)`)**:
on the smooth planar unit disk $\Omega = B(0, 1) \subseteq \mathbb{R}^2$ with $k = 1$ and constant
coercive potential $A(x) = I_1$, $A$ satisfies `(A2)` and `(A1)`, the constant boundary datum
$h \equiv 1$ satisfies $P h \neq 0$ yet $-\Delta u + u = 0$ in $\Omega$, $\partial_\nu u = h$ on
$\partial\Omega$ ($g = 0$) admits a **unique** weak solution $u \in H^1(\Omega; \mathbb{R}^1)$, and
the homogeneous problem ($g = 0, h = 0$) has trivial kernel $\ker L = \{0\}$. -/
theorem coercive_neumann_nonzero_mean_solvable :
    ∃ hΩ_ck : IsBoundedCkHolderDomain 2 1 (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      HasCoerciveMatrixPotential (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      HasDiagonalPotential (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (1 : ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      systemBoundaryMean (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain
        (constSystemBoundaryL2 (Ω := ⟨ball 0 1, isOpen_ball⟩) zero_lt_two
          hΩ_ck.isBoundedLipschitzDomain (WithLp.toLp 2 ![1])) ≠ 0 ∧
      (∃! u : SystemH1 ⟨ball 0 1, isOpen_ball⟩ 1,
        IsWeakEllipticNeumannSolution (Ω := ⟨ball 0 1, isOpen_ball⟩) zero_lt_two
          hΩ_ck.isBoundedLipschitzDomain (fun _ ↦ 1) 0 (fun _ ↦ WithLp.toLp 2 ![1]) u) ∧
      (∀ u : SystemH1 ⟨ball 0 1, isOpen_ball⟩ 1,
        IsWeakEllipticNeumannSolution (Ω := ⟨ball 0 1, isOpen_ball⟩) zero_lt_two
          hΩ_ck.isBoundedLipschitzDomain (fun _ ↦ 1) 0 0 u ↔ u = 0) ∧
      ¬ IsWeakEllipticNeumannSolution (Ω := ⟨ball 0 1, isOpen_ball⟩) zero_lt_two
        hΩ_ck.isBoundedLipschitzDomain (fun _ ↦ 1) 0 0
          (constSystemH1 (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain
            (WithLp.toLp 2 ![1])) := by
  have hΩ_ck : IsBoundedCkHolderDomain 2 1 (ball (0 : E2) 1) :=
    isBoundedCkHolderDomain_ball (d := 2) (k := 2) (γ := 1) le_rfl one_le_two zero_le_one
      le_rfl zero_lt_one 0
  have hvol := measure_ball_pos volume (0 : E2) zero_lt_one
  obtain ⟨hc_pot, hd_pot, hmean⟩ :=
    coercive_id1_potentials (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain hvol
  obtain ⟨hker, hnot⟩ :=
    coercive_id1_kernel (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain hvol
  exact ⟨hΩ_ck, hc_pot, hd_pot, hmean,
    coercive_id1_unique_sol (Ω := ⟨ball 0 1, isOpen_ball⟩) hΩ_ck.isBoundedLipschitzDomain,
    hker, hnot⟩

end CoerciveFredholmCounterexample

end Papers.arxiv_1411_3184

end
