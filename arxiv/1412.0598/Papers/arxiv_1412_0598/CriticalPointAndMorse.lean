module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1412_0598.TorusCover

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Unique Non-Degenerate Global Maximum Branch

This module establishes Lemma 2.1 of the paper: under `Hypothesis1`, there
exists a $\delta$-neighborhood $U_\delta(p_0) \subset \mathbb{T}^3$ of $p_0$ on which the
unique global maximum $\mathbf{q}_0(p)$ of $w_p(\cdot)$ and the upper spectral edge
$M(p) = w(p, \mathbf{q}_0(p))$ vary real-analytically, with $\mathbf{q}_0(p)$ remaining a
strict non-degenerate global maximum with negative-definite Hessian.

## Main declarations

* `Papers.arxiv_1412_0598.canonicalMaxPoint`: canonical global maximum point
  $\mathbf{q}_0(p) \in \mathbb{T}^3$ of $w_p(\cdot)$.
* `Papers.arxiv_1412_0598.exists_nondegenerate_max_branch`: Lemma 2.1,
  existence and real-analyticity of $\mathbf{q}_0(p)$ and $M(p)$ on $U_\delta(p_0)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (branch $\mathbf{q}_0(p)$, lines 412–419) and
  Section 2, Lemma 2.1 (lines 520–550).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-- Canonical choice of global maximum point $\mathbf{q}_0(p) \in \mathbb{T}^3$ of $w_p(\cdot)$:
returns a point $q \in \mathbb{T}^3$ maximizing $q' \mapsto w(p, q')$ when one exists. Whenever
$w_p$ has a unique global maximum $q_*$, `canonicalMaxPoint w p = q_*` uniquely. -/
def canonicalMaxPoint (w : Torus3 × Torus3 → ℝ) (p : Torus3) : Torus3 :=
  Classical.epsilon fun q ↦ ∀ q' : Torus3, w (p, q') ≤ w (p, q)

theorem canonicalMaxPoint_def (w : Torus3 × Torus3 → ℝ) (p : Torus3) :
    canonicalMaxPoint w p = Classical.epsilon fun q ↦ ∀ q' : Torus3, w (p, q') ≤ w (p, q) := by
  rfl

/-- If $q_*$ is the unique global maximum of $w_p$ on $\mathbb{T}^3$, then
`canonicalMaxPoint w p = q_*`. -/
theorem canonicalMaxPoint_eq_of_unique_max {w : Torus3 × Torus3 → ℝ} {p qBase : Torus3}
    (hmax : ∀ q : Torus3, q ≠ qBase → w (p, q) < w (p, qBase)) :
    canonicalMaxPoint w p = qBase := by
  have hex : ∃ q : Torus3, ∀ q' : Torus3, w (p, q') ≤ w (p, q) := ⟨qBase, fun q' ↦ by
    by_cases h : q' = qBase
    · rw [h]
    · exact (hmax q' h).le⟩
  have hspec : ∀ q' : Torus3, w (p, q') ≤ w (p, canonicalMaxPoint w p) :=
    Classical.epsilon_spec hex
  by_contra hne
  exact (lt_irrefl _ ((hmax _ hne).trans_le (hspec qBase))).elim

/-- If $q_*$ maximizes $w_p$ on $\mathbb{T}^3$, then `spectralMax w p = w (p, q_*)`. -/
theorem spectralMax_eq_of_max {w : Torus3 × Torus3 → ℝ} {p qBase : Torus3}
    (hmax : ∀ q : Torus3, w (p, q) ≤ w (p, qBase)) :
    spectralMax w p = w (p, qBase) := by
  rw [spectralMax_def]
  have hbdd : BddAbove (Set.range (dispersionSlice w p)) :=
    ⟨w (p, qBase), by rintro _ ⟨q, rfl⟩; simpa using hmax q⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (le_csSup hbdd ⟨qBase, dispersionSlice_apply w p qBase⟩)
  rintro _ ⟨q, rfl⟩
  simpa using hmax q

/-- Under `Hypothesis1 φ w p₀ q₀`, `canonicalMaxPoint w p₀ = q₀`. -/
theorem canonicalMaxPoint_base {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3}
    (hH : Hypothesis1 φ w p₀ q₀) :
    canonicalMaxPoint w p₀ = q₀ := by
  rw [hypothesis1_iff] at hH
  exact canonicalMaxPoint_eq_of_unique_max fun q hq ↦
    hH.2.2.2.1 (p₀, q) (fun h ↦ hq (Prod.mk.inj h).2)

/-- Under `Hypothesis1 φ w p₀ q₀`, for any Euclidean lift $(u_0, v_0)$ of $(p_0, q_0)$, the
negated Euclidean lift of $w$ has positive-definite Hessian at $(u_0, v_0)$, and in particular its
vertical second derivative in $v$ is negative-definite on $\mathbb{R}^3$. -/
private theorem neg_fderiv_fderiv_slice_posDef_at_base {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀)
    {u₀ v₀ : E3} (hu₀ : torusCoverE u₀ = p₀) (hv₀ : torusCoverE v₀ = q₀) :
    let wLift : E3 × E3 → ℝ := fun uv ↦ w (torusCoverE uv.1, torusCoverE uv.2)
    ∀ y : E3, y ≠ 0 → 0 < -fderiv ℝ (fderiv ℝ (fun v ↦ wLift (u₀, v))) v₀ y y := by
  intro wLift y hy
  rw [hypothesis1_iff] at hH
  obtain ⟨-, -, hw_an, hw_max, hw_nd⟩ := hH
  have hwL : ContDiff ℝ ω wLift := contDiff_prod_torusCoverE_comp hw_an
  have hnd : TauCeti.IsNondegenerateCriticalPoint wLift (u₀, v₀) := by
    rw [← isManifoldNondegenerateCriticalPoint_prod_torusModel_iff, hu₀, hv₀]
    exact hw_nd
  have hmin : IsLocalMin (-wLift) (u₀, v₀) := by
    refine Filter.Eventually.of_forall fun uv ↦ ?_
    simp only [Pi.neg_apply, neg_le_neg_iff, wLift]
    by_cases heq : (torusCoverE uv.1, torusCoverE uv.2) = (p₀, q₀)
    · rw [hu₀, hv₀, heq]
    · rw [hu₀, hv₀]
      exact (hw_max _ heq).le
  have hidx0 : TauCeti.morseIndex (-wLift) (u₀, v₀) = 0 := by
    rw [← TauCeti.manifoldMorseIndex_modelSpace]
    exact TauCeti.manifoldMorseIndex_eq_zero_of_isLocalMin
      ((hwL.neg.of_le (by simp)).contDiffAt.contMDiffAt) hmin
  have hpos : (TauCeti.hessianQuadraticForm (-wLift) (u₀, v₀)).PosDef :=
    (hnd.neg.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero).mpr hidx0
  have hslice := TauCeti.fderiv_fderiv_slice_right_apply
    ((hwL.of_le (by simp)).contDiffAt (x := (u₀, v₀))) y y
  have hy0 : ((0 : E3), y) ≠ 0 := fun h ↦ hy (Prod.mk.inj h).2
  have hval := hpos (0, y) hy0
  simpa [TauCeti.hessianQuadraticForm_neg, TauCeti.hessianQuadraticForm_apply, ← hslice] using hval

/-- Local Euclidean-lift version of Lemma 2.1: near any lift `uBase : E3` of
a point `pBase` at which `vBase : E3` covers the unique global maximum of `w_{pBase}` with
negative-definite vertical Hessian, there is an analytic lift `qLift : E3 → E3` of
`canonicalMaxPoint w ∘ torusCoverE` on `Metric.ball uBase r` whose image under `torusCoverE` is
the unique non-degenerate global maximum of `w_{torusCoverE u}` with negative-definite Hessian. -/
private theorem exists_analytic_max_lift_near {w : Torus3 × Torus3 → ℝ}
    (hw_an : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w)
    {uBase vBase : E3}
    (hmaxB : ∀ q : Torus3, q ≠ torusCoverE vBase →
      w (torusCoverE uBase, q) < w (torusCoverE uBase, torusCoverE vBase))
    (hcritB : fderiv ℝ (fun v ↦ w (torusCoverE uBase, torusCoverE v)) vBase = 0)
    (hnegB : ∀ y : E3, y ≠ 0 →
      0 < -fderiv ℝ (fderiv ℝ (fun v ↦ w (torusCoverE uBase, torusCoverE v))) vBase y y) :
    ∃ r > 0, ∃ qLift : E3 → E3,
      r ≤ Real.pi ∧
      qLift uBase = vBase ∧
      AnalyticOnNhd ℝ qLift (Metric.ball uBase r) ∧
      ∀ u ∈ Metric.ball uBase r,
        torusCoverE (qLift u) = canonicalMaxPoint w (torusCoverE u) ∧
        (∀ q : Torus3, q ≠ torusCoverE (qLift u) →
          w (torusCoverE u, q) < w (torusCoverE u, torusCoverE (qLift u))) ∧
        fderiv ℝ (fun v ↦ w (torusCoverE u, torusCoverE v)) (qLift u) = 0 ∧
        (∀ y : E3, y ≠ 0 →
          0 < -fderiv ℝ (fderiv ℝ (fun v ↦ w (torusCoverE u, torusCoverE v))) (qLift u) y y) ∧
        TauCeti.IsManifoldNondegenerateCriticalPoint torusModel
          (dispersionSlice w (torusCoverE u)) (torusCoverE (qLift u)) := by
  let wLift : E3 × E3 → ℝ := fun uv ↦ w (torusCoverE uv.1, torusCoverE uv.2)
  have hwL : ContDiff ℝ ω wLift := contDiff_prod_torusCoverE_comp hw_an
  let G : E3 × E3 → (E3 →L[ℝ] ℝ) := fun uv ↦ fderiv ℝ (fun v ↦ wLift (uv.1, v)) uv.2
  have hG_cd : ContDiff ℝ ω G := by
    apply ContDiff.fderiv (f := fun uv : E3 × E3 ↦ fun v : E3 ↦ wLift (uv.1, v))
    · exact hwL.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    · exact contDiff_snd
    · simp
  have hG_an : AnalyticAt ℝ G (uBase, vBase) := hG_cd.contDiffAt.analyticAt
  have hdfu : HasStrictFDerivAt G (fderiv ℝ G (uBase, vBase)) (uBase, vBase) :=
    hG_an.hasStrictFDerivAt
  have hpartial : fderiv ℝ G (uBase, vBase) ∘L ContinuousLinearMap.inr ℝ E3 E3 =
      fderiv ℝ (fderiv ℝ (fun v ↦ wLift (uBase, v))) vBase := by
    have hd : HasFDerivAt (fun v ↦ G (uBase, v))
        (fderiv ℝ G (uBase, vBase) ∘L ContinuousLinearMap.inr ℝ E3 E3) vBase :=
      hG_an.differentiableAt.hasFDerivAt.comp vBase (hasFDerivAt_prodMk_right uBase vBase)
    exact hd.fderiv.symm
  have hH_inv : (fderiv ℝ (fderiv ℝ (fun v ↦ wLift (uBase, v))) vBase).IsInvertible := by
    rw [← ContinuousLinearMap.isInvertible_smul_iff (c := (-1 : ℝ)) (by norm_num), neg_one_smul]
    exact ContinuousLinearMap.isInvertible_of_pos fun y hy ↦ by simpa using hnegB y hy
  have hif2 : (fderiv ℝ G (uBase, vBase) ∘L ContinuousLinearMap.inr ℝ E3 E3).IsInvertible := by
    rwa [hpartial]
  let qLift : E3 → E3 := hdfu.implicitFunctionOfProdDomain hif2
  have hq_an0 : AnalyticAt ℝ qLift uBase :=
    hdfu.analyticAt_implicitFunctionOfProdDomain hif2 hG_an
  have hq_base : qLift uBase = vBase :=
    eq_of_tendsto_nhds (hdfu.tendsto_implicitFunctionOfProdDomain hif2)
  have hev_zero : ∀ᶠ u in 𝓝 uBase, G (u, qLift u) = 0 := by
    simpa [G, wLift, hcritB] using hdfu.eventually_apply_implicitFunctionOfProdDomain hif2
  have hev_iff : ∀ᶠ uv in 𝓝 (uBase, vBase), G uv = 0 ↔ qLift uv.1 = uv.2 := by
    simpa [G, wLift, hcritB, eq_comm] using
      hdfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif2
  obtain ⟨ε₁, hε₁, hball_iff⟩ := Metric.mem_nhds_iff.mp hev_iff
  let ρ : ℝ := min (Real.pi / 2) (ε₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos Real.pi_pos) (half_pos hε₁)
  let H2 : E3 × E3 → (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    fun uv ↦ fderiv ℝ (fderiv ℝ (fun v ↦ wLift (uv.1, v))) uv.2
  have hH2_cont : Continuous H2 := by
    have hcd : ContDiff ℝ ω H2 := by
      apply ContDiff.fderiv (f := fun uv : E3 × E3 ↦ fun v : E3 ↦ G (uv.1, v))
      · exact hG_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      · exact contDiff_snd
      · simp
    exact hcd.continuous
  have hH2_neg : ∀ᶠ uv in 𝓝 (uBase, vBase), ∀ y : E3, y ≠ 0 → 0 < -H2 uv y y := by
    have hopen : IsOpen {b : E3 →L[ℝ] E3 →L[ℝ] ℝ | ∀ y, y ≠ 0 → 0 < b y y} :=
      TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos
    have hmem : -H2 (uBase, vBase) ∈ {b : E3 →L[ℝ] E3 →L[ℝ] ℝ | ∀ y, y ≠ 0 → 0 < b y y} :=
      fun y hy ↦ by simpa [H2, wLift] using hnegB y hy
    exact (hH2_cont.neg.continuousAt.tendsto.eventually (hopen.mem_nhds hmem)).mono
      fun uv huv y hy ↦ by simpa using huv y hy
  let U_q : Set Torus3 := torusCoverE '' Metric.ball vBase ρ
  have hUq_open : IsOpen U_q := isOpen_image_torusCoverE Metric.isOpen_ball
  have hK_comp : IsCompact U_qᶜ := hUq_open.isClosed_compl.isCompact
  have hw_cont : Continuous w := hw_an.continuous
  have hev_out : ∀ᶠ u in 𝓝 uBase,
      ∀ q ∈ U_qᶜ, w (torusCoverE u, q) < w (torusCoverE u, torusCoverE (qLift u)) := by
    rcases Set.eq_empty_or_nonempty U_qᶜ with hempty | hne
    · exact Filter.Eventually.of_forall fun u q hq ↦ (hempty ▸ hq).elim
    · have hcont_slice : ContinuousOn (fun q ↦ w (torusCoverE uBase, q)) U_qᶜ :=
        (hw_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨q₁, hq₁K, hq₁max⟩ := hK_comp.exists_isMaxOn hne hcont_slice
      have hq₁_ne : q₁ ≠ torusCoverE vBase := by
        intro heq
        exact hq₁K ⟨vBase, Metric.mem_ball_self hρ_pos, heq.symm⟩
      let gap : ℝ := w (torusCoverE uBase, torusCoverE vBase) - w (torusCoverE uBase, q₁)
      have hgap : 0 < gap := sub_pos.mpr (hmaxB q₁ hq₁_ne)
      obtain ⟨δ_w, hδ_w, huc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous hw_cont) (gap / 3) (by linarith)
      have hcont_val : ContinuousAt (fun u ↦ w (torusCoverE u, torusCoverE (qLift u))) uBase := by
        have h1 : ContinuousAt (fun u ↦ (torusCoverE u, torusCoverE (qLift u))) uBase :=
          (continuous_torusCoverE.continuousAt).prodMk
            (continuous_torusCoverE.continuousAt.comp hq_an0.continuousAt)
        exact hw_cont.continuousAt.comp h1
      have hev1 : ∀ᶠ u in 𝓝 uBase, dist (torusCoverE u) (torusCoverE uBase) < δ_w :=
        continuous_torusCoverE.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ_w)
      have hev2 : ∀ᶠ u in 𝓝 uBase,
          |w (torusCoverE u, torusCoverE (qLift u)) - w (torusCoverE uBase, torusCoverE vBase)| <
            gap / 3 := by
        have ht := tendsto_iff_norm_sub_tendsto_zero.mp hcont_val.tendsto
        rw [hq_base] at ht
        simpa [Real.norm_eq_abs] using ht.eventually (gt_mem_nhds (by linarith : 0 < gap / 3))
      filter_upwards [hev1, hev2] with u hu1 hu2 q hqK
      have hdist_pq : dist (torusCoverE u, q) (torusCoverE uBase, q) < δ_w := by
        simpa [Prod.dist_eq] using hu1
      have hclose_q : |w (torusCoverE u, q) - w (torusCoverE uBase, q)| < gap / 3 := by
        simpa [Real.dist_eq] using huc hdist_pq
      have hle_q₁ : w (torusCoverE uBase, q) ≤ w (torusCoverE uBase, q₁) := hq₁max hqK
      linarith [abs_lt.mp hu2, abs_lt.mp hclose_q]
  have hev_q_in_ball : ∀ᶠ u in 𝓝 uBase, qLift u ∈ Metric.ball vBase ρ := by
    have ht := hq_an0.continuousAt.tendsto
    rw [hq_base] at ht
    exact ht.eventually (Metric.ball_mem_nhds vBase hρ_pos)
  have hev_H2_q : ∀ᶠ u in 𝓝 uBase, ∀ y : E3, y ≠ 0 → 0 < -H2 (u, qLift u) y y := by
    have hpair_cont : ContinuousAt (fun u ↦ (u, qLift u)) uBase :=
      continuousAt_id.prodMk hq_an0.continuousAt
    have ht := hpair_cont.tendsto
    change Tendsto (fun u ↦ (u, qLift u)) (𝓝 uBase) (𝓝 (uBase, qLift uBase)) at ht
    rw [hq_base] at ht
    exact ht.eventually hH2_neg
  have hev_an : ∀ᶠ u in 𝓝 uBase, AnalyticAt ℝ qLift u :=
    (isOpen_analyticAt ℝ qLift).mem_nhds hq_an0
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (hev_zero.and (hev_out.and (hev_q_in_ball.and (hev_H2_q.and hev_an))))
  let r : ℝ := min Real.pi (min (ε₁ / 2) r₀)
  have hr_pos : 0 < r := lt_min Real.pi_pos (lt_min (half_pos hε₁) hr₀_pos)
  have hr_pi : r ≤ Real.pi := min_le_left _ _
  refine ⟨r, hr_pos, qLift, hr_pi, hq_base, ?_, ?_⟩
  · intro u hu
    have hu_r₀ : u ∈ Metric.ball uBase r₀ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu
    exact (hr₀_sub hu_r₀).2.2.2.2
  · intro u hu
    have hu_r₀ : u ∈ Metric.ball uBase r₀ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hu
    have hu_ε : u ∈ Metric.ball uBase (ε₁ / 2) :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
    obtain ⟨hGu, hout, -, hneg_u, -⟩ := hr₀_sub hu_r₀
    have hw_slice_cont : Continuous (dispersionSlice w (torusCoverE u)) := by
      rw [dispersionSlice_def]
      exact hw_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨-, ⟨qMax, hqMax_eq⟩, hqMax_le⟩ :=
      spectralMin_le_and_le_spectralMax_of_continuous hw_slice_cont
    have hqMax_is_qLift : ∀ q : Torus3,
        (∀ q' : Torus3, w (torusCoverE u, q') ≤ w (torusCoverE u, q)) →
        q = torusCoverE (qLift u) := by
      intro q hq_top
      have hq_in_Uq : q ∈ U_q := by
        by_contra hq_not
        exact lt_irrefl _ ((hout q hq_not).trans_le (hq_top (torusCoverE (qLift u))))
      obtain ⟨v, hv_ρ, rfl⟩ := hq_in_Uq
      have hv_locmax : IsLocalMax (fun v' ↦ wLift (u, v')) v :=
        Filter.Eventually.of_forall fun v' ↦ hq_top (torusCoverE v')
      have hv_fderiv : G (u, v) = 0 := hv_locmax.fderiv_eq_zero
      have huv_in_ε : (u, v) ∈ Metric.ball (uBase, vBase) ε₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hu_d : dist u uBase < ε₁ / 2 := Metric.mem_ball.mp hu_ε
        have hv_d : dist v vBase < ρ := Metric.mem_ball.mp hv_ρ
        exact ⟨hu_d.trans (by linarith), hv_d.trans_le ((min_le_right _ _).trans (by linarith))⟩
      have hv_eq : qLift u = v := (hball_iff huv_in_ε).mp hv_fderiv
      rw [hv_eq]
    have hmax_strict : ∀ q : Torus3, q ≠ torusCoverE (qLift u) →
        w (torusCoverE u, q) < w (torusCoverE u, torusCoverE (qLift u)) := by
      intro q hq_ne
      have hqMax_id : qMax = torusCoverE (qLift u) :=
        hqMax_is_qLift qMax fun q' ↦ by rw [hqMax_eq]; exact (hqMax_le q').2
      have hle : w (torusCoverE u, q) ≤ w (torusCoverE u, torusCoverE (qLift u)) := by
        rw [← hqMax_id, hqMax_eq]
        exact (hqMax_le q).2
      refine lt_of_le_of_ne hle fun heq ↦ hq_ne ?_
      refine hqMax_is_qLift q fun q' ↦ ?_
      rw [heq, ← hqMax_id, hqMax_eq]
      exact (hqMax_le q').2
    have hcanon : torusCoverE (qLift u) = canonicalMaxPoint w (torusCoverE u) :=
      (canonicalMaxPoint_eq_of_unique_max hmax_strict).symm
    have hnd_u : TauCeti.IsManifoldNondegenerateCriticalPoint torusModel
        (dispersionSlice w (torusCoverE u)) (torusCoverE (qLift u)) := by
      rw [isManifoldNondegenerateCriticalPoint_torusModel_iff]
      have hslice_eq : dispersionSlice w (torusCoverE u) ∘ torusCoverE = fun v ↦ wLift (u, v) := by
        ext v
        exact dispersionSlice_apply w (torusCoverE u) (torusCoverE v)
      rw [hslice_eq]
      refine ⟨((hwL.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt, hGu, ?_⟩
      rw [← ContinuousLinearMap.isInvertible_smul_iff (c := (-1 : ℝ)) (by norm_num), neg_one_smul]
      exact ContinuousLinearMap.isInvertible_of_pos fun y hy ↦ by simpa [H2] using hneg_u y hy
    exact ⟨hcanon, hmax_strict, hGu, hneg_u, hnd_u⟩

/-- **Lemma 2.1** (label: `non degenerate`):
Under `Hypothesis1 φ w p₀ q₀`, there exists a radius $\delta > 0$ around $p_0 \in \mathbb{T}^3$
such that `canonicalMaxPoint w` and `spectralMax w` are real-analytic on $U_\delta(p_0)$,
$\mathbf{q}_0(p_0) = q_0$, and for every $p \in U_\delta(p_0)$, $\mathbf{q}_0(p)$ is the unique
non-degenerate global maximum of $w_p(\cdot)$ with negative-definite Hessian. -/
theorem exists_nondegenerate_max_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0,
      canonicalMaxPoint w p₀ = q₀ ∧
      ContMDiffOn torusModel torusModel ω (canonicalMaxPoint w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (spectralMax w) (Metric.ball p₀ δ) ∧
      ∀ p ∈ Metric.ball p₀ δ,
        spectralMax w p = w (p, canonicalMaxPoint w p) ∧
        (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
        TauCeti.IsManifoldNondegenerateCriticalPoint torusModel
          (dispersionSlice w p) (canonicalMaxPoint w p) ∧
        ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
          TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v <
            0 := by
  obtain ⟨u₀, rfl⟩ := torusCoverE_surjective p₀
  obtain ⟨v₀, rfl⟩ := torusCoverE_surjective q₀
  have hH_orig := hH
  rw [hypothesis1_iff] at hH
  obtain ⟨-, -, hw_an, hw_max, -⟩ := hH
  have hmax₀ : ∀ q : Torus3, q ≠ torusCoverE v₀ →
      w (torusCoverE u₀, q) < w (torusCoverE u₀, torusCoverE v₀) :=
    fun q hq ↦ hw_max (torusCoverE u₀, q) (fun h ↦ hq (Prod.mk.inj h).2)
  have hcrit₀ : fderiv ℝ (fun v ↦ w (torusCoverE u₀, torusCoverE v)) v₀ = 0 := by
    have hloc : IsLocalMax (fun v ↦ w (torusCoverE u₀, torusCoverE v)) v₀ :=
      Filter.Eventually.of_forall fun v ↦ by
        dsimp only
        by_cases h : torusCoverE v = torusCoverE v₀
        · rw [h]
        · exact (hmax₀ _ h).le
    exact hloc.fderiv_eq_zero
  have hneg₀ := neg_fderiv_fderiv_slice_posDef_at_base hH_orig rfl rfl
  obtain ⟨r, hr_pos, qLift, -, -, hq_an, hq_spec⟩ :=
    exists_analytic_max_lift_near hw_an hmax₀ hcrit₀ hneg₀
  let δ : ℝ := min Real.pi (r / 2)
  have hδ_pos : 0 < δ := lt_min Real.pi_pos (half_pos hr_pos)
  have hball_sub : Metric.ball (torusCoverE u₀) δ ⊆ torusCoverE '' Metric.ball u₀ r :=
    ball_subset_image_torusCoverE_ball u₀ hr_pos
  have hq_smooth : ContMDiffOn torusModel torusModel ω (canonicalMaxPoint w)
      (Metric.ball (torusCoverE u₀) δ) := by
    intro p hp
    obtain ⟨u, hu_r, rfl⟩ := hball_sub hp
    refine (contMDiffAt_torusModel_iff_comp_torusCoverE.mpr ?_).contMDiffWithinAt
    have hev_eq : (canonicalMaxPoint w ∘ torusCoverE) =ᶠ[𝓝 u] (torusCoverE ∘ qLift) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu_r] with u' hu'
      exact (hq_spec u' hu').1.symm
    have hcd_q : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ω qLift u :=
      contMDiffAt_iff_contDiffAt.mpr (hq_an u hu_r).contDiffAt
    exact ((contMDiff_torusCoverE ω (qLift u)).comp u hcd_q).congr_of_eventuallyEq hev_eq
  have hM_smooth : ContMDiffOn torusModel 𝓘(ℝ) ω (spectralMax w)
      (Metric.ball (torusCoverE u₀) δ) := by
    have heq_on : Set.EqOn (spectralMax w) (fun p ↦ w (p, canonicalMaxPoint w p))
        (Metric.ball (torusCoverE u₀) δ) := by
      intro p hp
      obtain ⟨u, hu_r, rfl⟩ := hball_sub hp
      obtain ⟨hcanon, hmax_u, -⟩ := hq_spec u hu_r
      dsimp only
      rw [← hcanon]
      exact spectralMax_eq_of_max fun q ↦ by
        by_cases h : q = torusCoverE (qLift u)
        · rw [h]
        · exact (hmax_u q h).le
    refine (hw_an.comp_contMDiffOn (contMDiffOn_id.prodMk hq_smooth)).congr heq_on
  refine ⟨δ, hδ_pos, canonicalMaxPoint_base hH_orig, hq_smooth, hM_smooth, fun p hp ↦ ?_⟩
  obtain ⟨u, hu_r, rfl⟩ := hball_sub hp
  obtain ⟨hcanon, hmax_u, -, hneg_u, hnd_u⟩ := hq_spec u hu_r
  rw [← hcanon]
  have hM_eq : spectralMax w (torusCoverE u) =
      w (torusCoverE u, torusCoverE (qLift u)) :=
    spectralMax_eq_of_max fun q ↦ by
      by_cases h : q = torusCoverE (qLift u)
      · rw [h]
      · exact (hmax_u q h).le
  have hhess_neg : ∀ v : TangentSpace torusModel (torusCoverE (qLift u)), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w (torusCoverE u))
        (torusCoverE (qLift u)) v v < 0 := by
    rw [← TauCeti.manifoldMorseIndex_eq_finrank_iff, manifoldMorseIndex_torusModel_eq]
    have hfr : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ E3 := by simp
    have hslice_eq : dispersionSlice w (torusCoverE u) ∘ torusCoverE =
        fun v ↦ w (torusCoverE u, torusCoverE v) := by
      ext v
      exact dispersionSlice_apply w (torusCoverE u) (torusCoverE v)
    rw [hfr, hslice_eq, ← TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank]
    intro y hy
    simpa [TauCeti.hessianQuadraticForm_apply] using hneg_u y hy
  exact ⟨hM_eq, hmax_u, hnd_u, hhess_neg⟩

/-- Local Euclidean lift of the unique non-degenerate maximum branch around any point
`uBase : E3` whose projection lies in a neighborhood where `canonicalMaxPoint w` satisfies the
conclusions of Lemma 2.1. -/
theorem exists_local_max_branch_lift {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀)
    {uBase : E3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE uBase) →
      w (torusCoverE uBase, q) < w (torusCoverE uBase, canonicalMaxPoint w (torusCoverE uBase)))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w (torusCoverE uBase)), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w (torusCoverE uBase))
        (canonicalMaxPoint w (torusCoverE uBase)) v v < 0) :
    ∃ r > 0, ∃ qLift : E3 → E3,
      AnalyticOnNhd ℝ qLift (Metric.ball uBase r) ∧
      ∀ u ∈ Metric.ball uBase r,
        torusCoverE (qLift u) = canonicalMaxPoint w (torusCoverE u) ∧
        (∀ q : Torus3, q ≠ torusCoverE (qLift u) →
          w (torusCoverE u, q) < w (torusCoverE u, torusCoverE (qLift u))) ∧
        fderiv ℝ (fun v ↦ w (torusCoverE u, torusCoverE v)) (qLift u) = 0 ∧
        (∀ y : E3, y ≠ 0 →
          0 < -fderiv ℝ (fderiv ℝ (fun v ↦ w (torusCoverE u, torusCoverE v))) (qLift u) y y) := by
  rw [hypothesis1_iff] at hH
  obtain ⟨-, -, hw_an, -, -⟩ := hH
  obtain ⟨vBase, hvBase⟩ := torusCoverE_surjective (canonicalMaxPoint w (torusCoverE uBase))
  have hmaxB : ∀ q : Torus3, q ≠ torusCoverE vBase →
      w (torusCoverE uBase, q) < w (torusCoverE uBase, torusCoverE vBase) := by
    simpa [hvBase] using hmax_p
  have hcritB : fderiv ℝ (fun v ↦ w (torusCoverE uBase, torusCoverE v)) vBase = 0 := by
    have hloc : IsLocalMax (fun v ↦ w (torusCoverE uBase, torusCoverE v)) vBase :=
      Filter.Eventually.of_forall fun v ↦ by
        dsimp only
        by_cases h : torusCoverE v = torusCoverE vBase
        · rw [h]
        · exact (hmaxB _ h).le
    exact hloc.fderiv_eq_zero
  have hnegB : ∀ y : E3, y ≠ 0 →
      0 < -fderiv ℝ (fderiv ℝ (fun v ↦ w (torusCoverE uBase, torusCoverE v))) vBase y y := by
    have hidx : TauCeti.manifoldMorseIndex torusModel
        (dispersionSlice w (torusCoverE uBase)) (torusCoverE vBase) =
        Module.finrank ℝ (Fin 3 → ℝ) := by
      rw [hvBase, TauCeti.manifoldMorseIndex_eq_finrank_iff]
      exact hhess_p
    rw [manifoldMorseIndex_torusModel_eq] at hidx
    have hfr : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ E3 := by simp
    have hslice_eq : dispersionSlice w (torusCoverE uBase) ∘ torusCoverE =
        fun v ↦ w (torusCoverE uBase, torusCoverE v) := by
      ext v
      exact dispersionSlice_apply w (torusCoverE uBase) (torusCoverE v)
    rw [hfr, hslice_eq, ← TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank]
      at hidx
    intro y hy
    simpa [TauCeti.hessianQuadraticForm_apply] using hidx y hy
  obtain ⟨r, hr_pos, qLift, -, -, hq_an, hq_spec⟩ :=
    exists_analytic_max_lift_near hw_an hmaxB hcritB hnegB
  exact ⟨r, hr_pos, qLift, hq_an, fun u hu ↦
    ⟨(hq_spec u hu).1, (hq_spec u hu).2.1, (hq_spec u hu).2.2.1, (hq_spec u hu).2.2.2.1⟩⟩

end Papers.arxiv_1412_0598

end
