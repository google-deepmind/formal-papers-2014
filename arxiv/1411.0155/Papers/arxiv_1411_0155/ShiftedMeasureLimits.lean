module

public import Papers.arxiv_1411_0155.DelayedControl

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-Limit Identities for Time-Shifted Vector Fields Along a Trajectory

Formalizes the Fubini, subinterval discrepancy, and dominated-convergence measure-limit lemmas
(Eqs. (`\ref{C1}`)–(`\ref{F1}`)) from Section 5 of R. B. Vinter, *Multifunctions of Bounded
Variation* (`arXiv:1411.0155v3`, `CC0 1.0`):

- `Papers.«arxiv-1411.0155».tendsto_inv_mul_integral_sub_partialVarMeasure_right`: limit of
  `h⁻¹ ∫_{[S, T]} ⟪p(t), m(max(t - h, S), x̄(t)) - m(t, x̄(t))⟫ dt` as `h ↓ 0`.
- `Papers.«arxiv-1411.0155».tendsto_inv_mul_integral_sub_partialVarMeasure_left`: limit of
  `h⁻¹ ∫_{[S, T]} ⟪p(t), m(min(t - h, T), x̄(t)) - m(t, x̄(t))⟫ dt` as `h ↑ 0`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».tendsto_inv_mul_integral_sub_partialVarMeasure_right`
- `Papers.«arxiv-1411.0155».tendsto_inv_mul_integral_sub_partialVarMeasure_left`

## Source correspondence

- `main.tex` (Section 5, lines 1744–1815, Eqs. (`\ref{C1}`)–
  (`\ref{F1}`)): `tendsto_inv_mul_integral_sub_partialVarMeasure_right` and
  `tendsto_inv_mul_integral_sub_partialVarMeasure_left`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1411_0155

/-! ### 1. Fubini and dominated-convergence measure limits for time-shifted fields -/

section MeasureLimits

private lemma tendsto_fin_sum_add {α : Type*} {n : ℕ} {l : Filter α}
    {f : Fin n → α → ℝ} {L : Fin n → ℝ} (hf : ∀ k, Tendsto (f k) l (𝓝 (L k))) :
    Tendsto (fun x ↦ ∑ k : Fin n, f k x) l (𝓝 (∑ k : Fin n, L k)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih => simp_rw [Fin.sum_univ_castSucc]; exact (ih fun k ↦ hf k.castSucc).add (hf _)

private lemma integral_fin_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {f : Fin n → α → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    ∫ x, ∑ k : Fin n, f k x ∂μ = ∑ k : Fin n, ∫ x, f k x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : Integrable (fun x ↦ ∑ k : Fin n, f k.castSucc x) μ := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Fin.sum_univ_castSucc]
        exact (ihm fun k ↦ hf k.castSucc).add (hf (Fin.last m).castSucc)
    simp_rw [Fin.sum_univ_castSucc]
    rw [integral_add hsum (hf (Fin.last n)), ih fun k ↦ hf k.castSucc]

private lemma monotoneOn_toReal {W : ℝ → ℝ≥0∞} {S T : ℝ}
    (hW : MonotoneOn W (Ici S)) (hfin : W T < ⊤) :
    MonotoneOn (fun t ↦ (W t).toReal) (Icc S T) := fun _ ha _ hb hab ↦
  ENNReal.toReal_mono ((hW hb.1 (ha.1.trans ha.2) hb.2).trans_lt hfin).ne (hW ha.1 hb.1 hab)

private lemma iSup_cumVar_eq_of_cont {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) {S T u : ℝ}
    (hfin : cumVar F xBar A S T < ⊤) (hu : u ∈ Ioo S T)
    (hcont : ContinuousWithinAt (fun t ↦ (cumVar F xBar A S t).toReal) (Icc S T) u) :
    (⨆ a' ∈ Ico S u, cumVar F xBar A S a').toReal = (cumVar F xBar A S u).toReal := by
  have hle : (⨆ a' ∈ Ico S u, cumVar F xBar A S a') ≤ cumVar F xBar A S u :=
    iSup₂_le fun _ ha' ↦ cumVar_monotoneOn F xBar A S ha'.1 hu.1.le ha'.2.le
  have hfin_u : cumVar F xBar A S u < ⊤ :=
    (cumVar_monotoneOn F xBar A S hu.1.le (hu.1.le.trans hu.2.le) hu.2.le).trans_lt hfin
  have hnhds : Tendsto (fun t ↦ (cumVar F xBar A S t).toReal) (𝓝[<] u)
      (𝓝 (cumVar F xBar A S u).toReal) :=
    hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hu.1)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2.le))))
  have hge : (cumVar F xBar A S u).toReal ≤ (⨆ a' ∈ Ico S u, cumVar F xBar A S a').toReal := by
    refine le_of_tendsto_of_tendsto hnhds tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hu.1] with t ht
    exact ENNReal.toReal_mono (hle.trans_lt hfin_u).ne
      (le_iSup₂ (f := fun a' (_ : a' ∈ Ico S u) ↦ cumVar F xBar A S a') t ⟨ht.1.le, ht.2⟩)
  exact le_antisymm (ENNReal.toReal_mono hfin_u.ne hle) hge

private lemma iInf_cumVar_eq_of_cont {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] (F : ℝ → X → P → Set V) (xBar : ℝ → X) (A : Set P) {S T u : ℝ}
    (hfin : cumVar F xBar A S T < ⊤) (hu : u ∈ Ioo S T)
    (hcont : ContinuousWithinAt (fun t ↦ (cumVar F xBar A S t).toReal) (Icc S T) u) :
    (⨅ b' ∈ Ioc u T, cumVar F xBar A S b').toReal = (cumVar F xBar A S u).toReal := by
  have hge_e : cumVar F xBar A S u ≤ ⨅ b' ∈ Ioc u T, cumVar F xBar A S b' :=
    le_iInf₂ fun _ hb' ↦ cumVar_monotoneOn F xBar A S hu.1.le (hu.1.le.trans hb'.1.le) hb'.1.le
  have hnhds : Tendsto (fun t ↦ (cumVar F xBar A S t).toReal) (𝓝[>] u)
      (𝓝 (cumVar F xBar A S u).toReal) :=
    hcont.tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hu.2)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hu.1.le))))
  have hle : (⨅ b' ∈ Ioc u T, cumVar F xBar A S b').toReal ≤ (cumVar F xBar A S u).toReal := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hnhds ?_
    filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
    have ht_lt : cumVar F xBar A S t < ⊤ :=
      (cumVar_monotoneOn F xBar A S (hu.1.le.trans ht.1.le) (hu.1.le.trans hu.2.le)
        ht.2.le).trans_lt hfin
    exact ENNReal.toReal_mono ht_lt.ne (iInf₂_le t ⟨ht.1, ht.2.le⟩)
  exact le_antisymm hle
    (ENNReal.toReal_mono ((iInf₂_le T ⟨hu.2, le_rfl⟩).trans_lt hfin).ne hge_e)

private lemma continuousAt_m_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {S T δ' δ ε₀ h₀ : ℝ} (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T))
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hδ : δ ∈ Ioo 0 δ') (hε₀ : 0 < ε₀)
    (hε₀_m : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ ε₀ T < ⊤)
    (hh₀ : 0 < h₀) (hmod : canonicalModulus xBar S T (2 * h₀) ≤ δ)
    {c t₀ : ℝ} (hc : c ∈ Ioo (-h₀) h₀) (ht₀ : t₀ ∈ Ioo S T) (hs₀ : t₀ + c ∈ Ioo S T)
    (hc_m : ContinuousWithinAt
      (fun s ↦ (cumVarEpsDelta (fun u x (_ : Unit) ↦ {m u x}) xBar univ S δ ε₀ s).toReal)
      (Icc S T) (t₀ + c)) :
    ContinuousAt (fun t ↦ m (t + c) (xBar t)) t₀ := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun s x _ ↦ {m s x}
  let s₀ := t₀ + c; have hs₀_icc : s₀ ∈ Icc S T := Ioo_subset_Icc_self hs₀
  have ht₀_icc : t₀ ∈ Icc S T := Ioo_subset_Icc_self ht₀
  have hxs₀_ball : xBar t₀ ∈ Metric.ball (xBar s₀) δ' := by
    rw [Metric.mem_ball]
    have hle : |t₀ - s₀| ≤ 2 * h₀ := by
      rw [show t₀ - s₀ = -c by dsimp [s₀]; ring, abs_neg]; linarith [abs_lt.mpr hc]
    exact (dist_le_canonicalModulus hxBar ht₀_icc hs₀_icc).trans_lt
      (((monotoneOn_canonicalModulus hxBar (abs_nonneg _) (mem_Ici.mpr (by positivity)) hle).trans
        hmod).trans_lt hδ.2)
  have hT2 : Tendsto (fun t ↦ ‖m s₀ (xBar t) - m s₀ (xBar t₀)‖) (𝓝 t₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr
      ((((hm_c1 s₀ hs₀_icc).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hxs₀_ball))).comp
        ((hxBar t₀ ht₀_icc).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))).tendsto)
  have hT1 : Tendsto (fun t ↦ ‖m (t + c) (xBar t) - m s₀ (xBar t)‖) (𝓝 t₀) (𝓝 0) := by
    let W : ℝ → ℝ := fun s ↦ (cumVarEpsDelta mMF xBar univ S δ ε₀ s).toReal
    have h_ev : ∀ᶠ t in 𝓝 t₀, t + c ∈ Ioo S T :=
      (continuous_id.add_const c).continuousAt.tendsto (Ioo_mem_nhds hs₀.1 hs₀.2)
    have hm_t : ∀ (g : ℝ → ℝ) (hg : Continuous g) (hgs₀ : g t₀ = s₀)
        (hsub : ∀ᶠ t in 𝓝 t₀, g t ∈ Icc S T), Tendsto (fun t ↦ W (g t)) (𝓝 t₀) (𝓝 (W s₀)) :=
      fun g hg hgs₀ hsub ↦ hc_m.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by change Tendsto g (𝓝 t₀) (𝓝 s₀); rw [← hgs₀]; exact hg.continuousAt.tendsto, hsub⟩)
    have hW_diff : Tendsto (fun t ↦ W (max (t + c) s₀) - W (min (t + c) s₀)) (𝓝 t₀) (𝓝 0) := by
      have hm1 := hm_t (fun t ↦ max (t + c) s₀) (by fun_prop) (max_self s₀)
        (h_ev.mono fun _ htc ↦ ⟨hs₀_icc.1.trans (le_max_right _ _), max_le htc.2.le hs₀_icc.2⟩)
      have hm2 := hm_t (fun t ↦ min (t + c) s₀) (by fun_prop) (min_self s₀)
        (h_ev.mono fun _ htc ↦ ⟨le_min htc.1.le hs₀_icc.1, (min_le_right _ _).trans hs₀_icc.2⟩)
      simpa only [sub_self] using hm1.sub hm2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hW_diff
    have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo S T ∧ t + c ∈ Ioo S T ∧ |t - t₀| < min h₀ ε₀ :=
      Filter.Eventually.and (Ioo_mem_nhds ht₀.1 ht₀.2) (Filter.Eventually.and h_ev
        (Metric.eventually_nhds_iff.mpr ⟨min h₀ ε₀, lt_min hh₀ hε₀,
          fun t ht ↦ by simpa [Real.dist_eq] using ht⟩))
    filter_upwards [hev] with t ⟨ht, htc, htd⟩
    let a := min (t + c) s₀; let b := max (t + c) s₀
    have ha_icc : a ∈ Icc S T := ⟨le_min htc.1.le hs₀_icc.1, min_le_of_left_le htc.2.le⟩
    have hb_icc : b ∈ Icc S T := ⟨le_max_of_le_left htc.1.le, max_le htc.2.le hs₀_icc.2⟩
    have hba_eq : b - a = |t - t₀| := by
      dsimp [a, b, s₀]; rcases le_total (t + c) (t₀ + c) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by linarith)]; ring
    have hx_tube : xBar t ∈ trajectoryTube xBar a b δ := by
      refine mem_trajectoryTube.mpr ⟨s₀, ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩
      rw [Metric.mem_closedBall]
      have hts₀ : |t - s₀| ≤ 2 * h₀ := by
        rw [show t - s₀ = (t - t₀) - c by dsimp [s₀]; ring]
        exact (abs_sub _ _).trans (by linarith [htd.le.trans (min_le_left _ _), abs_lt.mpr hc])
      exact (dist_le_canonicalModulus hxBar (Ioo_subset_Icc_self ht) hs₀_icc).trans
        ((monotoneOn_canonicalModulus hxBar (abs_nonneg _)
          (mem_Ici.mpr (by positivity)) hts₀).trans hmod)
    have hinc := toReal_hausdorffEDist_le_cumVarEpsDelta_sub (F := mMF) ha_icc.1 min_le_max
      (hba_eq ▸ (htd.trans_le (min_le_right _ _)).le)
      ((cumVarEpsDelta_monotoneOn mMF xBar univ S δ ε₀ hb_icc.1 (hb_icc.1.trans hb_icc.2)
        hb_icc.2).trans_lt hε₀_m) hx_tube (mem_univ ())
    rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm,
      ENNReal.toReal_ofReal (norm_nonneg _)] at hinc
    rcases le_total (t + c) s₀ with hle | hle
    · simpa [a, b, max_eq_right hle, min_eq_left hle, norm_sub_rev] using hinc
    · simpa [a, b, max_eq_left hle, min_eq_right hle] using hinc
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using hT1.add hT2)
  calc ‖m (t + c) (xBar t) - m s₀ (xBar t₀)‖
      = ‖(m (t + c) (xBar t) - m s₀ (xBar t)) + (m s₀ (xBar t) - m s₀ (xBar t₀))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _

private lemma integrableOn_m_clamp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {S T δ' δ ε₀ h₀ : ℝ}
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (hxBar : ContinuousOn xBar (Icc S T))
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hδ : δ ∈ Ioo 0 δ') (hε₀ : 0 < ε₀)
    (hε₀_m : cumVarEpsDelta (fun t x (_ : Unit) ↦ {m t x}) xBar univ S δ ε₀ T < ⊤)
    (hST : S < T) (hh₀ : 0 < h₀) (hmod : canonicalModulus xBar S T (2 * h₀) ≤ δ)
    {h : ℝ} (hh : h ∈ Ioo (-h₀) h₀) (hhε : |h| ≤ ε₀) :
    IntegrableOn (fun t ↦ m (min (max (t - h) S) T) (xBar t) - m t (xBar t)) (Icc S T) := by
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun s x _ ↦ {m s x}
  let N : Set ℝ := {u ∈ Icc S T |
    ¬ ContinuousWithinAt (fun s ↦ (cumVarEpsDelta mMF xBar univ S δ ε₀ s).toReal) (Icc S T) u}
  have hN : N.Countable := (monotoneOn_toReal (cumVarEpsDelta_monotoneOn mMF xBar univ S δ ε₀)
    hε₀_m).countable_not_continuousWithinAt
  let C := N ∪ ((· + h) '' N) ∪ {S + h, T + h}; let U := Ioo S T \ C
  have hC : C.Countable :=
    (hN.union (hN.image _)).union ((Set.countable_singleton _).union (Set.countable_singleton _))
  have hU_ae : (U : Set ℝ) =ᵐ[volume] Icc S T := by
    have hdiff1 : (Icc S T \ U : Set ℝ) ⊆ ({S, T} ∪ C : Set ℝ) := fun x hx ↦ by
      rw [Set.mem_sdiff, Set.mem_sdiff] at hx
      by_cases hxC : x ∈ C
      · exact Or.inr hxC
      · left; rcases hx.1.1.eq_or_lt with rfl | hSx
        · exact Or.inl rfl
        · rcases hx.1.2.eq_or_lt with rfl | hxT
          · exact Or.inr rfl
          · exact False.elim (hx.2 ⟨⟨hSx, hxT⟩, hxC⟩)
    exact (ae_eq_set.mpr ⟨measure_mono_null hdiff1 (Set.Countable.measure_zero
      (((Set.countable_singleton S).union (Set.countable_singleton T)).union hC) volume), by
      rw [Set.sdiff_eq_empty.mpr (Set.sdiff_subset.trans Ioo_subset_Icc_self), measure_empty]⟩).symm
  have hmeas : AEStronglyMeasurable
      (fun t ↦ m (min (max (t - h) S) T) (xBar t) - m t (xBar t)) (volume.restrict (Icc S T)) := by
    rw [Measure.restrict_congr_set hU_ae.symm]
    refine ContinuousOn.aestronglyMeasurable (fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_)
      (measurableSet_Ioo.diff hC.measurableSet)
    have ht₀_Ioo : t₀ ∈ Ioo S T := ht₀.1
    have hc_m₀ : ContinuousWithinAt (fun s ↦ (cumVarEpsDelta mMF xBar univ S δ ε₀ s).toReal)
        (Icc S T) (t₀ + 0) := by
      rw [add_zero]; by_contra hnc; exact ht₀.2 (Or.inl (Or.inl ⟨Ioo_subset_Icc_self ht₀_Ioo, hnc⟩))
    have hcont2 : ContinuousAt (fun t ↦ m t (xBar t)) t₀ := by
      simpa only [add_zero] using continuousAt_m_shift m xBar hxBar hm_c1 hδ hε₀ hε₀_m hh₀ hmod
        (c := 0) ⟨by linarith, hh₀⟩ ht₀_Ioo (by simpa only [add_zero] using ht₀_Ioo) hc_m₀
    have hcont_end : ∀ e ∈ Icc S T, |t₀ - e| ≤ 2 * h₀ → ContinuousAt (fun t ↦ m e (xBar t)) t₀ :=
      fun e he hle ↦ (((hm_c1 e he).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball]
        exact (dist_le_canonicalModulus hxBar (Ioo_subset_Icc_self ht₀_Ioo) he).trans_lt
          (((monotoneOn_canonicalModulus hxBar (abs_nonneg _)
            (mem_Ici.mpr (by positivity)) hle).trans hmod).trans_lt hδ.2))))).comp
        ((hxBar t₀ (Ioo_subset_Icc_self ht₀_Ioo)).continuousAt (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2))
    have hcont1 : ContinuousAt (fun t ↦ m (min (max (t - h) S) T) (xBar t)) t₀ := by
      rcases lt_or_gt_of_ne (fun heq ↦ ht₀.2 (Or.inr (Or.inl heq))) with hltS | hgtS
      · refine (hcont_end S (left_mem_Icc.mpr hST.le) (by
          rw [abs_of_pos (sub_pos.mpr ht₀_Ioo.1)]; linarith [hh.2])).congr ?_
        filter_upwards [Iio_mem_nhds hltS] with t (ht : t < S + h)
        rw [max_eq_right (by linarith), min_eq_left hST.le]
      · rcases lt_or_gt_of_ne (fun heq ↦ ht₀.2 (Or.inr (Or.inr heq))) with hltT | hgtT
        · have hs₀ : t₀ + (-h) ∈ Ioo S T := ⟨by linarith, by linarith⟩
          have hc_m1 : ContinuousWithinAt
              (fun s ↦ (cumVarEpsDelta mMF xBar univ S δ ε₀ s).toReal) (Icc S T) (t₀ + (-h)) := by
            by_contra hnc
            exact ht₀.2 (Or.inl (Or.inr ⟨t₀ + (-h), ⟨Ioo_subset_Icc_self hs₀, hnc⟩, by ring⟩))
          refine (continuousAt_m_shift m xBar hxBar hm_c1 hδ hε₀ hε₀_m hh₀ hmod
            (c := -h) ⟨by linarith [hh.2], by linarith [hh.1]⟩ ht₀_Ioo hs₀ hc_m1).congr ?_
          filter_upwards [Ioo_mem_nhds hgtS hltT] with t (ht : S + h < t ∧ t < T + h)
          rw [show t + (-h) = t - h by ring, max_eq_left (by linarith [ht.1]),
            min_eq_left (by linarith [ht.2])]
        · refine (hcont_end T (right_mem_Icc.mpr hST.le) (by
            rw [abs_of_neg (sub_neg.mpr ht₀_Ioo.2)]; linarith [hh.1])).congr ?_
          filter_upwards [Ioi_mem_nhds hgtT] with t (ht : T + h < t)
          rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    exact hcont1.sub hcont2
  let Cval : ℝ := (cumVarEpsDelta mMF xBar univ S δ ε₀ T).toReal
  refine (integrableOn_const (C := Cval) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let φ := min (max (t - h) S) T; let a := min φ t; let b := max φ t
  have hφ_icc : φ ∈ Icc S T := ⟨le_min (le_max_right _ _) hST.le, min_le_right _ _⟩
  have ha_icc : a ∈ Icc S T := ⟨le_min hφ_icc.1 ht.1, min_le_of_left_le hφ_icc.2⟩
  have hb_icc : b ∈ Icc S T := ⟨le_max_of_le_left hφ_icc.1, max_le hφ_icc.2 ht.2⟩
  have hba_le : b - a ≤ ε₀ := by
    have heq : b - a = |φ - t| := by
      dsimp [a, b]; rcases le_total φ t with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by linarith)]
    have hφt : |φ - t| ≤ |h| := by
      dsimp [φ]; rw [abs_le]
      rcases le_total (t - h) S with h1 | h1
      · rw [max_eq_right h1, min_eq_left hST.le]
        constructor <;> linarith [ht.1, abs_nonneg h, le_abs_self h]
      · rw [max_eq_left h1]; rcases le_total (t - h) T with h2 | h2
        · rw [min_eq_left h2]; constructor <;> linarith [le_abs_self h, neg_le_abs h]
        · rw [min_eq_right h2]; constructor <;> linarith [ht.2, abs_nonneg h, neg_le_abs h]
    exact heq ▸ hφt.trans hhε
  have hinc := toReal_hausdorffEDist_le_cumVarEpsDelta_sub (F := mMF) ha_icc.1 min_le_max hba_le
    ((cumVarEpsDelta_monotoneOn mMF xBar univ S δ ε₀ hb_icc.1 (hb_icc.1.trans hb_icc.2)
      hb_icc.2).trans_lt hε₀_m)
    (mem_trajectoryTube.mpr ⟨t, ⟨min_le_right φ t, le_max_right φ t⟩,
      Metric.mem_closedBall_self hδ.1.le⟩) (mem_univ ())
  rw [Metric.hausdorffEDist_singleton, edist_dist, dist_eq_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)] at hinc
  have hle_C : (cumVarEpsDelta mMF xBar univ S δ ε₀ b).toReal -
      (cumVarEpsDelta mMF xBar univ S δ ε₀ a).toReal ≤ Cval := by
    have ha_nn : 0 ≤ (cumVarEpsDelta mMF xBar univ S δ ε₀ a).toReal := ENNReal.toReal_nonneg
    have hb_le : (cumVarEpsDelta mMF xBar univ S δ ε₀ b).toReal ≤ Cval :=
      ENNReal.toReal_mono hε₀_m.ne (cumVarEpsDelta_monotoneOn mMF xBar univ S δ ε₀ hb_icc.1
        (hb_icc.1.trans hb_icc.2) hb_icc.2)
    linarith
  dsimp only [a, b] at hinc hle_C
  rcases le_total φ t with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hinc hle_C
    rw [norm_sub_rev] at hinc; exact hinc.trans hle_C
  · rw [min_eq_right hle, max_eq_left hle] at hinc hle_C; exact hinc.trans hle_C

private lemma integral_monotoneOn_sub_max_le {W : ℝ → ℝ} {S T h : ℝ}
    (hST : S ≤ T) (hh : 0 < h) (hW_mono : MonotoneOn W (Icc S T)) (hWS : 0 ≤ W S) :
    ∫ t in Icc S T, (W t - W (max (t - h) S)) ≤ W T * h := by
  have hW_int : IntegrableOn W (Icc S T) := hW_mono.integrableOn_isCompact isCompact_Icc
  have hW_iv : IntervalIntegrable W volume S T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr hW_int
  let W_shift : ℝ → ℝ := fun t ↦ W (max (t - h) S)
  have hWs_mono : MonotoneOn W_shift (Icc S T) := fun a ha b hb hab ↦
    hW_mono ⟨le_max_right _ _, max_le ((sub_le_self a hh.le).trans ha.2) hST⟩
      ⟨le_max_right _ _, max_le ((sub_le_self b hh.le).trans hb.2) hST⟩
      (max_le_max_right S (sub_le_sub_right hab h))
  have hWs_iv : IntervalIntegrable W_shift volume S T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hST).mpr
      (hWs_mono.integrableOn_isCompact isCompact_Icc)
  rw [show (∫ t in Icc S T, (W t - W_shift t)) = ∫ t in S..T, (W t - W_shift t) by
      rw [intervalIntegral.integral_of_le hST, ← integral_Icc_eq_integral_Ioc]]
  by_cases hh_big : T - S < h
  · calc (∫ t in S..T, (W t - W_shift t))
        ≤ ∫ _ in S..T, W T := intervalIntegral.integral_mono_on hST (hW_iv.sub hWs_iv)
          intervalIntegrable_const fun t ht ↦ by
            have h1 : W t ≤ W T := hW_mono ht ⟨hST, le_rfl⟩ ht.2
            have h2 : W S ≤ W_shift t := hW_mono ⟨le_rfl, hST⟩
              ⟨le_max_right _ _, max_le ((sub_le_self t hh.le).trans ht.2) hST⟩ (le_max_right _ _)
            dsimp [W_shift] at h2 ⊢; linarith
      _ = (T - S) * W T := by simp
      _ ≤ h * W T := mul_le_mul_of_nonneg_right hh_big.le
          (hWS.trans (hW_mono ⟨le_rfl, hST⟩ ⟨hST, le_rfl⟩ hST))
      _ = W T * h := mul_comm _ _
  · push Not at hh_big
    have hSh : S + h ∈ Icc S T := ⟨by linarith, by linarith⟩
    have hTh : T - h ∈ Icc S T := ⟨by linarith, by linarith⟩
    have hWi : ∀ {a b : ℝ}, a ∈ Icc S T → b ∈ Icc S T → a ≤ b →
        IntervalIntegrable W volume a b := fun ha hb hab ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hW_int.mono_set (Icc_subset_Icc ha.1 hb.2))
    have hW_left : (∫ t in S..(S + h), W_shift t) = h * W S := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ W S) fun t ht ↦ by
        rw [uIcc_of_le hSh.1] at ht; change W (max (t - h) S) = W S
        rw [max_eq_right (by linarith [ht.2])], intervalIntegral.integral_const, smul_eq_mul]; ring
    have hW_right : (∫ t in (S + h)..T, W_shift t) = ∫ s in S..(T - h), W s := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ W (t - h)) fun t ht ↦ by
        rw [uIcc_of_le hSh.2] at ht; change W (max (t - h) S) = W (t - h)
        rw [max_eq_left (by linarith [ht.1])]]
      simpa only [add_sub_cancel_right] using
        intervalIntegral.integral_comp_sub_right W h (a := S + h) (b := T)
    have hW_tot : (∫ t in S..T, W_shift t) = h * W S + ∫ s in S..(T - h), W s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hWs_iv.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hST ▸ hSh)))
        (hWs_iv.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hST ▸ hSh))), hW_left, hW_right]
    have hW_split := intervalIntegral.integral_add_adjacent_intervals
      (hWi ⟨le_rfl, hST⟩ hTh hTh.1) (hWi hTh ⟨hST, le_rfl⟩ hTh.2)
    calc (∫ t in S..T, (W t - W_shift t))
        = (∫ t in S..T, W t) - ∫ t in S..T, W_shift t := intervalIntegral.integral_sub hW_iv hWs_iv
      _ = (∫ s in (T - h)..T, W s) - h * W S := by rw [hW_tot, ← hW_split]; ring
      _ ≤ (∫ _ in (T - h)..T, W T) - 0 := sub_le_sub
          (intervalIntegral.integral_mono_on hTh.2 (hWi hTh ⟨hST, le_rfl⟩ hTh.2)
            intervalIntegrable_const fun s hs ↦ hW_mono ⟨hTh.1.trans hs.1, hs.2⟩ ⟨hST, le_rfl⟩ hs.2)
          (mul_nonneg hh.le hWS)
      _ = W T * h := by simp [mul_comm]

private lemma integral_monotoneOn_min_sub_le {W : ℝ → ℝ} {S T r' : ℝ}
    (hST : S ≤ T) (hr' : 0 < r') (hW_mono : MonotoneOn W (Icc S T)) (hWS : 0 ≤ W S) :
    ∫ t in Icc S T, (W (min (t + r') T) - W t) ≤ W T * r' := by
  let V : ℝ → ℝ := fun s ↦ W T - W (-s)
  have hV_mono : MonotoneOn V (Icc (-T) (-S)) := fun a ha b hb hab ↦
    sub_le_sub_left (hW_mono ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)) _
  have hbound := integral_monotoneOn_sub_max_le (S := -T) (T := -S) (h := r') (by linarith) hr'
    hV_mono (by simp only [V, neg_neg, sub_self, le_refl])
  have heq : (∫ t in Icc S T, (W (min (t + r') T) - W t)) =
      ∫ s in Icc (-T) (-S), (V s - V (max (s - r') (-T))) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hST,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ -S),
      ← intervalIntegral.integral_comp_neg (a := S) (b := T)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hmax : max (-s - r') (-T) = -min (s + r') T := by
      rcases le_total (s + r') T with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hle, max_eq_right (by linarith)]
    dsimp [V]; rw [hmax, neg_neg, neg_neg]; ring
  rw [heq]; refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hr'.le)
  dsimp [V]; rw [neg_neg]; linarith

private lemma aesm_measure_Icc {S T : ℝ} (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ]
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    AEStronglyMeasurable (fun t ↦ ρ.real (Subtype.val ⁻¹' Icc (f t) (g t)))
      (volume.restrict (Icc S T)) := by
  have hcoord : (fun t ↦ ρ.real (Subtype.val ⁻¹' Icc (f t) (g t))) =
      fun t ↦ if f t ≤ g t then
        ρ.real (Subtype.val ⁻¹' Iic (g t)) - ρ.real (Subtype.val ⁻¹' Iio (f t))
      else 0 := funext fun t ↦ by
    by_cases hfg : f t ≤ g t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfg h]
      have hdiff : (Subtype.val ⁻¹' Iic (g t) : Set (Icc S T)) \ Subtype.val ⁻¹' Iio (f t) =
          Subtype.val ⁻¹' Icc (f t) (g t) := by
        ext x; simp only [Set.mem_sdiff, mem_preimage, mem_Iic, mem_Iio, not_lt, mem_Icc]; tauto
      have hsub : (Subtype.val ⁻¹' Iio (f t) : Set (Icc S T)) ⊆ Subtype.val ⁻¹' Iic (g t) :=
        fun _ hx ↦ le_trans (le_of_lt hx) hfg
      rw [← hdiff, measureReal_sdiff hsub
        (isOpen_Iio.preimage continuous_subtype_val).measurableSet (measure_ne_top ρ _)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfg, Icc_eq_empty hfg, preimage_empty,
        measureReal_empty]
  rw [hcoord]
  have hm1 : Measurable (fun t ↦ ρ.real (Subtype.val ⁻¹' Iic (g t))) :=
    Monotone.measurable fun _ _ hab ↦
      measureReal_mono (Set.preimage_mono (Iic_subset_Iic.mpr (hg hab)))
  have hm2 : Measurable (fun t ↦ ρ.real (Subtype.val ⁻¹' Iio (f t))) :=
    Monotone.measurable fun _ _ hab ↦
      measureReal_mono (Set.preimage_mono fun _ (hx : _ < _) ↦ lt_of_lt_of_le hx (hf hab))
  exact (Measurable.ite (measurableSet_le hf.measurable hg.measurable)
    (hm1.sub hm2) measurable_const).aestronglyMeasurable

private lemma integrableOn_evalVecMeasure_Icc {S T : ℝ} {r : ℕ}
    (μ : Fin r → RadonSignedMeasure (Icc S T)) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) :
    IntegrableOn (fun t ↦ evalVecMeasure μ (Subtype.val ⁻¹' Icc (f t) (g t))) (Icc S T) := by
  have heq : (fun t ↦ evalVecMeasure μ (Subtype.val ⁻¹' Icc (f t) (g t))) =
      fun t ↦ ∑ k : Fin r, ((μ k) (Subtype.val ⁻¹' Icc (f t) (g t))) •
        EuclideanSpace.single k (1 : ℝ) := by
    ext t j; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  have hmeas : AEStronglyMeasurable (fun t ↦ evalVecMeasure μ (Subtype.val ⁻¹' Icc (f t) (g t)))
      (volume.restrict (Icc S T)) := by
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hsub : (fun t ↦ (μ k) (Subtype.val ⁻¹' Icc (f t) (g t))) =
        fun t ↦ (μ k).toSignedMeasure.toJordanDecomposition.posPart.real
            (Subtype.val ⁻¹' Icc (f t) (g t)) -
          (μ k).toSignedMeasure.toJordanDecomposition.negPart.real
            (Subtype.val ⁻¹' Icc (f t) (g t)) := funext fun t ↦ by
      rw [← RadonSignedMeasure.coe_toSignedMeasure]
      exact (μ k).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
        (isClosed_Icc.preimage continuous_subtype_val).measurableSet
    exact AEStronglyMeasurable.smul_const
      (hsub ▸ (aesm_measure_Icc _ hf hg).sub (aesm_measure_Icc _ hf hg)) _
  refine (integrableOn_const (C := ∑ k : Fin r, ‖μ k‖)
    (hs := measure_Icc_lt_top.ne)).mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  have hnorm_eq : ‖evalVecMeasure μ (Subtype.val ⁻¹' Icc (f t) (g t))‖ =
      ‖∑ k : Fin r, ((μ k) (Subtype.val ⁻¹' Icc (f t) (g t))) •
        EuclideanSpace.single k (1 : ℝ)‖ := by rw [← congrFun heq t]
  calc ‖evalVecMeasure μ (Subtype.val ⁻¹' Icc (f t) (g t))‖
      ≤ ∑ k : Fin r, |(μ k) (Subtype.val ⁻¹' Icc (f t) (g t))| := by
        rw [hnorm_eq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ k : Fin r, ‖μ k‖ := Finset.sum_le_sum fun k _ ↦ RadonSignedMeasure.abs_apply_le_norm _ _

private lemma fubini_partialVarMeasure_gen {S T : ℝ} (hST : S < T)
    (p : ℝ → ℝ) (hp : ContinuousOn p (Icc S T)) {Mp : ℝ} (hMp : ∀ t ∈ Icc S T, |p t| ≤ Mp)
    (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ]
    (a b a' b' : ℝ → ℝ → ℝ) (I_lim : Set ℝ)
    (ha_cont : ∀ h, Continuous (a h)) (hb_cont : ∀ h, Continuous (b h))
    (ha'_sub : ∀ s ∈ Icc S T, ∀ h > 0, S ≤ a' h s)
    (hb'_sub : ∀ s ∈ Icc S T, ∀ h > 0, b' h s ≤ T)
    (hab_flip : ∀ h > 0, ∀ t ∈ Icc S T, ∀ s : Icc S T,
      (a h t ≤ s.1 ∧ s.1 ≤ b h t) ↔ t ∈ Icc (a' h s.1) (b' h s.1))
    (hlen : ∀ h > 0, ∀ s : Icc S T, b' h s.1 - a' h s.1 ≤ h)
    (hlim_out : ∀ s : Icc S T, s.1 ∉ I_lim → ∀ h > 0, b' h s.1 ≤ a' h s.1 ∧ (a' h s.1 = b' h s.1 →
      Icc (a' h s.1) (b' h s.1) = {a' h s.1}))
    (hlim_in : ∀ s : Icc S T, s.1 ∈ I_lim → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Icc (a' h s.1) (b' h s.1) ⊆ Icc S T ∧ b' h s.1 - a' h s.1 = h ∧
      a' h s.1 ≤ s.1 ∧ s.1 ≤ b' h s.1) :
    Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T, ρ.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t)
      (𝓝[>] 0) (𝓝 (∫ s : Icc S T, (Subtype.val ⁻¹' I_lim).indicator (fun q ↦ p q.1) s ∂ρ)) := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc S T)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hMp_nn : 0 ≤ Mp := (abs_nonneg _).trans (hMp S (left_mem_Icc.mpr hST.le))
  let φ : ℝ → ℝ × Icc S T → ℝ := fun h x ↦ if a h x.1 ≤ x.2.1 ∧ x.2.1 ≤ b h x.1 then p x.1 else 0
  have hφ_int : ∀ h : ℝ, Integrable (φ h) (ν.prod ρ) := fun h ↦ by
    have hp_meas : AEStronglyMeasurable (fun x : ℝ × Icc S T ↦ p x.1) (ν.prod ρ) :=
      (hp.aestronglyMeasurable measurableSet_Icc).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    let Eset : Set (ℝ × Icc S T) := {x | a h x.1 ≤ x.2.1 ∧ x.2.1 ≤ b h x.1}
    have hset : MeasurableSet Eset :=
      ((isClosed_le ((ha_cont h).comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd)
          ((hb_cont h).comp continuous_fst))).measurableSet
    have hφ_eq : φ h = Eset.piecewise (fun x ↦ p x.1) (fun _ ↦ 0) := by
      ext x; simp [φ, Eset, Set.piecewise]
    refine (integrable_const Mp).mono'
      (hφ_eq ▸ (hp_meas.mono_measure Measure.restrict_le_self).piecewise
        hset.nullMeasurableSet aestronglyMeasurable_const) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with x hx
    dsimp [φ]; split_ifs
    · exact (Real.norm_eq_abs _).trans_le (hMp x.1 hx)
    · simpa using hMp_nn
  have hR_eq : ∀ h > 0, ∀ s : Icc S T,
      (∫ t, φ h (t, s) ∂ν) = ∫ t in Icc (a' h s.1) (b' h s.1), p t := fun h hh s ↦ by
    change (∫ t in Icc S T, φ h (t, s)) = ∫ t in Icc (a' h s.1) (b' h s.1), p t
    have hind : (∫ t in Icc S T, φ h (t, s)) =
        ∫ t in Icc S T, (Icc (a' h s.1) (b' h s.1)).indicator p t :=
      setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        dsimp [φ]; have heq := hab_flip h hh t ht s
        by_cases hm : t ∈ Icc (a' h s.1) (b' h s.1)
        · rw [indicator_of_mem hm, ite_eq_left_iff.mpr fun hn ↦ absurd (heq.mpr hm) hn]
        · rw [indicator_of_notMem hm, ite_eq_right_iff.mpr fun hp' ↦ absurd (heq.mp hp') hm]
    rw [hind, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc (ha'_sub s.1 s.2 h hh) (hb'_sub s.1 s.2 h hh))]
  have hfub : ∀ h > 0, h⁻¹ * ∫ t in Icc S T, ρ.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t =
      ∫ s : Icc S T, (h⁻¹ * ∫ t in Icc (a' h s.1) (b' h s.1), p t) ∂ρ := fun h hh ↦ by
    have hL : (∫ t in Icc S T, ρ.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t) =
        ∫ x, φ h x ∂(ν.prod ρ) := by
      rw [integral_prod _ (hφ_int h)]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      have hcond : (fun s : Icc S T ↦ φ h (t, s)) =
          (Subtype.val ⁻¹' Icc (a h t) (b h t)).indicator (fun _ ↦ p t) := by
        ext s; dsimp [φ]; by_cases hs : a h t ≤ s.1 ∧ s.1 ≤ b h t
        · rw [indicator_of_mem (show s ∈ Subtype.val ⁻¹' Icc (a h t) (b h t) from hs),
            ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
        · rw [indicator_of_notMem (show s ∉ Subtype.val ⁻¹' Icc (a h t) (b h t) from hs),
            ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hs]
      rw [hcond, integral_indicator (isClosed_Icc.preimage continuous_subtype_val).measurableSet,
        setIntegral_const, smul_eq_mul]
    have hR : (∫ s : Icc S T, (∫ t in Icc (a' h s.1) (b' h s.1), p t) ∂ρ) =
        ∫ x, φ h x ∂(ν.prod ρ) := by
      rw [integral_prod_symm _ (hφ_int h)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ (hR_eq h hh s).symm)
    rw [hL, ← hR, ← integral_const_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mp) ?_ ?_
      (integrable_const Mp) (Filter.Eventually.of_forall fun s ↦ ?_)).congr'
      (Eventually.mono self_mem_nhdsWithin fun h hh ↦ (hfub h hh).symm)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ((hφ_int h).integral_prod_right.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun s ↦ hR_eq h hh s)).const_mul h⁻¹
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hh]
    have hbound : ‖∫ t in Icc (a' h s.1) (b' h s.1), p t‖ ≤
        Mp * volume.real (Icc (a' h s.1) (b' h s.1)) :=
      norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht ↦ by
        simpa [Real.norm_eq_abs] using hMp t (Icc_subset_Icc (ha'_sub s.1 s.2 h hh)
          (hb'_sub s.1 s.2 h hh) ht)
    have hvol : volume.real (Icc (a' h s.1) (b' h s.1)) ≤ h := by
      by_cases hle : a' h s.1 ≤ b' h s.1
      · rw [Real.volume_real_Icc_of_le hle]; exact hlen h hh s
      · rw [Icc_eq_empty hle, measureReal_empty]; exact hh.le
    calc h⁻¹ * |∫ t in Icc (a' h s.1) (b' h s.1), p t|
        ≤ h⁻¹ * (Mp * h) := by gcongr; exact hbound.trans (mul_le_mul_of_nonneg_left hvol hMp_nn)
      _ = Mp := by field_simp [hh.ne']
  · by_cases hs : s.1 ∈ I_lim
    · rw [indicator_of_mem (show s ∈ Subtype.val ⁻¹' I_lim from hs), Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hcont⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hp s.1 s.2) (ε / 2) (half_pos hε)
      obtain ⟨r₁, hr₁, hr₁_ev⟩ := Metric.mem_nhdsWithin_iff.mp (hlim_in s hs)
      refine ⟨min δ₁ r₁, lt_min hδ₁ hr₁, fun h hh_pos hh_lt ↦ ?_⟩
      rw [mem_Ioi] at hh_pos
      obtain ⟨hsub, hdiff, ha_le, hb_ge⟩ :=
        hr₁_ev ⟨by simpa using hh_lt.trans_le (min_le_right _ _), hh_pos⟩
      have hvol_eq : volume.real (Icc (a' h s.1) (b' h s.1)) = h := by
        rw [Real.volume_real_Icc_of_le (ha_le.trans hb_ge), hdiff]
      have hconst : p s.1 = h⁻¹ * ∫ _ in Icc (a' h s.1) (b' h s.1), p s.1 := by
        rw [setIntegral_const, hvol_eq, smul_eq_mul]; field_simp [hh_pos.ne']
      rw [Real.dist_eq]
      conv_lhs => rw [hconst, ← mul_sub, ← integral_sub
        (hp.integrableOn_Icc.mono_set hsub) (integrableOn_const (hs := measure_Icc_lt_top.ne))]
      rw [abs_mul, abs_inv, abs_of_pos hh_pos]
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc (a' h s.1) (b' h s.1)) (C := ε / 2) (f := fun t ↦ p t - p s.1)
        measure_Icc_lt_top fun t ht ↦ by
          have htd : dist t s.1 < δ₁ := by
            rw [Real.dist_eq]
            have h1 : |t - s.1| ≤ b' h s.1 - a' h s.1 :=
              abs_le.mpr ⟨by linarith [ht.1, hb_ge], by linarith [ht.2, ha_le]⟩
            exact (h1.trans_eq hdiff).trans_lt (by
              simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt.trans_le (min_le_left _ _))
          exact (hcont (hsub ht) htd).le
      rw [Real.norm_eq_abs, hvol_eq] at hnorm
      calc h⁻¹ * |∫ t in Icc (a' h s.1) (b' h s.1), (p t - p s.1)|
          ≤ h⁻¹ * ((ε / 2) * h) := by gcongr
        _ = ε / 2 := by field_simp [hh_pos.ne']
        _ < ε := half_lt_self hε
    · rw [indicator_of_notMem (show s ∉ Subtype.val ⁻¹' I_lim from hs)]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      obtain ⟨hle, heq⟩ := hlim_out s hs h hh
      rcases hle.eq_or_lt with hba | hba
      · rw [heq hba.symm, integral_singleton, measureReal_def, Real.volume_singleton,
          ENNReal.toReal_zero, zero_smul, mul_zero]
      · rw [Icc_eq_empty (not_le.mpr hba), setIntegral_empty, mul_zero]

private lemma tendsto_inv_mul_integral_sub_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {S T δ' : ℝ} (hST : S ≤ T) (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (p : ℝ → EuclideanSpace ℝ (Fin r))
    (hxBar : ContinuousOn xBar (Icc S T)) (hp : ContinuousOn p (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T)
    (dir : Bool) :
    let sign : ℝ := if dir then 1 else -1
    let I_lim : Set ℝ := if dir then Ico S T else Ioc S T
    Tendsto (fun r' ↦ sign * (r'⁻¹ * ∫ t in Icc S T,
        inner ℝ (p t) (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t))))
      (𝓝[>] 0) (𝓝 (- integralVecMeasure (partialVarMeasure m xBar S T)
        ((Subtype.val ⁻¹' I_lim).indicator fun s ↦ p s.1))) := by
  classical
  intro sign I_lim
  let μ := partialVarMeasure m xBar S T
  rcases hST.eq_or_lt with rfl | hlt
  · have h_ind : ((Subtype.val ⁻¹' I_lim).indicator fun s : Icc S S ↦ p s.1) = 0 := by
      ext s; cases dir <;> simp [I_lim]
    rw [h_ind, show integralVecMeasure μ (0 : Icc S S → EuclideanSpace ℝ (Fin r)) = 0 by
      simp [integralVecMeasure_apply], neg_zero]
    simp [Icc_self]
  let mMF : ℝ → E → Unit → Set (EuclideanSpace ℝ (Fin r)) := fun s x _ ↦ {m s x}
  let DmMF : ℝ → E → Unit → Set (E →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    fun s x _ ↦ {fderiv ℝ (m s) x}
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, hfin_mε⟩ := hm_bv.exists_delta_eps_lt_top
  obtain ⟨δ₂, hδ₂, hfin_Dm⟩ := hDm_bv.exists_delta_lt_top
  let δ := min (min δ₁ δ₂) (δ' / 2)
  have hδ : δ ∈ Ioo 0 δ' :=
    ⟨lt_min (lt_min hδ₁ hδ₂) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hε₁_m : cumVarEpsDelta mMF xBar univ S δ ε₁ T < ⊤ :=
    HasBoundedVariationAlong.cumVarEpsDelta_lt_top hfin_mε
      ((min_le_left _ _).trans (min_le_left _ _)) le_rfl ⟨hlt.le, le_rfl⟩
  have hδ_m : cumVarDelta mMF xBar univ S δ T < ⊤ :=
    (cumVarDelta_le_cumVarEpsDelta mMF xBar univ S δ hε₁ T).trans_lt hε₁_m
  have hδ_Dm : cumVarDelta DmMF xBar univ S δ T < ⊤ :=
    HasBoundedVariationAlong.cumVarDelta_lt_top hfin_Dm
      ((min_le_left _ _).trans (min_le_right _ _)) ⟨hlt.le, le_rfl⟩
  obtain ⟨Mp_raw, hMp_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let Mp := max Mp_raw 0
  have hMp : ∀ t ∈ Icc S T, ‖p t‖ ≤ Mp := fun t ht ↦ (hMp_raw t ht).trans (le_max_left _ _)
  have hm_tend : Tendsto (fun r' ↦ canonicalModulus xBar S T (2 * r')) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ 2 * x := by fun_prop
    exact (tendsto_canonicalModulus_nhdsGT_zero hxBar).comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [mul_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact mul_pos two_pos hx⟩)
  obtain ⟨r₀, hr₀, hr₀_mod⟩ := Metric.tendsto_nhdsWithin_nhds.mp hm_tend δ hδ.1
  let h₀ := min (min (r₀ / 2) (T - S)) ε₁
  have hh₀ : 0 < h₀ := lt_min (lt_min (half_pos hr₀) (sub_pos.mpr hlt)) hε₁
  have hmod : canonicalModulus xBar S T (2 * h₀) ≤ δ := by
    have hh₀_dist : dist h₀ 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
    simpa [Real.dist_eq, abs_of_nonneg (canonicalModulus_nonneg hxBar (by positivity : 0 ≤ 2 * h₀))]
      using (hr₀_mod hh₀ hh₀_dist).le
  let a : ℝ → ℝ → ℝ := fun r' t ↦ if dir then max (t - r') S else t
  let b : ℝ → ℝ → ℝ := fun r' t ↦ if dir then t else min (t + r') T
  let a' : ℝ → ℝ → ℝ := fun r' s ↦ if dir then s else max (s - r') S
  let b' : ℝ → ℝ → ℝ := fun r' s ↦ if dir then min (s + r') T else s
  have ha_mono : ∀ r', Monotone (a r') := fun r' u v huv ↦ by
    cases dir <;> simp only [a, Bool.false_eq_true, ↓reduceIte]
    · exact huv
    · exact max_le_max_right S (sub_le_sub_right huv r')
  have hb_mono : ∀ r', Monotone (b r') := fun r' u v huv ↦ by
    cases dir <;> simp only [b, Bool.false_eq_true, ↓reduceIte]
    · exact min_le_min_right T (by linarith)
    · exact huv
  have ha_cont : ∀ r', Continuous (a r') := fun r' ↦ by
    cases dir <;> simp only [a, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hb_cont : ∀ r', Continuous (b r') := fun r' ↦ by
    cases dir <;> simp only [b, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have ha'_sub : ∀ s ∈ Icc S T, ∀ r' > 0, S ≤ a' r' s := fun s hs _ _ ↦ by
    cases dir <;> simp only [a', Bool.false_eq_true, ↓reduceIte]; exacts [le_max_right _ _, hs.1]
  have hb'_sub : ∀ s ∈ Icc S T, ∀ r' > 0, b' r' s ≤ T := fun s hs _ _ ↦ by
    cases dir <;> simp only [b', Bool.false_eq_true, ↓reduceIte]; exacts [hs.2, min_le_right _ _]
  have hab_flip : ∀ r' > 0, ∀ t ∈ Icc S T, ∀ s : Icc S T,
      (a r' t ≤ s.1 ∧ s.1 ≤ b r' t) ↔ t ∈ Icc (a' r' s.1) (b' r' s.1) := fun r' _ t ht s ↦ by
    cases dir <;> simp only [a, b, a', b', Bool.false_eq_true, ↓reduceIte, mem_Icc,
      max_le_iff, le_min_iff] <;> constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨⟨by linarith, ht.1⟩, h1⟩
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, by linarith, s.2.2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, by linarith, ht.2⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨⟨by linarith, s.2.1⟩, h1⟩
  have hlen : ∀ r' > 0, ∀ s : Icc S T, b' r' s.1 - a' r' s.1 ≤ r' := fun r' _ s ↦ by
    cases dir <;> simp only [a', b', Bool.false_eq_true, ↓reduceIte]
    · linarith [le_max_left (s.1 - r') S]
    · linarith [min_le_left (s.1 + r') T]
  have hlim_out : ∀ s : Icc S T, s.1 ∉ I_lim → ∀ r' > 0, b' r' s.1 ≤ a' r' s.1 ∧
      (a' r' s.1 = b' r' s.1 → Icc (a' r' s.1) (b' r' s.1) = {a' r' s.1}) := fun s hs r' hr' ↦ by
    cases dir <;> simp only [I_lim, a', b', Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · have hsS : s.1 = S :=
        (lt_or_eq_of_le s.2.1).resolve_left (fun hlt' ↦ hs ⟨hlt', s.2.2⟩) |>.symm
      rw [hsS, max_eq_right (by linarith)]; exact ⟨le_rfl, fun _ ↦ Icc_self _⟩
    · have hsT : s.1 = T := (lt_or_eq_of_le s.2.2).resolve_left (fun hlt' ↦ hs ⟨s.2.1, hlt'⟩)
      rw [hsT, min_eq_right (by linarith)]; exact ⟨le_rfl, fun _ ↦ Icc_self _⟩
  have hlim_in : ∀ s : Icc S T, s.1 ∈ I_lim → ∀ᶠ r' in 𝓝[>] (0 : ℝ),
      Icc (a' r' s.1) (b' r' s.1) ⊆ Icc S T ∧ b' r' s.1 - a' r' s.1 = r' ∧
      a' r' s.1 ≤ s.1 ∧ s.1 ≤ b' r' s.1 := fun s hs ↦ by
    cases dir <;> simp only [I_lim, a', b', Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.1)] with r' hr'
      rw [max_eq_left (by linarith [hr'.2])]
      exact ⟨Icc_subset_Icc (by linarith [hr'.2]) s.2.2, by ring, by linarith [hr'.1], le_rfl⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with r' hr'
      rw [min_eq_left (by linarith [hr'.2])]
      exact ⟨Icc_subset_Icc s.2.1 (by linarith [hr'.2]), by ring, le_rfl, by linarith [hr'.1]⟩
  have hcoord : ∀ k : Fin r, Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T,
      (μ k) (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k) (𝓝[>] 0)
      (𝓝 ((∫ s : Icc S T, (Subtype.val ⁻¹' I_lim).indicator (fun q ↦ p q.1 k) s
          ∂(μ k).toSignedMeasure.toJordanDecomposition.posPart) -
        (∫ s : Icc S T, (Subtype.val ⁻¹' I_lim).indicator (fun q ↦ p q.1 k) s
          ∂(μ k).toSignedMeasure.toJordanDecomposition.negPart))) := fun k ↦ by
    have hp_cont : ContinuousOn (fun t ↦ p t k) (Icc S T) :=
      (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp_continuousOn hp
    have hMp_k : ∀ t ∈ Icc S T, |p t k| ≤ Mp := fun t ht ↦
      (PiLp.norm_apply_le (p t) k).trans (hMp t ht)
    let ρp := (μ k).toSignedMeasure.toJordanDecomposition.posPart
    let ρn := (μ k).toSignedMeasure.toJordanDecomposition.negPart
    have hint_rho : ∀ (ρ : Measure (Icc S T)) [IsFiniteMeasure ρ] (h : ℝ),
        IntegrableOn (fun t ↦ ρ.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k)
          (Icc S T) := fun ρ _ h ↦ by
      refine (integrableOn_const (C := ρ.real Set.univ * Mp)
        (hs := measure_Icc_lt_top.ne)).mono' ((aesm_measure_Icc ρ (ha_mono h) (hb_mono h)).mul
          (hp_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul (measureReal_mono (subset_univ _)) (hMp_k t ht) (abs_nonneg _)
        measureReal_nonneg
    refine ((fubini_partialVarMeasure_gen hlt (fun t ↦ p t k) hp_cont hMp_k ρp
      a b a' b' I_lim ha_cont hb_cont ha'_sub hb'_sub hab_flip hlen hlim_out hlim_in).sub
      (fubini_partialVarMeasure_gen hlt (fun t ↦ p t k) hp_cont hMp_k ρn
      a b a' b' I_lim ha_cont hb_cont ha'_sub hb'_sub hab_flip hlen hlim_out hlim_in)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    have heq_fun : (fun t ↦ ρp.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k -
        ρn.real (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k) =
        fun t ↦ (μ k) (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k := funext fun t ↦ by
      rw [← RadonSignedMeasure.coe_toSignedMeasure,
        (μ k).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
          (isClosed_Icc.preimage continuous_subtype_val).measurableSet]; ring
    rw [← mul_sub, ← integral_sub (hint_rho ρp h) (hint_rho ρn h), heq_fun]
  have h_main : Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T,
      inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a h t) (b h t))))
      (𝓝[>] 0) (𝓝 (integralVecMeasure μ ((Subtype.val ⁻¹' I_lim).indicator fun s ↦ p s.1))) := by
    refine (tendsto_fin_sum_add hcoord).congr' ?_ |>.trans_eq ?_
    · filter_upwards [self_mem_nhdsWithin] with h _
      have hint_k : ∀ k : Fin r, IntegrableOn (fun t ↦
          (μ k) (Subtype.val ⁻¹' Icc (a h t) (b h t)) * p t k) (Icc S T) := fun k ↦ by
        have h1 : AEStronglyMeasurable (fun t ↦ (μ k) (Subtype.val ⁻¹' Icc (a h t) (b h t)))
            (volume.restrict (Icc S T)) := by
          have hsub : (fun t ↦ (μ k) (Subtype.val ⁻¹' Icc (a h t) (b h t))) =
              fun t ↦ (μ k).toSignedMeasure.toJordanDecomposition.posPart.real
                  (Subtype.val ⁻¹' Icc (a h t) (b h t)) -
                (μ k).toSignedMeasure.toJordanDecomposition.negPart.real
                  (Subtype.val ⁻¹' Icc (a h t) (b h t)) := funext fun t ↦ by
            rw [← RadonSignedMeasure.coe_toSignedMeasure]
            exact (μ k).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
              (isClosed_Icc.preimage continuous_subtype_val).measurableSet
          exact hsub ▸ (aesm_measure_Icc _ (ha_mono h) (hb_mono h)).sub
            (aesm_measure_Icc _ (ha_mono h) (hb_mono h))
        refine (integrableOn_const (C := ‖μ k‖ * Mp) (hs := measure_Icc_lt_top.ne)).mono'
          (h1.mul (((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) k).comp_continuousOn
            hp).aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (RadonSignedMeasure.abs_apply_le_norm _ _)
          ((PiLp.norm_apply_le (p t) k).trans (hMp t ht)) (abs_nonneg _) (norm_nonneg _)
      rw [← Finset.mul_sum, ← integral_fin_sum hint_k]
      refine congrArg (fun x ↦ h⁻¹ * x) (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_)
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, evalVecMeasure_apply, mul_comm]
    · rw [integralVecMeasure_apply]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq_ind : ∀ s : Icc S T, ((Subtype.val ⁻¹' I_lim).indicator (fun q ↦ p q.1) s) k =
          (Subtype.val ⁻¹' I_lim).indicator (fun q ↦ p q.1 k) s := fun s ↦ by
        by_cases hs : s ∈ (Subtype.val ⁻¹' I_lim : Set (Icc S T)) <;> simp [hs]
      simp_rw [heq_ind]
  have h_err : Tendsto (fun r' ↦ r'⁻¹ * ∫ t in Icc S T,
      inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
        sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t))))
      (𝓝[>] 0) (𝓝 0) := by
    let ηDm : ℝ → ℝ := fun t ↦ (cumVarDelta DmMF xBar univ S δ t).toReal
    have hfin_m := (hasBoundedVariationAlong_iff mMF xBar univ S T).mp hm_bv
    have hηDm_mono : MonotoneOn ηDm (Icc S T) :=
      monotoneOn_toReal (cumVarDelta_monotoneOn DmMF xBar univ S δ) hδ_Dm
    have hηDmS : ηDm S = 0 := by simp [ηDm]
    have hMp_nn : 0 ≤ Mp := (norm_nonneg _).trans (hMp S (left_mem_Icc.mpr hlt.le))
    have htend_rhs : Tendsto (fun r' ↦ Mp * canonicalModulus xBar S T r' * ηDm T)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := Mp)).mul
        (tendsto_canonicalModulus_nhdsGT_zero hxBar)).mul (tendsto_const_nhds (x := ηDm T))
    refine squeeze_zero_norm' ?_ htend_rhs
    filter_upwards [Ioo_mem_nhdsGT hh₀] with r' hr'
    have hr'_pos : 0 < r' := hr'.1
    have hmaj_int : IntegrableOn (fun t ↦ Mp * canonicalModulus xBar S T r' *
        (ηDm (b r' t) - ηDm (a r' t))) (Icc S T) := by
      have hη_int := hηDm_mono.integrableOn_isCompact (μ := volume) isCompact_Icc
      cases dir
      · simp only [b, a, Bool.false_eq_true, ↓reduceIte]
        have hWs : MonotoneOn (fun t ↦ ηDm (min (t + r') T)) (Icc S T) := fun u hu v hv huv ↦
          hηDm_mono ⟨le_min (hu.1.trans (le_add_of_nonneg_right hr'_pos.le)) hlt.le,
            min_le_right _ _⟩
            ⟨le_min (hv.1.trans (le_add_of_nonneg_right hr'_pos.le)) hlt.le, min_le_right _ _⟩
            (min_le_min_right T (by linarith))
        exact ((hWs.integrableOn_isCompact (μ := volume) isCompact_Icc).sub hη_int).const_mul _
      · simp only [b, a, ↓reduceIte]
        have hWs : MonotoneOn (fun t ↦ ηDm (max (t - r') S)) (Icc S T) := fun u hu v hv huv ↦
          hηDm_mono ⟨le_max_right _ _, max_le ((sub_le_self u hr'_pos.le).trans hu.2) hlt.le⟩
            ⟨le_max_right _ _, max_le ((sub_le_self v hr'_pos.le).trans hv.2) hlt.le⟩
            (max_le_max_right S (sub_le_sub_right huv r'))
        exact (hη_int.sub (hWs.integrableOn_isCompact (μ := volume) isCompact_Icc)).const_mul _
    let N₁ : Set ℝ := {u ∈ Icc S T |
      ¬ ContinuousWithinAt (fun s ↦ (cumVar mMF xBar univ S s).toReal) (Icc S T) u}
    have hN₁ : N₁.Countable := (monotoneOn_toReal (cumVar_monotoneOn mMF xBar univ S)
      hfin_m).countable_not_continuousWithinAt
    let E₀ : Set ℝ := {S, T} ∪ N₁ ∪ ((· - (if dir then -r' else r')) '' N₁)
    have hE₀ : E₀.Countable :=
      (((Set.countable_singleton S).union (Set.countable_singleton T)).union hN₁).union
        (hN₁.image _)
    have h_ae_cont : ∀ᵐ t ∂(volume.restrict (Icc S T)), t ∈ Ioo S T ∧
        ContinuousWithinAt (fun s ↦ (cumVar mMF xBar univ S s).toReal) (Icc S T) t ∧
        (t + (if dir then -r' else r') ∈ Ioo S T →
          ContinuousWithinAt (fun s ↦ (cumVar mMF xBar univ S s).toReal) (Icc S T)
            (t + (if dir then -r' else r'))) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine (ae_iff.mpr (measure_mono_null (s := _) (t := E₀) (fun t hnot_imp ↦ by
        simp only [mem_ofPred_eq, not_forall] at hnot_imp
        obtain ⟨ht_icc, hnot⟩ := hnot_imp
        by_cases ht_ioo : t ∈ Ioo S T
        · by_cases hc1 : ContinuousWithinAt (fun s ↦ (cumVar mMF xBar univ S s).toReal) (Icc S T) t
          · have hc2 : ¬ (_ → _) := fun h ↦ hnot ⟨ht_ioo, hc1, h⟩
            push Not at hc2
            exact Or.inr ⟨t + (if dir then -r' else r'),
              ⟨Ioo_subset_Icc_self hc2.1, hc2.2⟩, by ring⟩
          · exact Or.inl (Or.inr ⟨ht_icc, hc1⟩)
        · rcases ht_icc.1.eq_or_lt with rfl | hSt
          · exact Or.inl (Or.inl (Or.inl rfl))
          · rcases ht_icc.2.eq_or_lt with rfl | htT
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact False.elim (ht_ioo ⟨hSt, htT⟩)) (hE₀.measure_zero volume)))
    have h_bound_ae : ∀ᵐ t ∂(volume.restrict (Icc S T)),
        ‖inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
          sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)))‖ ≤
        Mp * canonicalModulus xBar S T r' * (ηDm (b r' t) - ηDm (a r' t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, h_ae_cont] with t ht ht_good
      have ha_icc : a r' t ∈ Icc S T := by
        cases dir <;> simp only [a, Bool.false_eq_true, ↓reduceIte]
        · exact ht
        · exact ⟨le_max_right _ _, max_le ((sub_le_self t hr'_pos.le).trans ht.2) hlt.le⟩
      have hb_icc : b r' t ∈ Icc S T := by
        cases dir <;> simp only [b, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨le_min (ht.1.trans (le_add_of_nonneg_right hr'_pos.le)) hlt.le, min_le_right _ _⟩
        · exact ht
      have hab : a r' t ≤ b r' t := by
        cases dir <;> simp only [a, b, Bool.false_eq_true, ↓reduceIte]
        · exact le_min (le_add_of_nonneg_right hr'_pos.le) ht.2
        · exact max_le (sub_le_self t hr'_pos.le) ht.1
      have hba_le : b r' t - a r' t ≤ r' := by
        cases dir <;> simp only [a, b, Bool.false_eq_true, ↓reduceIte]
        · linarith [min_le_left (t + r') T]
        · linarith [le_max_left (t - r') S]
      have hdisc := norm_partialVarMeasure_Icc_sub_le m xBar hxBar hδ' hm_c1 hm_bv hDm_bv
        ha_icc hb_icc hab hδ hδ_m hδ_Dm (by
          cases dir <;> simp only [a, b, Bool.false_eq_true, ↓reduceIte]
          exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩]) rfl (monotoneOn_canonicalModulus hxBar)
        (fun _ hu _ hv ↦ dist_le_canonicalModulus hxBar hu hv)
        ((monotoneOn_canonicalModulus hxBar (abs_nonneg _) (mem_Ici.mpr (by positivity))
          (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith [hr'.2])).trans hmod)
      have hLJ : (if a r' t = S then (0 : ℝ) else
          (cumVar mMF xBar univ S (a r' t)).toReal -
            (⨆ a' ∈ Ico S (a r' t), cumVar mMF xBar univ S a').toReal) = 0 := by
        cases dir <;> simp only [a, Bool.false_eq_true, ↓reduceIte]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_good.1.1.ne',
            iSup_cumVar_eq_of_cont mMF xBar univ hfin_m ht_good.1 ht_good.2.1, sub_self]
        · by_cases haS : max (t - r') S = S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd haS h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h haS]
            have htr_eq : max (t - r') S = t + (-r') := by
              rcases le_total (t - r') S with hle | hlt'
              · exact False.elim (haS (max_eq_right hle))
              · rw [max_eq_left hlt']; ring
            have ha_ioo : max (t - r') S ∈ Ioo S T :=
              ⟨lt_of_le_of_ne ha_icc.1 (Ne.symm haS), by linarith [ht_good.1.2, htr_eq]⟩
            rw [iSup_cumVar_eq_of_cont mMF xBar univ hfin_m ha_ioo
              (htr_eq ▸ ht_good.2.2 (by simpa [htr_eq] using ha_ioo)), sub_self]
      have hRJ : (if b r' t = T then (0 : ℝ) else
          (⨅ b' ∈ Ioc (b r' t) T, cumVar mMF xBar univ S b').toReal -
            (cumVar mMF xBar univ S (b r' t)).toReal) = 0 := by
        cases dir <;> simp only [b, Bool.false_eq_true, ↓reduceIte]
        · by_cases hbT : min (t + r') T = T
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbT h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbT]
            have htr_eq : min (t + r') T = t + r' := by
              rcases le_total T (t + r') with hle | hlt'
              · exact False.elim (hbT (min_eq_right hle))
              · exact min_eq_left hlt'
            have hb_ioo : min (t + r') T ∈ Ioo S T :=
              ⟨by linarith [ht_good.1.1, htr_eq], lt_of_le_of_ne hb_icc.2 hbT⟩
            have hc := ht_good.2.2 (by
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]; exact htr_eq ▸ hb_ioo)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true, ← htr_eq] at hc
            rw [iInf_cumVar_eq_of_cont mMF xBar univ hfin_m hb_ioo hc, sub_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_good.1.2.ne,
            iInf_cumVar_eq_of_cont mMF xBar univ hfin_m ht_good.1 ht_good.2.1, sub_self]
      rw [hLJ, hRJ, add_zero, add_zero] at hdisc
      have hvec_eq : evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
          sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)) =
          evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) -
            (m (b r' t) (xBar t) - m (a r' t) (xBar t)) := by
        cases dir <;> simp only [sign, a, b, Bool.false_eq_true, ↓reduceIte]
        · rw [show t - (-1 : ℝ) * r' = t + r' by ring,
            max_eq_left (by linarith [ht.1, hr'_pos]), neg_one_smul]; abel
        · rw [one_mul, min_eq_left (max_le (by linarith [ht.2]) hlt.le), one_smul]; abel
      have hmod_le : canonicalModulus xBar S T |b r' t - a r' t| ≤ canonicalModulus xBar S T r' :=
        monotoneOn_canonicalModulus hxBar (abs_nonneg _) (mem_Ici.mpr hr'_pos.le)
          (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact hba_le)
      have hη_nn : 0 ≤ ηDm (b r' t) - ηDm (a r' t) := sub_nonneg.mpr (hηDm_mono ha_icc hb_icc hab)
      rw [Real.norm_eq_abs, hvec_eq]
      calc |inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) -
              (m (b r' t) (xBar t) - m (a r' t) (xBar t)))|
          ≤ ‖p t‖ * ‖evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) -
              (m (b r' t) (xBar t) - m (a r' t) (xBar t))‖ := abs_real_inner_le_norm _ _
        _ ≤ Mp * (canonicalModulus xBar S T |b r' t - a r' t| * (ηDm (b r' t) - ηDm (a r' t))) :=
            mul_le_mul (hMp t ht) hdisc (norm_nonneg _) hMp_nn
        _ ≤ Mp * (canonicalModulus xBar S T r' * (ηDm (b r' t) - ηDm (a r' t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmod_le hη_nn) hMp_nn
        _ = Mp * canonicalModulus xBar S T r' * (ηDm (b r' t) - ηDm (a r' t)) := by ring
    have hint_norm := norm_integral_le_of_norm_le hmaj_int h_bound_ae
    rw [integral_const_mul] at hint_norm
    have hint_mono : ∫ t in Icc S T, (ηDm (b r' t) - ηDm (a r' t)) ≤ ηDm T * r' := by
      cases dir <;> simp only [a, b, Bool.false_eq_true, ↓reduceIte]
      · exact integral_monotoneOn_min_sub_le hlt.le hr'_pos hηDm_mono hηDmS.ge
      · exact integral_monotoneOn_sub_max_le hlt.le hr'_pos hηDm_mono hηDmS.ge
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr'_pos]
    calc r'⁻¹ * ‖∫ t in Icc S T, inner ℝ (p t)
            (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
              sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)))‖
        ≤ r'⁻¹ * (Mp * canonicalModulus xBar S T r' * (ηDm T * r')) := by
          gcongr; exact hint_norm.trans (mul_le_mul_of_nonneg_left hint_mono
            (mul_nonneg hMp_nn (canonicalModulus_nonneg hxBar hr'_pos.le)))
      _ = Mp * canonicalModulus xBar S T r' * ηDm T := by field_simp [hr'_pos.ne']
  have h_sub := h_err.sub h_main
  rw [zero_sub] at h_sub
  refine h_sub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hh₀] with r' hr'
  have hi1 := integrableOn_evalVecMeasure_Icc μ (ha_mono r') (hb_mono r')
  have hsr_mem : sign * r' ∈ Ioo (-h₀) h₀ := by
    cases dir <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, mem_Ioo] <;>
      constructor <;> linarith [hr'.1, hr'.2]
  have hsr_le : |sign * r'| ≤ ε₁ := by
    rw [abs_mul, show |sign| = 1 by cases dir <;> simp [sign], one_mul, abs_of_pos hr'.1]
    exact hr'.2.le.trans (min_le_right _ _)
  have hi2 := integrableOn_m_clamp_sub m xBar hxBar hm_c1 hδ hε₁ hε₁_m hlt hh₀ hmod hsr_mem hsr_le
  have hint_in : ∀ {w : ℝ → EuclideanSpace ℝ (Fin r)}, IntegrableOn w (Icc S T) →
      IntegrableOn (fun t ↦ inner ℝ (p t) (w t)) (Icc S T) := fun {w} hw ↦ by
    refine (hw.norm.const_mul Mp).mono' (continuous_inner.comp_aestronglyMeasurable₂
      (hp.aestronglyMeasurable measurableSet_Icc) hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMp t ht) (norm_nonneg _))
  have hsplit : (∫ t in Icc S T, inner ℝ (p t)
      (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
        sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)))) =
      (∫ t in Icc S T, inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)))) +
        sign * ∫ t in Icc S T, inner ℝ (p t)
          (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)) := by
    rw [show (fun t ↦ inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t)) +
          sign • (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)))) =
        fun t ↦ inner ℝ (p t) (evalVecMeasure μ (Subtype.val ⁻¹' Icc (a r' t) (b r' t))) +
          sign * inner ℝ (p t) (m (min (max (t - sign * r') S) T) (xBar t) - m t (xBar t)) from
        funext fun t ↦ by rw [inner_add_right, real_inner_smul_right],
      integral_add (hint_in hi1) ((hint_in hi2).const_mul sign), integral_const_mul]
  change r'⁻¹ * _ - _ = _
  rw [hsplit]
  ring

/-- Measure-limit theorem for right shifts `h ↓ 0`:
`h⁻¹ ∫_{[S, T]} ⟪p(t), m(max(t - h, S), x̄(t)) - m(t, x̄(t))⟫ dt` converges to
`- ∫_{[S, T)} ⟪p(s), d_s m(s, x̄(s))⟫` as `h → 0⁺`. -/
theorem tendsto_inv_mul_integral_sub_partialVarMeasure_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {S T δ' : ℝ} (hST : S ≤ T)
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (p : ℝ → EuclideanSpace ℝ (Fin r))
    (hxBar : ContinuousOn xBar (Icc S T)) (hp : ContinuousOn p (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T) :
    Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T,
        inner ℝ (p t) (m (max (t - h) S) (xBar t) - m t (xBar t)))
      (𝓝[>] 0) (𝓝 (- integralVecMeasure (partialVarMeasure m xBar S T)
        ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ p s.1))) := by
  refine (tendsto_inv_mul_integral_sub_dir hST m xBar p hxBar hp hδ' hm_c1 hm_bv hDm_bv
    true).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [↓reduceIte, one_mul]
  refine congrArg (fun x ↦ h⁻¹ * x) (setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_)
  rw [min_eq_left (max_le (by linarith [ht.2, hh]) hST)]

/-- Measure-limit theorem for left shifts `h ↑ 0`:
`h⁻¹ ∫_{[S, T]} ⟪p(t), m(min(t - h, T), x̄(t)) - m(t, x̄(t))⟫ dt` converges to
`- ∫_{(S, T]} ⟪p(s), d_s m(s, x̄(s))⟫` as `h → 0⁻`. -/
theorem tendsto_inv_mul_integral_sub_partialVarMeasure_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {S T δ' : ℝ} (hST : S ≤ T)
    (m : ℝ → E → EuclideanSpace ℝ (Fin r)) (xBar : ℝ → E)
    (p : ℝ → EuclideanSpace ℝ (Fin r))
    (hxBar : ContinuousOn xBar (Icc S T)) (hp : ContinuousOn p (Icc S T)) (hδ' : 0 < δ')
    (hm_c1 : ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m t) (Metric.ball (xBar t) δ'))
    (hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m t x}) xBar univ S T)
    (hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m t) x}) xBar univ S T) :
    Tendsto (fun h ↦ h⁻¹ * ∫ t in Icc S T,
        inner ℝ (p t) (m (min (t - h) T) (xBar t) - m t (xBar t)))
      (𝓝[<] 0) (𝓝 (- integralVecMeasure (partialVarMeasure m xBar S T)
        ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ p s.1))) := by
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with h hh; exact neg_pos.mpr hh⟩
  refine ((tendsto_inv_mul_integral_sub_dir hST m xBar p hxBar hp hδ' hm_c1 hm_bv hDm_bv
    false).comp hneg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
  have heq_int : (∫ t in Icc S T,
      inner ℝ (p t) (m (min (max (t - (-1 : ℝ) * -h) S) T) (xBar t) - m t (xBar t))) =
      ∫ t in Icc S T, inner ℝ (p t) (m (min (t - h) T) (xBar t) - m t (xBar t)) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
      rw [show t - (-1 : ℝ) * -h = t - h by ring, max_eq_left (by linarith [ht.1, hh])]
  simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, heq_int, inv_neg]
  ring

end MeasureLimits

end Papers.arxiv_1411_0155

end
