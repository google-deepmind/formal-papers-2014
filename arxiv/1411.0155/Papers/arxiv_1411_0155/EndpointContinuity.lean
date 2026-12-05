module

public import Papers.arxiv_1411_0155.EndpointJumpInterior

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Endpoint Continuity, Jump Formulas, and Non-Degenerate Witness for Modified Multifunctions

Completes Proposition 3.3 (`\label{prop2.3}`) from R. B. Vinter, *Multifunctions of Bounded
Variation* (`arXiv:1411.0155v1`, `CC0 1.0`), building on
`Papers.«arxiv-1411.0155».EndpointJumpInterior`:

1. Right-endpoint jump identities `\eqref{right_cont1}` and `\eqref{right_cont2}`, left-continuity
   of the modified variations at `T` (`\eqref{z1}` at `T`), and full right-endpoint jump formulas
   `\eqref{z2}` at `T` (Appendix Step 4).
2. Endpoint-continuity corollaries connecting one-sided Kuratowski jump vanishing to one-sided
   continuity of `cumVar`, used in Section 5 (`hasDerivAt_controlCost_zero`).
3. A non-degenerate non-vacuity witness jointly satisfying every hypothesis of Proposition 3.3
   with strictly positive endpoint jumps at both `S` and `T`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».cumVarDelta_eq_iSup_add_jumpRight`
- `Papers.«arxiv-1411.0155».toReal_cumVarDelta_eq_lim_add_jumpRight`
- `Papers.«arxiv-1411.0155».cumVar_eq_iSup_add_jumpRight`
- `Papers.«arxiv-1411.0155».toReal_cumVar_eq_lim_add_jumpRight`
- `Papers.«arxiv-1411.0155».tendsto_cumVarDelta_endpointModifiedMF_nhdsLT_right`
- `Papers.«arxiv-1411.0155».tendsto_toReal_cumVarDelta_endpointModifiedMF_nhdsLT_right`
- `Papers.«arxiv-1411.0155».tendsto_cumVar_endpointModifiedMF_nhdsLT_right`
- `Papers.«arxiv-1411.0155».tendsto_toReal_cumVar_endpointModifiedMF_nhdsLT_right`
- `Papers.«arxiv-1411.0155».cumVarDelta_eq_endpointModifiedMF_add_at_right`
- `Papers.«arxiv-1411.0155».cumVar_eq_endpointModifiedMF_add_at_right`
- `Papers.«arxiv-1411.0155».toReal_cumVarDelta_endpointModifiedMF_at_right`
- `Papers.«arxiv-1411.0155».toReal_cumVar_endpointModifiedMF_at_right`
- `Papers.«arxiv-1411.0155».hausdorffEDist_setLimRight_eq_zero_of_tendsto`
- `Papers.«arxiv-1411.0155».hausdorffEDist_setLimLeft_eq_zero_of_tendsto`
- `Papers.«arxiv-1411.0155».tendsto_cumVar_nhdsGT_left_of_jump_zero`
- `Papers.«arxiv-1411.0155».tendsto_cumVar_nhdsLT_right_of_jump_zero`
- `Papers.«arxiv-1411.0155».prop2_3_witnessMF`
- `Papers.«arxiv-1411.0155».prop2_3_nondegenerate`

## Source correspondence

- `main.tex` (Section 3, lines 676–825; Appendix, lines 2162–2338):
  - Step 4 (`\eqref{right_cont1}`, `\eqref{right_cont2}`, `\eqref{z1}` at `T`, `\eqref{z2}` at
    `T`): `cumVarDelta_eq_iSup_add_jumpRight`, `cumVar_eq_iSup_add_jumpRight`,
    `tendsto_cumVarDelta_endpointModifiedMF_nhdsLT_right`,
    `tendsto_cumVar_endpointModifiedMF_nhdsLT_right`,
    `cumVarDelta_eq_endpointModifiedMF_add_at_right`,
    `cumVar_eq_endpointModifiedMF_add_at_right`.

-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

noncomputable section

public section

/-! ### 1. Local order, supremum, and Hausdorff continuity helpers -/

section Helpers

private lemma le_biSup_of_mem {α β : Type*} {s : Set α} {t : Set β} (g : α → β → ℝ≥0∞)
    {x : α} (hx : x ∈ s) {a : β} (ha : a ∈ t) : g x a ≤ ⨆ z ∈ s, ⨆ b ∈ t, g z b :=
  (le_iSup₂ (f := fun b (_ : b ∈ t) ↦ g x b) a ha).trans
    (le_iSup₂ (f := fun z (_ : z ∈ s) ↦ ⨆ b ∈ t, g z b) x hx)

private lemma partition_n_pos {a b : ℝ} (hab : a < b) (Ppart : IntervalPartition a b) :
    0 < Ppart.n := by
  by_contra h0
  have hz := Ppart.pts_last
  rw [show Fin.last Ppart.n = 0 from Fin.ext (by simp [Nat.eq_zero_of_not_pos h0]),
    Ppart.pts_zero] at hz
  linarith

private lemma exists_gamma_bound {γ : ℝ → ℝ} (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0))
    {M : ℝ} (hM : 0 < M) : ∃ η > 0, ∀ r : ℝ, 0 < r → r < η → γ r ≤ M := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hγ_lim M hM
  refine ⟨η, hη_pos, fun r hr_pos hr_lt ↦ ?_⟩
  have hlt := hη hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
  rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le

private lemma ofReal_div_two_add {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) = ENNReal.ofReal θ := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma tendsto_iSup_Ico_of_monotoneOn {f : ℝ → ℝ≥0∞} {S T : ℝ} (hST : S < T)
    (hf : MonotoneOn f (Ici S)) :
    Tendsto f (𝓝[<] T) (𝓝 (⨆ t ∈ Ico S T, f t)) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [lt_iSup_iff, mem_Ico, exists_prop] at ha
    obtain ⟨t₀, ht₀, hat₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    exact hat₀.trans_le (hf ht₀.1 (ht₀.1.trans ht.1.le) ht.1.le)
  · filter_upwards [Ioo_mem_nhdsLT hST] with t ht
    exact (le_iSup₂ (f := fun u (_ : u ∈ Ico S T) ↦ f u) t ⟨ht.1.le, ht.2⟩).trans_lt hb

private lemma toReal_iSup_mem_eq {α : Type*} {s : Set α} {g : α → ℝ≥0∞}
    (hfin : (⨆ a ∈ s, g a) < ⊤) : (⨆ a ∈ s, g a).toReal = ⨆ a ∈ s, (g a).toReal := by
  by_cases hs : s.Nonempty
  · refine le_antisymm ?_ (Real.iSup_le (fun a ↦ Real.iSup_le (fun ha ↦ ENNReal.toReal_mono
      hfin.ne (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ g b) a ha)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)
    have hbdd : BddAbove (Set.range fun a : α ↦ ⨆ (_ : a ∈ s), (g a).toReal) :=
      ⟨(⨆ a ∈ s, g a).toReal, fun _ ⟨a, ha_eq⟩ ↦ ha_eq ▸ Real.iSup_le (fun ha ↦
        ENNReal.toReal_mono hfin.ne (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ g b) a ha))
        ENNReal.toReal_nonneg⟩
    have hle_ofReal : (⨆ a ∈ s, g a) ≤ ENNReal.ofReal (⨆ a ∈ s, (g a).toReal) :=
      iSup₂_le fun a ha ↦ by
        rw [← ENNReal.ofReal_toReal ((le_iSup₂ (f := fun b (_ : b ∈ s) ↦ g b) a ha).trans_lt
          hfin).ne]
        exact ENNReal.ofReal_le_ofReal ((show (g a).toReal ≤ ⨆ (_ : a ∈ s), (g a).toReal by
          simp [ha]).trans (le_ciSup hbdd a))
    obtain ⟨a₀, ha₀⟩ := hs
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal).trans_eq (ENNReal.toReal_ofReal
      ((show (0 : ℝ) ≤ ⨆ (_ : a₀ ∈ s), (g a₀).toReal by simp [ha₀]).trans (le_ciSup hbdd a₀)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]; simp

private lemma toReal_biSup_eq {α β : Type*} {s : Set α} {t : Set β} {g : α → β → ℝ≥0∞}
    (hfin : (⨆ x ∈ s, ⨆ a ∈ t, g x a) < ⊤) :
    (⨆ x ∈ s, ⨆ a ∈ t, g x a).toReal = ⨆ x ∈ s, ⨆ a ∈ t, (g x a).toReal := by
  rw [toReal_iSup_mem_eq hfin]; refine iSup_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [hx, toReal_iSup_mem_eq ((le_iSup₂ (f := fun z (_ : z ∈ s) ↦ ⨆ a ∈ t, g z a) x hx).trans_lt
      hfin)]
  · simp [hx]

private lemma tendsto_biSup_closedBall_nhdsGT {E P : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] {A : Set P} (hA : IsCompact A) {x₀ : E} {δ δ₁ : ℝ} (hδ₁ : δ < δ₁)
    {g : E → P → ℝ≥0∞}
    (hg_cont : ∀ eps > 0, ∃ η > 0, ∀ x ∈ Metric.closedBall x₀ δ₁,
      ∀ x' ∈ Metric.closedBall x₀ δ₁, ∀ a ∈ A, ∀ a' ∈ A,
        dist x x' + dist a a' < η → g x a ≤ g x' a' + ENNReal.ofReal eps) :
    Tendsto (fun r ↦ ⨆ x ∈ Metric.closedBall x₀ r, ⨆ a ∈ A, g x a)
      (𝓝[>] δ) (𝓝 (⨆ x ∈ Metric.closedBall x₀ δ, ⨆ a ∈ A, g x a)) := by
  rw [tendsto_order]; refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hu.trans_le (iSup₂_le fun x hx ↦ (le_iSup₂ (f := fun z (_ : z ∈ Metric.closedBall x₀ r) ↦
      ⨆ a ∈ A, g z a) x (Metric.closedBall_subset_closedBall hr.le hx)))
  · obtain ⟨eps, _, heps_pos, heps_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (tsub_pos_of_lt hu)
    have heps : 0 < eps := ENNReal.ofReal_pos.mp heps_pos
    obtain ⟨η, hη_pos, hη⟩ := hg_cont (eps / 2) (half_pos heps)
    obtain ⟨F, hF_sub, _, hF_cov⟩ :=
      ((isCompact_closedBall x₀ δ).prod hA).elim_finite_subcover_image
        (fun (p : E × P) (_ : p ∈ Metric.closedBall x₀ δ ×ˢ A) ↦
          Metric.isOpen_ball.prod Metric.isOpen_ball)
        (fun p hp ↦ mem_biUnion hp ⟨Metric.mem_ball_self (by positivity : 0 < η / 3),
          Metric.mem_ball_self (by positivity : 0 < η / 3)⟩)
    let U : Set (E × P) := ⋃ p ∈ F, Metric.ball p.1 (η / 3) ×ˢ Metric.ball p.2 (η / 3)
    have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
    let δ_mid : ℝ := (δ + δ₁) / 2
    have h_rad : ∃ rStar ∈ Ioo δ δ_mid, Metric.closedBall x₀ rStar ×ˢ A ⊆ U := by
      by_contra! hno
      let rSeq : ℕ → ℝ := fun n ↦ min ((δ + δ_mid) / 2) (δ + 1 / ((n : ℝ) + 1))
      have hrSeq_mem (n : ℕ) : rSeq n ∈ Ioo δ δ_mid :=
        ⟨lt_min (by dsimp [δ_mid]; linarith) (lt_add_of_pos_right δ (by positivity)),
          (min_le_left _ _).trans_lt (by dsimp [δ_mid]; linarith)⟩
      choose q hq_mem hq_notU using fun n ↦ Set.not_subset.mp (hno (rSeq n) (hrSeq_mem n))
      obtain ⟨qStar, hqStar_K, φ, hφ_mono, hφ_lim⟩ :=
        (((isCompact_closedBall x₀ δ_mid).prod hA).diff hU_open).tendsto_subseq fun n ↦
          ⟨⟨Metric.closedBall_subset_closedBall (hrSeq_mem n).2.le (hq_mem n).1, (hq_mem n).2⟩,
            hq_notU n⟩
      have hr_lim : Tendsto (fun k ↦ rSeq (φ k)) atTop (𝓝 δ) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun k ↦ (hrSeq_mem (φ k)).1.le) (fun k ↦ min_le_right _ _)
        simpa [Function.comp_def] using (tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp hφ_mono.tendsto_atTop
      have hdist_le : dist qStar.1 x₀ ≤ δ := le_of_tendsto_of_tendsto
        ((continuous_fst.comp continuous_id).tendsto _ |>.comp hφ_lim |>.dist tendsto_const_nhds)
        hr_lim (Filter.Eventually.of_forall fun k ↦ Metric.mem_closedBall.mp (hq_mem (φ k)).1)
      exact hqStar_K.2 (hF_cov ⟨Metric.mem_closedBall.mpr hdist_le, hqStar_K.1.2⟩)
    obtain ⟨rStar, hrStar_Ioo, hrStar_sub⟩ := h_rad
    filter_upwards [Ioo_mem_nhdsGT hrStar_Ioo.1] with r hr
    have hle : (⨆ x ∈ Metric.closedBall x₀ r, ⨆ a ∈ A, g x a) ≤
        (⨆ x ∈ Metric.closedBall x₀ δ, ⨆ a ∈ A, g x a) + ENNReal.ofReal (eps / 2) := by
      refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
      have hx_r : x ∈ Metric.closedBall x₀ rStar := Metric.closedBall_subset_closedBall hr.2.le hx
      obtain ⟨p, hp_F, hxp⟩ := mem_iUnion₂.mp (hrStar_sub (mk_mem_prod hx_r ha))
      have hxp1 : dist x p.1 < η / 3 := Metric.mem_ball.mp hxp.1
      have hxp2 : dist a p.2 < η / 3 := Metric.mem_ball.mp hxp.2
      exact (hη x (Metric.closedBall_subset_closedBall (hrStar_Ioo.2.le.trans (by
        dsimp [δ_mid]; linarith)) hx_r) p.1 (Metric.closedBall_subset_closedBall hδ₁.le
        (hF_sub hp_F).1) a ha p.2 (hF_sub hp_F).2 (by linarith)).trans
        (add_le_add (le_biSup_of_mem g (hF_sub hp_F).1 (hF_sub hp_F).2) le_rfl)
    have hM_fin : (⨆ x ∈ Metric.closedBall x₀ δ, ⨆ a ∈ A, g x a) ≠ ⊤ :=
      (lt_of_lt_of_le hu le_top).ne
    exact hle.trans_lt (((ENNReal.add_lt_add_iff_left hM_fin).mpr ((ENNReal.ofReal_lt_ofReal_iff
      heps).mpr (half_lt_self heps))).trans ((ENNReal.add_lt_add_iff_left hM_fin).mpr heps_lt
        |>.trans_eq (add_tsub_cancel_of_le hu.le)))

private lemma hausdorffEDist_le_of_subset_add {V : Type*} [NormedAddCommGroup V]
    {S₁ S₂ : Set V} {R : ℝ} (h12 : S₁ ⊆ S₂ + Metric.closedBall (0 : V) R)
    (h21 : S₂ ⊆ S₁ + Metric.closedBall (0 : V) R) :
    Metric.hausdorffEDist S₁ S₂ ≤ ENNReal.ofReal R := by
  have hmem : ∀ U W : Set V, U ⊆ W + Metric.closedBall (0 : V) R →
      ∀ u ∈ U, ∃ w ∈ W, edist u w ≤ ENNReal.ofReal R := fun U W hUW u hu ↦ by
    obtain ⟨w, hw, z, hz, huw⟩ := hUW hu
    exact ⟨w, hw, (edist_dist u w).trans_le (ENNReal.ofReal_le_ofReal
      (by rw [dist_eq_norm, ← huw, add_sub_cancel_left]
          simpa [Metric.mem_closedBall, dist_zero_right] using hz))⟩
  exact Metric.hausdorffEDist_le_of_mem_edist (hmem S₁ S₂ h12) (hmem S₂ S₁ h21)

private lemma hausdorffEDist_modulus_le {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] {G : E → P → Set V} {K : Set E} {A : Set P} {γ : ℝ → ℝ}
    (hmod : ∀ x ∈ K, ∀ x' ∈ K, ∀ a ∈ A, ∀ a' ∈ A,
      G x a ⊆ G x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    {eps : ℝ} {x x' : E} {a a' : P} (hx : x ∈ K) (hx' : x' ∈ K) (ha : a ∈ A) (ha' : a' ∈ A)
    (hγ_le : dist x x' + dist a a' ≠ 0 → γ (dist x x' + dist a a') ≤ eps) :
    Metric.hausdorffEDist (G x a) (G x' a') ≤ ENNReal.ofReal eps := by
  by_cases hzero : dist x x' + dist a a' = 0
  · obtain rfl : x = x' := dist_le_zero.mp (by linarith [dist_nonneg (x := a) (y := a')])
    obtain rfl : a = a' := dist_le_zero.mp (by linarith [dist_nonneg (x := x) (y := x)])
    simp
  · have h21 := hmod x' hx' x hx a' ha' a ha; rw [dist_comm x' x, dist_comm a' a] at h21
    exact (hausdorffEDist_le_of_subset_add (hmod x hx x' hx' a ha a' ha') h21).trans
      (ENNReal.ofReal_le_ofReal (hγ_le hzero))

private lemma jump_pair_modulus_cont {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] {G₁ G₂ : E → P → Set V} {K : Set E} {A : Set P} {γ : ℝ → ℝ}
    (hmod₁ : ∀ x ∈ K, ∀ x' ∈ K, ∀ a ∈ A, ∀ a' ∈ A,
      G₁ x a ⊆ G₁ x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hmod₂ : ∀ x ∈ K, ∀ x' ∈ K, ∀ a ∈ A, ∀ a' ∈ A,
      G₂ x a ⊆ G₂ x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    ∀ eps > 0, ∃ η > 0, ∀ x ∈ K, ∀ x' ∈ K, ∀ a ∈ A, ∀ a' ∈ A,
      dist x x' + dist a a' < η →
        Metric.hausdorffEDist (G₁ x a) (G₂ x a) ≤
          Metric.hausdorffEDist (G₁ x' a') (G₂ x' a') + ENNReal.ofReal eps := by
  intro eps heps
  obtain ⟨η, hη_pos, hη⟩ := exists_gamma_bound hγ_lim (half_pos heps)
  refine ⟨η, hη_pos, fun x hx x' hx' a ha a' ha' hdist ↦ ?_⟩
  have hbd : dist x x' + dist a a' ≠ 0 → γ (dist x x' + dist a a') ≤ eps / 2 := fun hne ↦
    hη _ (lt_of_le_of_ne (add_nonneg dist_nonneg dist_nonneg) (Ne.symm hne)) hdist
  calc Metric.hausdorffEDist (G₁ x a) (G₂ x a)
      ≤ Metric.hausdorffEDist (G₁ x a) (G₁ x' a') + Metric.hausdorffEDist (G₁ x' a') (G₂ x' a') +
          Metric.hausdorffEDist (G₂ x' a') (G₂ x a) :=
        Metric.hausdorffEDist_triangle.trans (add_le_add Metric.hausdorffEDist_triangle le_rfl)
    _ ≤ ENNReal.ofReal (eps / 2) + Metric.hausdorffEDist (G₁ x' a') (G₂ x' a') +
          ENNReal.ofReal (eps / 2) :=
        add_le_add (add_le_add (hausdorffEDist_modulus_le hmod₁ hx hx' ha ha' hbd) le_rfl)
          (Metric.hausdorffEDist_comm.trans_le (hausdorffEDist_modulus_le hmod₂ hx hx' ha ha' hbd))
    _ = Metric.hausdorffEDist (G₁ x' a') (G₂ x' a') + ENNReal.ofReal eps := by
        rw [add_comm (ENNReal.ofReal (eps / 2)), add_assoc, ofReal_div_two_add heps.le]

private lemma iSup_mesh_add_const {E P V : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (A : Set P) (δ ε S t : ℝ) (hSt : S < t)
    (hε : 0 < ε) (c : ℝ≥0∞) :
    (⨆ Ppart : IntervalPartition S t, ⨆ (_ : Ppart.mesh ≤ ε), partVarSum F xBar A δ Ppart) + c =
      ⨆ Ppart : IntervalPartition S t, ⨆ (_ : Ppart.mesh ≤ ε),
        (partVarSum F xBar A δ Ppart + c) := by
  obtain ⟨P₀, hP₀⟩ := IntervalPartition.exists_mesh_le hSt.le hε
  let _ : Nonempty (IntervalPartition S t) := ⟨P₀⟩
  refine le_antisymm ?_ (iSup₂_le fun Ppart hmesh ↦ add_le_add
    (le_iSup₂ (f := fun Q (_ : Q.mesh ≤ ε) ↦ partVarSum F xBar A δ Q) Ppart hmesh) le_rfl)
  rw [ENNReal.iSup_add]; refine iSup_le fun Ppart ↦ ?_
  by_cases hm : Ppart.mesh ≤ ε
  · exact (add_le_add (le_of_eq (by simp [hm])) le_rfl).trans
      (le_iSup₂ (f := fun Q (_ : Q.mesh ≤ ε) ↦ partVarSum F xBar A δ Q + c) Ppart hm)
  · simp only [hm, iSup_false, ENNReal.bot_eq_zero, zero_add]
    exact le_add_self.trans (le_iSup₂ (f := fun Q (_ : Q.mesh ≤ ε) ↦
      partVarSum F xBar A δ Q + c) P₀ hP₀)

end Helpers

/-! ### 2. Appendix Step 4: right-endpoint jump formulas and left-continuity at `T` -/

section AppendixStepFour

private lemma cumVarDelta_add_jump_le_cumVarEpsDelta {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (xBar : ℝ → E) (A : Set P) (δ : ℝ)
    {S T ε : ℝ} (hε : ε ∈ Ioo 0 (T - S)) :
    cumVarDelta F xBar A S δ (T - ε) +
        (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) ≤
      cumVarEpsDelta F xBar A S δ ε T := by
  have hS_Teps : S < T - ε := by linarith [hε.2]
  have hTeps_T : T - ε < T := by linarith [hε.1]
  refine le_of_tendsto_of_tendsto ((tendsto_cumVarEpsDelta F xBar A S δ (T - ε)).add
    tendsto_const_nhds) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT hε.1] with ε' hε'
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hS_Teps,
    iSup_mesh_add_const F xBar A δ ε' S (T - ε) hS_Teps hε'.1]
  refine iSup₂_le fun Ppart hmesh ↦ ?_
  have hcat := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ)
    (Ppart.concat (IntervalPartition.single hTeps_T))
    ((Ppart.mesh_concat_le _).trans (max_le (hmesh.trans hε'.2.le)
      (by rw [IntervalPartition.mesh_single]; linarith)))
  rw [partVarSum_concat, partVarSum_single] at hcat
  refine le_trans (add_le_add le_rfl (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_)) hcat
  exact le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F T z b) (F (T - ε) z b))
    (closedBall_subset_trajectoryTube (right_mem_Icc.mpr hTeps_T.le) δ hx) ha

private lemma tendsto_sub_nhdsGT_zero_nhdsLT (T : ℝ) :
    Tendsto (fun ε : ℝ ↦ T - ε) (𝓝[>] 0) (𝓝[<] T) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds.sub continuousWithinAt_id :
        Tendsto (fun ε : ℝ ↦ T - ε) (𝓝[>] 0) (𝓝 (T - 0))),
      by filter_upwards [self_mem_nhdsWithin] with ε hε; exact sub_lt_self T hε⟩

/-- Right-endpoint jump identity `\eqref{right_cont1}` for `cumVarDelta`. -/
theorem cumVarDelta_eq_iSup_add_jumpRight {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta F xBar A S δ T =
      (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') +
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a) := by
  let JR : ℝ → ℝ≥0∞ := fun r ↦ ⨆ x ∈ Metric.closedBall (xBar T) r, ⨆ a ∈ A,
    Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)
  have hfin_δ : cumVarDelta F xBar A S δ T < ⊤ :=
    HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ.2.le ⟨hST.le, le_rfl⟩
  have hfin_L : (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') < ⊤ :=
    (iSup₂_le fun _ hT' ↦ cumVarDelta_monotoneOn F xBar A S δ hT'.1 hST.le hT'.2.le).trans_lt
      hfin_δ
  have hfin_JR : JR δ < ⊤ := jumpRight_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  refine le_antisymm ?_ ?_
  · let δmid : ℝ := (δ + δBar) / 2
    have hδ_mid : δ < δmid := by dsimp [δmid]; linarith [hδ.2]
    have hmid_δBar : δmid < δBar := by dsimp [δmid]; linarith [hδ.2]
    have hJR_tend : Tendsto (fun r ↦ (JR r).toReal) (𝓝[>] δ) (𝓝 (JR δ).toReal) := by
      refine (ENNReal.tendsto_toReal hfin_JR.ne).comp (tendsto_biSup_closedBall_nhdsGT hA hδ_mid ?_)
      exact jump_pair_modulus_cont
        (fun x hx x' hx' a ha a' ha' ↦ hcont T ⟨hST.le, le_rfl⟩ x
          (Metric.closedBall_subset_closedBall hmid_δBar.le hx) x'
          (Metric.closedBall_subset_closedBall hmid_δBar.le hx') a ha a' ha')
        (fun x hx x' hx' a ha a' ha' ↦
          setLimLeft_subset_add_closedBall hxBar ⟨hST, le_rfl⟩ hmid_δBar hcont hx hx' ha ha')
        hγ_lim
    suffices hreal : (cumVarDelta F xBar A S δ T).toReal ≤
        (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T').toReal + (JR δ).toReal by
      change cumVarDelta F xBar A S δ T ≤
        (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') + JR δ
      rw [← ENNReal.ofReal_toReal hfin_δ.ne, ← ENNReal.ofReal_toReal hfin_L.ne,
        ← ENNReal.ofReal_toReal hfin_JR.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    refine le_of_forall_pos_le_add fun θ hθ ↦ ?_
    obtain ⟨u, hu_pos, hu⟩ := Metric.tendsto_nhdsWithin_nhds.mp hJR_tend θ hθ
    let r : ℝ := min δBar (δ + u)
    have hδr : δ < r := lt_min hδ.2 (lt_add_of_pos_right δ hu_pos)
    have hr_δBar : r ≤ δBar := min_le_left _ _
    let g : ℝ → ℝ := fun d ↦ (cumVarDelta F xBar A S d T).toReal
    have hg_mono : MonotoneOn g (Icc δ r) := fun d₁ _ d₂ hd₂ h12 ↦
      ENNReal.toReal_mono (HasBoundedVariationAlong.cumVarDelta_lt_top hfin
        (hd₂.2.trans hr_δBar) ⟨hST.le, le_rfl⟩).ne
        (cumVarDelta_mono_params F xBar Subset.rfl h12 S T)
    have hD_null : volume {d | d ∈ Icc δ r ∧ ¬ ContinuousWithinAt g (Icc δ r) d} = 0 :=
      hg_mono.countable_not_continuousWithinAt.measure_zero volume
    have hex_δ₁ : ∃ δ₁ ∈ Ioo δ r, ContinuousWithinAt g (Icc δ r) δ₁ := by
      by_contra! hno
      have hsub : Ioo δ r ⊆ {d | d ∈ Icc δ r ∧ ¬ ContinuousWithinAt g (Icc δ r) d} :=
        fun d hd ↦ ⟨Ioo_subset_Icc_self hd, hno d hd⟩
      have hvol0 := measure_mono_null hsub hD_null
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
      linarith
    obtain ⟨δ₁, hδ₁, hδ₁_cont⟩ := hex_δ₁
    have hδ₁_δBar : δ₁ < δBar := hδ₁.2.trans_le hr_δBar
    have hfin_δ₁ : cumVarDelta F xBar A S δ₁ T < ⊤ :=
      HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ₁_δBar.le ⟨hST.le, le_rfl⟩
    have hfin_L₁ : (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T') < ⊤ :=
      (iSup₂_le fun _ hT' ↦ cumVarDelta_monotoneOn F xBar A S δ₁ hT'.1 hST.le hT'.2.le).trans_lt
        hfin_δ₁
    have hfin_JR₁ : JR δ₁ < ⊤ := jumpRight_lt_top hA hxBar hST hδ₁_δBar hfin hcont hγ_lim
    have hg_tend : Tendsto g (𝓝[<] δ₁) (𝓝 (g δ₁)) :=
      (hδ₁_cont.continuousAt (Icc_mem_nhds hδ₁.1 hδ₁.2)).tendsto.mono_left nhdsWithin_le_nhds
    have hg_ev : ∀ᶠ δ' in 𝓝[<] δ₁,
        g δ' ≤ (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T').toReal + (JR δ₁).toReal := by
      filter_upwards [Ioo_mem_nhdsLT hδ₁.1] with δ' hδ'
      have hbound := cumVarDelta_le_iSup_add_jumpRight_of_lt hA hxBar hST hδ'.2 hδ₁_δBar hfin
        hcont hγ_lim
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_L₁.ne, hfin_JR₁.ne⟩) hbound
      rwa [ENNReal.toReal_add hfin_L₁.ne hfin_JR₁.ne] at htoReal
    have hgδ₁_le : g δ₁ ≤ (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T').toReal + (JR δ₁).toReal :=
      le_of_tendsto hg_tend hg_ev
    have h_diff_ev : ∀ᶠ T' in 𝓝[<] T,
        (cumVarDelta F xBar A S δ T).toReal - (cumVarDelta F xBar A S δ T').toReal ≤
          g δ₁ - (cumVarDelta F xBar A S δ₁ T').toReal := by
      filter_upwards [Ioo_mem_nhdsLT hST] with T' hT'
      exact toReal_cumVarDelta_sub_le_of_subset Subset.rfl hxBar (hδ.2) hδ₁.1.le hδ₁_δBar.le
        hT'.1.le hT'.2.le le_rfl hfin hcont hγ_lim
    have h_t_δ : Tendsto (fun T' ↦ (cumVarDelta F xBar A S δ T').toReal) (𝓝[<] T)
        (𝓝 (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T').toReal) :=
      (ENNReal.tendsto_toReal hfin_L.ne).comp
        (tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn F xBar A S δ))
    have h_t_δ₁ : Tendsto (fun T' ↦ (cumVarDelta F xBar A S δ₁ T').toReal) (𝓝[<] T)
        (𝓝 (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T').toReal) :=
      (ENNReal.tendsto_toReal hfin_L₁.ne).comp
        (tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn F xBar A S δ₁))
    have h_diff_lim := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h_t_δ)
      (tendsto_const_nhds.sub h_t_δ₁) h_diff_ev
    have hJR₁_lt : (JR δ₁).toReal < (JR δ).toReal + θ := by
      have hd := hu hδ₁.1 (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hδ₁.1)]
        linarith [hδ₁.2.trans_le (min_le_right δBar (δ + u))])
      rw [Real.dist_eq] at hd; linarith [le_abs_self ((JR δ₁).toReal - (JR δ).toReal)]
    linarith
  · have h_sub_tend := tendsto_sub_nhdsGT_zero_nhdsLT T
    have h_lhs_tend : Tendsto (fun ε : ℝ ↦ cumVarDelta F xBar A S δ (T - ε) + JR δ) (𝓝[>] 0)
        (𝓝 ((⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') + JR δ)) :=
      ((tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn F xBar A S δ)).comp
        h_sub_tend).add tendsto_const_nhds
    have h_err_tend : Tendsto (fun ε : ℝ ↦
        cumVarEpsDelta F xBar A S δ ε T + ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a)) (𝓝[>] 0)
        (𝓝 (cumVarDelta F xBar A S δ T + 0)) :=
      (tendsto_cumVarEpsDelta F xBar A S δ T).add
        ((tendsto_hausdorffEDist_setLimLeft hA hxBar hfin ⟨hST, le_rfl⟩ hδ.2 hcont hγ_lim).comp
          h_sub_tend)
    rw [add_zero] at h_err_tend
    refine le_of_tendsto_of_tendsto h_lhs_tend h_err_tend ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hST)] with ε hε
    have hJR_tri : JR δ ≤ (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) :=
      iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ Metric.hausdorffEDist_triangle.trans (add_le_add
        (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F T z b) (F (T - ε) z b)) hx ha)
        (Metric.hausdorffEDist_comm.trans_le (le_biSup_of_mem
          (fun z b ↦ Metric.hausdorffEDist (setLimLeft F S T z b) (F (T - ε) z b)) hx ha)))
    calc cumVarDelta F xBar A S δ (T - ε) + JR δ
        ≤ cumVarDelta F xBar A S δ (T - ε) +
            ((⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
              Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
            ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
              Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a)) :=
            add_le_add le_rfl hJR_tri
      _ = (cumVarDelta F xBar A S δ (T - ε) + ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
            Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
            ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
              Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) := (add_assoc _ _ _).symm
      _ ≤ cumVarEpsDelta F xBar A S δ ε T + ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
            Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) :=
            add_le_add (cumVarDelta_add_jump_le_cumVarEpsDelta F xBar A δ hε) le_rfl

/-- Real-valued right-endpoint jump identity `\eqref{right_cont1}` for `cumVarDelta`. -/
theorem toReal_cumVarDelta_eq_lim_add_jumpRight {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVarDelta F xBar A S δ T).toReal =
      (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T').toReal +
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffDist (F T x a) (setLimLeft F S T x a) := by
  have hfin_δ := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ.2.le ⟨hST.le, le_rfl⟩
  have hfin_L : (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') < ⊤ :=
    (iSup₂_le fun _ hT' ↦ cumVarDelta_monotoneOn F xBar A S δ hT'.1 hST.le hT'.2.le).trans_lt
      hfin_δ
  have hfin_JR := jumpRight_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  rw [cumVarDelta_eq_iSup_add_jumpRight hA hxBar hST hδ hfin hcont hγ_lim,
    ENNReal.toReal_add hfin_L.ne hfin_JR.ne, toReal_biSup_eq hfin_JR]
  simp [Metric.hausdorffDist]

/-- Right-endpoint jump identity `\eqref{right_cont2}` for `cumVar`. -/
theorem cumVar_eq_iSup_add_jumpRight {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVar F xBar A S T =
      (⨆ T' ∈ Ico S T, cumVar F xBar A S T') +
        ⨆ a ∈ A, Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) := by
  let JR : ℝ → ℝ≥0∞ := fun r ↦ ⨆ x ∈ Metric.closedBall (xBar T) r, ⨆ a ∈ A,
    Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)
  have hJR₀_eq : JR 0 = ⨆ a ∈ A,
      Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) := by
    simp [JR]
  have hfin₀ : cumVar F xBar A S T < ⊤ := (cumVar_le_cumVarDelta F xBar A S hδBar T).trans_lt hfin
  have hfin_L₀ : (⨆ T' ∈ Ico S T, cumVar F xBar A S T') < ⊤ :=
    (iSup₂_le fun _ hT' ↦ cumVar_monotoneOn F xBar A S hT'.1 hST.le hT'.2.le).trans_lt hfin₀
  have hfin_JR₀ : JR 0 < ⊤ := jumpRight_lt_top hA hxBar hST hδBar hfin hcont hγ_lim
  refine le_antisymm ?_ ?_
  · have hJR_tend : Tendsto (fun r ↦ (JR r).toReal) (𝓝[>] 0) (𝓝 (JR 0).toReal) := by
      refine (ENNReal.tendsto_toReal hfin_JR₀.ne).comp
        (tendsto_biSup_closedBall_nhdsGT hA (half_pos hδBar) ?_)
      have hδ₁ : δBar / 2 < δBar := half_lt_self hδBar
      exact jump_pair_modulus_cont
        (fun x hx x' hx' a ha a' ha' ↦ hcont T ⟨hST.le, le_rfl⟩ x
          (Metric.closedBall_subset_closedBall hδ₁.le hx) x'
          (Metric.closedBall_subset_closedBall hδ₁.le hx') a ha a' ha')
        (fun x hx x' hx' a ha a' ha' ↦
          setLimLeft_subset_add_closedBall hxBar ⟨hST, le_rfl⟩ hδ₁ hcont hx hx' ha ha')
        hγ_lim
    suffices hreal : (cumVar F xBar A S T).toReal ≤
        (⨆ T' ∈ Ico S T, cumVar F xBar A S T').toReal + (JR 0).toReal by
      rw [← hJR₀_eq, ← ENNReal.ofReal_toReal hfin₀.ne, ← ENNReal.ofReal_toReal hfin_L₀.ne,
        ← ENNReal.ofReal_toReal hfin_JR₀.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    have h_diff_delta : ∀ δ₁ ∈ Ioo 0 δBar,
        (cumVar F xBar A S T).toReal - (⨆ T' ∈ Ico S T, cumVar F xBar A S T').toReal ≤
          (JR δ₁).toReal := fun δ₁ hδ₁ ↦ by
      have hfin_δ₁ := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ₁.2.le ⟨hST.le, le_rfl⟩
      have hfin_L₁ : (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T') < ⊤ :=
        (iSup₂_le fun _ hT' ↦ cumVarDelta_monotoneOn F xBar A S δ₁ hT'.1 hST.le hT'.2.le).trans_lt
          hfin_δ₁
      have hfin_JR₁ : JR δ₁ < ⊤ := jumpRight_lt_top hA hxBar hST hδ₁.2 hfin hcont hγ_lim
      have h_ev : ∀ᶠ T' in 𝓝[<] T,
          (cumVar F xBar A S T).toReal - (cumVar F xBar A S T').toReal ≤
            (cumVarDelta F xBar A S δ₁ T).toReal - (cumVarDelta F xBar A S δ₁ T').toReal := by
        filter_upwards [Ioo_mem_nhdsLT hST] with T' hT'
        exact toReal_cumVar_sub_le_cumVarDelta_sub hxBar hδ₁.1 hδ₁.2.le hT'.1.le hT'.2.le le_rfl
          hfin hcont hγ_lim
      have h_t₀ : Tendsto (fun T' ↦ (cumVar F xBar A S T').toReal) (𝓝[<] T)
          (𝓝 (⨆ T' ∈ Ico S T, cumVar F xBar A S T').toReal) :=
        (ENNReal.tendsto_toReal hfin_L₀.ne).comp
          (tendsto_iSup_Ico_of_monotoneOn hST (cumVar_monotoneOn F xBar A S))
      have h_t₁ : Tendsto (fun T' ↦ (cumVarDelta F xBar A S δ₁ T').toReal) (𝓝[<] T)
          (𝓝 (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ₁ T').toReal) :=
        (ENNReal.tendsto_toReal hfin_L₁.ne).comp
          (tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn F xBar A S δ₁))
      have h_lim := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h_t₀)
        (tendsto_const_nhds.sub h_t₁) h_ev
      have hrc1 := toReal_cumVarDelta_eq_lim_add_jumpRight hA hxBar hST hδ₁ hfin hcont hγ_lim
      have hJR₁_eq : (JR δ₁).toReal = ⨆ x ∈ Metric.closedBall (xBar T) δ₁, ⨆ a ∈ A,
          Metric.hausdorffDist (F T x a) (setLimLeft F S T x a) := by
        dsimp only [JR]; rw [toReal_biSup_eq hfin_JR₁]; simp [Metric.hausdorffDist]
      rw [← hJR₁_eq] at hrc1
      linarith
    have h_ev_JR : ∀ᶠ δ₁ in 𝓝[>] 0,
        (cumVar F xBar A S T).toReal - (⨆ T' ∈ Ico S T, cumVar F xBar A S T').toReal ≤
          (JR δ₁).toReal := by
      filter_upwards [Ioo_mem_nhdsGT hδBar] with δ₁ hδ₁; exact h_diff_delta δ₁ hδ₁
    have h_le_JR₀ := ge_of_tendsto hJR_tend h_ev_JR
    linarith
  · have h_delta_le : ∀ δ ∈ Ioo 0 δBar,
        (⨆ T' ∈ Ico S T, cumVar F xBar A S T') + JR 0 ≤ cumVarDelta F xBar A S δ T := fun δ hδ ↦ by
      have h_sub_tend := tendsto_sub_nhdsGT_zero_nhdsLT T
      have h_lhs_tend : Tendsto (fun ε : ℝ ↦ cumVar F xBar A S (T - ε) + JR 0) (𝓝[>] 0)
          (𝓝 ((⨆ T' ∈ Ico S T, cumVar F xBar A S T') + JR 0)) :=
        ((tendsto_iSup_Ico_of_monotoneOn hST (cumVar_monotoneOn F xBar A S)).comp
          h_sub_tend).add tendsto_const_nhds
      have h_err_tend : Tendsto (fun ε : ℝ ↦
          cumVarEpsDelta F xBar A S δ ε T + ⨆ x ∈ Metric.closedBall (xBar T) 0, ⨆ a ∈ A,
            Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a)) (𝓝[>] 0)
          (𝓝 (cumVarDelta F xBar A S δ T + 0)) :=
        (tendsto_cumVarEpsDelta F xBar A S δ T).add
          ((tendsto_hausdorffEDist_setLimLeft hA hxBar hfin ⟨hST, le_rfl⟩ hδBar hcont hγ_lim).comp
            h_sub_tend)
      rw [add_zero] at h_err_tend
      refine le_of_tendsto_of_tendsto h_lhs_tend h_err_tend ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hST)] with ε hε
      have hJR_tri : JR 0 ≤ (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
            Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
          ⨆ x ∈ Metric.closedBall (xBar T) 0, ⨆ a ∈ A,
            Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) :=
        iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ Metric.hausdorffEDist_triangle.trans (add_le_add
          (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F T z b) (F (T - ε) z b))
            (Metric.closedBall_subset_closedBall hδ.1.le hx) ha)
          (Metric.hausdorffEDist_comm.trans_le (le_biSup_of_mem
            (fun z b ↦ Metric.hausdorffEDist (setLimLeft F S T z b) (F (T - ε) z b)) hx ha)))
      calc cumVar F xBar A S (T - ε) + JR 0
          ≤ cumVarDelta F xBar A S δ (T - ε) +
              ((⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
                Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
              ⨆ x ∈ Metric.closedBall (xBar T) 0, ⨆ a ∈ A,
                Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a)) :=
              add_le_add (cumVar_le_cumVarDelta F xBar A S hδ.1 (T - ε)) hJR_tri
        _ = (cumVarDelta F xBar A S δ (T - ε) + ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
              Metric.hausdorffEDist (F T x a) (F (T - ε) x a)) +
              ⨆ x ∈ Metric.closedBall (xBar T) 0, ⨆ a ∈ A,
                Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) :=
              (add_assoc _ _ _).symm
        _ ≤ cumVarEpsDelta F xBar A S δ ε T + ⨆ x ∈ Metric.closedBall (xBar T) 0, ⨆ a ∈ A,
              Metric.hausdorffEDist (setLimLeft F S T x a) (F (T - ε) x a) :=
              add_le_add (cumVarDelta_add_jump_le_cumVarEpsDelta F xBar A δ hε) le_rfl
    rw [← hJR₀_eq]
    refine ge_of_tendsto (tendsto_cumVarDelta F xBar A S T) ?_
    filter_upwards [Ioo_mem_nhdsGT hδBar] with δ hδ; exact h_delta_le δ hδ

/-- Real-valued right-endpoint jump identity `\eqref{right_cont2}` for `cumVar`. -/
theorem toReal_cumVar_eq_lim_add_jumpRight {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVar F xBar A S T).toReal =
      (⨆ T' ∈ Ico S T, cumVar F xBar A S T').toReal +
        ⨆ a ∈ A, Metric.hausdorffDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) := by
  have hfin₀ : cumVar F xBar A S T < ⊤ := (cumVar_le_cumVarDelta F xBar A S hδBar T).trans_lt hfin
  have hfin_L₀ : (⨆ T' ∈ Ico S T, cumVar F xBar A S T') < ⊤ :=
    (iSup₂_le fun _ hT' ↦ cumVar_monotoneOn F xBar A S hT'.1 hST.le hT'.2.le).trans_lt hfin₀
  have hfin_JR : (⨆ a ∈ A,
      Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a)) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun a ha ↦ le_biSup_of_mem
      (fun z b ↦ Metric.hausdorffEDist (F T z b) (setLimLeft F S T z b))
      (Metric.mem_closedBall_self (half_pos hδBar).le) ha)
      (jumpRight_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim)
  rw [cumVar_eq_iSup_add_jumpRight hA hxBar hST hδBar hfin hcont hγ_lim,
    ENNReal.toReal_add hfin_L₀.ne hfin_JR.ne, toReal_iSup_mem_eq hfin_JR]
  simp [Metric.hausdorffDist]

/-- Left-continuity of `cumVarDelta (endpointModifiedMF ...)` at `T` (`\eqref{z1}` at `T`). -/
theorem tendsto_cumVarDelta_endpointModifiedMF_nhdsLT_right {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ) (𝓝[<] T)
      (𝓝 (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ T)) := by
  let Ft := endpointModifiedMF F xBar S T δBar
  let δ₁ : ℝ := (δ + δBar) / 2
  have hδ₁ : δ < δ₁ := by dsimp [δ₁]; linarith [hδ.2]
  have hδ₁_lt : δ₁ < δBar := by dsimp [δ₁]; linarith [hδ.2]
  have hrc1 := cumVarDelta_eq_iSup_add_jumpRight (F := Ft) hA hxBar hST ⟨hδ.1, hδ₁⟩
    (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ₁_lt hfin hcont hγ_lim)
    (fun t ht x hx x' hx' a ha a' ha' ↦
      endpointModifiedMF_subset_add_closedBall hxBar hST hδ₁_lt hcont ht hx hx' ha ha') hγ_lim
  have hzero : (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (Ft T x a) (setLimLeft Ft S T x a)) = 0 := by
    simp only [ENNReal.iSup_eq_zero]; intro x hx a _
    have hx_lt : dist x (xBar T) < δBar := (Metric.mem_closedBall.mp hx).trans_lt hδ.2
    rw [show Ft T x a = setLimLeft F S T x a from
        endpointModifiedMF_right_of_lt F xBar hST δBar hx_lt a,
      show setLimLeft Ft S T x a = setLimLeft F S T x a from
        setLimLeft_endpointModifiedMF F xBar δBar ⟨hST, le_rfl⟩ x a,
      Metric.hausdorffEDist_self]
  rw [hzero, add_zero] at hrc1
  rw [hrc1]
  exact tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn Ft xBar A S δ)

/-- Real-valued left-continuity of `cumVarDelta (endpointModifiedMF ...)` at `T`. -/
theorem tendsto_toReal_cumVarDelta_endpointModifiedMF_nhdsLT_right {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t).toReal)
      (𝓝[<] T)
      (𝓝 (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ T).toReal) :=
  (ENNReal.tendsto_toReal (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ.2 hfin hcont
    hγ_lim).ne).comp
    (tendsto_cumVarDelta_endpointModifiedMF_nhdsLT_right hA hxBar hST hδ hfin hcont hγ_lim)

/-- Left-continuity of `cumVar (endpointModifiedMF ...)` at `T` (`\eqref{z1}` at `T` for `δ = 0`).
-/
theorem tendsto_cumVar_endpointModifiedMF_nhdsLT_right {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S) (𝓝[<] T)
      (𝓝 (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S T)) := by
  let Ft := endpointModifiedMF F xBar S T δBar
  let δ₁ : ℝ := δBar / 2
  have hδ₁ : 0 < δ₁ := half_pos hδBar
  have hδ₁_lt : δ₁ < δBar := half_lt_self hδBar
  have hrc2 := cumVar_eq_iSup_add_jumpRight (F := Ft) hA hxBar hST hδ₁
    (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ₁_lt hfin hcont hγ_lim)
    (fun t ht x hx x' hx' a ha a' ha' ↦
      endpointModifiedMF_subset_add_closedBall hxBar hST hδ₁_lt hcont ht hx hx' ha ha') hγ_lim
  have hzero : (⨆ a ∈ A, Metric.hausdorffEDist (Ft T (xBar T) a) (setLimLeft Ft S T (xBar T) a)) =
      0 := by
    simp only [ENNReal.iSup_eq_zero]; intro a _
    rw [show Ft T (xBar T) a = setLimLeft F S T (xBar T) a from
        endpointModifiedMF_right_of_lt F xBar hST δBar (by simpa using hδBar) a,
      show setLimLeft Ft S T (xBar T) a = setLimLeft F S T (xBar T) a from
        setLimLeft_endpointModifiedMF F xBar δBar ⟨hST, le_rfl⟩ (xBar T) a,
      Metric.hausdorffEDist_self]
  rw [hzero, add_zero] at hrc2
  rw [hrc2]
  exact tendsto_iSup_Ico_of_monotoneOn hST (cumVar_monotoneOn Ft xBar A S)

/-- Real-valued left-continuity of `cumVar (endpointModifiedMF ...)` at `T`. -/
theorem tendsto_toReal_cumVar_endpointModifiedMF_nhdsLT_right {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t).toReal)
      (𝓝[<] T)
      (𝓝 (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S T).toReal) :=
  (ENNReal.tendsto_toReal
    ((hasBoundedVariationAlong_iff _ _ _ _ _).mp
      (hasBoundedVariationAlong_endpointModifiedMF hA hxBar hST hδBar hfin hcont hγ_lim)).ne).comp
    (tendsto_cumVar_endpointModifiedMF_nhdsLT_right hA hxBar hST hδBar hfin hcont hγ_lim)

/-- Right-endpoint formula `\eqref{z2}` at `t = T` for `cumVarDelta`. -/
theorem cumVarDelta_eq_endpointModifiedMF_add_at_right {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta F xBar A S δ T =
      cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ T +
        (⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)) +
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a) := by
  let Ft := endpointModifiedMF F xBar S T δBar
  let JL := ⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
    Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)
  have hlim_eq : (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') =
      cumVarDelta Ft xBar A S δ T + JL := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_iSup_Ico_of_monotoneOn hST (cumVarDelta_monotoneOn F xBar A S δ))
      ((tendsto_cumVarDelta_endpointModifiedMF_nhdsLT_right hA hxBar hST hδ hfin hcont
        hγ_lim).add tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hST] with t ht
    exact cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδ ht hfin hcont hγ_lim
  rw [cumVarDelta_eq_iSup_add_jumpRight hA hxBar hST hδ hfin hcont hγ_lim, hlim_eq]

/-- Right-endpoint formula `\eqref{z2}` at `t = T` for `cumVar`. -/
theorem cumVar_eq_endpointModifiedMF_add_at_right {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVar F xBar A S T =
      cumVar (endpointModifiedMF F xBar S T δBar) xBar A S T +
        (⨆ a ∈ A, Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) +
        ⨆ a ∈ A, Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) := by
  let Ft := endpointModifiedMF F xBar S T δBar
  let JL := ⨆ a ∈ A, Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)
  have hlim_eq : (⨆ T' ∈ Ico S T, cumVar F xBar A S T') = cumVar Ft xBar A S T + JL := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_iSup_Ico_of_monotoneOn hST (cumVar_monotoneOn F xBar A S))
      ((tendsto_cumVar_endpointModifiedMF_nhdsLT_right hA hxBar hST hδBar hfin hcont
        hγ_lim).add tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hST] with t ht
    exact cumVar_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδBar ht hfin hcont hγ_lim
  rw [cumVar_eq_iSup_add_jumpRight hA hxBar hST hδBar hfin hcont hγ_lim, hlim_eq]

/-- Real-valued right-endpoint formula `\eqref{z2}` at `t = T` for `cumVarDelta`. -/
theorem toReal_cumVarDelta_endpointModifiedMF_at_right {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ T).toReal =
      (cumVarDelta F xBar A S δ T).toReal -
        (⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
          Metric.hausdorffDist (F S x a) (setLimRight F T S x a)) -
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffDist (F T x a) (setLimLeft F S T x a) := by
  have hfin_Ft := cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  have hfin_JL := jumpLeft_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  have hfin_JR := jumpRight_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  rw [cumVarDelta_eq_endpointModifiedMF_add_at_right hA hxBar hST hδ hfin hcont hγ_lim,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_Ft.ne, hfin_JL.ne⟩) hfin_JR.ne,
    ENNReal.toReal_add hfin_Ft.ne hfin_JL.ne, toReal_biSup_eq hfin_JL, toReal_biSup_eq hfin_JR]
  simp [Metric.hausdorffDist]; ring

/-- Real-valued right-endpoint formula `\eqref{z2}` at `t = T` for `cumVar`. -/
theorem toReal_cumVar_endpointModifiedMF_at_right {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S T).toReal =
      (cumVar F xBar A S T).toReal -
        (⨆ a ∈ A, Metric.hausdorffDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) -
        ⨆ a ∈ A, Metric.hausdorffDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) := by
  have hfin_Ft := (hasBoundedVariationAlong_iff _ _ _ _ _).mp
    (hasBoundedVariationAlong_endpointModifiedMF hA hxBar hST hδBar hfin hcont hγ_lim)
  have hfin_JL : (⨆ a ∈ A,
      Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun a ha ↦ le_biSup_of_mem
      (fun z b ↦ Metric.hausdorffEDist (F S z b) (setLimRight F T S z b))
      (Metric.mem_closedBall_self (half_pos hδBar).le) ha)
      (jumpLeft_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim)
  have hfin_JR : (⨆ a ∈ A,
      Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a)) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun a ha ↦ le_biSup_of_mem
      (fun z b ↦ Metric.hausdorffEDist (F T z b) (setLimLeft F S T z b))
      (Metric.mem_closedBall_self (half_pos hδBar).le) ha)
      (jumpRight_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim)
  rw [cumVar_eq_endpointModifiedMF_add_at_right hA hxBar hST hδBar hfin hcont hγ_lim,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_Ft.ne, hfin_JL.ne⟩) hfin_JR.ne,
    ENNReal.toReal_add hfin_Ft.ne hfin_JL.ne, toReal_iSup_mem_eq hfin_JL,
    toReal_iSup_mem_eq hfin_JR]
  simp [Metric.hausdorffDist]; ring

end AppendixStepFour

/-! ### 3. Endpoint continuity corollaries (for Section 5) -/

section EndpointContinuityCorollaries

/-- If `F(s, x, a) → F(s̄, x, a)` in Hausdorff distance as `s ↓ s̄`, then `F(s̄, x, a)` and
`setLimRight F T s̄ x a` are at Hausdorff distance `0`. -/
theorem hausdorffEDist_setLimRight_eq_zero_of_tendsto {E P V : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar) (hx : x ∈ Metric.closedBall (xBar sBar) δ)
    (ha : a ∈ A)
    (htend : Tendsto (fun s ↦ Metric.hausdorffEDist (F s x a) (F sBar x a)) (𝓝[>] sBar) (𝓝 0)) :
    Metric.hausdorffEDist (F sBar x a) (setLimRight F T sBar x a) = 0 := by
  have hlim := tendsto_hausdorffEDist_setLimRight_pointwise hxBar hfin hsBar hδ hx ha
  have htri : Tendsto (fun s ↦
      Metric.hausdorffEDist (F sBar x a) (F s x a) +
        Metric.hausdorffEDist (F s x a) (setLimRight F T sBar x a)) (𝓝[>] sBar) (𝓝 0) := by
    simpa only [add_zero] using (htend.congr fun s ↦ Metric.hausdorffEDist_comm).add
      (hlim.congr fun s ↦ Metric.hausdorffEDist_comm)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htri
    (Eventually.of_forall fun _ ↦ Metric.hausdorffEDist_triangle)) bot_le

/-- If `F(t, x, a) → F(t̄, x, a)` in Hausdorff distance as `t ↑ t̄`, then `F(t̄, x, a)` and
`setLimLeft F S t̄ x a` are at Hausdorff distance `0`. -/
theorem hausdorffEDist_setLimLeft_eq_zero_of_tendsto {E P V : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar) (hx : x ∈ Metric.closedBall (xBar tBar) δ)
    (ha : a ∈ A)
    (htend : Tendsto (fun t ↦ Metric.hausdorffEDist (F t x a) (F tBar x a)) (𝓝[<] tBar) (𝓝 0)) :
    Metric.hausdorffEDist (F tBar x a) (setLimLeft F S tBar x a) = 0 := by
  have hlim := tendsto_hausdorffEDist_setLimLeft_pointwise hxBar hfin htBar hδ hx ha
  have htri : Tendsto (fun t ↦
      Metric.hausdorffEDist (F tBar x a) (F t x a) +
        Metric.hausdorffEDist (F t x a) (setLimLeft F S tBar x a)) (𝓝[<] tBar) (𝓝 0) := by
    simpa only [add_zero] using (htend.congr fun t ↦ Metric.hausdorffEDist_comm).add
      (hlim.congr fun t ↦ Metric.hausdorffEDist_comm)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htri
    (Eventually.of_forall fun _ ↦ Metric.hausdorffEDist_triangle)) bot_le

/-- If the right-limit jump at `(S, x̄(S))` vanishes uniformly over `A`, then `cumVar` is
right-continuous at `S`. -/
theorem tendsto_cumVar_nhdsGT_left_of_jump_zero {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0))
    (hjump : ∀ a ∈ A, Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a) = 0) :
    Tendsto (cumVar F xBar A S) (𝓝[>] S) (𝓝 0) := by
  have hzero : (⨆ a ∈ A,
      Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) = 0 := by
    simp only [ENNReal.iSup_eq_zero]; exact fun a ha ↦ hjump a ha
  refine (tendsto_cumVar_endpointModifiedMF_nhdsGT_left hA hxBar hST hδBar hfin hcont hγ_lim).congr'
    ?_
  filter_upwards [Ioo_mem_nhdsGT hST] with s hs
  rw [cumVar_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδBar hs hfin hcont hγ_lim, hzero,
    add_zero]

/-- If the left-limit jump at `(T, x̄(T))` vanishes uniformly over `A`, then `cumVar` is
left-continuous at `T`. -/
theorem tendsto_cumVar_nhdsLT_right_of_jump_zero {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0))
    (hjump : ∀ a ∈ A, Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a) = 0) :
    Tendsto (cumVar F xBar A S) (𝓝[<] T) (𝓝 (cumVar F xBar A S T)) := by
  have hzero : (⨆ a ∈ A,
      Metric.hausdorffEDist (F T (xBar T) a) (setLimLeft F S T (xBar T) a)) = 0 := by
    simp only [ENNReal.iSup_eq_zero]; exact fun a ha ↦ hjump a ha
  have hrc2 := cumVar_eq_iSup_add_jumpRight hA hxBar hST hδBar hfin hcont hγ_lim
  rw [hzero, add_zero] at hrc2
  rw [hrc2]
  exact tendsto_iSup_Ico_of_monotoneOn hST (cumVar_monotoneOn F xBar A S)

end EndpointContinuityCorollaries

/-! ### 4. Non-degenerate non-vacuity witness for Proposition 3.3 -/

section Witness

/-- Non-degenerate witness multifunction on `[0, 2]` with `x̄ = id`, `A = {0}`, `δ̄ = 1`, and
strictly positive endpoint jumps of size `1` at `S = 0` and `2` at `T = 2`. -/
def prop2_3_witnessMF (t x a : ℝ) : Set ℝ :=
  {t * x + a + (if t = 0 then 1 else if t = 2 then 2 else 0)}

private lemma prop2_3_witnessMF_def (t x a : ℝ) :
    prop2_3_witnessMF t x a = {t * x + a + (if t = 0 then 1 else if t = 2 then 2 else 0)} := rfl

private lemma prop2_3_witnessMF_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) (x a : ℝ) :
    prop2_3_witnessMF t x a = {t * x + a} := by
  simp [prop2_3_witnessMF_def, ht.1.ne', ht.2.ne]

private lemma setLimRight_prop2_3_witnessMF (x a : ℝ) :
    setLimRight prop2_3_witnessMF 2 0 x a = {a} := by
  ext v; simp only [mem_setLimRight, mem_singleton_iff]
  constructor
  · intro hv
    by_contra hne
    let eps : ℝ := |v - a| / (2 * (|x| + 1))
    have heps : 0 < eps := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
    have hcl := hv (min eps 1) (lt_min heps zero_lt_one)
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp hcl (|v - a| / 2)
      (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.mp hu
    have hs_ioo : s ∈ Ioo (0 : ℝ) 2 := ⟨hs.1, (hs.2.trans (min_le_left _ _)).trans_lt (by norm_num)⟩
    rw [prop2_3_witnessMF_of_Ioo hs_ioo x a, mem_singleton_iff] at hus
    subst hus
    have hs_bd : s ≤ eps :=
      ((hs.2.trans (min_le_left _ _)).trans_eq (zero_add _)).trans (min_le_left _ _)
    have hsx : |s * x| < |v - a| / 2 := by
      rw [abs_mul, abs_of_pos hs.1]
      calc s * |x| ≤ eps * |x| := mul_le_mul_of_nonneg_right hs_bd (abs_nonneg x)
        _ < eps * (|x| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) heps
        _ = |v - a| / 2 := by dsimp [eps]; field_simp
    rw [Real.dist_eq] at hvu
    have htri : |v - a| ≤ |v - (s * x + a)| + |s * x| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (v - (s * x + a)) (s * x)
    linarith
  · intro hva r hr; subst hva
    refine Metric.mem_closure_iff.mpr fun eps heps ↦ ?_
    let s : ℝ := min (min r 1) (eps / (2 * (|x| + 1)))
    have hs_pos : 0 < s := lt_min (lt_min hr zero_lt_one) (div_pos heps (by positivity))
    have hs_ioo : s ∈ Ioo (0 : ℝ) 2 :=
      ⟨hs_pos, ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)⟩
    have hs_r : s ≤ min (0 + r) 2 :=
      le_min (by linarith [(min_le_left (min r 1) (eps / (2 * (|x| + 1)))).trans (min_le_left r 1)])
        hs_ioo.2.le
    refine ⟨s * x + v, mem_biUnion ⟨hs_pos, hs_r⟩ ?_, ?_⟩
    · rw [prop2_3_witnessMF_of_Ioo hs_ioo, mem_singleton_iff]
    · rw [Real.dist_eq, show v - (s * x + v) = -(s * x) by ring, abs_neg, abs_mul,
        abs_of_pos hs_pos]
      calc s * |x| ≤ (eps / (2 * (|x| + 1))) * |x| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg x)
        _ < (eps / (2 * (|x| + 1))) * (|x| + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos heps (by positivity))
        _ = eps / 2 := by field_simp
        _ < eps := half_lt_self heps

private lemma setLimLeft_prop2_3_witnessMF (x a : ℝ) :
    setLimLeft prop2_3_witnessMF 0 2 x a = {2 * x + a} := by
  ext v; simp only [mem_setLimLeft, mem_singleton_iff]
  constructor
  · intro hv
    by_contra hne
    let d : ℝ := |v - (2 * x + a)|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
    let eps : ℝ := d / (2 * (|x| + 1))
    have heps : 0 < eps := div_pos hd (by positivity)
    have hcl := hv (min eps 1) (lt_min heps zero_lt_one)
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp hcl (d / 2) (half_pos hd)
    obtain ⟨t, ht, hut⟩ := mem_iUnion₂.mp hu
    have ht_ioo : t ∈ Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le
      ((by linarith [min_le_right eps 1] : (0 : ℝ) < 2 - min eps 1).trans_le (le_max_right _ _))
      ht.1, ht.2⟩
    rw [prop2_3_witnessMF_of_Ioo ht_ioo x a, mem_singleton_iff] at hut
    subst hut
    have h2t_pos : 0 < 2 - t := sub_pos.mpr ht.2
    have h2t_bd : 2 - t ≤ eps := by
      linarith [(le_max_right (0 : ℝ) (2 - min eps 1)).trans ht.1, min_le_left eps 1]
    have htx : |(2 - t) * x| < d / 2 := by
      rw [abs_mul, abs_of_pos h2t_pos]
      calc (2 - t) * |x| ≤ eps * |x| := mul_le_mul_of_nonneg_right h2t_bd (abs_nonneg x)
        _ < eps * (|x| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) heps
        _ = d / 2 := by dsimp [eps]; field_simp
    rw [Real.dist_eq] at hvu
    have htri : d ≤ |v - (t * x + a)| + |(2 - t) * x| := by
      dsimp [d]; rw [show v - (2 * x + a) = (v - (t * x + a)) - (2 - t) * x by ring]
      exact abs_sub _ _
    linarith
  · intro hva r hr; subst hva
    refine Metric.mem_closure_iff.mpr fun eps heps ↦ ?_
    let s : ℝ := min (min r 1) (eps / (2 * (|x| + 1)))
    have hs_pos : 0 < s := lt_min (lt_min hr zero_lt_one) (div_pos heps (by positivity))
    have ht_ioo : 2 - s ∈ Ioo (0 : ℝ) 2 :=
      ⟨by linarith [(min_le_left (min r 1) (eps / (2 * (|x| + 1)))).trans (min_le_right r 1)],
        by linarith⟩
    have ht_ico : 2 - s ∈ Ico (max 0 (2 - r)) 2 :=
      ⟨max_le ht_ioo.1.le (by
        linarith [(min_le_left (min r 1) (eps / (2 * (|x| + 1)))).trans (min_le_left r 1)]),
        ht_ioo.2⟩
    refine ⟨(2 - s) * x + a, mem_biUnion ht_ico ?_, ?_⟩
    · rw [prop2_3_witnessMF_of_Ioo ht_ioo, mem_singleton_iff]
    · rw [Real.dist_eq, show 2 * x + a - ((2 - s) * x + a) = s * x by ring, abs_mul,
        abs_of_pos hs_pos]
      calc s * |x| ≤ (eps / (2 * (|x| + 1))) * |x| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg x)
        _ < (eps / (2 * (|x| + 1))) * (|x| + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos heps (by positivity))
        _ = eps / 2 := by field_simp
        _ < eps := half_lt_self heps

/-- Joint non-vacuity witness for Proposition `\ref{prop2.3}`: every hypothesis holds on `[0, 2]`
with `x̄ = id`, `A = {0}`, `δ̄ = 1`, `γ(r) = 2 r`, endpoint jumps `1` and `2`, and `cumVar`
strictly drops by `3` under endpoint modification. -/
theorem prop2_3_nondegenerate :
    IsCompact ({0} : Set ℝ) ∧
    ContinuousOn (id : ℝ → ℝ) (Icc 0 2) ∧
    (0 : ℝ) < 2 ∧
    (0 : ℝ) < 1 ∧
    cumVarDelta prop2_3_witnessMF id ({0} : Set ℝ) 0 1 2 < ⊤ ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1,
      ∀ x' ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0} : Set ℝ), ∀ a' ∈ ({0} : Set ℝ),
        prop2_3_witnessMF t x a ⊆
          prop2_3_witnessMF t x' a' + Metric.closedBall (0 : ℝ) (2 * (dist x x' + dist a a'))) ∧
    Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) ∧
    Metric.hausdorffEDist (prop2_3_witnessMF 0 (id 0) 0)
      (setLimRight prop2_3_witnessMF 2 0 (id 0) 0) = 1 ∧
    Metric.hausdorffEDist (prop2_3_witnessMF 2 (id 2) 0)
      (setLimLeft prop2_3_witnessMF 0 2 (id 2) 0) = 2 ∧
    cumVar prop2_3_witnessMF id ({0} : Set ℝ) 0 2 =
      cumVar (endpointModifiedMF prop2_3_witnessMF id 0 2 1) id ({0} : Set ℝ) 0 2 + 1 + 2 := by
  have hfin : cumVarDelta prop2_3_witnessMF id ({0} : Set ℝ) 0 1 2 < ⊤ := by
    refine (cumVarDelta_le_cumVarEpsDelta _ id {0} 0 1 one_pos 2).trans_lt ?_
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (by norm_num : (0 : ℝ) < 2)]
    refine lt_of_le_of_lt (iSup₂_le fun P _ ↦ ?_) (ENNReal.ofReal_lt_top (r := 9))
    rw [partVarSum_def]
    let eL : Fin P.n → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    let eR : Fin P.n → ℝ := fun i ↦ if i.1 + 1 = P.n then 2 else 0
    have hP_pos := partition_n_pos (by norm_num : (0 : ℝ) < 2) P
    have hterm : ∀ i : Fin P.n,
        (⨆ x ∈ trajectoryTube id (P.pts i.castSucc) (P.pts i.succ) 1, ⨆ a ∈ ({0} : Set ℝ),
          Metric.hausdorffEDist (prop2_3_witnessMF (P.pts i.succ) x a)
            (prop2_3_witnessMF (P.pts i.castSucc) x a)) ≤
          ENNReal.ofReal (3 * (P.pts i.succ - P.pts i.castSucc) + eL i + eR i) := fun i ↦ by
      refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
      obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
      have hs02 : s ∈ Icc (0 : ℝ) 2 :=
        ⟨(P.pts_mem_Icc i.castSucc).1.trans hs.1, hs.2.trans (P.pts_mem_Icc i.succ).2⟩
      have hx_bd : |x| ≤ 3 := by
        rw [Metric.mem_closedBall, id_eq, Real.dist_eq] at hxs
        have htri : |x| ≤ |x - s| + |s| := by simpa [sub_add_cancel] using abs_add_le (x - s) s
        rw [abs_of_nonneg hs02.1] at htri; linarith [hs02.2]
      rw [mem_singleton_iff.mp ha, prop2_3_witnessMF_def, prop2_3_witnessMF_def,
        Metric.hausdorffEDist_singleton, edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      let φ : ℝ → ℝ := fun t ↦ if t = 0 then 1 else if t = 2 then 2 else 0
      have htri : |(P.pts i.succ * x + 0 + φ (P.pts i.succ)) -
          (P.pts i.castSucc * x + 0 + φ (P.pts i.castSucc))| ≤
          |(P.pts i.succ - P.pts i.castSucc) * x| + |φ (P.pts i.succ)| +
            |φ (P.pts i.castSucc)| := by
        have h1 := abs_add_le ((P.pts i.succ - P.pts i.castSucc) * x)
          (φ (P.pts i.succ) - φ (P.pts i.castSucc))
        have h2 := abs_sub (φ (P.pts i.succ)) (φ (P.pts i.castSucc))
        rw [show (P.pts i.succ * x + 0 + φ (P.pts i.succ)) -
            (P.pts i.castSucc * x + 0 + φ (P.pts i.castSucc)) =
            (P.pts i.succ - P.pts i.castSucc) * x + (φ (P.pts i.succ) - φ (P.pts i.castSucc)) by
          ring]
        linarith
      have hx_mul : |(P.pts i.succ - P.pts i.castSucc) * x| ≤
          3 * (P.pts i.succ - P.pts i.castSucc) := by
        rw [abs_mul, abs_of_pos (P.step_pos i)]; nlinarith [(P.step_pos i).le]
      have hφ_L : |φ (P.pts i.castSucc)| = eL i := by
        dsimp [φ, eL]
        have hlt2 : P.pts i.castSucc ≠ 2 :=
          ((P.step_lt i).trans_le (P.pts_mem_Icc i.succ).2).ne
        by_cases hi0 : i.1 = 0
        · have hp0 : P.pts i.castSucc = 0 := (Fin.ext hi0 : i.castSucc = 0) ▸ P.pts_zero
          simp [hi0, hp0]
        · have hp0 : P.pts i.castSucc ≠ 0 := (lt_of_eq_of_lt P.pts_zero.symm
            (P.strictMono (Fin.pos_iff_ne_zero.mpr (Fin.ext_iff.not.mpr hi0)))).ne'
          simp [hi0, hp0, hlt2]
      have hφ_R : |φ (P.pts i.succ)| = eR i := by
        dsimp [φ, eR]
        have hgt0 : P.pts i.succ ≠ 0 := ((P.pts_mem_Icc i.castSucc).1.trans_lt (P.step_lt i)).ne'
        by_cases hiN : i.1 + 1 = P.n
        · have hpN : P.pts i.succ = 2 :=
            (Fin.ext hiN : i.succ = Fin.last P.n) ▸ P.pts_last
          simp [hiN, hpN]
        · have hpN : P.pts i.succ ≠ 2 := (lt_of_lt_of_eq (P.strictMono
            (Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne i.isLt hiN))) P.pts_last).ne
          simp [hiN, hgt0, hpN]
      linarith
    have hnn : ∀ i : Fin P.n, 0 ≤ 3 * (P.pts i.succ - P.pts i.castSucc) + eL i + eR i := fun i ↦ by
      have := (P.step_pos i).le; dsimp [eL, eR]; split_ifs <;> linarith
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpts : ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = 2 := by
      let g : ℕ → ℝ := fun m ↦ if hm : m < P.n + 1 then P.pts ⟨m, hm⟩ else 0
      have hc : ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc = g (i.1 + 1) - g i.1 := fun i ↦ by
        simp only [g, dite_eq_left (Nat.lt_succ_of_lt i.isLt),
          dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl
      simp_rw [hc, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) P.n,
        Finset.sum_range_sub g P.n]
      simp only [g, dite_eq_left (Nat.lt_succ_self P.n), dite_eq_left (Nat.zero_lt_succ P.n)]
      rw [show (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n from rfl,
        show (⟨0, Nat.zero_lt_succ P.n⟩ : Fin (P.n + 1)) = 0 from rfl, P.pts_last, P.pts_zero]
      norm_num
    have heL_le : ∑ i : Fin P.n, eL i = 1 := by
      rw [Finset.sum_eq_single_of_mem ⟨0, hP_pos⟩ (Finset.mem_univ _) fun j _ hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj]
      dsimp only [eL]; simp
    have heR_le : ∑ i : Fin P.n, eR i = 2 := by
      rw [Finset.sum_eq_single_of_mem ⟨P.n - 1, Nat.sub_lt hP_pos zero_lt_one⟩ (Finset.mem_univ _)
        fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj]
      dsimp only [eR]; split_ifs with h <;> [rfl; omega]
    linarith
  have hcont : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1,
      ∀ x' ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0} : Set ℝ), ∀ a' ∈ ({0} : Set ℝ),
        prop2_3_witnessMF t x a ⊆ prop2_3_witnessMF t x' a' +
          Metric.closedBall (0 : ℝ) (2 * (dist x x' + dist a a')) := by
    intro t ht x _ x' _ a ha a' ha' y hy
    rcases mem_singleton_iff.mp ha with rfl
    rcases mem_singleton_iff.mp ha' with rfl
    rw [prop2_3_witnessMF_def, mem_singleton_iff] at hy
    subst hy
    let φ : ℝ → ℝ := fun s ↦ if s = 0 then 1 else if s = 2 then 2 else 0
    refine ⟨t * x' + 0 + φ t, by simp [prop2_3_witnessMF_def, φ],
      (t * x + 0 + φ t) - (t * x' + 0 + φ t), ?_, by ring⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, dist_self, add_zero]
    rw [show (t * x + φ t) - (t * x' + φ t) = t * (x - x') by ring, abs_mul,
      abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  have hγ_lim : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul continuousWithinAt_id :
      Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 (2 * 0)))
  have hJL : Metric.hausdorffEDist (prop2_3_witnessMF 0 (id 0) 0)
      (setLimRight prop2_3_witnessMF 2 0 (id 0) 0) = 1 := by
    rw [setLimRight_prop2_3_witnessMF, prop2_3_witnessMF_def]
    simp [Metric.hausdorffEDist_singleton, edist_dist]
  have hJR : Metric.hausdorffEDist (prop2_3_witnessMF 2 (id 2) 0)
      (setLimLeft prop2_3_witnessMF 0 2 (id 2) 0) = 2 := by
    rw [setLimLeft_prop2_3_witnessMF, prop2_3_witnessMF_def]
    simp [Metric.hausdorffEDist_singleton, edist_dist]
  have hz2 := cumVar_eq_endpointModifiedMF_add_at_right (isCompact_singleton (x := (0 : ℝ)))
    continuousOn_id (by norm_num : (0 : ℝ) < 2) zero_lt_one hfin hcont hγ_lim
  simp only [iSup_iSup_eq_left, mem_singleton_iff, hJL, hJR] at hz2
  exact ⟨isCompact_singleton, continuousOn_id, by norm_num, zero_lt_one, hfin, hcont, hγ_lim,
    hJL, hJR, hz2⟩

end Witness

end

end

end Papers.arxiv_1411_0155
