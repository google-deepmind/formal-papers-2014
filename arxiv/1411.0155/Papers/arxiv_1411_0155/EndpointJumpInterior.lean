module

public import Papers.arxiv_1411_0155.EndpointModification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Interior Jump Formulas and Increment Preservation for Modified Multifunctions

Formalizes Appendix Step 2 of Proposition 3.3 (`\label{prop2.3}`) from R. B. Vinter,
*Multifunctions of Bounded Variation* (`arXiv:1411.0155v3`, `CC0 1.0`), building on
`Papers.«arxiv-1411.0155».EndpointModification`:

1. Interior jump relation (`\eqref{z2}` on `(S, T)`) for `cumVarDelta` and `cumVar`
   (`cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo`,
   `cumVar_eq_endpointModifiedMF_add_of_mem_Ioo`, and their `.toReal` counterparts).
2. Interior increment preservation (`\eqref{z3}`) for `[s, t] ⊂ (S, T)`
   (`cumVarDelta_endpointModifiedMF_sub_eq`, `cumVar_endpointModifiedMF_sub_eq`, and `.toReal`
   versions).

Right-endpoint formulas (`\eqref{right_cont1}`, `\eqref{right_cont2}`, `\eqref{z1}` and
`\eqref{z2}` at `T`), endpoint-continuity corollaries, and the non-vacuity witness live in
`Papers.«arxiv-1411.0155».EndpointContinuity`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo`
- `Papers.«arxiv-1411.0155».cumVar_eq_endpointModifiedMF_add_of_mem_Ioo`
- `Papers.«arxiv-1411.0155».toReal_cumVarDelta_endpointModifiedMF_of_mem_Ioo`
- `Papers.«arxiv-1411.0155».toReal_cumVar_endpointModifiedMF_of_mem_Ioo`
- `Papers.«arxiv-1411.0155».cumVarDelta_endpointModifiedMF_sub_eq`
- `Papers.«arxiv-1411.0155».cumVar_endpointModifiedMF_sub_eq`
- `Papers.«arxiv-1411.0155».toReal_cumVarDelta_endpointModifiedMF_sub_eq`
- `Papers.«arxiv-1411.0155».toReal_cumVar_endpointModifiedMF_sub_eq`

## Source correspondence

- `main.tex` (Section 3, lines 676–825; Appendix, lines 1991–2084):
  - Step 2 (`\eqref{z2}` on `(S, T)`, `\eqref{z3}`):
    `cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo`,
    `cumVar_eq_endpointModifiedMF_add_of_mem_Ioo`,
    `cumVarDelta_endpointModifiedMF_sub_eq`, `cumVar_endpointModifiedMF_sub_eq`.

## Formalization notes

None.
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

private lemma mem_single_toFinset {u v z : ℝ} (huv : u < v) :
    z ∈ (IntervalPartition.single huv).toFinset ↔ z = u ∨ z = v := by
  simp only [IntervalPartition.mem_toFinset]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ ⟨0, h ▸ (IntervalPartition.single huv).pts_zero⟩)
    (fun h ↦ ⟨Fin.last _, h ▸ (IntervalPartition.single huv).pts_last⟩)⟩
  have hi2 : i.1 < 2 := by simpa [IntervalPartition.single_n] using i.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with h0 | h1
  · exact Or.inl (hi.symm.trans ((congrArg _ (Fin.ext (Nat.lt_one_iff.mp h0))).trans
      (IntervalPartition.single huv).pts_zero))
  · exact Or.inr (hi.symm.trans ((congrArg _ (Fin.ext (by
      simpa [IntervalPartition.single_n] using h1))).trans (IntervalPartition.single huv).pts_last))

private lemma eq_single_of_mem_toFinset {u v : ℝ} (Q : IntervalPartition u v) (huv : u < v)
    (hsub : ∀ z ∈ Q.toFinset, z = u ∨ z = v) : Q = IntervalPartition.single huv := by
  refine IntervalPartition.eq_of_toFinset_eq (Finset.ext fun z ↦ ?_)
  rw [mem_single_toFinset huv]
  exact ⟨hsub z, fun h ↦ h.elim (· ▸ Q.left_mem_toFinset) (· ▸ Q.right_mem_toFinset)⟩

private lemma splitLeft_first_eq_single {a b : ℝ} (Ppart : IntervalPartition a b)
    (hn : 0 < Ppart.n) :
    Ppart.splitLeft (IntervalPartition.mem_toFinset.mpr ⟨(⟨0, hn⟩ : Fin Ppart.n).succ, rfl⟩) =
      IntervalPartition.single (lt_of_eq_of_lt Ppart.pts_zero.symm (Ppart.step_lt ⟨0, hn⟩)) := by
  refine eq_single_of_mem_toFinset _ _ fun z hz ↦ ?_
  rw [IntervalPartition.toFinset_splitLeft, Finset.mem_filter,
    IntervalPartition.mem_toFinset] at hz
  obtain ⟨⟨j, rfl⟩, hj⟩ := hz
  have hj_le : j.1 ≤ 1 := by simpa [Fin.le_def] using Ppart.strictMono.le_iff_le.mp hj
  rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h | h
  · exact Or.inl ((congrArg Ppart.pts (Fin.ext h)).trans Ppart.pts_zero)
  · exact Or.inr (congrArg Ppart.pts (Fin.ext h))

private lemma exists_gamma_bound {γ : ℝ → ℝ} (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0))
    {M : ℝ} (hM : 0 < M) : ∃ η > 0, ∀ r : ℝ, 0 < r → r < η → γ r ≤ M := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hγ_lim M hM
  refine ⟨η, hη_pos, fun r hr_pos hr_lt ↦ ?_⟩
  have hlt := hη hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
  rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le

private lemma ennreal_add_sub_add_cancel_right {a b c : ℝ≥0∞} (hba : b ≤ a) (ha : a ≠ ⊤)
    (hc : c ≠ ⊤) : (a + c) - (b + c) = a - b := by
  refine ENNReal.sub_eq_of_eq_add_rev (ENNReal.add_ne_top.mpr ⟨(lt_of_le_of_lt hba
    (lt_top_iff_ne_top.mpr ha)).ne, hc⟩) ?_
  calc a + c = ((a - b) + b) + c := by rw [tsub_add_cancel_of_le hba]
    _ = (b + c) + (a - b) := by ac_rfl

private lemma ofReal_div_two_add {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) = ENNReal.ofReal θ := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma ofReal_quarter_add_quarter {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 4) + ENNReal.ofReal (θ / 4) = ENNReal.ofReal (θ / 2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

private lemma ofReal_div_four_add {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 4) + ENNReal.ofReal (θ / 4) + ENNReal.ofReal (θ / 4) +
      ENNReal.ofReal (θ / 4) = ENNReal.ofReal θ := by
  rw [ofReal_quarter_add_quarter hθ, add_assoc, ofReal_quarter_add_quarter hθ,
    ofReal_div_two_add hθ]

private lemma hausdorffEDist_tri4 {V : Type*} [PseudoEMetricSpace V] (U₁ U₂ U₃ U₄ U₅ : Set V) :
    Metric.hausdorffEDist U₁ U₅ ≤ Metric.hausdorffEDist U₁ U₂ + Metric.hausdorffEDist U₂ U₃ +
      Metric.hausdorffEDist U₃ U₄ + Metric.hausdorffEDist U₄ U₅ :=
  Metric.hausdorffEDist_triangle.trans (add_le_add
    (Metric.hausdorffEDist_triangle.trans (add_le_add Metric.hausdorffEDist_triangle le_rfl))
    le_rfl)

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

end Helpers

/-! ### 2. Appendix Step 2: interior jump relation (`\eqref{z2}` on `(S, T)`) and `\eqref{z3}` -/

section AppendixStepTwo

private lemma iSup₂_add_const_of_nonempty {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → β → ℝ≥0∞) (c : ℝ≥0∞) :
    (⨆ x ∈ s, ⨆ a ∈ t, f x a) + c = ⨆ x ∈ s, ⨆ a ∈ t, (f x a + c) := by
  obtain ⟨x₀, hx₀⟩ := hs; obtain ⟨a₀, ha₀⟩ := ht
  let _ : Nonempty α := ⟨x₀⟩; let _ : Nonempty β := ⟨a₀⟩
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦
    add_le_add (le_biSup_of_mem f hx ha) le_rfl)
  rw [ENNReal.iSup_add]; refine iSup_le fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [iSup_pos hx, ENNReal.iSup_add]; refine iSup_le fun a ↦ ?_
    by_cases ha : a ∈ t
    · rw [iSup_pos ha]; exact le_biSup_of_mem (fun z b ↦ f z b + c) hx ha
    · simp only [ha, iSup_false, ENNReal.bot_eq_zero, zero_add]
      exact le_add_self.trans (le_biSup_of_mem (fun z b ↦ f z b + c) hx ha₀)
  · simp only [hx, iSup_false, ENNReal.bot_eq_zero, zero_add]
    exact le_add_self.trans (le_biSup_of_mem (fun z b ↦ f z b + c) hx₀ ha₀)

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

private lemma partVarSum_splitRight_endpointModifiedMF_eq {E P V : Type*} [PseudoMetricSpace E]
    [TopologicalSpace V] [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (xBar : ℝ → E)
    (A : Set P) (δBar δ : ℝ) {S t T : ℝ} (htT : t < T) (Ppart : IntervalPartition S t)
    {t₁ : ℝ} (hSt₁ : S < t₁) (ht₁_mem : t₁ ∈ Ppart.toFinset) :
    partVarSum (endpointModifiedMF F xBar S T δBar) xBar A δ (Ppart.splitRight ht₁_mem) =
      partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) := by
  rw [partVarSum_def, partVarSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : S < (Ppart.splitRight ht₁_mem).pts j.castSucc :=
    hSt₁.trans_le ((Ppart.splitRight ht₁_mem).pts_mem_Icc j.castSucc).1
  have hrt : (Ppart.splitRight ht₁_mem).pts j.succ < T :=
    ((Ppart.splitRight ht₁_mem).pts_mem_Icc j.succ).2.trans_lt htT
  have hj_lt := (Ppart.splitRight ht₁_mem).step_lt j
  simp_rw [endpointModifiedMF_of_Ioo F xBar δBar ⟨hlt.trans hj_lt, hrt⟩,
    endpointModifiedMF_of_Ioo F xBar δBar ⟨hlt, hj_lt.trans hrt⟩]

private lemma mem_closedBall_of_tube {E : Type*} [NormedAddCommGroup E] {xBar : ℝ → E}
    {x : E} {u v t₀ δ δ₁ r : ℝ} (hx : x ∈ trajectoryTube xBar u v δ)
    (hr : ∀ s ∈ Icc u v, dist (xBar s) (xBar t₀) ≤ r) (hδ : δ + r ≤ δ₁) :
    x ∈ Metric.closedBall (xBar t₀) δ₁ := by
  obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
  exact Metric.mem_closedBall.mpr ((dist_triangle x (xBar s) (xBar t₀)).trans
    (by linarith [Metric.mem_closedBall.mp hxs, hr s hs]))

private lemma cumVarDelta_endpointModifiedMF_add_le_aux {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hA_ne : A.Nonempty) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ : δ ∈ Ioo 0 δBar) (ht : t ∈ Ioo S T) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ s ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar s) δBar,
      ∀ x' ∈ Metric.closedBall (xBar s) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F s x a ⊆ F s x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t +
        (⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)) ≤
      cumVarDelta F xBar A S δ t := by
  have hST := ht.1.trans ht.2
  let JL := ⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
    Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)
  let Ft := endpointModifiedMF F xBar S T δBar
  let δ₁ : ℝ := (δ + δBar) / 2
  have hδ_lt_δ₁ : δ < δ₁ := by dsimp [δ₁]; linarith [hδ.2]
  have hδ₁_lt : δ₁ < δBar := by dsimp [δ₁]; linarith [hδ.2]
  have hlim_mod : ∀ x ∈ Metric.closedBall (xBar S) δ₁, ∀ x' ∈ Metric.closedBall (xBar S) δ₁,
      ∀ a ∈ A, ∀ a' ∈ A, setLimRight F T S x a ⊆
        setLimRight F T S x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')) :=
    fun x hx x' hx' a ha a' ha' ↦
      setLimRight_subset_add_closedBall hxBar ⟨le_rfl, hST⟩ hδ₁_lt hcont hx hx' ha ha'
  refine ENNReal.le_of_forall_pos_le_add fun θ hθ_pos _ ↦ ?_
  have hθ : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ_pos
  obtain ⟨η, hη_pos, hγ_le⟩ := exists_gamma_bound hγ_lim (by positivity : 0 < (θ : ℝ) / 4)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp (hxBar S ⟨le_rfl, hST.le⟩)
    (min ((δBar - δ) / 2) (η / 2)) (lt_min (by linarith [hδ.2]) (by positivity))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_hausdorffEDist_setLimRight hA hxBar hfin ⟨le_rfl, hST⟩ hδ₁_lt hcont hγ_lim).eventually
      (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < (θ : ℝ) / 4))))
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  refine le_of_tendsto_of_tendsto ((tendsto_cumVarEpsDelta Ft xBar A S δ t).add tendsto_const_nhds)
    ((tendsto_cumVarEpsDelta F xBar A S δ t).add tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀_pos (lt_min (sub_pos.mpr ht.1)
    (lt_min hr₀_pos hr₁_pos)))] with ε hε
  have hF_bd : cumVarEpsDelta F xBar A S δ ε t < ⊤ :=
    (cumVarEpsDelta_monotoneOn F xBar A S δ ε ht.1.le (ht.1.le.trans ht.2.le) ht.2.le).trans_lt
      ((cumVarEpsDelta_mono_params F xBar Subset.rfl hδ.2.le
        (hε.2.le.trans (min_le_left _ _)) S T).trans_lt hε₀_fin)
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ ht.1, iSup_mesh_add_const Ft xBar A δ ε S t ht.1 hε.1 JL]
  refine iSup₂_le fun Ppart hmesh ↦ ?_
  have hP_pos := partition_n_pos ht.1 Ppart
  let idx₀ : Fin Ppart.n := ⟨0, hP_pos⟩
  let t₁ : ℝ := Ppart.pts idx₀.succ
  have hSt₁ : S < t₁ := lt_of_eq_of_lt Ppart.pts_zero.symm (Ppart.step_lt idx₀)
  have ht₁t : t₁ ≤ t := (Ppart.pts_mem_Icc idx₀.succ).2
  have ht₁_mem := IntervalPartition.mem_toFinset.mpr ⟨idx₀.succ, rfl⟩
  have hR_eq := partVarSum_splitRight_endpointModifiedMF_eq F xBar A δBar δ ht.2 Ppart hSt₁ ht₁_mem
  rw [partVarSum_split Ft xBar A δ Ppart ht₁_mem, splitLeft_first_eq_single Ppart hP_pos,
    partVarSum_single, hR_eq]
  have hstep : t₁ - S ≤ ε := by
    have := (Ppart.step_le_mesh idx₀).trans hmesh
    rwa [show idx₀.castSucc = 0 from rfl, Ppart.pts_zero] at this
  have hr₀_mem : ∀ u ∈ Icc S t₁, dist (xBar u) (xBar S) < min ((δBar - δ) / 2) (η / 2) :=
    fun u hu ↦ hr₀ ⟨hu.1, hu.2.trans (ht₁t.trans ht.2.le)⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))])
  have hsum_R_le : partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) ≤
      cumVarEpsDelta F xBar A S δ ε t := by
    have := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ) Ppart hmesh
    rw [partVarSum_split F xBar A δ Ppart ht₁_mem] at this; exact le_add_self.trans this
  have hpair : (⨆ x₁ ∈ trajectoryTube xBar S t₁ δ, ⨆ a₁ ∈ A,
        Metric.hausdorffEDist (Ft t₁ x₁ a₁) (Ft S x₁ a₁)) + JL ≤
      (cumVarEpsDelta F xBar A S δ ε t -
        partVarSum F xBar A δ (Ppart.splitRight ht₁_mem)) + (θ : ℝ≥0∞) := by
    rw [iSup₂_add_const_of_nonempty ⟨xBar S, closedBall_subset_trajectoryTube
      (left_mem_Icc.mpr hSt₁.le) δ (Metric.mem_closedBall_self hδ.1.le)⟩ hA_ne]
    refine iSup₂_le fun x₁ hx₁ ↦ iSup₂_le fun a₁ ha₁ ↦ ?_
    rw [add_comm _ JL, iSup₂_add_const_of_nonempty ⟨xBar S, Metric.mem_closedBall_self hδ.1.le⟩
      hA_ne]
    refine iSup₂_le fun x₀ hx₀ ↦ iSup₂_le fun a₀ ha₀ ↦ ?_
    obtain ⟨sStar, hsStar_Icc, hxsStar⟩ := mem_trajectoryTube.mp hx₁
    have hx₁_δ₁ : x₁ ∈ Metric.closedBall (xBar S) δ₁ := mem_closedBall_of_tube hx₁
      (fun u hu ↦ (hr₀_mem u hu).le.trans (min_le_left _ _)) (by dsimp [δ₁]; linarith)
    change Metric.hausdorffEDist (F S x₀ a₀) (setLimRight F T S x₀ a₀) +
      Metric.hausdorffEDist (Ft t₁ x₁ a₁) (Ft S x₁ a₁) ≤ _
    dsimp only [Ft]
    rw [endpointModifiedMF_of_Ioo F xBar δBar ⟨hSt₁, ht₁t.trans_lt ht.2⟩,
      endpointModifiedMF_left_of_lt F xBar S T δBar
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hx₁_δ₁) hδ₁_lt)]
    obtain ⟨rLim, hrLim_pos, hrLim⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_hausdorffEDist_setLimRight_pointwise hxBar hfin ⟨le_rfl, hST⟩
        hδ₁_lt (Metric.closedBall_subset_closedBall hδ_lt_δ₁.le hx₀) ha₀).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < (θ : ℝ) / 4))))
    let s' : ℝ := S + min ((t₁ - S) / 2) (min (r₀ / 2) (min (r₁ / 2) (rLim / 2)))
    have hs'_Ioo : s' ∈ Ioo S t₁ := by
      have hmin := lt_min (half_pos (sub_pos.mpr hSt₁))
        (lt_min (half_pos hr₀_pos) (lt_min (half_pos hr₁_pos) (half_pos hrLim_pos)))
      have hle := min_le_left ((t₁ - S) / 2) (min (r₀ / 2) (min (r₁ / 2) (rLim / 2)))
      exact ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩
    have hs'_r₁ : dist s' S < r₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_Ioo.1)]
      have hle := (min_le_right ((t₁ - S) / 2) _).trans ((min_le_right (r₀ / 2) _).trans
        (min_le_left (r₁ / 2) (rLim / 2)))
      dsimp [s']; linarith
    have hs'_rLim : dist s' S < rLim := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_Ioo.1)]
      have hle := (min_le_right ((t₁ - S) / 2) _).trans ((min_le_right (r₀ / 2) _).trans
        (min_le_right (r₁ / 2) (rLim / 2)))
      dsimp [s']; linarith
    let y₁ : E := if s' ≤ sStar then x₁ else x₁ + (xBar s' - xBar sStar)
    have hy₁_tube : y₁ ∈ trajectoryTube xBar s' t₁ δ := by
      dsimp only [y₁]; split_ifs with hle
      · exact mem_trajectoryTube.mpr ⟨sStar, ⟨hle, hsStar_Icc.2⟩, hxsStar⟩
      · refine closedBall_subset_trajectoryTube (left_mem_Icc.mpr hs'_Ioo.2.le) δ ?_
        have hd : dist (x₁ + (xBar s' - xBar sStar)) (xBar s') = dist x₁ (xBar sStar) := by
          simp only [dist_eq_norm]; congr 1; abel
        simpa [Metric.mem_closedBall, hd] using hxsStar
    have hy₁_lt_η : dist x₁ y₁ < η := by
      dsimp only [y₁]; split_ifs with hle
      · simp [hη_pos]
      · have hd : dist x₁ (x₁ + (xBar s' - xBar sStar)) = dist (xBar sStar) (xBar s') := by
          simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_sub_rev]
        rw [hd]; linarith [(hr₀_mem sStar hsStar_Icc).trans_le (min_le_right _ _),
          (hr₀_mem s' ⟨hs'_Ioo.1.le, hs'_Ioo.2.le⟩).trans_le (min_le_right _ _),
          dist_triangle (xBar sStar) (xBar S) (xBar s'), dist_comm (xBar S) (xBar s')]
    have hy₁_δ₁ : y₁ ∈ Metric.closedBall (xBar S) δ₁ := mem_closedBall_of_tube hy₁_tube
      (fun u hu ↦ (hr₀_mem u ⟨hs'_Ioo.1.le.trans hu.1, hu.2⟩).le.trans (min_le_left _ _))
      (by dsimp [δ₁]; linarith)
    have hP_ins_mesh :
        (((IntervalPartition.single hs'_Ioo.1).concat (IntervalPartition.single hs'_Ioo.2)).concat
          (Ppart.splitRight ht₁_mem)).mesh ≤ ε := by
      refine (((IntervalPartition.single hs'_Ioo.1).concat
        (IntervalPartition.single hs'_Ioo.2)).mesh_concat_le _).trans
        (max_le ?_ ((Ppart.mesh_splitRight_le ht₁_mem).trans hmesh))
      refine ((IntervalPartition.single hs'_Ioo.1).mesh_concat_le _).trans (max_le ?_ ?_) <;>
        · rw [IntervalPartition.mesh_single]; linarith [hs'_Ioo.1, hs'_Ioo.2]
    have hsum_ins := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ)
      (((IntervalPartition.single hs'_Ioo.1).concat (IntervalPartition.single hs'_Ioo.2)).concat
        (Ppart.splitRight ht₁_mem)) hP_ins_mesh
    rw [partVarSum_concat, partVarSum_concat, partVarSum_single, partVarSum_single] at hsum_ins
    have hs'_sum_le : Metric.hausdorffEDist (F s' x₀ a₀) (F S x₀ a₀) +
          Metric.hausdorffEDist (F t₁ y₁ a₁) (F s' y₁ a₁) ≤
        cumVarEpsDelta F xBar A S δ ε t - partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) :=
      ENNReal.le_sub_of_add_le_right (hsum_R_le.trans_lt hF_bd).ne
        ((add_le_add (add_le_add
          (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F s' z b) (F S z b))
            (closedBall_subset_trajectoryTube (left_mem_Icc.mpr hs'_Ioo.1.le) δ hx₀) ha₀)
          (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F t₁ z b) (F s' z b))
            hy₁_tube ha₁)) le_rfl).trans hsum_ins)
    have hxt₁_δBar : x₁ ∈ Metric.closedBall (xBar t₁) δBar := mem_closedBall_of_tube hx₁
      (r := (δBar - δ))
      (fun u hu ↦ by
        have h1 := (hr₀_mem u hu).le.trans (min_le_left _ _)
        have h2 := (hr₀_mem t₁ ⟨hSt₁.le, le_rfl⟩).le.trans (min_le_left _ _)
        linarith [dist_triangle (xBar u) (xBar S) (xBar t₁), dist_comm (xBar S) (xBar t₁)])
      (by linarith)
    have hyt₁_δBar : y₁ ∈ Metric.closedBall (xBar t₁) δBar := mem_closedBall_of_tube hy₁_tube
      (r := (δBar - δ))
      (fun u hu ↦ by
        have h1 := (hr₀_mem u ⟨hs'_Ioo.1.le.trans hu.1, hu.2⟩).le.trans (min_le_left _ _)
        have h2 := (hr₀_mem t₁ ⟨hSt₁.le, le_rfl⟩).le.trans (min_le_left _ _)
        linarith [dist_triangle (xBar u) (xBar S) (xBar t₁), dist_comm (xBar S) (xBar t₁)])
      (by linarith)
    have ht₁_mod : Metric.hausdorffEDist (F t₁ x₁ a₁) (F t₁ y₁ a₁) ≤
        ENNReal.ofReal ((θ : ℝ) / 4) := hausdorffEDist_modulus_le (eps := (θ : ℝ) / 4)
      (hcont t₁ ⟨hSt₁.le, ht₁t.trans ht.2.le⟩) hxt₁_δBar hyt₁_δBar ha₁ ha₁ fun hne ↦ by
        rw [dist_self, add_zero] at hne ⊢
        exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hy₁_lt_η
    have hs'_lim_y₁ : Metric.hausdorffEDist (F s' y₁ a₁) (setLimRight F T S y₁ a₁) ≤
        ENNReal.ofReal ((θ : ℝ) / 4) := by
      rw [Metric.hausdorffEDist_comm]
      exact (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (setLimRight F T S z b) (F s' z b))
        hy₁_δ₁ ha₁).trans (hr₁ ⟨Metric.mem_ball.mpr hs'_r₁, hs'_Ioo.1⟩)
    have hlim_mod_y₁ : Metric.hausdorffEDist (setLimRight F T S y₁ a₁)
        (setLimRight F T S x₁ a₁) ≤ ENNReal.ofReal ((θ : ℝ) / 4) := by
      rw [Metric.hausdorffEDist_comm]
      exact hausdorffEDist_modulus_le (eps := (θ : ℝ) / 4)
        hlim_mod hx₁_δ₁ hy₁_δ₁ ha₁ ha₁ fun hne ↦ by
          rw [dist_self, add_zero] at hne ⊢
          exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hy₁_lt_η
    have h1 := (hausdorffEDist_tri4 (F t₁ x₁ a₁) (F t₁ y₁ a₁) (F s' y₁ a₁)
      (setLimRight F T S y₁ a₁) (setLimRight F T S x₁ a₁)).trans
      (add_le_add (add_le_add (add_le_add ht₁_mod le_rfl) hs'_lim_y₁) hlim_mod_y₁)
    have h2 : Metric.hausdorffEDist (F S x₀ a₀) (setLimRight F T S x₀ a₀) ≤
        Metric.hausdorffEDist (F s' x₀ a₀) (F S x₀ a₀) + ENNReal.ofReal ((θ : ℝ) / 4) :=
      (Metric.hausdorffEDist_triangle (t := F s' x₀ a₀)).trans (add_le_add
        (by rw [Metric.hausdorffEDist_comm])
        (by rw [Metric.hausdorffEDist_comm]; exact (hrLim ⟨Metric.mem_ball.mpr hs'_rLim,
          hs'_Ioo.1⟩).le))
    calc Metric.hausdorffEDist (F S x₀ a₀) (setLimRight F T S x₀ a₀) +
          Metric.hausdorffEDist (F t₁ x₁ a₁) (setLimRight F T S x₁ a₁)
        ≤ (Metric.hausdorffEDist (F s' x₀ a₀) (F S x₀ a₀) +
            Metric.hausdorffEDist (F t₁ y₁ a₁) (F s' y₁ a₁)) +
          (ENNReal.ofReal ((θ : ℝ) / 4) + ENNReal.ofReal ((θ : ℝ) / 4) +
            ENNReal.ofReal ((θ : ℝ) / 4) + ENNReal.ofReal ((θ : ℝ) / 4)) :=
          (add_le_add h2 h1).trans_eq (by ac_rfl)
      _ ≤ (cumVarEpsDelta F xBar A S δ ε t -
            partVarSum F xBar A δ (Ppart.splitRight ht₁_mem)) + (θ : ℝ≥0∞) := by
          rw [ofReal_div_four_add (by positivity), ENNReal.ofReal_coe_nnreal]
          exact add_le_add hs'_sum_le le_rfl
  calc (⨆ x ∈ trajectoryTube xBar S t₁ δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (Ft t₁ x a) (Ft S x a)) +
        partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) + JL
      = ((⨆ x ∈ trajectoryTube xBar S t₁ δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (Ft t₁ x a) (Ft S x a)) + JL) +
        partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) := by ac_rfl
    _ ≤ ((cumVarEpsDelta F xBar A S δ ε t -
            partVarSum F xBar A δ (Ppart.splitRight ht₁_mem)) + (θ : ℝ≥0∞)) +
          partVarSum F xBar A δ (Ppart.splitRight ht₁_mem) := add_le_add hpair le_rfl
    _ = cumVarEpsDelta F xBar A S δ ε t + (θ : ℝ≥0∞) := by
        rw [add_right_comm, tsub_add_cancel_of_le hsum_R_le]

private lemma cumVarDelta_empty_eq_zero {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (xBar : ℝ → E) (S δ t : ℝ) :
    cumVarDelta F xBar (∅ : Set P) S δ t = 0 := by
  by_cases hSt : t ≤ S
  · simp [hSt]
  · rw [cumVarDelta_def]
    refine le_antisymm ((iInf₂_le (1 : ℝ) one_pos).trans ?_) bot_le
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (not_le.mp hSt)]
    refine iSup₂_le fun Ppart _ ↦ le_of_eq ?_
    rw [partVarSum_def]; simp

/-- On `(S, T)`, adding the `δ`-ball right-limit jump at `S` to the `δ`-perturbed cumulative
variation of `endpointModifiedMF` recovers that of `F`. -/
theorem cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ : δ ∈ Ioo 0 δBar) (ht : t ∈ Ioo S T) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ s ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar s) δBar,
      ∀ x' ∈ Metric.closedBall (xBar s) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F s x a ⊆ F s x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta F xBar A S δ t =
      cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t +
        ⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F S x a) (setLimRight F T S x a) := by
  have hST : S < T := ht.1.trans ht.2
  by_cases hA_ne : A.Nonempty
  · let JL := ⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)
    let Ft := endpointModifiedMF F xBar S T δBar
    let δ₁ : ℝ := (δ + δBar) / 2
    have hδ_lt_δ₁ : δ < δ₁ := by dsimp [δ₁]; linarith [hδ.2]
    have hδ₁_lt : δ₁ < δBar := by dsimp [δ₁]; linarith [hδ.2]
    refine le_antisymm ?_ (cumVarDelta_endpointModifiedMF_add_le_aux hA hA_ne hxBar hδ ht hfin
      hcont hγ_lim)
    refine ENNReal.le_of_forall_pos_le_add fun θ hθ_pos _ ↦ ?_
    have hθ : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ_pos
    obtain ⟨η, hη_pos, hγ_le⟩ := exists_gamma_bound hγ_lim (by positivity : 0 < (θ : ℝ) / 2)
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp (hxBar S ⟨le_rfl, hST.le⟩)
      (min ((δBar - δ) / 2) (η / 2)) (lt_min (by linarith [hδ.2]) (by positivity))
    refine le_of_tendsto_of_tendsto (tendsto_cumVarEpsDelta F xBar A S δ t)
      (((tendsto_cumVarEpsDelta Ft xBar A S δ t).add tendsto_const_nhds).add tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht.1) hr₀_pos)] with ε hε
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ ht.1]
    refine iSup₂_le fun Ppart hmesh ↦ ?_
    have hP_pos := partition_n_pos ht.1 Ppart
    let idx₀ : Fin Ppart.n := ⟨0, hP_pos⟩
    let t₁ : ℝ := Ppart.pts idx₀.succ
    have hSt₁ : S < t₁ := lt_of_eq_of_lt Ppart.pts_zero.symm (Ppart.step_lt idx₀)
    have ht₁t : t₁ ≤ t := (Ppart.pts_mem_Icc idx₀.succ).2
    have ht₁_mem := IntervalPartition.mem_toFinset.mpr ⟨idx₀.succ, rfl⟩
    have hR_eq :=
      (partVarSum_splitRight_endpointModifiedMF_eq F xBar A δBar δ ht.2 Ppart hSt₁ ht₁_mem).symm
    rw [partVarSum_split F xBar A δ Ppart ht₁_mem, splitLeft_first_eq_single Ppart hP_pos,
      partVarSum_single]
    have hL_bd : (⨆ x ∈ trajectoryTube xBar S t₁ δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F t₁ x a) (F S x a)) ≤
        (⨆ x ∈ trajectoryTube xBar S t₁ δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (Ft t₁ x a) (Ft S x a)) + JL + (θ : ℝ≥0∞) := by
      refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
      obtain ⟨s, hs_Icc, hxs⟩ := mem_trajectoryTube.mp hx
      have hstep : t₁ - S ≤ ε := by
        have := (Ppart.step_le_mesh idx₀).trans hmesh
        rwa [show idx₀.castSucc = 0 from rfl, Ppart.pts_zero] at this
      have hxs_S : dist (xBar s) (xBar S) < min ((δBar - δ) / 2) (η / 2) :=
        hr₀ ⟨hs_Icc.1, hs_Icc.2.trans (ht₁t.trans ht.2.le)⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_Icc.1)]
          linarith [hs_Icc.2, hε.2.trans_le (min_le_right _ _)])
      have hx_δ₁ : x ∈ Metric.closedBall (xBar S) δ₁ := Metric.mem_closedBall.mpr
        ((dist_triangle x (xBar s) (xBar S)).trans (by
          dsimp [δ₁]; linarith [Metric.mem_closedBall.mp hxs, hxs_S.trans_le (min_le_left _ _)]))
      let x₀ : E := x + (xBar S - xBar s)
      have hx₀_ball : x₀ ∈ Metric.closedBall (xBar S) δ := by
        have hd : dist (x + (xBar S - xBar s)) (xBar S) = dist x (xBar s) := by
          simp only [dist_eq_norm]; congr 1; abel
        simpa [Metric.mem_closedBall, hd, x₀] using hxs
      have hxx₀_lt : dist x x₀ < η := by
        have hd : dist x (x + (xBar S - xBar s)) = dist (xBar s) (xBar S) := by
          simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_sub_rev]
        rw [hd]; linarith [hxs_S.trans_le (min_le_right _ _)]
      have hmod_S_bd := hausdorffEDist_modulus_le (eps := (θ : ℝ) / 2)
        (hcont S ⟨le_rfl, hST.le⟩) (Metric.closedBall_subset_closedBall hδ₁_lt.le hx_δ₁)
        (Metric.closedBall_subset_closedBall hδ.2.le hx₀_ball) ha ha fun hne ↦ by
          rw [dist_self, add_zero] at hne ⊢
          exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hxx₀_lt
      have hlim_bd : Metric.hausdorffEDist (setLimRight F T S x₀ a) (setLimRight F T S x a) ≤
          ENNReal.ofReal ((θ : ℝ) / 2) := by
        rw [Metric.hausdorffEDist_comm]
        exact hausdorffEDist_modulus_le (eps := (θ : ℝ) / 2)
          (fun z hz z' hz' b hb b' hb' ↦
            setLimRight_subset_add_closedBall hxBar ⟨le_rfl, hST⟩ hδ₁_lt hcont hz hz' hb hb')
          hx_δ₁ (Metric.closedBall_subset_closedBall hδ_lt_δ₁.le hx₀_ball) ha ha fun hne ↦ by
            rw [dist_self, add_zero] at hne ⊢
            exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hxx₀_lt
      have hFt_eq := (endpointModifiedMF_of_Ioo F xBar δBar ⟨hSt₁, ht₁t.trans_lt ht.2⟩ x a).symm
      have hS_eq := (endpointModifiedMF_left_of_lt F xBar S T δBar
        ((Metric.mem_closedBall.mp hx_δ₁).trans_lt hδ₁_lt) a).symm
      calc Metric.hausdorffEDist (F t₁ x a) (F S x a)
          ≤ Metric.hausdorffEDist (F t₁ x a) (setLimRight F T S x a) +
              Metric.hausdorffEDist (setLimRight F T S x a) (setLimRight F T S x₀ a) +
              Metric.hausdorffEDist (setLimRight F T S x₀ a) (F S x₀ a) +
              Metric.hausdorffEDist (F S x₀ a) (F S x a) := hausdorffEDist_tri4 _ _ _ _ _
        _ ≤ (⨆ z ∈ trajectoryTube xBar S t₁ δ, ⨆ b ∈ A,
                Metric.hausdorffEDist (Ft t₁ z b) (Ft S z b)) +
              ENNReal.ofReal ((θ : ℝ) / 2) + JL + ENNReal.ofReal ((θ : ℝ) / 2) :=
            add_le_add (add_le_add (add_le_add
              (hFt_eq ▸ hS_eq ▸ le_biSup_of_mem
                (fun z b ↦ Metric.hausdorffEDist (Ft t₁ z b) (Ft S z b)) hx ha)
              (Metric.hausdorffEDist_comm.trans_le hlim_bd))
              (Metric.hausdorffEDist_comm.trans_le (le_biSup_of_mem
                (fun z b ↦ Metric.hausdorffEDist (F S z b) (setLimRight F T S z b))
                hx₀_ball ha)))
              (Metric.hausdorffEDist_comm.trans_le hmod_S_bd)
        _ = (⨆ z ∈ trajectoryTube xBar S t₁ δ, ⨆ b ∈ A,
                Metric.hausdorffEDist (Ft t₁ z b) (Ft S z b)) + JL + (θ : ℝ≥0∞) := by
            rw [add_right_comm _ (ENNReal.ofReal ((θ : ℝ) / 2)),
              add_assoc (_ + JL), ofReal_div_two_add (by positivity), ENNReal.ofReal_coe_nnreal]
    have hpart_le := partVarSum_le_cumVarEpsDelta (F := Ft) (xBar := xBar) (A := A) (δ := δ)
      Ppart hmesh
    rw [partVarSum_split Ft xBar A δ Ppart ht₁_mem, splitLeft_first_eq_single Ppart hP_pos,
      partVarSum_single] at hpart_le
    dsimp only [Ft] at hL_bd hpart_le ⊢
    exact ((add_le_add hL_bd hR_eq.le).trans_eq (by dsimp [t₁, JL]; ac_rfl)).trans
      (add_le_add (add_le_add hpart_le le_rfl) le_rfl)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA_ne, cumVarDelta_empty_eq_zero,
      cumVarDelta_empty_eq_zero]
    simp

/-- Exact (`δ = 0`) version of `cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo` on `(S, T)`. -/
theorem cumVar_eq_endpointModifiedMF_add_of_mem_Ioo {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδBar : 0 < δBar) (ht : t ∈ Ioo S T) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ s ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar s) δBar,
      ∀ x' ∈ Metric.closedBall (xBar s) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F s x a ⊆ F s x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVar F xBar A S t =
      cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t +
        ⨆ a ∈ A, Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a) := by
  have hST : S < T := ht.1.trans ht.2
  have hδ₁_lt : δBar / 2 < δBar := half_lt_self hδBar
  have hlim_jump := tendsto_biSup_closedBall_nhdsGT hA (half_pos hδBar) (jump_pair_modulus_cont
    (fun x hx x' hx' a ha a' ha' ↦ hcont S ⟨le_rfl, hST.le⟩ x
      (Metric.closedBall_subset_closedBall hδ₁_lt.le hx) x'
      (Metric.closedBall_subset_closedBall hδ₁_lt.le hx') a ha a' ha')
    (fun x hx x' hx' a ha a' ha' ↦
      setLimRight_subset_add_closedBall hxBar ⟨le_rfl, hST⟩ hδ₁_lt hcont hx hx' ha ha') hγ_lim)
  simp only [Metric.closedBall_zero, iSup_singleton] at hlim_jump
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cumVarDelta F xBar A S t)
    ((tendsto_cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S t).add hlim_jump) ?_
  filter_upwards [Ioo_mem_nhdsGT hδBar] with δ hδ
  exact cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδ ht hfin hcont hγ_lim

/-- Real-valued relation between `cumVarDelta` of `endpointModifiedMF` and `F` on `(S, T)`. -/
theorem toReal_cumVarDelta_endpointModifiedMF_of_mem_Ioo {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ : δ ∈ Ioo 0 δBar) (ht : t ∈ Ioo S T) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ s ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar s) δBar,
      ∀ x' ∈ Metric.closedBall (xBar s) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F s x a ⊆ F s x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t).toReal =
      (cumVarDelta F xBar A S δ t).toReal -
        ⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
          Metric.hausdorffDist (F S x a) (setLimRight F T S x a) := by
  have hST := ht.1.trans ht.2
  have hfin_Ft : cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t < ⊤ :=
    (cumVarDelta_monotoneOn _ xBar A S δ ht.1.le (ht.1.le.trans ht.2.le) ht.2.le).trans_lt
      (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim)
  have hfin_JL := jumpLeft_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  rw [cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδ ht hfin hcont hγ_lim,
    ENNReal.toReal_add hfin_Ft.ne hfin_JL.ne, toReal_biSup_eq hfin_JL]
  simp [Metric.hausdorffDist]

/-- Real-valued relation between `cumVar` of `endpointModifiedMF` and `F` on `(S, T)`. -/
theorem toReal_cumVar_endpointModifiedMF_of_mem_Ioo {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδBar : 0 < δBar) (ht : t ∈ Ioo S T) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ s ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar s) δBar,
      ∀ x' ∈ Metric.closedBall (xBar s) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F s x a ⊆ F s x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t).toReal =
      (cumVar F xBar A S t).toReal -
        ⨆ a ∈ A, Metric.hausdorffDist (F S (xBar S) a) (setLimRight F T S (xBar S) a) := by
  have hST := ht.1.trans ht.2
  have hfin_Ft : cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t < ⊤ :=
    (cumVar_le_cumVarDelta _ xBar A S (half_pos hδBar) t).trans_lt
      ((cumVarDelta_monotoneOn _ xBar A S (δBar / 2) ht.1.le (ht.1.le.trans ht.2.le)
        ht.2.le).trans_lt
        (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim))
  have hfin_JL : (⨆ a ∈ A,
      Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun a ha ↦ le_biSup_of_mem
      (fun z b ↦ Metric.hausdorffEDist (F S z b) (setLimRight F T S z b))
      (Metric.mem_closedBall_self (half_pos hδBar).le) ha)
      (jumpLeft_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim)
  rw [cumVar_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδBar ht hfin hcont hγ_lim,
    ENNReal.toReal_add hfin_Ft.ne hfin_JL.ne, toReal_iSup_mem_eq hfin_JL]
  simp [Metric.hausdorffDist]

/-- Interior increment preservation (`[s, t] ⊂ (S, T)`) for `cumVarDelta`. -/
theorem cumVarDelta_endpointModifiedMF_sub_eq {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar s t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ : δ ∈ Ioo 0 δBar) (hs : S < s) (hst : s ≤ t) (ht : t < T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
      ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F u x a ⊆ F u x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t -
        cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ s =
      cumVarDelta F xBar A S δ t - cumVarDelta F xBar A S δ s := by
  rw [cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδ ⟨hs.trans_le hst, ht⟩ hfin
      hcont hγ_lim,
    cumVarDelta_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδ ⟨hs, hst.trans_lt ht⟩ hfin hcont
      hγ_lim]
  exact (ennreal_add_sub_add_cancel_right
    (cumVarDelta_monotoneOn _ xBar A S δ hs.le (hs.le.trans hst) hst)
    ((cumVarDelta_monotoneOn _ xBar A S δ (hs.trans_le hst).le
      ((hs.trans_le hst).le.trans ht.le) ht.le).trans_lt
      (cumVarDelta_endpointModifiedMF_lt_top hA hxBar (hs.trans (hst.trans_lt ht)) hδ.2 hfin hcont
        hγ_lim)).ne
    (jumpLeft_lt_top hA hxBar (hs.trans (hst.trans_lt ht)) hδ.2 hfin hcont hγ_lim).ne).symm

/-- Interior increment preservation (`[s, t] ⊂ (S, T)`) for `cumVar`. -/
theorem cumVar_endpointModifiedMF_sub_eq {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δBar s t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδBar : 0 < δBar) (hs : S < s) (hst : s ≤ t) (ht : t < T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
      ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F u x a ⊆ F u x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t -
        cumVar (endpointModifiedMF F xBar S T δBar) xBar A S s =
      cumVar F xBar A S t - cumVar F xBar A S s := by
  rw [cumVar_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδBar ⟨hs.trans_le hst, ht⟩ hfin hcont
      hγ_lim,
    cumVar_eq_endpointModifiedMF_add_of_mem_Ioo hA hxBar hδBar ⟨hs, hst.trans_lt ht⟩ hfin hcont
      hγ_lim]
  have hJt : cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t < ⊤ :=
    (cumVar_le_cumVarDelta _ xBar A S (half_pos hδBar) t).trans_lt
      ((cumVarDelta_monotoneOn _ xBar A S (δBar / 2) (hs.trans_le hst).le
        ((hs.trans_le hst).le.trans ht.le) ht.le).trans_lt
        (cumVarDelta_endpointModifiedMF_lt_top hA hxBar (hs.trans (hst.trans_lt ht))
          (half_lt_self hδBar) hfin hcont hγ_lim))
  have hJL : (⨆ a ∈ A, Metric.hausdorffEDist (F S (xBar S) a) (setLimRight F T S (xBar S) a)) < ⊤ :=
    lt_of_le_of_lt (iSup₂_le fun a ha ↦ le_biSup_of_mem
      (fun z b ↦ Metric.hausdorffEDist (F S z b) (setLimRight F T S z b))
      (Metric.mem_closedBall_self (half_pos hδBar).le) ha)
      (jumpLeft_lt_top hA hxBar (hs.trans (hst.trans_lt ht)) (half_lt_self hδBar) hfin hcont
        hγ_lim)
  exact (ennreal_add_sub_add_cancel_right
    (cumVar_monotoneOn _ xBar A S hs.le (hs.le.trans hst) hst) hJt.ne hJL.ne).symm

/-- Real-valued interior increment preservation (`[s, t] ⊂ (S, T)`) for `cumVarDelta`. -/
theorem toReal_cumVarDelta_endpointModifiedMF_sub_eq {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar s t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ : δ ∈ Ioo 0 δBar) (hs : S < s) (hst : s ≤ t) (ht : t < T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
      ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F u x a ⊆ F u x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ t).toReal -
        (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ s).toReal =
      (cumVarDelta F xBar A S δ t).toReal - (cumVarDelta F xBar A S δ s).toReal := by
  rw [toReal_cumVarDelta_endpointModifiedMF_of_mem_Ioo hA hxBar hδ ⟨hs.trans_le hst, ht⟩ hfin
      hcont hγ_lim,
    toReal_cumVarDelta_endpointModifiedMF_of_mem_Ioo hA hxBar hδ ⟨hs, hst.trans_lt ht⟩ hfin hcont
      hγ_lim]
  ring

/-- Real-valued interior increment preservation (`[s, t] ⊂ (S, T)`) for `cumVar`. -/
theorem toReal_cumVar_endpointModifiedMF_sub_eq {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar s t : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδBar : 0 < δBar) (hs : S < s) (hst : s ≤ t) (ht : t < T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
      ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F u x a ⊆ F u x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S t).toReal -
        (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S s).toReal =
      (cumVar F xBar A S t).toReal - (cumVar F xBar A S s).toReal := by
  rw [toReal_cumVar_endpointModifiedMF_of_mem_Ioo hA hxBar hδBar ⟨hs.trans_le hst, ht⟩ hfin hcont
      hγ_lim,
    toReal_cumVar_endpointModifiedMF_of_mem_Ioo hA hxBar hδBar ⟨hs, hst.trans_lt ht⟩ hfin hcont
      hγ_lim]
  ring

end AppendixStepTwo

end

end

end Papers.arxiv_1411_0155
