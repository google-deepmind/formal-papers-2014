module

public import Papers.arxiv_1411_0155.Continuity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Endpoint Modification of Bounded-Variation Multifunctions

Formalizes the construction, inherited regularity, strict-radius right-endpoint bound
(`\eqref{right_cont}`), and right-continuity at `S` (`\eqref{z1}` at `S`) for Proposition 3.3
(`\label{prop2.3}`) from R. B. Vinter, *Multifunctions of Bounded Variation* (`arXiv:1411.0155v1`,
`CC0 1.0`). The remaining interior and right-endpoint identities (`\eqref{z2}`, `\eqref{z3}`,
`\eqref{right_cont1}`, `\eqref{right_cont2}`), left-continuity at `T` (`\eqref{z1}` at `T`),
endpoint-continuity corollaries, and non-vacuity witness are proved in `EndpointContinuity.lean`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».endpointModifiedMF`
- `Papers.«arxiv-1411.0155».setLimRight_endpointModifiedMF`, `setLimLeft_endpointModifiedMF`
- `Papers.«arxiv-1411.0155».isClosed_and_nonempty_endpointModifiedMF`,
  `Papers.«arxiv-1411.0155».endpointModifiedMF_subset_closedBall`,
  `Papers.«arxiv-1411.0155».measurableSet_endpointModifiedMF`,
  `Papers.«arxiv-1411.0155».endpointModifiedMF_subset_add_closedBall`
- `Papers.«arxiv-1411.0155».jumpLeft_lt_top`, `Papers.«arxiv-1411.0155».jumpRight_lt_top`
- `Papers.«arxiv-1411.0155».cumVarDelta_endpointModifiedMF_lt_top`,
  `Papers.«arxiv-1411.0155».hasBoundedVariationAlong_endpointModifiedMF`
- `Papers.«arxiv-1411.0155».cumVarDelta_le_iSup_add_jumpRight_of_lt`
- `Papers.«arxiv-1411.0155».tendsto_cumVarDelta_endpointModifiedMF_nhdsGT_left`,
  `Papers.«arxiv-1411.0155».tendsto_cumVar_endpointModifiedMF_nhdsGT_left`

## Source correspondence

- `main.tex` (Section 3, lines 676–825; Appendix, lines 1832–1934,
  2088–2158):
  - Eq. (`\ref{modified}`): `endpointModifiedMF`.
  - Proposition (`\label{prop2.3}`), Step 1 (`\eqref{right_cont}`), and Step 3 (`\eqref{z1}` at
    `S`): `cumVarDelta_le_iSup_add_jumpRight_of_lt`,
    `tendsto_cumVarDelta_endpointModifiedMF_nhdsGT_left`,
    `tendsto_cumVar_endpointModifiedMF_nhdsGT_left`.

## Formalization notes

None.
-/

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

noncomputable section

public section

/-! ### 1. Endpoint-modified multifunction, inherited regularity, and bounded variation -/

section EndpointModifiedBasic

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

/-- Endpoint-modified multifunction replacing `F(S, x, a)` by `setLimRight F T S x a` on
`ball (xBar S) δBar` and `F(T, x, a)` by `setLimLeft F S T x a` on `ball (xBar T) δBar`. -/
def endpointModifiedMF {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (S T δBar t : ℝ) (x : E) (a : P) : Set V :=
  if t = S ∧ dist x (xBar S) < δBar then setLimRight F T S x a
  else if t = T ∧ dist x (xBar T) < δBar then setLimLeft F S T x a
  else F t x a

/-- Unapplied unfolding equation for `endpointModifiedMF`. -/
theorem endpointModifiedMF_def {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (S T δBar : ℝ) :
    endpointModifiedMF F xBar S T δBar = fun t x a ↦
      if t = S ∧ dist x (xBar S) < δBar then setLimRight F T S x a
      else if t = T ∧ dist x (xBar T) < δBar then setLimLeft F S T x a
      else F t x a := by
  ext t x a; rw [endpointModifiedMF]

/-- Pointwise evaluation formula for `endpointModifiedMF`. -/
@[simp]
theorem endpointModifiedMF_apply {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (S T δBar t : ℝ) (x : E) (a : P) :
    endpointModifiedMF F xBar S T δBar t x a =
      if t = S ∧ dist x (xBar S) < δBar then setLimRight F T S x a
      else if t = T ∧ dist x (xBar T) < δBar then setLimLeft F S T x a
      else F t x a := by
  rw [endpointModifiedMF]

/-- On the open interval `Ioo S T`, `endpointModifiedMF` coincides with `F`. -/
theorem endpointModifiedMF_of_Ioo {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) {S T t : ℝ} (δBar : ℝ) (ht : t ∈ Ioo S T)
    (x : E) (a : P) :
    endpointModifiedMF F xBar S T δBar t x a = F t x a := by simp [ht.1.ne', ht.2.ne]

/-- At `S`, `endpointModifiedMF` evaluates to `setLimRight F T S x a` on `ball (xBar S) δBar`. -/
theorem endpointModifiedMF_left_of_lt {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (S T δBar : ℝ) {x : E}
    (hx : dist x (xBar S) < δBar) (a : P) :
    endpointModifiedMF F xBar S T δBar S x a = setLimRight F T S x a := by simp [hx]

/-- At `T` when `S < T`, `endpointModifiedMF` evaluates to `setLimLeft F S T x a` on
`ball (xBar T) δBar`. -/
theorem endpointModifiedMF_right_of_lt {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) {S T : ℝ} (hST : S < T) (δBar : ℝ) {x : E}
    (hx : dist x (xBar T) < δBar) (a : P) :
    endpointModifiedMF F xBar S T δBar T x a = setLimLeft F S T x a := by simp [hST.ne', hx]

/-- Right Kuratowski limits on `Ico S T` are unchanged under endpoint modification. -/
theorem setLimRight_endpointModifiedMF {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) {S T sBar : ℝ} (δBar : ℝ)
    (hsBar : sBar ∈ Ico S T) (x : E) (a : P) :
    setLimRight (endpointModifiedMF F xBar S T δBar) T sBar x a = setLimRight F T sBar x a := by
  let r₀ : ℝ := (T - sBar) / 2
  have h_eq : ∀ r ∈ Ioc 0 r₀,
      (⋃ s ∈ Ioc sBar (min (sBar + r) T), endpointModifiedMF F xBar S T δBar s x a) =
        ⋃ s ∈ Ioc sBar (min (sBar + r) T), F s x a := fun r hr ↦
    iUnion₂_congr fun s hs ↦ endpointModifiedMF_of_Ioo F xBar δBar
      ⟨hsBar.1.trans_lt hs.1, (hs.2.trans (min_le_left _ _)).trans_lt
        (by dsimp [r₀] at hr; linarith [hr.2, hsBar.2])⟩ x a
  have hsub (r : ℝ) : Ioc sBar (min (sBar + min r r₀) T) ⊆ Ioc sBar (min (sBar + r) T) :=
    Ioc_subset_Ioc_right (min_le_min_right T (add_le_add_right (min_le_left r r₀) sBar))
  ext v; simp only [mem_setLimRight]
  exact ⟨fun hv r hr ↦ closure_mono (biUnion_subset_biUnion_left (hsub r)) <| by
      have hmin : min r r₀ ∈ Ioc 0 r₀ :=
        ⟨lt_min hr (half_pos (sub_pos.mpr hsBar.2)), min_le_right r r₀⟩
      rw [← h_eq _ hmin]; exact hv _ hmin.1,
    fun hv r hr ↦ closure_mono (biUnion_subset_biUnion_left (hsub r)) <| by
      have hmin : min r r₀ ∈ Ioc 0 r₀ :=
        ⟨lt_min hr (half_pos (sub_pos.mpr hsBar.2)), min_le_right r r₀⟩
      rw [h_eq _ hmin]; exact hv _ hmin.1⟩

/-- Left Kuratowski limits on `Ioc S T` are unchanged under endpoint modification. -/
theorem setLimLeft_endpointModifiedMF {E P V : Type*} [PseudoMetricSpace E] [TopologicalSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) {S T tBar : ℝ} (δBar : ℝ)
    (htBar : tBar ∈ Ioc S T) (x : E) (a : P) :
    setLimLeft (endpointModifiedMF F xBar S T δBar) S tBar x a = setLimLeft F S tBar x a := by
  let r₀ : ℝ := (tBar - S) / 2
  have h_eq : ∀ r ∈ Ioc 0 r₀,
      (⋃ t ∈ Ico (max S (tBar - r)) tBar, endpointModifiedMF F xBar S T δBar t x a) =
        ⋃ t ∈ Ico (max S (tBar - r)) tBar, F t x a := fun r hr ↦
    iUnion₂_congr fun t ht ↦ endpointModifiedMF_of_Ioo F xBar δBar
      ⟨lt_of_lt_of_le (by dsimp [r₀] at hr; linarith [hr.2, htBar.1])
        ((le_max_right S _).trans ht.1), ht.2.trans_le htBar.2⟩ x a
  have hsub (r : ℝ) : Ico (max S (tBar - min r r₀)) tBar ⊆ Ico (max S (tBar - r)) tBar :=
    Ico_subset_Ico_left (max_le_max_left S (sub_le_sub_left (min_le_left r r₀) tBar))
  ext v; simp only [mem_setLimLeft]
  exact ⟨fun hv r hr ↦ closure_mono (biUnion_subset_biUnion_left (hsub r)) <| by
      have hmin : min r r₀ ∈ Ioc 0 r₀ :=
        ⟨lt_min hr (half_pos (sub_pos.mpr htBar.1)), min_le_right r r₀⟩
      rw [← h_eq _ hmin]; exact hv _ hmin.1,
    fun hv r hr ↦ closure_mono (biUnion_subset_biUnion_left (hsub r)) <| by
      have hmin : min r r₀ ∈ Ioc 0 r₀ :=
        ⟨lt_min hr (half_pos (sub_pos.mpr htBar.1)), min_le_right r r₀⟩
      rw [h_eq _ hmin]; exact hv _ hmin.1⟩

/-- Closedness and nonemptiness pass from `F` to `endpointModifiedMF`. -/
theorem isClosed_and_nonempty_endpointModifiedMF {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T δBar c : ℝ} (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hclosed : ∀ t ∈ Icc S T, ∀ x : E, ∀ a ∈ A, IsClosed (F t x a) ∧ (F t x a).Nonempty)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    {t : ℝ} (ht : t ∈ Icc S T) (x : E) {a : P} (ha : a ∈ A) :
    IsClosed (endpointModifiedMF F xBar S T δBar t x a) ∧
      (endpointModifiedMF F xBar S T δBar t x a).Nonempty := by
  simp only [endpointModifiedMF_apply]; split_ifs with h1 h2
  · exact ⟨isClosed_setLimRight F T S x a, setLimRight_nonempty hxBar ⟨le_rfl, hST⟩
      (by linarith [h1.2] : (dist x (xBar S) + δBar) / 2 < δBar) hclosed hbdd
      (Metric.mem_closedBall.mpr (by linarith [h1.2])) ha⟩
  · exact ⟨isClosed_setLimLeft F S T x a, setLimLeft_nonempty hxBar ⟨hST, le_rfl⟩
      (by linarith [h2.2] : (dist x (xBar T) + δBar) / 2 < δBar) hclosed hbdd
      (Metric.mem_closedBall.mpr (by linarith [h2.2])) ha⟩
  · exact hclosed t ht x a ha

/-- Uniform norm boundedness on `closedBall (xBar t) δBar` passes from `F` to
`endpointModifiedMF`. -/
theorem endpointModifiedMF_subset_closedBall {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T δBar c : ℝ} (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    {t : ℝ} (ht : t ∈ Icc S T) {x : E} (hx : x ∈ Metric.closedBall (xBar t) δBar)
    {a : P} (ha : a ∈ A) :
    endpointModifiedMF F xBar S T δBar t x a ⊆ Metric.closedBall (0 : V) c := by
  simp only [endpointModifiedMF_apply]; split_ifs with h1 h2
  · exact setLimRight_subset_closedBall hxBar ⟨le_rfl, hST⟩
      (by linarith [h1.2] : (dist x (xBar S) + δBar) / 2 < δBar) hbdd
      (Metric.mem_closedBall.mpr (by linarith [h1.2])) ha
  · exact setLimLeft_subset_closedBall hxBar ⟨hST, le_rfl⟩
      (by linarith [h2.2] : (dist x (xBar T) + δBar) / 2 < δBar) hbdd
      (Metric.mem_closedBall.mpr (by linarith [h2.2])) ha
  · exact hbdd t ht x hx a ha

/-- Effros measurability in `t` passes from `F` to `endpointModifiedMF`. -/
theorem measurableSet_endpointModifiedMF {E P V : Type*} [PseudoMetricSpace E]
    [TopologicalSpace V] {F : ℝ → E → P → Set V} (xBar : ℝ → E) (S T δBar : ℝ)
    {x : E} {a : P} {K : Set V}
    (hmeas : MeasurableSet {t : ℝ | (F t x a ∩ K).Nonempty}) :
    MeasurableSet {t : ℝ | (endpointModifiedMF F xBar S T δBar t x a ∩ K).Nonempty} := by
  let M := {t : ℝ | (endpointModifiedMF F xBar S T δBar t x a ∩ K).Nonempty}
  have h_eq : M = ({t : ℝ | (F t x a ∩ K).Nonempty} \ {S, T}) ∪ (M ∩ {S, T}) := by
    ext t; by_cases ht : t ∈ ({S, T} : Set ℝ)
    · simp [M, ht]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      simp [M, ht.1, ht.2]
  change MeasurableSet M; rw [h_eq]
  exact (hmeas.diff ((Set.finite_singleton T).insert S).measurableSet).union
    (((Set.finite_singleton T).insert S).subset inter_subset_right).measurableSet

/-- On any strictly smaller radius `δs < δBar`, `endpointModifiedMF` inherits the uniform
modulus of continuity `γ`. -/
theorem endpointModifiedMF_subset_add_closedBall {E P V : Type*} [NormedAddCommGroup E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δs δBar : ℝ} {γ : ℝ → ℝ}
    (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T) (hδs : δs < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    {t : ℝ} (ht : t ∈ Icc S T) {x x' : E} (hx : x ∈ Metric.closedBall (xBar t) δs)
    (hx' : x' ∈ Metric.closedBall (xBar t) δs) {a a' : P} (ha : a ∈ A) (ha' : a' ∈ A) :
    endpointModifiedMF F xBar S T δBar t x a ⊆
      endpointModifiedMF F xBar S T δBar t x' a' +
        Metric.closedBall (0 : V) (γ (dist x x' + dist a a')) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hSt
  · rw [endpointModifiedMF_left_of_lt F xBar S T δBar
        ((Metric.mem_closedBall.mp hx).trans_lt hδs) a,
      endpointModifiedMF_left_of_lt F xBar S T δBar
        ((Metric.mem_closedBall.mp hx').trans_lt hδs) a']
    exact setLimRight_subset_add_closedBall hxBar ⟨le_rfl, hST⟩ hδs hcont hx hx' ha ha'
  · rcases eq_or_lt_of_le ht.2 with rfl | htT
    · rw [endpointModifiedMF_right_of_lt F xBar hST δBar
          ((Metric.mem_closedBall.mp hx).trans_lt hδs) a,
        endpointModifiedMF_right_of_lt F xBar hST δBar
          ((Metric.mem_closedBall.mp hx').trans_lt hδs) a']
      exact setLimLeft_subset_add_closedBall hxBar ⟨hST, le_rfl⟩ hδs hcont hx hx' ha ha'
    · rw [endpointModifiedMF_of_Ioo F xBar δBar ⟨hSt, htT⟩ x a,
        endpointModifiedMF_of_Ioo F xBar δBar ⟨hSt, htT⟩ x' a']
      exact hcont t ht x (Metric.closedBall_subset_closedBall hδs.le hx) x'
        (Metric.closedBall_subset_closedBall hδs.le hx') a ha a' ha'

/-- Finiteness of the uniform left-endpoint jump between `F(S, x, a)` and `setLimRight` over
`closedBall (xBar S) δ × A` for any `δ < δBar`. -/
theorem jumpLeft_lt_top {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ} (hA : IsCompact A)
    (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T) (hδ : δ < δBar)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (⨆ x ∈ Metric.closedBall (xBar S) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)) < ⊤ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  obtain ⟨s, hs_bd, hs_Ioo⟩ := ((tendsto_hausdorffEDist_setLimRight hA hxBar hfin ⟨le_rfl, hST⟩
    hδ hcont hγ_lim).eventually (gt_mem_nhds one_pos) |>.and
      (Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right S hε₀_pos) hST))).exists
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_)
    (ENNReal.add_lt_top.mpr ⟨hε₀_fin, ENNReal.one_lt_top⟩)
  have h1 : Metric.hausdorffEDist (F S x a) (F s x a) ≤ cumVarEpsDelta F xBar A S δBar ε₀ T := by
    rw [Metric.hausdorffEDist_comm, ← zero_add (Metric.hausdorffEDist _ _),
      ← cumVarEpsDelta_self F xBar A S δBar ε₀]
    exact (cumVarEpsDelta_add_hausdorffEDist_le le_rfl hs_Ioo.1.le
      (by linarith [hs_Ioo.2.le.trans (min_le_left _ _)])
      (closedBall_subset_trajectoryTube (left_mem_Icc.mpr hs_Ioo.1.le) δBar
        (Metric.closedBall_subset_closedBall hδ.le hx)) ha).trans
      (cumVarEpsDelta_monotoneOn F xBar A S δBar ε₀ hs_Ioo.1.le hST.le
        (hs_Ioo.2.le.trans (min_le_right _ _)))
  exact Metric.hausdorffEDist_triangle.trans (add_le_add h1 (Metric.hausdorffEDist_comm.trans_le
    ((le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (setLimRight F T S z b) (F s z b))
      hx ha).trans hs_bd.le)))

/-- Finiteness of the uniform right-endpoint jump between `F(T, x, a)` and `setLimLeft` over
`closedBall (xBar T) δ × A` for any `δ < δBar`. -/
theorem jumpRight_lt_top {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ} (hA : IsCompact A)
    (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T) (hδ : δ < δBar)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)) < ⊤ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  obtain ⟨τ, hτ_bd, hτ_Ioo⟩ := ((tendsto_hausdorffEDist_setLimLeft hA hxBar hfin ⟨hST, le_rfl⟩
    hδ hcont hγ_lim).eventually (gt_mem_nhds one_pos) |>.and
      (Ioo_mem_nhdsLT (max_lt hST (sub_lt_self T hε₀_pos)))).exists
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_)
    (ENNReal.add_lt_top.mpr ⟨hε₀_fin, ENNReal.one_lt_top⟩)
  have h1 : Metric.hausdorffEDist (F T x a) (F τ x a) ≤ cumVarEpsDelta F xBar A S δBar ε₀ T :=
    le_add_self.trans (cumVarEpsDelta_add_hausdorffEDist_le ((le_max_left _ _).trans hτ_Ioo.1.le)
      hτ_Ioo.2.le (by linarith [(le_max_right S _).trans hτ_Ioo.1.le])
      (closedBall_subset_trajectoryTube (right_mem_Icc.mpr hτ_Ioo.2.le) δBar
        (Metric.closedBall_subset_closedBall hδ.le hx)) ha)
  exact Metric.hausdorffEDist_triangle.trans (add_le_add h1 (Metric.hausdorffEDist_comm.trans_le
    ((le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (setLimLeft F S T z b) (F τ z b))
      hx ha).trans hτ_bd.le)))

/-- For every `δs < δBar`, the `δs`-perturbed cumulative variation of `endpointModifiedMF` on
`[S, T]` is finite. -/
theorem cumVarDelta_endpointModifiedMF_lt_top {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δs δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hST : S < T) (hδs : δs < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δs T < ⊤ := by
  let δ₁ : ℝ := (δs + δBar) / 2
  have hδ₁_lt : δ₁ < δBar := by dsimp [δ₁]; linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  obtain ⟨rL, _, hrL⟩ := Metric.continuousWithinAt_iff.mp
    (hxBar S ⟨le_rfl, hST.le⟩) ((δBar - δs) / 2) (by linarith)
  obtain ⟨rR, _, hrR⟩ := Metric.continuousWithinAt_iff.mp
    (hxBar T ⟨hST.le, le_rfl⟩) ((δBar - δs) / 2) (by linarith)
  let ε₁ : ℝ := min (min ε₀ ((T - S) / 2)) (min (rL / 2) (rR / 2))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min hε₀_pos (by linarith)) (lt_min (by linarith) (by linarith))
  let JL := ⨆ x ∈ Metric.closedBall (xBar S) δ₁, ⨆ a ∈ A,
    Metric.hausdorffEDist (F S x a) (setLimRight F T S x a)
  let JR := ⨆ x ∈ Metric.closedBall (xBar T) δ₁, ⨆ a ∈ A,
    Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)
  refine (cumVarDelta_le_cumVarEpsDelta _ xBar A S δs hε₁_pos T).trans_lt ?_
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hST]
  refine lt_of_le_of_lt (iSup₂_le fun Ppart hmesh ↦ ?_) (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hε₀_fin, jumpLeft_lt_top hA hxBar hST hδ₁_lt hfin hcont hγ_lim⟩,
      jumpRight_lt_top hA hxBar hST hδ₁_lt hfin hcont hγ_lim⟩)
  let eL : Fin Ppart.n → ℝ≥0∞ := fun i ↦ if i.1 = 0 then JL else 0
  let eR : Fin Ppart.n → ℝ≥0∞ := fun i ↦ if i.1 + 1 = Ppart.n then JR else 0
  have hPn := partition_n_pos hST Ppart
  have hsum_le : partVarSum (endpointModifiedMF F xBar S T δBar) xBar A δs Ppart ≤
      partVarSum F xBar A δs Ppart + ∑ i : Fin Ppart.n, eL i + ∑ i : Fin Ppart.n, eR i := by
    rw [partVarSum_def, partVarSum_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
    obtain ⟨s, hs_Icc, hxs⟩ := mem_trajectoryTube.mp hx
    have hstep := (Ppart.step_le_mesh i).trans hmesh
    have hs_ST : s ∈ Icc S T :=
      ⟨(Ppart.pts_mem_Icc i.castSucc).1.trans hs_Icc.1, hs_Icc.2.trans (Ppart.pts_mem_Icc i.succ).2⟩
    have hL_bd : Metric.hausdorffEDist (F (Ppart.pts i.castSucc) x a)
        (endpointModifiedMF F xBar S T δBar (Ppart.pts i.castSucc) x a) ≤ eL i := by
      by_cases hi0 : i.1 = 0
      · have hp0 : Ppart.pts i.castSucc = S := (Fin.ext hi0 : i.castSucc = 0) ▸ Ppart.pts_zero
        have hε_rL : ε₁ ≤ rL / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hs_S := hrL hs_ST (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ST.1)]
          linarith [hs_Icc.1, hs_Icc.2])
        have hx_δ₁ : x ∈ Metric.closedBall (xBar S) δ₁ := Metric.mem_closedBall.mpr
          ((dist_triangle x (xBar s) (xBar S)).trans
            (by dsimp [δ₁]; linarith [Metric.mem_closedBall.mp hxs]))
        rw [hp0, endpointModifiedMF_left_of_lt F xBar S T δBar
          ((Metric.mem_closedBall.mp hx_δ₁).trans_lt hδ₁_lt) a]
        dsimp only [eL]; rw [ite_eq_left hi0]
        exact le_biSup_of_mem
          (fun z b ↦ Metric.hausdorffEDist (F S z b) (setLimRight F T S z b)) hx_δ₁ ha
      · rw [endpointModifiedMF_of_Ioo F xBar δBar
          ⟨lt_of_eq_of_lt Ppart.pts_zero.symm (Ppart.strictMono (Fin.pos_iff_ne_zero.mpr
            (Fin.ext_iff.not.mpr hi0))), (Ppart.step_lt i).trans_le (Ppart.pts_mem_Icc i.succ).2⟩]
        simp
    have hR_bd : Metric.hausdorffEDist (endpointModifiedMF F xBar S T δBar (Ppart.pts i.succ) x a)
        (F (Ppart.pts i.succ) x a) ≤ eR i := by
      by_cases hiN : i.1 + 1 = Ppart.n
      · have hpN : Ppart.pts i.succ = T :=
          (Fin.ext hiN : i.succ = Fin.last Ppart.n) ▸ Ppart.pts_last
        have hε_rR : ε₁ ≤ rR / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hs_T := hrR hs_ST (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_ST.2)]
          linarith [hs_Icc.1, hs_Icc.2])
        have hx_δ₁ : x ∈ Metric.closedBall (xBar T) δ₁ := Metric.mem_closedBall.mpr
          ((dist_triangle x (xBar s) (xBar T)).trans
            (by dsimp [δ₁]; linarith [Metric.mem_closedBall.mp hxs]))
        rw [hpN, endpointModifiedMF_right_of_lt F xBar hST δBar
          ((Metric.mem_closedBall.mp hx_δ₁).trans_lt hδ₁_lt) a, Metric.hausdorffEDist_comm]
        dsimp only [eR]; rw [ite_eq_left hiN]
        exact le_biSup_of_mem
          (fun z b ↦ Metric.hausdorffEDist (F T z b) (setLimLeft F S T z b)) hx_δ₁ ha
      · rw [endpointModifiedMF_of_Ioo F xBar δBar
          ⟨(Ppart.pts_mem_Icc i.castSucc).1.trans_lt (Ppart.step_lt i),
            lt_of_lt_of_eq (Ppart.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne i.isLt hiN)))
              Ppart.pts_last⟩]
        simp
    refine (Metric.hausdorffEDist_triangle.trans (add_le_add Metric.hausdorffEDist_triangle le_rfl)
      |>.trans (add_le_add (add_le_add hR_bd (le_biSup_of_mem
        (fun z b ↦ Metric.hausdorffEDist (F (Ppart.pts i.succ) z b) (F (Ppart.pts i.castSucc) z b))
        hx ha)) hL_bd)).trans_eq (by ac_rfl)
  have hsum_eL : (∑ i : Fin Ppart.n, eL i) ≤ JL := by
    rw [Finset.sum_eq_single_of_mem ⟨0, hPn⟩ (Finset.mem_univ _) fun j _ hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj]; simp
  have hsum_eR : (∑ i : Fin Ppart.n, eR i) ≤ JR := by
    rw [Finset.sum_eq_single_of_mem ⟨Ppart.n - 1, Nat.sub_lt hPn zero_lt_one⟩ (Finset.mem_univ _)
      fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj]
    dsimp only [eR]; split_ifs <;> simp
  exact hsum_le.trans (add_le_add (add_le_add ((partVarSum_mono Subset.rfl hδs.le Ppart).trans
    (partVarSum_le_cumVarEpsDelta Ppart (hmesh.trans ((min_le_left _ _).trans (min_le_left _ _)))))
    hsum_eL) hsum_eR)

/-- Endpoint modification preserves bounded variation along `xBar` uniformly over `A`. -/
theorem hasBoundedVariationAlong_endpointModifiedMF {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T) (hδBar : 0 < δBar)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    HasBoundedVariationAlong (endpointModifiedMF F xBar S T δBar) xBar A S T :=
  (hasBoundedVariationAlong_iff _ _ _ _ _).mpr <|
    (cumVar_le_cumVarDelta _ xBar A S (half_pos hδBar) T).trans_lt
      (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST (half_lt_self hδBar) hfin hcont hγ_lim)

end EndpointModifiedBasic

/-! ### 2. Order-limit, single-partition, and closed-ball supremum continuity helpers -/

section OrderAndBallHelpers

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

private lemma splitRight_penult_eq_single {a b : ℝ} (Ppart : IntervalPartition a b)
    (hn : 0 < Ppart.n) :
    Ppart.splitRight (IntervalPartition.mem_toFinset.mpr
      ⟨(⟨Ppart.n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin Ppart.n).castSucc, rfl⟩) =
      IntervalPartition.single (lt_of_lt_of_eq
        (Ppart.step_lt ⟨Ppart.n - 1, Nat.sub_lt hn zero_lt_one⟩)
        ((congrArg Ppart.pts (Fin.ext (by simp; omega) :
          (⟨Ppart.n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin Ppart.n).succ =
            Fin.last Ppart.n)).trans Ppart.pts_last)) := by
  refine eq_single_of_mem_toFinset _ _ fun z hz ↦ ?_
  rw [IntervalPartition.toFinset_splitRight, Finset.mem_filter,
    IntervalPartition.mem_toFinset] at hz
  obtain ⟨⟨j, rfl⟩, hj⟩ := hz
  have hj_ge : Ppart.n - 1 ≤ j.1 := by simpa [Fin.le_def] using Ppart.strictMono.le_iff_le.mp hj
  have hj_lt := j.isLt
  rcases (show j.1 = Ppart.n - 1 ∨ j.1 = Ppart.n by omega) with h | h
  · exact Or.inl (congrArg Ppart.pts (Fin.ext h))
  · exact Or.inr ((congrArg Ppart.pts (Fin.ext h)).trans Ppart.pts_last)

private lemma exists_gamma_bound {γ : ℝ → ℝ} (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0))
    {M : ℝ} (hM : 0 < M) : ∃ η > 0, ∀ r : ℝ, 0 < r → r < η → γ r ≤ M := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hγ_lim M hM
  refine ⟨η, hη_pos, fun r hr_pos hr_lt ↦ ?_⟩
  have hlt := hη hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
  rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le

private lemma exists_near_opt_part {E P V : Type*} [PseudoMetricSpace E] [PseudoEMetricSpace V]
    (F : ℝ → E → P → Set V) (xBar : ℝ → E) (A : Set P) (δ ε a b : ℝ) (hab : a < b) (hε : 0 < ε)
    (hfin : cumVarEpsDelta F xBar A a δ ε b < ⊤) {c : ℝ} (hc : 0 < c) :
    ∃ Ppart : IntervalPartition a b, Ppart.mesh ≤ ε ∧
      cumVarEpsDelta F xBar A a δ ε b ≤ partVarSum F xBar A δ Ppart + ENNReal.ofReal c := by
  by_cases h0 : cumVarEpsDelta F xBar A a δ ε b = 0
  · obtain ⟨P₀, hP₀⟩ := IntervalPartition.exists_mesh_le hab.le hε
    exact ⟨P₀, hP₀, by simp [h0]⟩
  · have hlt := ENNReal.sub_lt_self hfin.ne h0 (ENNReal.ofReal_pos.mpr hc).ne'
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hab] at hlt
    obtain ⟨P₀, hlt'⟩ := lt_iSup_iff.mp hlt; obtain ⟨hP₀, hlt''⟩ := lt_iSup_iff.mp hlt'
    rw [← cumVarEpsDelta_eq_iSup_of_lt _ _ _ hab] at hlt''
    exact ⟨P₀, hP₀, tsub_le_iff_right.mp hlt''.le⟩

private lemma ofReal_div_two_add {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) = ENNReal.ofReal θ := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma ofReal_quarter_add_quarter {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ / 4) + ENNReal.ofReal (θ / 4) = ENNReal.ofReal (θ / 2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

private lemma hausdorffEDist_tri4 {V : Type*} [PseudoEMetricSpace V] (U₁ U₂ U₃ U₄ U₅ : Set V) :
    Metric.hausdorffEDist U₁ U₅ ≤ Metric.hausdorffEDist U₁ U₂ + Metric.hausdorffEDist U₂ U₃ +
      Metric.hausdorffEDist U₃ U₄ + Metric.hausdorffEDist U₄ U₅ :=
  Metric.hausdorffEDist_triangle.trans (add_le_add
    (Metric.hausdorffEDist_triangle.trans (add_le_add Metric.hausdorffEDist_triangle le_rfl))
    le_rfl)

private lemma tendsto_iInf_Ioo_of_monotoneOn {f : ℝ → ℝ≥0∞} {S T : ℝ} (hST : S < T)
    (hf : MonotoneOn f (Ici S)) :
    Tendsto f (𝓝[>] S) (𝓝 (⨅ s ∈ Ioo S T, f s)) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hST] with s hs; exact ha.trans_le (iInf₂_le s hs)
  · simp only [iInf_lt_iff, mem_Ioo, exists_prop] at hb
    obtain ⟨s₀, hs₀, hfs₀⟩ := hb
    filter_upwards [Ioo_mem_nhdsGT hs₀.1] with s hs
    exact (hf hs.1.le hs₀.1.le hs.2.le).trans_lt hfs₀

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

end OrderAndBallHelpers

/-! ### 3. Appendix Step 1: frozen-ball mesh invariance and strict-radius right-endpoint bound -/

section AppendixStepOne

private lemma trajectoryTube_const {E : Type*} [PseudoMetricSpace E] (x₀ : E) {u v : ℝ}
    (huv : u ≤ v) (r : ℝ) : trajectoryTube (fun _ ↦ x₀) u v r = Metric.closedBall x₀ r := by
  ext x; simp only [mem_trajectoryTube]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨u, left_mem_Icc.mpr huv, hx⟩⟩

private lemma exists_straddling_split {a b c : ℝ} (Ppart : IntervalPartition a b)
    (hc : c ∈ Icc a b) (hnot : c ∉ Ppart.toFinset) :
    ∃ (k : Fin Ppart.n) (hk1 : Ppart.pts k.castSucc < c) (hk2 : c < Ppart.pts k.succ)
      (T₁ : IntervalPartition a (Ppart.pts k.castSucc))
      (T₂ : IntervalPartition (Ppart.pts k.succ) b),
      T₁.mesh ≤ Ppart.mesh ∧ T₂.mesh ≤ Ppart.mesh ∧
      (T₁.concat (IntervalPartition.single (Ppart.step_lt k))).concat T₂ = Ppart ∧
      ((T₁.concat (IntervalPartition.single hk1)).concat
        (IntervalPartition.single hk2)).concat T₂ = Ppart.insertPoint hc := by
  have hac : a < c := lt_of_le_of_ne hc.1 fun h ↦ hnot (h ▸ Ppart.left_mem_toFinset)
  have hcb : c < b := lt_of_le_of_ne hc.2 fun h ↦ hnot (h.symm ▸ Ppart.right_mem_toFinset)
  let idxSet := Finset.univ.filter fun m : Fin (Ppart.n + 1) ↦ Ppart.pts m < c
  have hidx_ne : idxSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
    lt_of_eq_of_lt Ppart.pts_zero hac⟩⟩
  let k₀ := idxSet.max' hidx_ne
  have hk₀_lt : Ppart.pts k₀ < c := (Finset.mem_filter.mp (idxSet.max'_mem hidx_ne)).2
  have hk₀_last : k₀ < Fin.last Ppart.n := by
    rw [← Ppart.strictMono.lt_iff_lt]; exact lt_of_lt_of_eq (hk₀_lt.trans hcb) Ppart.pts_last.symm
  let k : Fin Ppart.n := ⟨k₀.1, by simpa [Fin.lt_def] using hk₀_last⟩
  have hk2 : c < Ppart.pts k.succ := lt_of_le_of_ne
    (not_lt.mp fun hlt ↦ not_lt_of_ge (idxSet.le_max' k.succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k.succ, hlt⟩)) (Fin.castSucc_lt_succ (i := k)))
    fun h ↦ hnot (IntervalPartition.mem_toFinset.mpr ⟨k.succ, h.symm⟩)
  have hm1 := IntervalPartition.mem_toFinset.mpr ⟨k.castSucc, rfl⟩
  have hm2 := IntervalPartition.mem_toFinset.mpr ⟨k.succ, rfl⟩
  refine ⟨k, hk₀_lt, hk2, Ppart.splitLeft hm1, Ppart.splitRight hm2,
    Ppart.mesh_splitLeft_le hm1, Ppart.mesh_splitRight_le hm2, ?_, ?_⟩ <;>
    apply IntervalPartition.eq_of_toFinset_eq <;> ext z
  · simp only [IntervalPartition.toFinset_concat, IntervalPartition.toFinset_splitLeft,
      IntervalPartition.toFinset_splitRight, Finset.mem_union, Finset.mem_filter,
      mem_single_toFinset]
    exact ⟨fun h ↦ by rcases h with ((⟨hz, _⟩ | rfl | rfl) | ⟨hz, _⟩) <;> assumption,
      fun hz ↦ (le_or_gt z (Ppart.pts k.castSucc)).elim (fun hle ↦ Or.inl (Or.inl ⟨hz, hle⟩))
        fun hgt ↦ Or.inr ⟨hz, not_lt.mp fun hlt2 ↦ Ppart.notMem_Ioo_of_adjacent k hz ⟨hgt, hlt2⟩⟩⟩
  · simp only [IntervalPartition.toFinset_concat, IntervalPartition.toFinset_splitLeft,
      IntervalPartition.toFinset_splitRight, IntervalPartition.toFinset_insertPoint,
      Finset.mem_union, Finset.mem_filter, Finset.mem_insert, mem_single_toFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (((⟨hz, _⟩ | rfl | rfl) | rfl | rfl) | ⟨hz, _⟩) <;>
        first | exact Or.inl rfl | exact Or.inr hz | exact Or.inr hm1 | exact Or.inr hm2
    · rcases h with rfl | hz
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
      · exact (le_or_gt z (Ppart.pts k.castSucc)).elim
          (fun hle ↦ Or.inl (Or.inl (Or.inl ⟨hz, hle⟩)))
          fun hgt ↦ Or.inr ⟨hz, not_lt.mp fun hlt2 ↦ Ppart.notMem_Ioo_of_adjacent k hz ⟨hgt, hlt2⟩⟩

private lemma partVarSum_const_insertPoint_le {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (x₀ : E) (A : Set P) (r : ℝ)
    {a b c : ℝ} (Ppart : IntervalPartition a b) (hc : c ∈ Icc a b) :
    partVarSum F (fun _ ↦ x₀) A r Ppart ≤ partVarSum F (fun _ ↦ x₀) A r (Ppart.insertPoint hc) := by
  by_cases hmem : c ∈ Ppart.toFinset
  · rw [show Ppart.insertPoint hc = Ppart from IntervalPartition.eq_of_toFinset_eq
      (by simp [Finset.insert_eq_of_mem hmem])]
  · obtain ⟨k, hk1, hk2, T₁, T₂, _, _, hP_eq, hins_eq⟩ := exists_straddling_split Ppart hc hmem
    conv_rhs => rw [← hins_eq]
    conv_lhs => rw [← hP_eq]
    simp only [partVarSum_concat, partVarSum_single, trajectoryTube_const x₀ (Ppart.step_lt k).le,
      trajectoryTube_const x₀ hk1.le, trajectoryTube_const x₀ hk2.le]
    conv_rhs => rw [add_assoc (partVarSum F (fun _ ↦ x₀) A r T₁)]
    refine add_le_add (add_le_add le_rfl (iSup₂_le fun x hx ↦ iSup₂_le fun u hu ↦ ?_)) le_rfl
    exact (Metric.hausdorffEDist_triangle (t := F c x u)).trans ((add_comm _ _).trans_le
      (add_le_add (le_biSup_of_mem (fun z w ↦ Metric.hausdorffEDist (F c z w)
        (F (Ppart.pts k.castSucc) z w)) hx hu)
        (le_biSup_of_mem (fun z w ↦ Metric.hausdorffEDist (F (Ppart.pts k.succ) z w)
          (F c z w)) hx hu)))

private lemma partVarSum_const_mono_toFinset {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (x₀ : E) (A : Set P) (r : ℝ)
    {a b : ℝ} {P₁ P₂ : IntervalPartition a b} (hsub : P₁.toFinset ⊆ P₂.toFinset) :
    partVarSum F (fun _ ↦ x₀) A r P₁ ≤ partVarSum F (fun _ ↦ x₀) A r P₂ := by
  classical
  have hsub_of : ∀ (E : Finset ℝ), (∀ x ∈ E, x ∈ Icc a b) →
      ((E ∪ P₁.toFinset : Finset ℝ) : Set ℝ) ⊆ Icc a b := fun E hE z hz ↦
    (Finset.mem_union.mp (Finset.mem_coe.mp hz)).elim (hE z) fun h ↦
      P₁.coe_toFinset_subset (Finset.mem_coe.mpr h)
  have hind : ∀ (D : Finset ℝ) (hD : ∀ x ∈ D, x ∈ Icc a b),
      partVarSum F (fun _ ↦ x₀) A r P₁ ≤
        partVarSum F (fun _ ↦ x₀) A r (IntervalPartition.ofFinset (D ∪ P₁.toFinset)
          (hsub_of D hD) (Finset.mem_union_right _ P₁.left_mem_toFinset)
          (Finset.mem_union_right _ P₁.right_mem_toFinset)) := by
    intro D; induction D using Finset.induction_on with
    | empty =>
      intro _; convert le_rfl using 2; exact IntervalPartition.eq_of_toFinset_eq (by simp)
    | insert c D _ ih =>
      intro hD
      have hc : c ∈ Icc a b := hD c (Finset.mem_insert_self c D)
      have hD' : ∀ x ∈ D, x ∈ Icc a b := fun z hz ↦ hD z (Finset.mem_insert_of_mem hz)
      let PD := IntervalPartition.ofFinset (D ∪ P₁.toFinset) (hsub_of D hD')
        (Finset.mem_union_right _ P₁.left_mem_toFinset)
        (Finset.mem_union_right _ P₁.right_mem_toFinset)
      have heq : IntervalPartition.ofFinset (insert c D ∪ P₁.toFinset) (hsub_of (insert c D) hD)
          (Finset.mem_union_right _ P₁.left_mem_toFinset)
          (Finset.mem_union_right _ P₁.right_mem_toFinset) = PD.insertPoint hc := by
        apply IntervalPartition.eq_of_toFinset_eq
        rw [IntervalPartition.toFinset_insertPoint, IntervalPartition.toFinset_ofFinset,
          Finset.insert_union]
        dsimp only [PD]; rw [IntervalPartition.toFinset_ofFinset]
      rw [heq]; exact (ih hD').trans (partVarSum_const_insertPoint_le F x₀ A r PD hc)
  have hP₂_eq : IntervalPartition.ofFinset ((P₂.toFinset \ P₁.toFinset) ∪ P₁.toFinset)
      (hsub_of (P₂.toFinset \ P₁.toFinset) fun z hz ↦
        P₂.coe_toFinset_subset (Finset.mem_sdiff.mp hz).1)
      (Finset.mem_union_right _ P₁.left_mem_toFinset)
      (Finset.mem_union_right _ P₁.right_mem_toFinset) = P₂ :=
    IntervalPartition.eq_of_toFinset_eq (by simp [Finset.sdiff_union_of_subset hsub])
  rw [← hP₂_eq]; exact hind (P₂.toFinset \ P₁.toFinset) fun z hz ↦
    P₂.coe_toFinset_subset (Finset.mem_sdiff.mp hz).1

private lemma cumVarEpsDelta_const_eq_iSup {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (x₀ : E) (A : Set P) (r : ℝ)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    cumVarEpsDelta F (fun _ ↦ x₀) A a r ε b =
      ⨆ Ppart : IntervalPartition a b, partVarSum F (fun _ ↦ x₀) A r Ppart := by
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hab]
  refine le_antisymm (iSup₂_le fun Ppart _ ↦ le_iSup _ Ppart) (iSup_le fun Ppart ↦ ?_)
  obtain ⟨U, hU⟩ := IntervalPartition.exists_mesh_le hab.le hε
  exact (partVarSum_const_mono_toFinset F x₀ A r (P₂ := Ppart.commonRefinement U)
    (by simp)).trans (le_iSup₂_of_le (Ppart.commonRefinement U)
      ((Ppart.mesh_commonRefinement_le_right U).trans hU) le_rfl)

private lemma cumVarDelta_const_eq_eps {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (x₀ : E) (A : Set P) (r a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    cumVarDelta F (fun _ ↦ x₀) A a r b = cumVarEpsDelta F (fun _ ↦ x₀) A a r ε b := by
  by_cases hab : b ≤ a
  · simp [hab]
  · rw [cumVarDelta_def]
    refine le_antisymm (iInf₂_le ε hε) (le_iInf₂ fun ε' hε' ↦ le_of_eq ?_)
    rw [cumVarEpsDelta_const_eq_iSup F x₀ A r (not_le.mp hab) hε,
      cumVarEpsDelta_const_eq_iSup F x₀ A r (not_le.mp hab) hε']

/-- Strict-radius right-endpoint cumulative variation bound. -/
theorem cumVarDelta_le_iSup_add_jumpRight_of_lt {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ' δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hST : S < T) (hδ'δ : δ' < δ) (hδBar : δ < δBar)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta F xBar A S δ' T ≤
      (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') +
        ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a) := by
  refine ENNReal.le_of_forall_pos_le_add fun θ hθ_pos _ ↦ ?_
  have hθ : 0 < (θ : ℝ) := NNReal.coe_pos.mpr hθ_pos
  let δ'' : ℝ := (δ' + δ) / 2
  have hδ''_lt : δ'' < δ := by dsimp [δ'']; linarith
  obtain ⟨η, hη_pos, hγ_le⟩ := exists_gamma_bound hγ_lim (by positivity : 0 < (θ : ℝ) / 4)
  obtain ⟨rT, hrT_pos, hrT⟩ := Metric.continuousWithinAt_iff.mp (hxBar T ⟨hST.le, le_rfl⟩)
    (min ((δ'' - δ') / 2) (min (δ - δ'') (η / 4)))
    (lt_min (by dsimp [δ'']; linarith) (lt_min (by linarith) (by positivity)))
  let T₀ : ℝ := max ((S + T) / 2) (T - rT / 2)
  have hT₀_S : S < T₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT₀_T : T₀ < T := max_lt (by linarith) (by linarith)
  let T₁ : ℝ := (T₀ + T) / 2
  have hT₀_T₁ : T₀ < T₁ := by dsimp [T₁]; linarith
  have hT₁_T : T₁ < T := by dsimp [T₁]; linarith
  have hxBar_T₀ : ∀ s ∈ Icc T₀ T,
      dist (xBar s) (xBar T) < min ((δ'' - δ') / 2) (min (δ - δ'') (η / 4)) := fun s hs ↦
    hrT ⟨(hT₀_S.trans_le hs.1).le, hs.2⟩ (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [(le_max_right ((S + T) / 2) (T - rT / 2)).trans hs.1])
  have htube_inclA : ∀ u v : ℝ, T₀ ≤ u → u ≤ v → v ≤ T →
      trajectoryTube xBar u v δ' ⊆ Metric.closedBall (xBar T) δ'' := fun u v hu _ hv x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
    exact Metric.mem_closedBall.mpr ((dist_triangle x (xBar s) (xBar T)).trans (by
      dsimp [δ'']; linarith [Metric.mem_closedBall.mp hxs,
        (hxBar_T₀ s ⟨hu.trans hs.1, hs.2.trans hv⟩).le.trans (min_le_left _ _)]))
  have hball_inclB : ∀ u ∈ Icc T₀ T,
      Metric.closedBall (xBar T) δ'' ⊆ Metric.closedBall (xBar u) δ := fun u hu x hx ↦ by
    have huT := ((hxBar_T₀ u hu).le.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [dist_comm (xBar u) (xBar T)] at huT
    exact Metric.mem_closedBall.mpr
      ((dist_triangle x (xBar T) (xBar u)).trans (by linarith [Metric.mem_closedBall.mp hx]))
  have hG_le_δ : ∀ τ ∈ Icc T₁ T,
      cumVarDelta F (fun _ ↦ xBar T) A T₁ δ'' τ ≤ cumVarDelta F xBar A T₁ δ τ := fun τ hτ ↦ by
    conv_rhs => rw [cumVarDelta_def]
    refine le_iInf₂ fun ε hε ↦ (cumVarDelta_const_eq_eps F (xBar T) A δ'' T₁ τ hε).le.trans ?_
    by_cases hle : τ ≤ T₁
    · simp [hle]
    · rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (not_le.mp hle),
        cumVarEpsDelta_eq_iSup_of_lt _ _ _ (not_le.mp hle)]
      refine iSup₂_le fun Ppart hPpart ↦ le_iSup₂_of_le Ppart hPpart ?_
      rw [partVarSum_def, partVarSum_def]
      refine Finset.sum_le_sum fun i _ ↦ iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
      rw [trajectoryTube_const (xBar T) (Ppart.step_lt i).le] at hx
      exact le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F (Ppart.pts i.succ) z b)
        (F (Ppart.pts i.castSucc) z b)) (closedBall_subset_trajectoryTube
          (left_mem_Icc.mpr (Ppart.step_lt i).le) δ (hball_inclB (Ppart.pts i.castSucc)
            ⟨hT₀_T₁.le.trans (Ppart.pts_mem_Icc i.castSucc).1,
              (Ppart.pts_mem_Icc i.castSucc).2.trans hτ.2⟩ hx)) ha
  have hfirst : cumVarDelta F xBar A S δ' T ≤
      cumVarDelta F xBar A S δ' T₁ + cumVarDelta F (fun _ ↦ xBar T) A T₁ δ'' T +
        ENNReal.ofReal ((θ : ℝ) / 2) := by
    refine le_of_tendsto_of_tendsto (tendsto_cumVarEpsDelta F xBar A S δ' T)
      (((tendsto_cumVarEpsDelta F xBar A S δ' T₁).add tendsto_const_nhds).add tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hT₀_T₁)] with ε hε
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ hST]
    refine iSup₂_le fun Ppart hmesh ↦ ?_
    have hpartA : ∀ {u : ℝ} (Q : IntervalPartition u T) (hu : T₀ ≤ u),
        partVarSum F xBar A δ' Q ≤ partVarSum F (fun _ ↦ xBar T) A δ'' Q := fun Q hu ↦ by
      rw [partVarSum_def, partVarSum_def]
      exact Finset.sum_le_sum fun i _ ↦ iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦
        le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F (Q.pts i.succ) z b)
          (F (Q.pts i.castSucc) z b)) ((trajectoryTube_const (xBar T) (Q.step_lt i).le δ'').symm ▸
            htube_inclA _ _ (hu.trans (Q.pts_mem_Icc i.castSucc).1)
              (Q.step_lt i).le (Q.pts_mem_Icc i.succ).2 hx) ha
    by_cases hmem : T₁ ∈ Ppart.toFinset
    · rw [partVarSum_split F xBar A δ' Ppart hmem]
      refine (add_le_add (partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ')
        (Ppart.splitLeft hmem) ((Ppart.mesh_splitLeft_le hmem).trans hmesh))
        ((hpartA (Ppart.splitRight hmem) hT₀_T₁.le).trans ?_)).trans le_self_add
      rw [cumVarDelta_const_eq_eps F (xBar T) A δ'' T₁ T hε.1]
      exact partVarSum_le_cumVarEpsDelta (F := F) (xBar := fun _ ↦ xBar T) (A := A) (δ := δ'')
        (Ppart.splitRight hmem) ((Ppart.mesh_splitRight_le hmem).trans hmesh)
    · obtain ⟨k, hk1, hk2, PL, PR, hPL, hPR, hP_eq, _⟩ :=
        exists_straddling_split Ppart ⟨(hT₀_S.trans hT₀_T₁).le, hT₁_T.le⟩ hmem
      have htk_T₀ : T₀ ≤ Ppart.pts k.castSucc := by
        linarith [(Ppart.step_le_mesh k).trans (hmesh.trans hε.2.le)]
      have hmid_le : partVarSum F xBar A δ' (IntervalPartition.single (Ppart.step_lt k)) ≤
          partVarSum F xBar A δ' (IntervalPartition.single hk1) +
            partVarSum F (fun _ ↦ xBar T) A δ'' (IntervalPartition.single hk2) +
            ENNReal.ofReal ((θ : ℝ) / 2) := by
        rw [partVarSum_single, partVarSum_single, partVarSum_single, trajectoryTube_const _ hk2.le]
        refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
        have hx_δ'' := htube_inclA _ _ htk_T₀ (Ppart.step_lt k).le (Ppart.pts_mem_Icc k.succ).2 hx
        obtain ⟨s', hs'_Icc, hxs'⟩ := mem_trajectoryTube.mp hx
        let x₁ : E := if s' ≤ T₁ then x else x + (xBar T₁ - xBar s')
        have hx₁_tube : x₁ ∈ trajectoryTube xBar (Ppart.pts k.castSucc) T₁ δ' := by
          dsimp only [x₁]; split_ifs with hs'
          · exact mem_trajectoryTube.mpr ⟨s', ⟨hs'_Icc.1, hs'⟩, hxs'⟩
          · refine closedBall_subset_trajectoryTube (right_mem_Icc.mpr hk1.le) δ' ?_
            have hd : dist (x + (xBar T₁ - xBar s')) (xBar T₁) = dist x (xBar s') := by
              simp only [dist_eq_norm]; congr 1; abel
            simpa [Metric.mem_closedBall, hd] using hxs'
        have hx₁_δ'' := htube_inclA _ _ htk_T₀ hk1.le hT₁_T.le hx₁_tube
        have hxx₁_lt : dist x x₁ < η := by
          dsimp only [x₁]; split_ifs with hs'
          · simp [hη_pos]
          · have hd : dist x (x + (xBar T₁ - xBar s')) = dist (xBar T₁) (xBar s') := by
              simp only [dist_eq_norm]; rw [norm_sub_rev]; congr 1; abel
            have h1 := ((hxBar_T₀ T₁ ⟨hT₀_T₁.le, hT₁_T.le⟩).trans_le
              (min_le_right _ _)).trans_le (min_le_right _ _)
            have h2 := ((hxBar_T₀ s' ⟨htk_T₀.trans hs'_Icc.1,
              hs'_Icc.2.trans (Ppart.pts_mem_Icc k.succ).2⟩).trans_le
              (min_le_right _ _)).trans_le (min_le_right _ _)
            rw [hd]; linarith [dist_triangle (xBar T₁) (xBar T) (xBar s'),
              dist_comm (xBar T) (xBar s')]
        have hmod_u : ∀ u ∈ Icc T₀ T,
            Metric.hausdorffEDist (F u x a) (F u x₁ a) ≤ ENNReal.ofReal ((θ : ℝ) / 4) :=
          fun u hu ↦ hausdorffEDist_modulus_le
            (fun z hz z' hz' b hb b' hb' ↦ hcont u ⟨(hT₀_S.trans_le hu.1).le, hu.2⟩
              z hz z' hz' b hb b' hb')
            (Metric.closedBall_subset_closedBall hδBar.le (hball_inclB u hu hx_δ''))
            (Metric.closedBall_subset_closedBall hδBar.le (hball_inclB u hu hx₁_δ''))
            ha ha fun hne ↦ by
              rw [dist_self, add_zero] at hne ⊢
              exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) hxx₁_lt
        calc Metric.hausdorffEDist (F (Ppart.pts k.succ) x a) (F (Ppart.pts k.castSucc) x a)
            ≤ Metric.hausdorffEDist (F (Ppart.pts k.succ) x a) (F T₁ x a) +
                Metric.hausdorffEDist (F T₁ x a) (F T₁ x₁ a) +
                Metric.hausdorffEDist (F T₁ x₁ a) (F (Ppart.pts k.castSucc) x₁ a) +
                Metric.hausdorffEDist (F (Ppart.pts k.castSucc) x₁ a)
                  (F (Ppart.pts k.castSucc) x a) := hausdorffEDist_tri4 _ _ _ _ _
          _ ≤ (⨆ z ∈ Metric.closedBall (xBar T) δ'', ⨆ b ∈ A,
                Metric.hausdorffEDist (F (Ppart.pts k.succ) z b) (F T₁ z b)) +
              ENNReal.ofReal ((θ : ℝ) / 4) +
              (⨆ z ∈ trajectoryTube xBar (Ppart.pts k.castSucc) T₁ δ', ⨆ b ∈ A,
                Metric.hausdorffEDist (F T₁ z b) (F (Ppart.pts k.castSucc) z b)) +
              ENNReal.ofReal ((θ : ℝ) / 4) :=
            add_le_add (add_le_add (add_le_add
              (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F (Ppart.pts k.succ) z b)
                (F T₁ z b)) hx_δ'' ha) (hmod_u T₁ ⟨hT₀_T₁.le, hT₁_T.le⟩))
              (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F T₁ z b)
                (F (Ppart.pts k.castSucc) z b)) hx₁_tube ha))
              (Metric.hausdorffEDist_comm.trans_le
                (hmod_u _ ⟨htk_T₀, (Ppart.pts_mem_Icc k.castSucc).2⟩))
          _ = (⨆ z ∈ trajectoryTube xBar (Ppart.pts k.castSucc) T₁ δ', ⨆ b ∈ A,
                Metric.hausdorffEDist (F T₁ z b) (F (Ppart.pts k.castSucc) z b)) +
              (⨆ z ∈ Metric.closedBall (xBar T) δ'', ⨆ b ∈ A,
                Metric.hausdorffEDist (F (Ppart.pts k.succ) z b) (F T₁ z b)) +
              ENNReal.ofReal ((θ : ℝ) / 2) := by
            rw [← ofReal_quarter_add_quarter (by positivity)]; ac_rfl
      have hL_le := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A) (δ := δ')
        (PL.concat (IntervalPartition.single hk1))
        ((PL.mesh_concat_le _).trans (max_le (hPL.trans hmesh)
          (by rw [IntervalPartition.mesh_single]; linarith [(Ppart.step_le_mesh k).trans hmesh])))
      have hR_le : partVarSum F (fun _ ↦ xBar T) A δ''
            (IntervalPartition.single hk2) + partVarSum F xBar A δ' PR ≤
          cumVarDelta F (fun _ ↦ xBar T) A T₁ δ'' T := by
        refine (add_le_add le_rfl (hpartA PR (htk_T₀.trans (Ppart.step_lt k).le))).trans ?_
        rw [← partVarSum_concat, cumVarDelta_const_eq_eps F (xBar T) A δ'' T₁ T hε.1]
        exact partVarSum_le_cumVarEpsDelta _
          (((IntervalPartition.single hk2).mesh_concat_le PR).trans
          (max_le (by rw [IntervalPartition.mesh_single]
                      linarith [(Ppart.step_le_mesh k).trans hmesh]) (hPR.trans hmesh)))
      rw [partVarSum_concat] at hL_le
      conv_lhs => rw [← hP_eq, partVarSum_concat, partVarSum_concat]
      refine ((add_le_add (add_le_add le_rfl hmid_le) le_rfl).trans_eq (by ac_rfl)).trans
        (add_le_add (add_le_add hL_le hR_le) le_rfl)
  have hG_fin : cumVarDelta F (fun _ ↦ xBar T) A T₁ δ'' T < ⊤ :=
    (hG_le_δ T ⟨hT₁_T.le, le_rfl⟩).trans_lt
      ((le_add_self.trans (cumVarDelta_add_le F xBar A δ (hT₀_S.trans hT₀_T₁).le
        hT₁_T.le)).trans_lt (HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδBar.le
          ⟨hST.le, le_rfl⟩))
  obtain ⟨rL, hrL_pos, hrL⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_hausdorffEDist_setLimLeft hA hxBar hfin ⟨hST, le_rfl⟩ (hδ''_lt.trans hδBar)
      hcont hγ_lim).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < (θ : ℝ) / 4))))
  let ρ : ℝ := min (rL / 2) ((T - T₁) / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hrL_pos) (by linarith)
  have hG_eq := cumVarDelta_const_eq_eps F (xBar T) A δ'' T₁ T (half_pos hρ_pos)
  rw [hG_eq] at hG_fin
  obtain ⟨Ppart, hP_mesh, hP_near⟩ := exists_near_opt_part F (fun _ ↦ xBar T) A δ'' (ρ / 2)
    T₁ T hT₁_T (half_pos hρ_pos) hG_fin (by positivity : 0 < (θ : ℝ) / 4)
  have hPn2 : 2 ≤ Ppart.n := by
    by_contra hlt2
    have hP_pos := partition_n_pos hT₁_T Ppart
    have hP1 : Ppart.n = 1 := by omega
    have hp1 : Ppart.pts (⟨0, hP_pos⟩ : Fin Ppart.n).succ = T :=
      (congrArg Ppart.pts (Fin.ext (by simp [hP1]) : _ = Fin.last Ppart.n)).trans Ppart.pts_last
    have hp0 : Ppart.pts (⟨0, hP_pos⟩ : Fin Ppart.n).castSucc = T₁ := Ppart.pts_zero
    linarith [(Ppart.step_le_mesh ⟨0, hP_pos⟩).trans hP_mesh, min_le_right (rL / 2) ((T - T₁) / 2)]
  let idxLast : Fin Ppart.n := ⟨Ppart.n - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let τ : ℝ := Ppart.pts idxLast.castSucc
  have hT₁_τ : T₁ < τ := lt_of_eq_of_lt Ppart.pts_zero.symm
    (Ppart.strictMono (by simp [idxLast, Fin.lt_def]; omega))
  have hsucc_last : idxLast.succ = Fin.last Ppart.n := Fin.ext (by simp [idxLast]; omega)
  have hτ_T : τ < T := lt_of_lt_of_eq (Ppart.step_lt idxLast)
    ((congrArg Ppart.pts hsucc_last).trans Ppart.pts_last)
  have hτ_mem := IntervalPartition.mem_toFinset.mpr ⟨idxLast.castSucc, rfl⟩
  have hsplit_sum : partVarSum F (fun _ ↦ xBar T) A δ'' Ppart ≤
      cumVarDelta F xBar A T₁ δ τ + ⨆ x ∈ Metric.closedBall (xBar T) δ'', ⨆ a ∈ A,
        Metric.hausdorffEDist (F T x a) (F τ x a) := by
    rw [partVarSum_split F (fun _ ↦ xBar T) A δ'' Ppart hτ_mem,
      splitRight_penult_eq_single Ppart (by omega), partVarSum_single,
      trajectoryTube_const (xBar T) hτ_T.le]
    refine add_le_add (le_trans ?_ (hG_le_δ τ ⟨hT₁_τ.le, hτ_T.le⟩)) le_rfl
    rw [cumVarDelta_const_eq_eps F (xBar T) A δ'' T₁ τ (half_pos hρ_pos)]
    exact partVarSum_le_cumVarEpsDelta (Ppart.splitLeft hτ_mem)
      ((Ppart.mesh_splitLeft_le hτ_mem).trans hP_mesh)
  have hτ_lim_bd : (⨆ x ∈ Metric.closedBall (xBar T) δ'', ⨆ a ∈ A,
      Metric.hausdorffEDist (setLimLeft F S T x a) (F τ x a)) ≤ ENNReal.ofReal ((θ : ℝ) / 4) :=
    hrL ⟨by
      have hs := (Ppart.step_le_mesh idxLast).trans hP_mesh
      have hpN : Ppart.pts idxLast.succ = T := (congrArg Ppart.pts hsucc_last).trans Ppart.pts_last
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_T)]
      dsimp [τ] at *; linarith [min_le_left (rL / 2) ((T - T₁) / 2)], hτ_T⟩
  have hsup_bd : (⨆ x ∈ Metric.closedBall (xBar T) δ'', ⨆ a ∈ A,
      Metric.hausdorffEDist (F T x a) (F τ x a)) ≤
        (⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
          Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)) +
          ENNReal.ofReal ((θ : ℝ) / 4) :=
    iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ Metric.hausdorffEDist_triangle.trans (add_le_add
      (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (F T z b) (setLimLeft F S T z b))
        (Metric.closedBall_subset_closedBall hδ''_lt.le hx) ha)
      ((le_biSup_of_mem
        (fun z b ↦ Metric.hausdorffEDist (setLimLeft F S T z b) (F τ z b)) hx ha).trans
        hτ_lim_bd))
  have hη_τ : cumVarDelta F xBar A S δ' T₁ + cumVarDelta F xBar A T₁ δ τ ≤
      ⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T' :=
    (add_le_add (cumVarDelta_mono_params F xBar Subset.rfl hδ'δ.le S T₁) le_rfl).trans
      ((cumVarDelta_add_le F xBar A δ (hT₀_S.trans hT₀_T₁).le hT₁_τ.le).trans
        (le_iSup₂ (f := fun u (_ : u ∈ Ico S T) ↦ cumVarDelta F xBar A S δ u) τ
          ⟨((hT₀_S.trans hT₀_T₁).trans hT₁_τ).le, hτ_T⟩))
  let JR := ⨆ x ∈ Metric.closedBall (xBar T) δ, ⨆ a ∈ A,
    Metric.hausdorffEDist (F T x a) (setLimLeft F S T x a)
  calc cumVarDelta F xBar A S δ' T
      ≤ cumVarDelta F xBar A S δ' T₁ + (cumVarDelta F xBar A T₁ δ τ + (JR +
            ENNReal.ofReal ((θ : ℝ) / 4)) + ENNReal.ofReal ((θ : ℝ) / 4)) +
          ENNReal.ofReal ((θ : ℝ) / 2) :=
        hfirst.trans (add_le_add (add_le_add le_rfl ((hG_eq.symm ▸ hP_near).trans
          (add_le_add (hsplit_sum.trans (add_le_add le_rfl hsup_bd)) le_rfl))) le_rfl)
    _ = (cumVarDelta F xBar A S δ' T₁ + cumVarDelta F xBar A T₁ δ τ) + JR +
          (ENNReal.ofReal ((θ : ℝ) / 4) + ENNReal.ofReal ((θ : ℝ) / 4) +
            ENNReal.ofReal ((θ : ℝ) / 2)) := by ac_rfl
    _ ≤ (⨆ T' ∈ Ico S T, cumVarDelta F xBar A S δ T') + JR + (θ : ℝ≥0∞) := by
        rw [ofReal_quarter_add_quarter (by positivity), ofReal_div_two_add (by positivity),
          ENNReal.ofReal_coe_nnreal]
        exact add_le_add (add_le_add hη_τ le_rfl) le_rfl

end AppendixStepOne

/-! ### 4. Appendix Step 3: right-continuity at `S` -/

section AppendixStepThree

private lemma mem_closedBall_of_tube {E : Type*} [NormedAddCommGroup E] {xBar : ℝ → E}
    {x : E} {u v t₀ δ δ₁ r : ℝ} (hx : x ∈ trajectoryTube xBar u v δ)
    (hr : ∀ s ∈ Icc u v, dist (xBar s) (xBar t₀) ≤ r) (hδ : δ + r ≤ δ₁) :
    x ∈ Metric.closedBall (xBar t₀) δ₁ := by
  obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
  exact Metric.mem_closedBall.mpr ((dist_triangle x (xBar s) (xBar t₀)).trans
    (by linarith [Metric.mem_closedBall.mp hxs, hr s hs]))

/-- For `δ ∈ Ioo 0 δBar`, `cumVarDelta (endpointModifiedMF ...)` is right-continuous at `S`. -/
theorem tendsto_cumVarDelta_endpointModifiedMF_nhdsGT_left {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ) (𝓝[>] S) (𝓝 0) := by
  let Ft := endpointModifiedMF F xBar S T δBar
  let L := ⨅ s ∈ Ioo S T, cumVarDelta Ft xBar A S δ s
  have hlim : Tendsto (cumVarDelta Ft xBar A S δ) (𝓝[>] S) (𝓝 L) :=
    tendsto_iInf_Ioo_of_monotoneOn hST (cumVarDelta_monotoneOn Ft xBar A S δ)
  suffices hL0 : L = 0 by rwa [hL0] at hlim
  by_contra hL_ne
  have hL_pos : 0 < L := pos_iff_ne_zero.mpr hL_ne
  let mid : ℝ := (S + T) / 2
  have hS_mid : S < mid := by dsimp [mid]; linarith [hST]
  have hmid_T : mid < T := by dsimp [mid]; linarith [hST]
  have hL_fin : L < ⊤ :=
    (iInf₂_le mid ⟨hS_mid, hmid_T⟩).trans_lt
      ((cumVarDelta_monotoneOn Ft xBar A S δ hS_mid.le hST.le hmid_T.le).trans_lt
        (cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim))
  let α : ℝ := L.toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hL_pos.ne' hL_fin.ne
  have hα_ofReal : ENNReal.ofReal α = L := ENNReal.ofReal_toReal hL_fin.ne
  let δ₁ : ℝ := (δ + δBar) / 2
  have hδ₁_lt : δ₁ < δBar := by dsimp [δ₁]; linarith [hδ.2]
  obtain ⟨r₀, _, hr₀⟩ := Metric.continuousWithinAt_iff.mp
    (hxBar S ⟨le_rfl, hST.le⟩) ((δBar - δ) / 2) (by linarith [hδ.2])
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_hausdorffEDist_setLimRight hA hxBar hfin ⟨le_rfl, hST⟩ hδ₁_lt hcont hγ_lim).eventually
      (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < α / 4))))
  have hFt_fin := cumVarDelta_endpointModifiedMF_lt_top hA hxBar hST hδ.2 hfin hcont hγ_lim
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ : ∃ ε₀ > 0, cumVarEpsDelta Ft xBar A S δ ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hFt_fin
  let ε : ℝ := min ((T - S) / 2) (min ε₀ (min (r₀ / 2) (r₁ / 2)))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (lt_min hε₀_pos (lt_min (half_pos (by assumption)) (half_pos hr₁_pos)))
  have hSε_lt_T : S + ε < T :=
    by linarith [min_le_left ((T - S) / 2) (min ε₀ (min (r₀ / 2) (r₁ / 2)))]
  have hFt_ε_fin : cumVarEpsDelta Ft xBar A S δ ε (S + ε) < ⊤ :=
    (cumVarEpsDelta_monotoneOn Ft xBar A S δ ε (le_add_of_nonneg_right hε_pos.le)
      hST.le hSε_lt_T.le).trans_lt
      ((cumVarEpsDelta_mono_params Ft xBar Subset.rfl le_rfl
        ((min_le_right _ _).trans (min_le_left _ _)) S T).trans_lt hε₀_fin)
  obtain ⟨Ps, hPs_mesh, hPs_near⟩ := exists_near_opt_part Ft xBar A δ ε S (S + ε)
    (by linarith) hε_pos hFt_ε_fin (by positivity : 0 < α / 4)
  have hPs_pos := partition_n_pos (by linarith : S < S + ε) Ps
  let idx₀ : Fin Ps.n := ⟨0, hPs_pos⟩
  let s₁ : ℝ := Ps.pts idx₀.succ
  have hSs₁ : S < s₁ := lt_of_eq_of_lt Ps.pts_zero.symm (Ps.step_lt idx₀)
  have hs₁_le : s₁ ≤ S + ε := (Ps.pts_mem_Icc idx₀.succ).2
  have hs₁_mem := IntervalPartition.mem_toFinset.mpr ⟨idx₀.succ, rfl⟩
  let sum2 := partVarSum Ft xBar A δ (Ps.splitRight hs₁_mem)
  have hfirst_bd : (⨆ x ∈ trajectoryTube xBar S s₁ δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (Ft s₁ x a) (Ft S x a)) ≤ ENNReal.ofReal (α / 4) := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
    have hx_δ₁ : x ∈ Metric.closedBall (xBar S) δ₁ := mem_closedBall_of_tube hx (fun u hu ↦
      (hr₀ ⟨hu.1, hu.2.trans (hs₁_le.trans hSε_lt_T.le)⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2, hs₁_le, (min_le_right ((T - S) / 2) _).trans
          ((min_le_right ε₀ _).trans (min_le_left (r₀ / 2) (r₁ / 2)))])).le)
      (by dsimp [δ₁]; linarith)
    change Metric.hausdorffEDist (Ft s₁ x a) (Ft S x a) ≤ _; dsimp only [Ft]
    rw [endpointModifiedMF_of_Ioo F xBar δBar ⟨hSs₁, hs₁_le.trans_lt hSε_lt_T⟩,
      endpointModifiedMF_left_of_lt F xBar S T δBar
        ((Metric.mem_closedBall.mp hx_δ₁).trans_lt hδ₁_lt), Metric.hausdorffEDist_comm]
    refine (le_biSup_of_mem (fun z b ↦ Metric.hausdorffEDist (setLimRight F T S z b) (F s₁ z b))
      hx_δ₁ ha).trans (hr₁ ⟨?_, hSs₁⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hSs₁.le)]
    linarith [hs₁_le, (min_le_right ((T - S) / 2) _).trans
      ((min_le_right ε₀ _).trans (min_le_right (r₀ / 2) (r₁ / 2)))]
  have hup_ε : cumVarEpsDelta Ft xBar A S δ ε (S + ε) ≤ sum2 + ENNReal.ofReal (α / 2) := by
    rw [partVarSum_split Ft xBar A δ Ps hs₁_mem, splitLeft_first_eq_single Ps hPs_pos,
      partVarSum_single] at hPs_near
    calc cumVarEpsDelta Ft xBar A S δ ε (S + ε)
        ≤ (⨆ x ∈ trajectoryTube xBar S s₁ δ, ⨆ a ∈ A,
              Metric.hausdorffEDist (Ft s₁ x a) (Ft S x a)) + sum2 + ENNReal.ofReal (α / 4) :=
          hPs_near
      _ ≤ ENNReal.ofReal (α / 4) + sum2 + ENNReal.ofReal (α / 4) :=
          add_le_add (add_le_add hfirst_bd le_rfl) le_rfl
      _ = sum2 + ENNReal.ofReal (α / 2) := by
          rw [add_comm _ sum2, add_assoc, ofReal_quarter_add_quarter (by positivity)]
  have hs₁_low : ENNReal.ofReal α ≤ cumVarEpsDelta Ft xBar A S δ ε s₁ :=
    hα_ofReal.symm ▸ (iInf₂_le s₁ ⟨hSs₁, hs₁_le.trans_lt hSε_lt_T⟩).trans
      (cumVarDelta_le_cumVarEpsDelta Ft xBar A S δ hε_pos s₁)
  obtain ⟨Pt, hPt_mesh, hPt_near⟩ := exists_near_opt_part Ft xBar A δ ε S s₁
    hSs₁ hε_pos ((cumVarEpsDelta_monotoneOn Ft xBar A S δ ε hSs₁.le (hSs₁.le.trans hs₁_le)
      hs₁_le).trans_lt hFt_ε_fin) (by positivity : 0 < α / 4)
  let sum1 := partVarSum Ft xBar A δ Pt
  have hconcat_le : sum1 + sum2 ≤ cumVarEpsDelta Ft xBar A S δ ε (S + ε) := by
    rw [← partVarSum_concat]
    exact partVarSum_le_cumVarEpsDelta (Pt.concat (Ps.splitRight hs₁_mem))
      ((Pt.mesh_concat_le (Ps.splitRight hs₁_mem)).trans
        (max_le hPt_mesh ((Ps.mesh_splitRight_le hs₁_mem).trans hPs_mesh)))
  have h34_le : ENNReal.ofReal (3 * α / 4) ≤ sum1 := by
    refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (α / 4)) ENNReal.ofReal_ne_top).mp ?_
    calc ENNReal.ofReal (3 * α / 4) + ENNReal.ofReal (α / 4)
        = ENNReal.ofReal α := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      _ ≤ sum1 + ENNReal.ofReal (α / 4) := hs₁_low.trans hPt_near
  have hreal_contr : 3 * α / 4 ≤ α / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.add_le_add_iff_left ((le_add_self.trans hconcat_le).trans_lt hFt_ε_fin).ne).mp
      ((add_le_add le_rfl h34_le).trans ((add_comm sum2 sum1 ▸ hconcat_le).trans hup_ε)))
  linarith

/-- Real-valued right-continuity of `cumVarDelta (endpointModifiedMF ...)` at `S`. -/
theorem tendsto_toReal_cumVarDelta_endpointModifiedMF_nhdsGT_left {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδ : δ ∈ Ioo 0 δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ (cumVarDelta (endpointModifiedMF F xBar S T δBar) xBar A S δ s).toReal)
      (𝓝[>] S) (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_cumVarDelta_endpointModifiedMF_nhdsGT_left hA hxBar hST hδ hfin hcont hγ_lim)

/-- Right-continuity of `cumVar (endpointModifiedMF ...)` at `S`. -/
theorem tendsto_cumVar_endpointModifiedMF_nhdsGT_left {E P V : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S) (𝓝[>] S) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_cumVarDelta_endpointModifiedMF_nhdsGT_left hA hxBar hST
      ⟨half_pos hδBar, half_lt_self hδBar⟩ hfin hcont hγ_lim)
    (fun _ ↦ bot_le) (fun s ↦ cumVar_le_cumVarDelta _ xBar A S (half_pos hδBar) s)

/-- Real-valued right-continuity of `cumVar (endpointModifiedMF ...)` at `S`. -/
theorem tendsto_toReal_cumVar_endpointModifiedMF_nhdsGT_left {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T)) (hST : S < T)
    (hδBar : 0 < δBar) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ (cumVar (endpointModifiedMF F xBar S T δBar) xBar A S s).toReal)
      (𝓝[>] S) (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_cumVar_endpointModifiedMF_nhdsGT_left hA hxBar hST hδBar hfin hcont hγ_lim)

end AppendixStepThree

end

end

end Papers.arxiv_1411_0155
