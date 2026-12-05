module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_1411_0155.CumVar

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Continuity Properties and Perturbation Bounds for Bounded-Variation Multifunctions

Formalizes Section 3 of R. B. Vinter, *Multifunctions of Bounded Variation* (`arXiv:1411.0155`,
`CC0 1.0`):

1. One-sided Kuratowski / Hausdorff limit multifunctions
   `Papers.«arxiv-1411.0155».setLimRight` (`F(s̄⁺, x, a)`) and
   `Papers.«arxiv-1411.0155».setLimLeft` (`F(t̄⁻, x, a)`), together with closedness,
   boundedness, nonemptiness, and inherited `(C2)` modulus of continuity.
2. One-sided limit existence, uniform Hausdorff convergence over `closedBall (xBar sBar) δ × A`
   (under `[ProperSpace E]`), and at most countably many Hausdorff discontinuities on `(S, T)`.
3. Sharp repair of the parameter-monotonicity increment inequality for `0 < δ' < δBar` and
   `δ' ≤ δ ≤ δBar` using the uniform continuity modulus of `xBar` on `[S, T]`, together with a
   boundary counterexample at `δ' = δ = δBar` showing strict reversal.

## Main declarations

- Limit sets: `setLimRight`, `setLimLeft`, `*_def`, `mem_setLim*`, `isClosed_setLim*`,
  `setLim*_subset_closedBall`, `setLim*_nonempty`, `setLim*_subset_add_closedBall`.
- Continuity & limits: `mem_setLim*_iff_liminf`, `tendsto_hausdorffEDist_setLim*_pointwise`,
  `tendsto_hausdorffEDist_setLim*`, `tendsto_hausdorffDist_setLim*`,
  `exists_countable_continuous_hausdorffEDist`, `exists_countable_continuous_hausdorffDist`.
- Increment monotonicity & boundary example: `hasBoundedVariationAlong_mono_set`,
  `cumVarDelta_sub_le_of_subset`, `toReal_cumVarDelta_sub_le_of_subset`,
  `cumVar_sub_le_cumVarDelta_sub`, `toReal_cumVar_sub_le_cumVarDelta_sub`,
  `counterexampleMF`, `counterexampleModulus`, `counterexample_prop_simple_eq_deltaBar`.

## Source correspondence & formalization notes

- `main.tex` (Section 3, lines 446–667): hypotheses `(C1)`–`(C2)`
  (Eqs. (3.1), (3.2)), Proposition 3.1, and Proposition 3.2 / Eq. (3.4).
- Formalization notes: Eq. (3.4) in Proposition 3.2 is stated for `0 < δ' ≤ δ ≤ δ̄`,
  which fails at `δ' = δ = δ̄` (`counterexample_prop_simple_eq_deltaBar`); the sharp condition is
  `0 < δ' < δ̄` and `δ' ≤ δ ≤ δ̄`. Also Eqs. (3.5), (3.6) write
  `2 γ(c ε)` assuming `c`-Lipschitzness of `x̄` instead of uniform continuity on `[S, T]`.
-/

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

noncomputable section

public section

/-! ### 1. One-sided Kuratowski / Hausdorff limit sets -/

section LimitSets

/-- The right Kuratowski limit set `⋂_{r > 0} closure (⋃_{s ∈ (s̄, min (s̄ + r) T]} F(s, x, a))`.
-/
def setLimRight {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (T sBar : ℝ) (x : E) (a : P) : Set V :=
  ⋂ r > (0 : ℝ), closure (⋃ s ∈ Ioc sBar (min (sBar + r) T), F s x a)

/-- The left Kuratowski limit set `⋂_{r > 0} closure (⋃_{t ∈ [max S (t̄ - r), t̄)} F(t, x, a))`.
-/
def setLimLeft {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (S tBar : ℝ) (x : E) (a : P) : Set V :=
  ⋂ r > (0 : ℝ), closure (⋃ t ∈ Ico (max S (tBar - r)) tBar, F t x a)

theorem setLimRight_def {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (T sBar : ℝ) (x : E) (a : P) :
    setLimRight F T sBar x a =
      ⋂ r > (0 : ℝ), closure (⋃ s ∈ Ioc sBar (min (sBar + r) T), F s x a) := by
  rw [setLimRight]

theorem setLimLeft_def {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (S tBar : ℝ) (x : E) (a : P) :
    setLimLeft F S tBar x a =
      ⋂ r > (0 : ℝ), closure (⋃ t ∈ Ico (max S (tBar - r)) tBar, F t x a) := by
  rw [setLimLeft]

theorem mem_setLimRight {E P V : Type*} [TopologicalSpace V] {F : ℝ → E → P → Set V}
    {T sBar : ℝ} {x : E} {a : P} {v : V} :
    v ∈ setLimRight F T sBar x a ↔
      ∀ r > (0 : ℝ), v ∈ closure (⋃ s ∈ Ioc sBar (min (sBar + r) T), F s x a) := by
  simp [setLimRight]

theorem mem_setLimLeft {E P V : Type*} [TopologicalSpace V] {F : ℝ → E → P → Set V}
    {S tBar : ℝ} {x : E} {a : P} {v : V} :
    v ∈ setLimLeft F S tBar x a ↔
      ∀ r > (0 : ℝ), v ∈ closure (⋃ t ∈ Ico (max S (tBar - r)) tBar, F t x a) := by
  simp [setLimLeft]

theorem isClosed_setLimRight {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (T sBar : ℝ) (x : E) (a : P) : IsClosed (setLimRight F T sBar x a) := by
  rw [setLimRight_def]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

theorem isClosed_setLimLeft {E P V : Type*} [TopologicalSpace V] (F : ℝ → E → P → Set V)
    (S tBar : ℝ) (x : E) (a : P) : IsClosed (setLimLeft F S tBar x a) := by
  rw [setLimLeft_def]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

private lemma exists_pos_Ioc_closedBall_subset {E : Type*} [PseudoMetricSpace E]
    {xBar : ℝ → E} {S T sBar δ δBar : ℝ} (hxBar : ContinuousOn xBar (Icc S T))
    (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar) :
    ∃ r₀ > 0, ∀ s ∈ Ioc sBar (min (sBar + r₀) T),
      s ∈ Icc S T ∧ Metric.closedBall (xBar sBar) δ ⊆ Metric.closedBall (xBar s) δBar := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
    (hxBar sBar ⟨hsBar.1, hsBar.2.le⟩) (δBar - δ) (sub_pos.mpr hδ)
  refine ⟨r / 2, half_pos hr_pos, fun s hs ↦ ?_⟩
  have hs_Icc : s ∈ Icc S T := ⟨hsBar.1.trans hs.1.le, hs.2.trans (min_le_right _ _)⟩
  refine ⟨hs_Icc, fun x hx ↦ ?_⟩
  have hxbar := hr hs_Icc <| by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2.trans (min_le_left _ _)]
  rw [Metric.mem_closedBall] at hx ⊢
  linarith [dist_triangle x (xBar sBar) (xBar s), dist_comm (xBar s) (xBar sBar)]

private lemma exists_pos_Ico_closedBall_subset {E : Type*} [PseudoMetricSpace E]
    {xBar : ℝ → E} {S T tBar δ δBar : ℝ} (hxBar : ContinuousOn xBar (Icc S T))
    (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar) :
    ∃ r₀ > 0, ∀ t ∈ Ico (max S (tBar - r₀)) tBar,
      t ∈ Icc S T ∧ Metric.closedBall (xBar tBar) δ ⊆ Metric.closedBall (xBar t) δBar := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp
    (hxBar tBar ⟨htBar.1.le, htBar.2⟩) (δBar - δ) (sub_pos.mpr hδ)
  refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc S T := ⟨(le_max_left _ _).trans ht.1, ht.2.le.trans htBar.2⟩
  refine ⟨ht_Icc, fun x hx ↦ ?_⟩
  have hxbar := hr ht_Icc <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]; linarith [(le_max_right _ _).trans ht.1]
  rw [Metric.mem_closedBall] at hx ⊢
  linarith [dist_triangle x (xBar tBar) (xBar t), dist_comm (xBar t) (xBar tBar)]

private lemma ioc_monotone (sBar T : ℝ) : Monotone fun r ↦ Ioc sBar (min (sBar + r) T) :=
  fun _ _ h ↦ Ioc_subset_Ioc_right (min_le_min_right T (add_le_add_right h sBar))

private lemma ico_monotone (S tBar : ℝ) : Monotone fun r ↦ Ico (max S (tBar - r)) tBar :=
  fun _ _ h ↦ Ico_subset_Ico_left (max_le_max_left S (sub_le_sub_left h tBar))

private lemma div_nat_succ_le_of {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    ∃ n : ℕ, r₀ / ((n : ℝ) + 1) ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hr hr₀)
  have hlt := mul_lt_mul_of_pos_left hn hr₀
  rw [mul_one_div, mul_div_cancel₀ _ hr₀.ne'] at hlt; exact ⟨n, hlt.le⟩

private lemma iInter_closure_nonempty_of {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E}
    {A : Set P} {S T δBar c : ℝ} {x : E} {a : P} {J : ℝ → Set ℝ}
    (hJ_mono : Monotone J) (hJ_ne : ∀ r > 0, (J r ∩ Icc S T).Nonempty)
    (hr₀ : ∃ r₀ > 0, ∀ t ∈ J r₀, t ∈ Icc S T ∧ x ∈ Metric.closedBall (xBar t) δBar)
    (hclosed : ∀ t ∈ Icc S T, ∀ x : E, ∀ a ∈ A, IsClosed (F t x a) ∧ (F t x a).Nonempty)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c) (ha : a ∈ A) :
    (⋂ r > (0 : ℝ), closure (⋃ t ∈ J r, F t x a)).Nonempty := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hr₀
  let C : ℕ → Set V := fun n ↦ closure (⋃ t ∈ J (r₀ / (n + 1)), F t x a)
  have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
    obtain ⟨t₁, ht₁_J, ht₁_Icc⟩ := hJ_ne (r₀ / (n + 1)) (div_pos hr₀_pos (by positivity))
    obtain ⟨w, hw⟩ := (hclosed t₁ ht₁_Icc x a ha).2
    exact ⟨w, subset_closure (mem_biUnion ht₁_J hw)⟩
  have hC_sub₀ : C 0 ⊆ Metric.closedBall (0 : V) c :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr (iUnion₂_subset fun t ht ↦
      have ht' : t ∈ J r₀ := by simpa using ht
      hbdd t (hr₀_sub t ht').1 x (hr₀_sub t ht').2 a ha)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n ↦ closure_mono (biUnion_subset_biUnion_left (hJ_mono (by gcongr; linarith))))
    hC_ne ((isCompact_closedBall (0 : V) c).of_isClosed_subset isClosed_closure hC_sub₀)
    (fun _ ↦ isClosed_closure)
  refine ⟨v, mem_iInter₂.mpr fun r hr ↦ ?_⟩
  obtain ⟨n, hrn_le⟩ := div_nat_succ_le_of hr₀_pos hr
  exact closure_mono (biUnion_subset_biUnion_left (hJ_mono hrn_le)) (mem_iInter.mp hv n)

private lemma iInter_closure_subset_add_closedBall {E P V : Type*} [NormedAddCommGroup E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T δBar : ℝ} {γ : ℝ → ℝ} {x x' : E} {a a' : P}
    {J : ℝ → Set ℝ} (hJ_mono : Monotone J)
    (hr₀ : ∃ r₀ > 0, ∀ t ∈ J r₀,
      t ∈ Icc S T ∧ x ∈ Metric.closedBall (xBar t) δBar ∧ x' ∈ Metric.closedBall (xBar t) δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (ha : a ∈ A) (ha' : a' ∈ A) :
    (⋂ r > (0 : ℝ), closure (⋃ t ∈ J r, F t x a)) ⊆
      (⋂ r > (0 : ℝ), closure (⋃ t ∈ J r, F t x' a')) +
        Metric.closedBall (0 : V) (γ (dist x x' + dist a a')) := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hr₀
  intro v hv
  let R : ℝ := γ (dist x x' + dist a a')
  have happrox : ∀ n : ℕ, ∃ w z : V, w ∈ ⋃ t ∈ J (r₀ / (n + 1)), F t x' a' ∧
      z ∈ Metric.closedBall (0 : V) R ∧ dist v (w + z) < 1 / (n + 1) := fun n ↦ by
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp
      (mem_iInter₂.mp hv (r₀ / (n + 1)) (div_pos hr₀_pos (by positivity)))
      (1 / (n + 1)) (by positivity)
    obtain ⟨t, ht, hut⟩ := mem_iUnion₂.mp hu
    obtain ⟨ht_Icc, hx_b, hx'_b⟩ := hr₀_sub t (hJ_mono (div_le_self hr₀_pos.le (by linarith)) ht)
    obtain ⟨w, hw, z, hz, hwz⟩ := hcont t ht_Icc x hx_b x' hx'_b a ha a' ha' hut
    dsimp only at hwz
    exact ⟨w, z, mem_iUnion₂.mpr ⟨t, ht, hw⟩, hz, by rw [hwz]; exact hvu⟩
  choose w z hw hz hdist using happrox
  obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : V) R).tendsto_subseq hz
  have hw_lim : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 (v - z₀)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (half_pos hε)
    refine ⟨max K M, fun k hk ↦ ?_⟩
    have hK_le : (K : ℝ) ≤ φ k := by
      exact_mod_cast (le_max_left K M |>.trans hk).trans (hφ_mono.id_le k)
    have h1 : dist (w (φ k) + z (φ k)) v < ε / 2 := by
      rw [dist_comm]
      exact (hdist (φ k)).trans
        ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hK)
    have h2 : dist (z (φ k)) z₀ < ε / 2 := hM k (le_max_right K M |>.trans hk)
    have htri : dist (w (φ k)) (v - z₀) ≤ dist (w (φ k) + z (φ k)) v + dist (z (φ k)) z₀ := by
      simp only [dist_eq_norm]
      calc ‖w (φ k) - (v - z₀)‖ = ‖(w (φ k) + z (φ k) - v) + (z₀ - z (φ k))‖ := by congr 1; abel
        _ ≤ ‖w (φ k) + z (φ k) - v‖ + ‖z (φ k) - z₀‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_sub_rev z₀])
    exact htri.trans_lt (by linarith)
  have hw_mem : v - z₀ ∈ ⋂ r > (0 : ℝ), closure (⋃ t ∈ J r, F t x' a') := by
    refine mem_iInter₂.mpr fun r hr ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN_le⟩ := div_nat_succ_le_of hr₀_pos hr
    obtain ⟨k, hkε⟩ := Metric.tendsto_atTop.mp hw_lim ε hε
    have hle : (N : ℝ) ≤ φ (max k N) := by
      exact_mod_cast (le_max_right k N).trans (hφ_mono.id_le (max k N))
    have hrk : r₀ / ((φ (max k N) : ℝ) + 1) ≤ r := le_trans (by gcongr) hN_le
    exact ⟨w (φ (max k N)), biUnion_subset_biUnion_left (hJ_mono hrk) (hw (φ (max k N))),
      by rw [dist_comm]; exact hkε (max k N) (le_max_left k N)⟩
  exact ⟨v - z₀, hw_mem, z₀, hz₀_mem, sub_add_cancel v z₀⟩

/-- Every point of `setLimRight` stays within the uniform norm ball `closedBall 0 c`. -/
theorem setLimRight_subset_closedBall {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar c : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (ha : a ∈ A) :
    setLimRight F T sBar x a ⊆ Metric.closedBall (0 : V) c := fun _ hv ↦ by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ioc_closedBall_subset hxBar hsBar hδ
  exact Metric.isClosed_closedBall.closure_subset_iff.mpr
    (iUnion₂_subset fun s hs ↦ hbdd s (hr₀ s hs).1 x ((hr₀ s hs).2 hx) a ha)
    ((mem_setLimRight.mp hv) r₀ hr₀_pos)

/-- Every point of `setLimLeft` stays within the uniform norm ball `closedBall 0 c`. -/
theorem setLimLeft_subset_closedBall {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar c : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (ha : a ∈ A) :
    setLimLeft F S tBar x a ⊆ Metric.closedBall (0 : V) c := fun _ hv ↦ by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ico_closedBall_subset hxBar htBar hδ
  exact Metric.isClosed_closedBall.closure_subset_iff.mpr
    (iUnion₂_subset fun t ht ↦ hbdd t (hr₀ t ht).1 x ((hr₀ t ht).2 hx) a ha)
    ((mem_setLimLeft.mp hv) r₀ hr₀_pos)

/-- Nonemptiness of `setLimRight` under closedness, nonemptiness, uniform boundedness, and
properness of `V`. -/
theorem setLimRight_nonempty {E P V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar c : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hclosed : ∀ t ∈ Icc S T, ∀ x : E, ∀ a ∈ A, IsClosed (F t x a) ∧ (F t x a).Nonempty)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (ha : a ∈ A) :
    (setLimRight F T sBar x a).Nonempty := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ioc_closedBall_subset hxBar hsBar hδ
  rw [setLimRight_def]
  exact iInter_closure_nonempty_of (ioc_monotone sBar T)
    (fun r hr ↦ ⟨min (sBar + r) T, ⟨lt_min (lt_add_of_pos_right sBar hr) hsBar.2, le_rfl⟩,
      hsBar.1.trans (lt_min (lt_add_of_pos_right sBar hr) hsBar.2).le, min_le_right _ _⟩)
    ⟨r₀, hr₀_pos, fun s hs ↦ ⟨(hr₀ s hs).1, (hr₀ s hs).2 hx⟩⟩ hclosed hbdd ha

/-- Nonemptiness of `setLimLeft` under closedness, nonemptiness, uniform boundedness, and
properness of `V`. -/
theorem setLimLeft_nonempty {E P V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar c : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hclosed : ∀ t ∈ Icc S T, ∀ x : E, ∀ a ∈ A, IsClosed (F t x a) ∧ (F t x a).Nonempty)
    (hbdd : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A,
      F t x a ⊆ Metric.closedBall (0 : V) c)
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (ha : a ∈ A) :
    (setLimLeft F S tBar x a).Nonempty := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ico_closedBall_subset hxBar htBar hδ
  rw [setLimLeft_def]
  exact iInter_closure_nonempty_of (ico_monotone S tBar)
    (fun r hr ↦ ⟨max S (tBar - r), ⟨le_rfl, max_lt htBar.1 (sub_lt_self tBar hr)⟩,
      le_max_left _ _, (max_lt htBar.1 (sub_lt_self tBar hr)).le.trans htBar.2⟩)
    ⟨r₀, hr₀_pos, fun t ht ↦ ⟨(hr₀ t ht).1, (hr₀ t ht).2 hx⟩⟩ hclosed hbdd ha

/-- Right limit sets inherit the uniform continuity modulus `γ` on
`closedBall (xBar sBar) δ × A`. -/
theorem setLimRight_subset_add_closedBall {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar : ℝ} {γ : ℝ → ℝ} {x x' : E} {a a' : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (hx' : x' ∈ Metric.closedBall (xBar sBar) δ)
    (ha : a ∈ A) (ha' : a' ∈ A) :
    setLimRight F T sBar x a ⊆
      setLimRight F T sBar x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ioc_closedBall_subset hxBar hsBar hδ
  rw [setLimRight_def, setLimRight_def]
  exact iInter_closure_subset_add_closedBall (ioc_monotone sBar T)
    ⟨r₀, hr₀_pos, fun s hs ↦ ⟨(hr₀ s hs).1, (hr₀ s hs).2 hx, (hr₀ s hs).2 hx'⟩⟩ hcont ha ha'

/-- Left limit sets inherit the uniform continuity modulus `γ` on
`closedBall (xBar tBar) δ × A`. -/
theorem setLimLeft_subset_add_closedBall {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar : ℝ} {γ : ℝ → ℝ} {x x' : E} {a a' : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (hx' : x' ∈ Metric.closedBall (xBar tBar) δ)
    (ha : a ∈ A) (ha' : a' ∈ A) :
    setLimLeft F S tBar x a ⊆
      setLimLeft F S tBar x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ico_closedBall_subset hxBar htBar hδ
  rw [setLimLeft_def, setLimLeft_def]
  exact iInter_closure_subset_add_closedBall (ico_monotone S tBar)
    ⟨r₀, hr₀_pos, fun t ht ↦ ⟨(hr₀ t ht).1, (hr₀ t ht).2 hx, (hr₀ t ht).2 hx'⟩⟩ hcont ha ha'

end LimitSets

/-! ### 2. One-sided limits, uniform convergence, and countable discontinuities -/

section PropOne

private lemma hausdorffEDist_le_of_add_closedBall {V : Type*} [NormedAddCommGroup V]
    {S₁ S₂ : Set V} {R : ℝ}
    (h12 : S₁ ⊆ S₂ + Metric.closedBall (0 : V) R)
    (h21 : S₂ ⊆ S₁ + Metric.closedBall (0 : V) R) :
    Metric.hausdorffEDist S₁ S₂ ≤ ENNReal.ofReal R := by
  have hmem : ∀ A B : Set V, A ⊆ B + Metric.closedBall (0 : V) R →
      ∀ u ∈ A, ∃ v ∈ B, edist u v ≤ ENNReal.ofReal R := by
    intro A B hAB u hu
    obtain ⟨v, hv, z, hz, huv⟩ := hAB hu
    refine ⟨v, hv, ?_⟩
    rw [edist_dist, dist_eq_norm, ← huv, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  exact Metric.hausdorffEDist_le_of_mem_edist (hmem S₁ S₂ h12) (hmem S₂ S₁ h21)

private lemma hausdorffEDist_le_of_add_modulus {E P V : Type*} [MetricSpace E]
    [MetricSpace P] [NormedAddCommGroup V] {G : E → P → Set V} {K : Set E} {A : Set P}
    {γ : ℝ → ℝ}
    (hmod : ∀ x ∈ K, ∀ x' ∈ K, ∀ a ∈ A, ∀ a' ∈ A,
      G x a ⊆ G x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    {eps : ℝ} {x x' : E} {a a' : P}
    (hx : x ∈ K) (hx' : x' ∈ K) (ha : a ∈ A) (ha' : a' ∈ A)
    (hγ_bound : dist x x' + dist a a' ≠ 0 → γ (dist x x' + dist a a') ≤ eps) :
    Metric.hausdorffEDist (G x a) (G x' a') ≤ ENNReal.ofReal eps := by
  by_cases hzero : dist x x' + dist a a' = 0
  · have hxeq : x = x' := dist_le_zero.mp (by linarith [dist_nonneg (x := a) (y := a')])
    have haeq : a = a' := dist_le_zero.mp (by linarith [dist_nonneg (x := x) (y := x')])
    subst hxeq; subst haeq; simp
  · have h21 := hmod x' hx' x hx a' ha' a ha
    rw [dist_comm x' x, dist_comm a' a] at h21
    exact (hausdorffEDist_le_of_add_closedBall
      (hmod x hx x' hx' a ha a' ha') h21).trans (ENNReal.ofReal_le_ofReal (hγ_bound hzero))

private lemma exists_pos_J_hausdorffEDist_lt {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T δBar : ℝ} {x : E} {a : P} {J : ℝ → Set ℝ} {l : Filter ℝ}
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hJ_mono : Monotone J) (hJ_basis : ∀ U ∈ l, ∃ r > 0, J r ⊆ U)
    (hJ_diam : ∀ r > 0, ∀ u ∈ J r, ∀ v ∈ J r, |v - u| ≤ r)
    (hr₂ : ∃ r₂ > 0, ∀ t ∈ J r₂, t ∈ Icc S T ∧ x ∈ Metric.closedBall (xBar t) δBar)
    (hlim : ∀ (f : ℝ → ℝ), MonotoneOn f (Icc S T) → ∃ L : ℝ, Tendsto f l (𝓝 L))
    (ha : a ∈ A) {eps : ℝ} (heps : 0 < eps) :
    ∃ r > 0, ∀ u ∈ J r, ∀ v ∈ J r,
      Metric.hausdorffEDist (F v x a) (F u x a) < ENNReal.ofReal eps := by
  have hfin_eps : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ := hfin_eps
  let f : ℝ → ℝ := fun u ↦ (cumVarEpsDelta F xBar A S δBar ε₀ u).toReal
  have hf_mono : MonotoneOn f (Icc S T) := fun u hu v hv huv ↦
    ENNReal.toReal_mono
      (HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl hv).ne
      (cumVarEpsDelta_monotoneOn F xBar A S δBar ε₀ hu.1 hv.1 huv)
  obtain ⟨L, hL⟩ := hlim f hf_mono
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    hJ_basis _ (hL (Metric.ball_mem_nhds L (by positivity : 0 < eps / 4)))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := hr₂
  let r : ℝ := min (min r₁ r₂) ε₀
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) hε₀_pos
  refine ⟨r, hr_pos, fun u hu v hv ↦ ?_⟩
  have hbound : ∀ p q : ℝ, p ∈ J r → q ∈ J r → p ≤ q →
      Metric.hausdorffEDist (F q x a) (F p x a) < ENNReal.ofReal eps := by
    intro p q hp hq hpq
    have hp_sub := hr₂_sub p (hJ_mono ((min_le_left _ _).trans (min_le_right _ _)) hp)
    have hq_sub := hr₂_sub q (hJ_mono ((min_le_left _ _).trans (min_le_right _ _)) hq)
    have hqp_ε₀ : q - p ≤ ε₀ := by
      have habs := hJ_diam r hr_pos p hp q hq
      linarith [le_abs_self (q - p), min_le_right (min r₁ r₂) ε₀]
    have hq_fin := HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl hq_sub.1
    have hp_fin := HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl hp_sub.1
    have h_edist := hausdorffEDist_le_cumVarEpsDelta_sub hp_sub.1.1 hpq hqp_ε₀ hp_fin
      (closedBall_subset_trajectoryTube (right_mem_Icc.mpr hpq) δBar hq_sub.2) ha
    have hfp : dist (f p) L < eps / 4 :=
      hr₁ (hJ_mono ((min_le_left _ _).trans (min_le_left _ _)) hp)
    have hfq : dist (f q) L < eps / 4 :=
      hr₁ (hJ_mono ((min_le_left _ _).trans (min_le_left _ _)) hq)
    rw [Real.dist_eq] at hfp hfq
    have hsub_lt : f q - f p < eps := by linarith [abs_lt.mp hfp, abs_lt.mp hfq]
    rw [← ENNReal.ofReal_toReal hq_fin.ne, ← ENNReal.ofReal_toReal hp_fin.ne,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h_edist
    exact h_edist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff heps).mpr hsub_lt)
  rcases le_total u v with huv | hvu
  · exact hbound u v hu hv huv
  · rw [Metric.hausdorffEDist_comm]; exact hbound v u hv hu hvu

private lemma exists_pos_Ioc_hausdorffEDist_lt {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (ha : a ∈ A)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ r > 0, ∀ s ∈ Ioc sBar (min (sBar + r) T), ∀ t ∈ Ioc sBar (min (sBar + r) T),
      Metric.hausdorffEDist (F t x a) (F s x a) < ENNReal.ofReal eps := by
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_Ioc_closedBall_subset hxBar hsBar hδ
  refine exists_pos_J_hausdorffEDist_lt (l := 𝓝[>] sBar) hfin (ioc_monotone sBar T) ?_ ?_
    ⟨r₂, hr₂_pos, fun s hs ↦ ⟨(hr₂ s hs).1, (hr₂ s hs).2 hx⟩⟩ ?_ ha heps
  · intro U hU
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨δu / 2, half_pos hδu_pos, fun s hs ↦ hδu ⟨?_, hs.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2.trans (min_le_left _ _)]
  · intro r _ u hu v hv
    rw [abs_le]
    have hu2 : u ≤ sBar + r := hu.2.trans (min_le_left _ _)
    have hv2 : v ≤ sBar + r := hv.2.trans (min_le_left _ _)
    constructor <;> linarith [hu.1, hv.1]
  · intro f hf_mono
    have hf_bdd : BddBelow (f '' Ioo sBar T) :=
      ⟨f S, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hf_mono ⟨le_rfl, hsBar.1.trans hsBar.2.le⟩
        ⟨hsBar.1.trans hu.1.le, hu.2.le⟩ (hsBar.1.trans hu.1.le)⟩
    exact ⟨_, (hf_mono.mono (show Ioo sBar T ⊆ Icc S T from fun _ hu ↦
      ⟨hsBar.1.trans hu.1.le, hu.2.le⟩)).tendsto_nhdsWithin_Ioo_right
      (Set.nonempty_Ioo.mpr hsBar.2) hf_bdd⟩

private lemma exists_pos_Ico_hausdorffEDist_lt {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (ha : a ∈ A)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ r > 0, ∀ s ∈ Ico (max S (tBar - r)) tBar, ∀ t ∈ Ico (max S (tBar - r)) tBar,
      Metric.hausdorffEDist (F t x a) (F s x a) < ENNReal.ofReal eps := by
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_Ico_closedBall_subset hxBar htBar hδ
  refine exists_pos_J_hausdorffEDist_lt (l := 𝓝[<] tBar) hfin (ico_monotone S tBar) ?_ ?_
    ⟨r₂, hr₂_pos, fun t ht ↦ ⟨(hr₂ t ht).1, (hr₂ t ht).2 hx⟩⟩ ?_ ha heps
  · intro U hU
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨δu / 2, half_pos hδu_pos, fun t ht ↦ hδu ⟨?_, ht.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith [(le_max_right _ _).trans ht.1]
  · intro r _ u hu v hv
    rw [abs_le]
    have hu1 : tBar - r ≤ u := (le_max_right _ _).trans hu.1
    have hv1 : tBar - r ≤ v := (le_max_right _ _).trans hv.1
    constructor <;> linarith [hu.2, hv.2]
  · intro f hf_mono
    have hf_bdd : BddAbove (f '' Ioo S tBar) :=
      ⟨f T, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hf_mono ⟨hu.1.le, hu.2.le.trans htBar.2⟩
        ⟨htBar.1.le.trans htBar.2, le_rfl⟩ (hu.2.le.trans htBar.2)⟩
    exact ⟨_, (hf_mono.mono (show Ioo S tBar ⊆ Icc S T from fun _ hu ↦
      ⟨hu.1.le, hu.2.le.trans htBar.2⟩)).tendsto_nhdsWithin_Ioo_left
      (Set.nonempty_Ioo.mpr htBar.1) hf_bdd⟩

private lemma mem_iInter_closure_iff_liminf {V : Type*} [PseudoMetricSpace V]
    {G : ℝ → Set V} {J : ℝ → Set ℝ}
    (hJ_min : ∀ r > 0, ∀ r' > 0, ∃ s, s ∈ J r ∧ s ∈ J r')
    (hcauchy : ∀ eps > 0, ∃ r > 0, ∀ u ∈ J r, ∀ v ∈ J r,
      Metric.hausdorffEDist (G v) (G u) < ENNReal.ofReal eps) (v : V) :
    v ∈ (⋂ r > (0 : ℝ), closure (⋃ t ∈ J r, G t)) ↔
      ∀ eps > 0, ∃ r > 0, ∀ t ∈ J r, ∃ w ∈ G t, dist v w < eps := by
  constructor
  · intro hv eps heps
    obtain ⟨r, hr_pos, hr⟩ := hcauchy (eps / 2) (half_pos heps)
    refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp (mem_iInter₂.mp hv r hr_pos)
      (eps / 2) (half_pos heps)
    obtain ⟨s, hs, hsu⟩ := mem_iUnion₂.mp hu
    obtain ⟨w, hw, hwu⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hsu (hr t ht s hs)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos heps)] at hwu
    exact ⟨w, hw, (dist_triangle v u w).trans_lt (by linarith)⟩
  · intro hlim
    refine mem_iInter₂.mpr fun r hr ↦ Metric.mem_closure_iff.mpr fun eps heps ↦ ?_
    obtain ⟨r', hr'_pos, hr'⟩ := hlim eps heps
    obtain ⟨s, hs_r, hs_r'⟩ := hJ_min r hr r' hr'_pos
    obtain ⟨w, hw, hvw⟩ := hr' s hs_r'
    exact ⟨w, mem_iUnion₂.mpr ⟨s, hs_r, hw⟩, hvw⟩

/-- Right Kuratowski limit membership coincides with `liminf` membership along `(sBar, T]`. -/
theorem mem_setLimRight_iff_liminf {E P V : Type*} [PseudoMetricSpace E] [PseudoMetricSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T sBar δ δBar : ℝ}
    {x : E} {a : P} {v : V}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (ha : a ∈ A) :
    v ∈ setLimRight F T sBar x a ↔
      ∀ eps > 0, ∃ r > 0, ∀ s ∈ Ioc sBar (min (sBar + r) T), ∃ w ∈ F s x a, dist v w < eps := by
  rw [setLimRight_def]
  exact mem_iInter_closure_iff_liminf (J := fun r ↦ Ioc sBar (min (sBar + r) T))
    (fun r hr r' hr' ↦ ⟨min (sBar + min r r') T,
      ⟨lt_min (lt_add_of_pos_right sBar (lt_min hr hr')) hsBar.2,
        min_le_min_right T (add_le_add_right (min_le_left _ _) sBar)⟩,
      ⟨lt_min (lt_add_of_pos_right sBar (lt_min hr hr')) hsBar.2,
        min_le_min_right T (add_le_add_right (min_le_right _ _) sBar)⟩⟩)
    (fun _ heps ↦ exists_pos_Ioc_hausdorffEDist_lt hxBar hfin hsBar hδ hx ha heps) v

/-- Left Kuratowski limit membership coincides with `liminf` membership along `[S, tBar)`. -/
theorem mem_setLimLeft_iff_liminf {E P V : Type*} [PseudoMetricSpace E] [PseudoMetricSpace V]
    {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P} {S T tBar δ δBar : ℝ}
    {x : E} {a : P} {v : V}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (ha : a ∈ A) :
    v ∈ setLimLeft F S tBar x a ↔
      ∀ eps > 0, ∃ r > 0, ∀ t ∈ Ico (max S (tBar - r)) tBar, ∃ w ∈ F t x a, dist v w < eps := by
  rw [setLimLeft_def]
  exact mem_iInter_closure_iff_liminf (J := fun r ↦ Ico (max S (tBar - r)) tBar)
    (fun r hr r' hr' ↦ ⟨max S (tBar - min r r'),
      ⟨max_le_max_left S (sub_le_sub_left (min_le_left _ _) tBar),
        max_lt htBar.1 (sub_lt_self tBar (lt_min hr hr'))⟩,
      ⟨max_le_max_left S (sub_le_sub_left (min_le_right _ _) tBar),
        max_lt htBar.1 (sub_lt_self tBar (lt_min hr hr'))⟩⟩)
    (fun _ heps ↦ exists_pos_Ico_hausdorffEDist_lt hxBar hfin htBar hδ hx ha heps) v

private lemma tendsto_hausdorffEDist_iInter_closure_pointwise {V : Type*}
    [NormedAddCommGroup V] [ProperSpace V] {G : ℝ → Set V} {J : ℝ → Set ℝ} {l : Filter ℝ}
    (hJ_mono : Monotone J) (hJ_mem : ∀ r > 0, J r ∈ l) (hJ_ne : ∀ r > 0, (J r).Nonempty)
    (hcauchy : ∀ eps > 0, ∃ r > 0, ∀ u ∈ J r, ∀ v ∈ J r,
      Metric.hausdorffEDist (G v) (G u) < ENNReal.ofReal eps) :
    Tendsto (fun t ↦ Metric.hausdorffEDist (⋂ r > (0 : ℝ), closure (⋃ s ∈ J r, G s)) (G t))
      l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨eps, _, heps_pos, heps_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr zero_lt_one) hε)
  have heps : 0 < eps := ENNReal.ofReal_pos.mp heps_pos
  obtain ⟨r, hr_pos, hr⟩ := hcauchy (eps / 3) (by positivity)
  filter_upwards [hJ_mem r hr_pos] with t ht
  refine le_trans ?_ (heps_lt.le.trans (min_le_right _ _))
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro v hv
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.mp (mem_iInter₂.mp hv r hr_pos)
      (eps / 3) (by positivity)
    obtain ⟨s, hs, hsu⟩ := mem_iUnion₂.mp hu
    obtain ⟨w, hw, hwu⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hsu (hr t ht s hs)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hwu
    have htri : dist v w ≤ eps := (dist_triangle v u w).trans (by linarith)
    exact ⟨w, hw, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal htri⟩
  · intro w hw
    let K : ℕ → Set V := fun n ↦
      Metric.closedBall w (eps / 2) ∩ closure (⋃ s ∈ J (r / (n + 1)), G s)
    have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
      obtain ⟨s₁, hs₁_n⟩ := hJ_ne (r / (n + 1)) (div_pos hr_pos (by positivity))
      have hs₁_r : s₁ ∈ J r := hJ_mono (div_le_self hr_pos.le (by linarith)) hs₁_n
      obtain ⟨v₁, hv₁, hwv₁⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hw (hr s₁ hs₁_r t ht)
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hwv₁
      exact ⟨v₁, by rw [Metric.mem_closedBall, dist_comm]; linarith,
        subset_closure (mem_biUnion hs₁_n hv₁)⟩
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n ↦ inter_subset_inter_right _ (closure_mono (biUnion_subset_biUnion_left
        (hJ_mono (by gcongr; linarith)))))
      hK_ne ((isCompact_closedBall w (eps / 2)).inter_right isClosed_closure)
      (fun _ ↦ Metric.isClosed_closedBall.inter isClosed_closure)
    refine ⟨v, mem_iInter₂.mpr fun r' hr' ↦ ?_, ?_⟩
    · obtain ⟨n, hrn_le⟩ := div_nat_succ_le_of hr_pos hr'
      exact closure_mono (biUnion_subset_biUnion_left (hJ_mono hrn_le)) (mem_iInter.mp hv n).2
    · rw [edist_dist]
      have hdwv : dist w v ≤ eps / 2 := by
        simpa [Metric.mem_closedBall, dist_comm] using (mem_iInter.mp hv 0).1
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Pointwise Hausdorff convergence of `F s x a` to `setLimRight F T sBar x a` as `s ↓ sBar`. -/
theorem tendsto_hausdorffEDist_setLimRight_pointwise {E P V : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T sBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar sBar) δ) (ha : a ∈ A) :
    Tendsto (fun s ↦ Metric.hausdorffEDist (setLimRight F T sBar x a) (F s x a))
      (𝓝[>] sBar) (𝓝 0) := by
  simp_rw [setLimRight_def]
  exact tendsto_hausdorffEDist_iInter_closure_pointwise (ioc_monotone sBar T)
    (fun r hr ↦ Ioc_mem_nhdsGT (lt_min (lt_add_of_pos_right sBar hr) hsBar.2))
    (fun r hr ↦ ⟨min (sBar + r) T, lt_min (lt_add_of_pos_right sBar hr) hsBar.2, le_rfl⟩)
    (fun _ heps ↦ exists_pos_Ioc_hausdorffEDist_lt hxBar hfin hsBar hδ hx ha heps)

/-- Pointwise Hausdorff convergence of `F t x a` to `setLimLeft F S tBar x a` as `t ↑ tBar`. -/
theorem tendsto_hausdorffEDist_setLimLeft_pointwise {E P V : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T tBar δ δBar : ℝ} {x : E} {a : P}
    (hxBar : ContinuousOn xBar (Icc S T)) (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hx : x ∈ Metric.closedBall (xBar tBar) δ) (ha : a ∈ A) :
    Tendsto (fun t ↦ Metric.hausdorffEDist (setLimLeft F S tBar x a) (F t x a))
      (𝓝[<] tBar) (𝓝 0) := by
  simp_rw [setLimLeft_def]
  exact tendsto_hausdorffEDist_iInter_closure_pointwise (ico_monotone S tBar)
    (fun r hr ↦ Ico_mem_nhdsLT (max_lt htBar.1 (sub_lt_self tBar hr)))
    (fun r hr ↦ ⟨max S (tBar - r), le_rfl, max_lt htBar.1 (sub_lt_self tBar hr)⟩)
    (fun _ heps ↦ exists_pos_Ico_hausdorffEDist_lt hxBar hfin htBar hδ hx ha heps)

private lemma tendsto_hausdorffEDist_uniform_of_compact {E P V : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MetricSpace P] [NormedAddCommGroup V]
    {F : ℝ → E → P → Set V} {L : E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S T t₀ δ δBar : ℝ} {γ : ℝ → ℝ} {l : Filter ℝ}
    (hA : IsCompact A)
    (hpt : ∀ x ∈ Metric.closedBall (xBar t₀) δ, ∀ a ∈ A,
      Tendsto (fun t ↦ Metric.hausdorffEDist (L x a) (F t x a)) l (𝓝 0))
    (hL_mod : ∀ x ∈ Metric.closedBall (xBar t₀) δ, ∀ x' ∈ Metric.closedBall (xBar t₀) δ,
      ∀ a ∈ A, ∀ a' ∈ A,
        L x a ⊆ L x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (h_ev_ball : ∀ᶠ t in l, t ∈ Icc S T ∧
      Metric.closedBall (xBar t₀) δ ⊆ Metric.closedBall (xBar t) δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ ⨆ x ∈ Metric.closedBall (xBar t₀) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (L x a) (F t x a)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨eps, _, heps_pos, heps_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr zero_lt_one) hε)
  have heps : 0 < eps := ENNReal.ofReal_pos.mp heps_pos
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hγ_lim (eps / 4) (by positivity)
  have hγ_le : ∀ r, 0 < r → r < η → γ r ≤ eps / 4 := fun r hr_pos hr_lt ↦ by
    have hlt := hη hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
    rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
  obtain ⟨t_fin, ht_sub, hfin_t, hcov⟩ :=
    ((isCompact_closedBall (xBar t₀) δ).prod hA).elim_finite_subcover_image
      (fun (p : E × P) (_ : p ∈ Metric.closedBall (xBar t₀) δ ×ˢ A) ↦
        Metric.isOpen_ball.prod Metric.isOpen_ball)
      (fun p hp ↦ mem_biUnion hp ⟨Metric.mem_ball_self (by positivity : 0 < η / 2),
        Metric.mem_ball_self (by positivity : 0 < η / 2)⟩)
  have hpt_ev : ∀ᶠ t in l, ∀ p ∈ t_fin,
      Metric.hausdorffEDist (L p.1 p.2) (F t p.1 p.2) ≤ ENNReal.ofReal (eps / 4) :=
    hfin_t.eventually_all.mpr fun p hp ↦ (hpt p.1 (ht_sub hp).1 p.2 (ht_sub hp).2).eventually
      (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  filter_upwards [hpt_ev, h_ev_ball] with t ht_pt ⟨ht_Icc, hsub_ball⟩
  refine le_trans (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_)
    (heps_lt.le.trans (min_le_right _ _))
  obtain ⟨p, hp_mem, hxp_ball⟩ := mem_iUnion₂.mp (hcov (mk_mem_prod hx ha))
  have hdist_lt : dist x p.1 + dist a p.2 < η := by
    linarith [Metric.mem_ball.mp hxp_ball.1, Metric.mem_ball.mp hxp_ball.2]
  have hγ_bd : dist x p.1 + dist a p.2 ≠ 0 → γ (dist x p.1 + dist a p.2) ≤ eps / 4 := fun hne ↦
    hγ_le _ (lt_of_le_of_ne (add_nonneg dist_nonneg dist_nonneg) (Ne.symm hne)) hdist_lt
  have hlim_bd := hausdorffEDist_le_of_add_modulus hL_mod hx (ht_sub hp_mem).1 ha
    (ht_sub hp_mem).2 hγ_bd
  have hF_bd : Metric.hausdorffEDist (F t p.1 p.2) (F t x a) ≤ ENNReal.ofReal (eps / 4) := by
    rw [Metric.hausdorffEDist_comm]
    exact hausdorffEDist_le_of_add_modulus
      (fun u hu u' hu' b hb b' hb' ↦
        hcont t ht_Icc u (hsub_ball hu) u' (hsub_ball hu') b hb b' hb')
      hx (ht_sub hp_mem).1 ha (ht_sub hp_mem).2 hγ_bd
  calc Metric.hausdorffEDist (L x a) (F t x a)
      ≤ Metric.hausdorffEDist (L x a) (L p.1 p.2) +
          Metric.hausdorffEDist (L p.1 p.2) (F t p.1 p.2) +
          Metric.hausdorffEDist (F t p.1 p.2) (F t x a) :=
        Metric.hausdorffEDist_triangle.trans (add_le_add Metric.hausdorffEDist_triangle le_rfl)
    _ ≤ ENNReal.ofReal (eps / 4) + ENNReal.ofReal (eps / 4) + ENNReal.ofReal (eps / 4) :=
        add_le_add (add_le_add hlim_bd (ht_pt p hp_mem)) hF_bd
    _ ≤ ENNReal.ofReal eps := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Uniform right Hausdorff convergence over `closedBall (xBar sBar) δ × A`. -/
theorem tendsto_hausdorffEDist_setLimRight {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T sBar δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ ⨆ x ∈ Metric.closedBall (xBar sBar) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (setLimRight F T sBar x a) (F s x a)) (𝓝[>] sBar) (𝓝 0) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ioc_closedBall_subset hxBar hsBar hδ
  exact tendsto_hausdorffEDist_uniform_of_compact hA
    (fun x hx a ha ↦ tendsto_hausdorffEDist_setLimRight_pointwise hxBar hfin hsBar hδ hx ha)
    (fun x hx x' hx' a ha a' ha' ↦
      setLimRight_subset_add_closedBall hxBar hsBar hδ hcont hx hx' ha ha')
    (Filter.Eventually.mono (Ioc_mem_nhdsGT (lt_min (lt_add_of_pos_right sBar hr₀_pos) hsBar.2))
      fun s hs ↦ hr₀ s hs) hcont hγ_lim

/-- Uniform left Hausdorff convergence over `closedBall (xBar tBar) δ × A`. -/
theorem tendsto_hausdorffEDist_setLimLeft {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T tBar δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ ⨆ x ∈ Metric.closedBall (xBar tBar) δ, ⨆ a ∈ A,
      Metric.hausdorffEDist (setLimLeft F S tBar x a) (F t x a)) (𝓝[<] tBar) (𝓝 0) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_Ico_closedBall_subset hxBar htBar hδ
  exact tendsto_hausdorffEDist_uniform_of_compact hA
    (fun x hx a ha ↦ tendsto_hausdorffEDist_setLimLeft_pointwise hxBar hfin htBar hδ hx ha)
    (fun x hx x' hx' a ha a' ha' ↦
      setLimLeft_subset_add_closedBall hxBar htBar hδ hcont hx hx' ha ha')
    (Filter.Eventually.mono (Ico_mem_nhdsLT (max_lt htBar.1 (sub_lt_self tBar hr₀_pos)))
      fun t ht ↦ hr₀ t ht) hcont hγ_lim

private lemma tendsto_biSup_toReal_zero {α β γ : Type*} {s : Set β} {t : Set γ}
    {f : α → β → γ → ℝ≥0∞} {l : Filter α}
    (hlim : Tendsto (fun z ↦ ⨆ x ∈ s, ⨆ y ∈ t, f z x y) l (𝓝 0)) :
    Tendsto (fun z ↦ ⨆ x ∈ s, ⨆ y ∈ t, (f z x y).toReal) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
    (Filter.Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    ((hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun z hz ↦
      Real.iSup_le (fun x ↦ Real.iSup_le (fun hx ↦ Real.iSup_le (fun y ↦ Real.iSup_le
        (fun hy ↦ ENNReal.toReal_mono hz.ne ((le_iSup₂ (f := fun b (_ : b ∈ t) ↦ f z x b)
          y hy).trans (le_iSup₂ (f := fun a (_ : a ∈ s) ↦ ⨆ b ∈ t, f z a b) x hx)))
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg)

/-- Real-valued uniform right Hausdorff convergence over `closedBall (xBar sBar) δ × A`. -/
theorem tendsto_hausdorffDist_setLimRight {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T sBar δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) (hsBar : sBar ∈ Ico S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s ↦ ⨆ x ∈ Metric.closedBall (xBar sBar) δ, ⨆ a ∈ A,
      Metric.hausdorffDist (setLimRight F T sBar x a) (F s x a)) (𝓝[>] sBar) (𝓝 0) :=
  tendsto_biSup_toReal_zero
    (tendsto_hausdorffEDist_setLimRight hA hxBar hfin hsBar hδ hcont hγ_lim)

/-- Real-valued uniform left Hausdorff convergence over `closedBall (xBar tBar) δ × A`. -/
theorem tendsto_hausdorffDist_setLimLeft {E P V : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MetricSpace P] [NormedAddCommGroup V] [ProperSpace V] {F : ℝ → E → P → Set V}
    {xBar : ℝ → E} {A : Set P} {S T tBar δ δBar : ℝ} {γ : ℝ → ℝ}
    (hA : IsCompact A) (hxBar : ContinuousOn xBar (Icc S T))
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) (htBar : tBar ∈ Ioc S T) (hδ : δ < δBar)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ ⨆ x ∈ Metric.closedBall (xBar tBar) δ, ⨆ a ∈ A,
      Metric.hausdorffDist (setLimLeft F S tBar x a) (F t x a)) (𝓝[<] tBar) (𝓝 0) :=
  tendsto_biSup_toReal_zero
    (tendsto_hausdorffEDist_setLimLeft hA hxBar hfin htBar hδ hcont hγ_lim)

/-- At most countably many points in `(S, T)` fail uniform Hausdorff continuity on
`closedBall (xBar t) δBar × A`. -/
theorem exists_countable_continuous_hausdorffEDist {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] (F : ℝ → E → P → Set V) (xBar : ℝ → E) (A : Set P)
    (S δBar T : ℝ) (hfin : cumVarDelta F xBar A S δBar T < ⊤) :
    ∃ 𝒜 : Set ℝ, 𝒜 ⊆ Ioo S T ∧ 𝒜.Countable ∧
      ∀ t ∈ Ioo S T \ 𝒜,
        Tendsto (fun t' ↦ ⨆ x ∈ Metric.closedBall (xBar t) δBar, ⨆ a ∈ A,
          Metric.hausdorffEDist (F t' x a) (F t x a)) (𝓝 t) (𝓝 0) := by
  have hfin_eps : ∃ ε₀ > 0, cumVarEpsDelta F xBar A S δBar ε₀ T < ⊤ := by
    simpa only [cumVarDelta_def, iInf_lt_iff, mem_Ioi, exists_prop] using hfin
  obtain ⟨ε₀, hε₀_pos, hε₀_fin⟩ := hfin_eps
  let f : ℝ → ℝ := fun u ↦ (cumVarEpsDelta F xBar A S δBar ε₀ u).toReal
  have hf_mono : MonotoneOn f (Ioo S T) := fun u hu v hv huv ↦
    ENNReal.toReal_mono (HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl
      ⟨hv.1.le, hv.2.le⟩).ne (cumVarEpsDelta_monotoneOn F xBar A S δBar ε₀ hu.1.le hv.1.le huv)
  refine ⟨{t ∈ Ioo S T | ¬ ContinuousWithinAt f (Ioo S T) t},
    fun _ ht ↦ ht.1, hf_mono.countable_not_continuousWithinAt, fun t ht ↦ ?_⟩
  have hcont_t : ContinuousAt f t :=
    (continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds ht.1)).mp
      (by simpa using (not_and.mp ht.2) ht.1)
  refine ENNReal.tendsto_nhds_zero.mpr fun ρ hρ ↦ ?_
  obtain ⟨rho, _, hrho_pos, hrho_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr zero_lt_one) hρ)
  filter_upwards [(Metric.tendsto_nhds.mp hcont_t) rho (ENNReal.ofReal_pos.mp hrho_pos),
    Metric.closedBall_mem_nhds t hε₀_pos, isOpen_Ioo.mem_nhds ht.1] with
    t' ht'_f ht'_ball ht'_Ioo
  refine le_trans (iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_)
    (hrho_lt.le.trans (min_le_right _ _))
  have ht_fin :=
    HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl ⟨ht.1.1.le, ht.1.2.le⟩
  have ht'_fin := HasBoundedVariationAlong.cumVarEpsDelta_lt_top hε₀_fin le_rfl le_rfl
    ⟨ht'_Ioo.1.le, ht'_Ioo.2.le⟩
  have hdist_le : |t' - t| ≤ ε₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using ht'_ball
  rcases le_total t t' with htt' | ht't
  · have h_edist := hausdorffEDist_le_cumVarEpsDelta_sub ht.1.1.le htt'
      (by linarith [le_abs_self (t' - t)]) ht_fin
      (closedBall_subset_trajectoryTube (left_mem_Icc.mpr htt') δBar hx) ha
    rw [← ENNReal.ofReal_toReal ht'_fin.ne, ← ENNReal.ofReal_toReal ht_fin.ne,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h_edist
    exact h_edist.trans (ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.dist_eq] using ht'_f.le)))
  · rw [Metric.hausdorffEDist_comm]
    have h_edist := hausdorffEDist_le_cumVarEpsDelta_sub ht'_Ioo.1.le ht't
      (by linarith [neg_le_abs (t' - t)]) ht'_fin
      (closedBall_subset_trajectoryTube (right_mem_Icc.mpr ht't) δBar hx) ha
    rw [← ENNReal.ofReal_toReal ht_fin.ne, ← ENNReal.ofReal_toReal ht'_fin.ne,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h_edist
    exact h_edist.trans (ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.dist_eq, abs_sub_comm] using ht'_f.le)))

/-- Real-valued version of `exists_countable_continuous_hausdorffEDist`. -/
theorem exists_countable_continuous_hausdorffDist {E P V : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace V] (F : ℝ → E → P → Set V) (xBar : ℝ → E) (A : Set P)
    (S δBar T : ℝ) (hfin : cumVarDelta F xBar A S δBar T < ⊤) :
    ∃ 𝒜 : Set ℝ, 𝒜 ⊆ Ioo S T ∧ 𝒜.Countable ∧
      ∀ t ∈ Ioo S T \ 𝒜,
        Tendsto (fun t' ↦ ⨆ x ∈ Metric.closedBall (xBar t) δBar, ⨆ a ∈ A,
          Metric.hausdorffDist (F t' x a) (F t x a)) (𝓝 t) (𝓝 0) := by
  obtain ⟨𝒜, h𝒜_sub, h𝒜_cnt, h𝒜⟩ :=
    exists_countable_continuous_hausdorffEDist F xBar A S δBar T hfin
  exact ⟨𝒜, h𝒜_sub, h𝒜_cnt, fun t ht ↦ tendsto_biSup_toReal_zero (h𝒜 t ht)⟩

end PropOne

/-! ### 3. Parameter monotonicity of cumulative variation increments -/

section PropTwo

/-- Bounded variation along `xBar` uniformly over `A` passes to every subset `A₁ ⊆ A`. -/
theorem hasBoundedVariationAlong_mono_set {E P V : Type*} [PseudoMetricSpace E]
    [PseudoEMetricSpace V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A₁ A : Set P}
    {S δBar T : ℝ} (hA₁ : A₁ ⊆ A) (hδBar : 0 < δBar)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤) :
    HasBoundedVariationAlong F xBar A₁ S T :=
  (hasBoundedVariationAlong_iff F xBar A₁ S T).mpr <|
    (cumVar_le_cumVarDelta F xBar A₁ S hδBar T).trans_lt
      ((cumVarDelta_mono_params F xBar hA₁ le_rfl S T).trans_lt hfin)

private lemma hausdorffEDist_triangle4 {V : Type*} [PseudoEMetricSpace V] (A B C D E : Set V) :
    Metric.hausdorffEDist A E ≤ Metric.hausdorffEDist A B + Metric.hausdorffEDist B C +
      Metric.hausdorffEDist C D + Metric.hausdorffEDist D E :=
  Metric.hausdorffEDist_triangle.trans (add_le_add (Metric.hausdorffEDist_triangle.trans
    (add_le_add Metric.hausdorffEDist_triangle le_rfl)) le_rfl)

private lemma single_partVarSum_split_le {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A₁ : Set P}
    {S T δ' δBar ε Δ ρ σ₁ σ σ₂ : ℝ} (hS1 : S ≤ σ₁) (h1σ : σ₁ < σ) (hσ2 : σ < σ₂) (h2T : σ₂ ≤ T)
    (hxBar_unif : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist u v ≤ ε → dist (xBar u) (xBar v) ≤ Δ)
    (hmesh : σ₂ - σ₁ ≤ ε) (hΔ_rad : Δ ≤ δBar - δ') (hρ_pos : 0 < ρ)
    (hΔ_mod : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A₁,
        dist x x' ≤ Δ → Metric.hausdorffEDist (F t x a) (F t x' a) ≤ ENNReal.ofReal (ρ / 2)) :
    partVarSum F xBar A₁ δ' (IntervalPartition.single (h1σ.trans hσ2)) ≤
      partVarSum F xBar A₁ δ' (IntervalPartition.single h1σ) +
        partVarSum F xBar A₁ δ' (IntervalPartition.single hσ2) + ENNReal.ofReal ρ := by
  rw [partVarSum_single, partVarSum_single, partVarSum_single]
  refine iSup₂_le fun x' hx' ↦ iSup₂_le fun a ha ↦ ?_
  obtain ⟨s', hs'_Icc, hx'_ball⟩ := mem_trajectoryTube.mp hx'
  have hdist_unif : ∀ u ∈ Icc σ₁ σ₂, ∀ v ∈ Icc σ₁ σ₂, dist (xBar u) (xBar v) ≤ Δ :=
    fun u hu v hv ↦ hxBar_unif u ⟨hS1.trans hu.1, hu.2.trans h2T⟩ v
      ⟨hS1.trans hv.1, hv.2.trans h2T⟩ (by rw [Real.dist_eq, abs_le]; constructor <;>
        linarith [hu.1, hu.2, hv.1, hv.2])
  let x₀ : E := x' + (xBar σ - xBar s')
  have hx₀_σ_dist : dist x₀ (xBar σ) = dist x' (xBar s') := by
    simp only [x₀, dist_eq_norm]; congr 1; abel
  have hx₀_σ_ball : x₀ ∈ Metric.closedBall (xBar σ) δ' := by
    simpa [Metric.mem_closedBall, hx₀_σ_dist] using hx'_ball
  have hx'_x₀_dist : dist x' x₀ ≤ Δ := by
    rw [show dist x' x₀ = dist (xBar σ) (xBar s') by
      simp only [x₀, dist_eq_norm]; rw [norm_sub_rev]; congr 1; abel]
    exact hdist_unif σ ⟨h1σ.le, hσ2.le⟩ s' hs'_Icc
  have hball_bd : ∀ t ∈ Icc σ₁ σ₂,
      x' ∈ Metric.closedBall (xBar t) δBar ∧ x₀ ∈ Metric.closedBall (xBar t) δBar := fun t ht ↦ by
    have ht1 := hdist_unif s' hs'_Icc t ht
    have ht2 := hdist_unif σ ⟨h1σ.le, hσ2.le⟩ t ht
    rw [Metric.mem_closedBall] at hx'_ball
    exact ⟨Metric.mem_closedBall.mpr ((dist_triangle x' (xBar s') (xBar t)).trans (by linarith)),
      Metric.mem_closedBall.mpr ((dist_triangle x₀ (xBar σ) (xBar t)).trans
        (by linarith [hx₀_σ_dist]))⟩
  have h1σ_bd := hball_bd σ₁ ⟨le_rfl, (h1σ.trans hσ2).le⟩
  have hσ_bd := hball_bd σ ⟨h1σ.le, hσ2.le⟩
  have hσ₂_bd := hball_bd σ₂ ⟨(h1σ.trans hσ2).le, le_rfl⟩
  have hmod_symm : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ y ∈ Metric.closedBall (xBar t) δBar, dist x y ≤ Δ →
        Metric.hausdorffEDist (F t y a) (F t x a) ≤ ENNReal.ofReal (ρ / 2) :=
    fun t ht x hx y hy hxy ↦ Metric.hausdorffEDist_comm.trans_le (hΔ_mod t ht x hx y hy a ha hxy)
  have hterm_add : ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) = ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hle_box : ∀ u v : ℝ, ∀ x ∈ trajectoryTube xBar u v δ',
      Metric.hausdorffEDist (F v x a) (F u x a) ≤
        ⨆ x ∈ trajectoryTube xBar u v δ', ⨆ a ∈ A₁,
          Metric.hausdorffEDist (F v x a) (F u x a) :=
    fun _ _ x hx ↦ le_iSup₂_of_le x hx (le_iSup₂_of_le a ha le_rfl)
  rcases le_total s' σ with hsσ | hσs
  · have ht1 := hΔ_mod σ₂ ⟨hS1.trans (h1σ.trans hσ2).le, h2T⟩ x' hσ₂_bd.1 x₀ hσ₂_bd.2
      a ha hx'_x₀_dist
    have ht2 := hle_box σ σ₂ x₀
      (closedBall_subset_trajectoryTube (left_mem_Icc.mpr hσ2.le) δ' hx₀_σ_ball)
    have ht3 := hmod_symm σ ⟨hS1.trans h1σ.le, hσ2.le.trans h2T⟩ x' hσ_bd.1 x₀ hσ_bd.2 hx'_x₀_dist
    have ht4 := hle_box σ₁ σ x' (mem_trajectoryTube.mpr ⟨s', ⟨hs'_Icc.1, hsσ⟩, hx'_ball⟩)
    exact (hausdorffEDist_triangle4 _ (F σ₂ x₀ a) (F σ x₀ a) (F σ x' a) _).trans
      ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq
        (by rw [← hterm_add]; ring))
  · have ht1 := hle_box σ σ₂ x' (mem_trajectoryTube.mpr ⟨s', ⟨hσs, hs'_Icc.2⟩, hx'_ball⟩)
    have ht2 := hΔ_mod σ ⟨hS1.trans h1σ.le, hσ2.le.trans h2T⟩ x' hσ_bd.1 x₀ hσ_bd.2
      a ha hx'_x₀_dist
    have ht3 := hle_box σ₁ σ x₀
      (closedBall_subset_trajectoryTube (right_mem_Icc.mpr h1σ.le) δ' hx₀_σ_ball)
    have ht4 := hmod_symm σ₁ ⟨hS1, (h1σ.trans hσ2).le.trans h2T⟩ x' h1σ_bd.1 x₀ h1σ_bd.2
      hx'_x₀_dist
    exact (hausdorffEDist_triangle4 _ (F σ x' a) (F σ x₀ a) (F σ₁ x₀ a) _).trans
      ((add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq
        (by rw [← hterm_add]; ring))

private lemma partVarSum_le_split_add {E P V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A₁ : Set P}
    {S s t T δ' δBar ε Δ ρ : ℝ}
    (hs : S ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (Ppart : IntervalPartition S t) (hmesh : Ppart.mesh ≤ ε)
    (hxBar_unif : ∀ u ∈ Icc S T, ∀ v ∈ Icc S T, dist u v ≤ ε → dist (xBar u) (xBar v) ≤ Δ)
    (hΔ_rad : Δ ≤ δBar - δ') (hρ_pos : 0 < ρ)
    (hΔ_mod : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
      ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A₁,
        dist x x' ≤ Δ → Metric.hausdorffEDist (F u x a) (F u x' a) ≤ ENNReal.ofReal (ρ / 2)) :
    partVarSum F xBar A₁ δ' Ppart ≤
      cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A₁ s δ' ε t +
        ENNReal.ofReal ρ := by
  by_cases hs_mem : s ∈ Ppart.toFinset
  · rw [partVarSum_split F xBar A₁ δ' Ppart hs_mem]
    exact (add_le_add
      (partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A₁) (δ := δ')
        (Ppart.splitLeft hs_mem) ((Ppart.mesh_splitLeft_le hs_mem).trans hmesh))
      (partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A₁) (δ := δ')
        (Ppart.splitRight hs_mem) ((Ppart.mesh_splitRight_le hs_mem).trans hmesh))).trans
      le_self_add
  · have hSs_lt : S < s := lt_of_le_of_ne hs (fun h ↦ hs_mem (h ▸ Ppart.left_mem_toFinset))
    have hst_lt : s < t := lt_of_le_of_ne hst (fun h ↦ hs_mem (h.symm ▸ Ppart.right_mem_toFinset))
    let idxSet := Finset.univ.filter fun m : Fin (Ppart.n + 1) ↦ Ppart.pts m < s
    have hidx_ne : idxSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
      simpa only [IntervalPartition.pts_zero] using hSs_lt⟩⟩
    let k₀ := idxSet.max' hidx_ne
    have hk₀_lt : Ppart.pts k₀ < s := (Finset.mem_filter.mp (idxSet.max'_mem hidx_ne)).2
    have hk₀_lt_last : k₀ < Fin.last Ppart.n := by
      rw [← Ppart.strictMono.lt_iff_lt, IntervalPartition.pts_last]; exact hk₀_lt.trans hst_lt
    let k : Fin Ppart.n := ⟨k₀.1, by simpa [Fin.lt_def] using hk₀_lt_last⟩
    have hk_lt_s : Ppart.pts k.castSucc < s := hk₀_lt
    have hk1_gt : s < Ppart.pts k.succ := lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ not_lt_of_ge (idxSet.le_max' k.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k.succ, hlt⟩)) (Fin.castSucc_lt_succ (i := k)))
      (fun h ↦ hs_mem (IntervalPartition.mem_toFinset.mpr ⟨k.succ, h.symm⟩))
    have h1_mem := IntervalPartition.mem_toFinset.mpr ⟨k.castSucc, rfl⟩
    have h2_mem := IntervalPartition.mem_toFinset.mpr ⟨k.succ, rfl⟩
    let T₁ := Ppart.splitLeft h1_mem; let T₂ := Ppart.splitRight h2_mem
    have hPpart_eq :
        (T₁.concat (IntervalPartition.single (Ppart.step_lt k))).concat T₂ = Ppart := by
      apply IntervalPartition.eq_of_toFinset_eq
      rw [IntervalPartition.toFinset_concat, IntervalPartition.toFinset_concat,
        IntervalPartition.toFinset_splitLeft, IntervalPartition.toFinset_splitRight]
      ext z; simp only [Finset.mem_union, Finset.mem_filter, IntervalPartition.mem_toFinset]
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ((⟨hz, _⟩ | ⟨i, rfl⟩) | ⟨hz, _⟩)
        · exact hz
        · have hi : i.1 < 2 := by simpa only [IntervalPartition.single_n] using i.isLt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h0 | h1
          · exact ⟨k.castSucc, by rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp h0),
              IntervalPartition.pts_zero]⟩
          · exact ⟨k.succ, by rw [show i = Fin.last _ from Fin.ext (by
              simpa [IntervalPartition.single_n] using h1), IntervalPartition.pts_last]⟩
        · exact hz
      · rcases le_or_gt z (Ppart.pts k.castSucc) with hle | hgt
        · exact Or.inl (Or.inl ⟨hz, hle⟩)
        · exact Or.inr ⟨hz, not_lt.mp fun hlt2 ↦ Ppart.notMem_Ioo_of_adjacent k
            (IntervalPartition.mem_toFinset.mpr hz) ⟨hgt, hlt2⟩⟩
    have hsingle_le := single_partVarSum_split_le
      (hS1 := (Ppart.pts_mem_Icc k.castSucc).1) (h1σ := hk_lt_s) (hσ2 := hk1_gt)
      (h2T := (Ppart.pts_mem_Icc k.succ).2.trans ht) hxBar_unif
      ((Ppart.step_le_mesh k).trans hmesh) hΔ_rad hρ_pos hΔ_mod
    let sL := IntervalPartition.single hk_lt_s; let sR := IntervalPartition.single hk1_gt
    have hsL_mesh : sL.mesh ≤ ε := by
      rw [IntervalPartition.mesh_single]; linarith [Ppart.step_le_mesh k]
    have hsR_mesh : sR.mesh ≤ ε := by
      rw [IntervalPartition.mesh_single]; linarith [Ppart.step_le_mesh k]
    have hL_part := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A₁) (δ := δ')
      (T₁.concat sL) ((T₁.mesh_concat_le sL).trans
        (max_le ((Ppart.mesh_splitLeft_le h1_mem).trans hmesh) hsL_mesh))
    have hR_part := partVarSum_le_cumVarEpsDelta (F := F) (xBar := xBar) (A := A₁) (δ := δ')
      (sR.concat T₂) ((sR.mesh_concat_le T₂).trans
        (max_le hsR_mesh ((Ppart.mesh_splitRight_le h2_mem).trans hmesh)))
    rw [partVarSum_concat] at hL_part hR_part
    calc partVarSum F xBar A₁ δ' Ppart
        = partVarSum F xBar A₁ δ' T₁ +
            partVarSum F xBar A₁ δ' (IntervalPartition.single (Ppart.step_lt k)) +
            partVarSum F xBar A₁ δ' T₂ := by
          conv_lhs => rw [← hPpart_eq, partVarSum_concat, partVarSum_concat]
      _ ≤ (partVarSum F xBar A₁ δ' T₁ + partVarSum F xBar A₁ δ' sL) +
            (partVarSum F xBar A₁ δ' sR + partVarSum F xBar A₁ δ' T₂) + ENNReal.ofReal ρ :=
          (add_le_add (add_le_add le_rfl hsingle_le) le_rfl).trans_eq (by ring)
      _ ≤ cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A₁ s δ' ε t +
            ENNReal.ofReal ρ := add_le_add (add_le_add hL_part hR_part) le_rfl

/-- Real-valued parameter-monotonicity increment inequality for `0 < δ' < δBar` and
`δ' ≤ δ ≤ δBar`. -/
theorem toReal_cumVarDelta_sub_le_of_subset {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A₁ A : Set P}
    {S δ' δ δBar s t T : ℝ} {γ : ℝ → ℝ}
    (hA₁ : A₁ ⊆ A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ'lt : δ' < δBar) (hδ'le : δ' ≤ δ) (hδle : δ ≤ δBar)
    (hs : S ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVarDelta F xBar A₁ S δ' t).toReal - (cumVarDelta F xBar A₁ S δ' s).toReal ≤
      (cumVarDelta F xBar A S δ t).toReal - (cumVarDelta F xBar A S δ s).toReal := by
  have hfin_δt := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδle ⟨hs.trans hst, ht⟩
  have hfin_δs := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδle ⟨hs, hst.trans ht⟩
  have hfin_δ't : cumVarDelta F xBar A₁ S δ' t < ⊤ :=
    (cumVarDelta_mono_params F xBar hA₁ hδ'le S t).trans_lt hfin_δt
  have hfin_δ's : cumVarDelta F xBar A₁ S δ' s < ⊤ :=
    (cumVarDelta_mono_params F xBar hA₁ hδ'le S s).trans_lt hfin_δs
  have h_add_le : cumVarDelta F xBar A₁ S δ' t + cumVarDelta F xBar A S δ s ≤
      cumVarDelta F xBar A₁ S δ' s + cumVarDelta F xBar A S δ t := by
    refine ENNReal.le_of_forall_pos_le_add fun ρ hρ_pos _ ↦ ?_
    have hρ : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ_pos
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hγ_lim ((ρ : ℝ) / 2) (half_pos hρ)
    have hγ_le : ∀ r, 0 < r → r < η → γ r ≤ (ρ : ℝ) / 2 := fun r hr_pos hr_lt ↦ by
      have hlt := hη hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt)
      rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hxBar) (min (δBar - δ') (η / 2))
      (lt_min (sub_pos.mpr hδ'lt) (half_pos hη_pos))
    have hΔ_mod : ∀ u ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar u) δBar,
        ∀ x' ∈ Metric.closedBall (xBar u) δBar, ∀ a ∈ A₁,
          dist x x' ≤ min (δBar - δ') (η / 2) →
          Metric.hausdorffEDist (F u x a) (F u x' a) ≤ ENNReal.ofReal ((ρ : ℝ) / 2) :=
      fun u hu x hx x' hx' a ha hxx' ↦ hausdorffEDist_le_of_add_modulus
        (fun z hz z' hz' b hb b' hb' ↦ hcont u hu z hz z' hz' b (hA₁ hb) b' (hA₁ hb'))
        hx hx' ha ha fun hne ↦ by
          rw [dist_self, add_zero] at hne ⊢
          exact hγ_le _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
            (hxx'.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)))
    have h_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        cumVarEpsDelta F xBar A₁ S δ' ε t + cumVarEpsDelta F xBar A S δ ε s ≤
          cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A S δ ε t +
            ENNReal.ofReal (ρ : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε₁_pos)] with ε hε
      have h_t_le : cumVarEpsDelta F xBar A₁ S δ' ε t ≤
          cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A₁ s δ' ε t +
            ENNReal.ofReal (ρ : ℝ) := by
        rw [cumVarEpsDelta_def]; split_ifs
        · simp
        exact iSup₂_le fun Ppart hPpart ↦ partVarSum_le_split_add hs hst ht Ppart hPpart
          (fun u hu v hv huv ↦ (hε₁ u hu v hv
            ((huv.trans hε.2.le).trans_lt (half_lt_self hε₁_pos))).le)
          (min_le_left _ _) hρ hΔ_mod
      calc cumVarEpsDelta F xBar A₁ S δ' ε t + cumVarEpsDelta F xBar A S δ ε s
          ≤ (cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A₁ s δ' ε t +
                ENNReal.ofReal (ρ : ℝ)) + cumVarEpsDelta F xBar A S δ ε s :=
              add_le_add h_t_le le_rfl
        _ ≤ cumVarEpsDelta F xBar A₁ S δ' ε s + (cumVarEpsDelta F xBar A S δ ε s +
                cumVarEpsDelta F xBar A s δ ε t) + ENNReal.ofReal (ρ : ℝ) :=
              (add_le_add (add_le_add (add_le_add le_rfl (cumVarEpsDelta_mono_params F xBar hA₁
                hδ'le (le_rfl : ε ≤ ε) s t)) le_rfl) le_rfl).trans_eq (by ring)
        _ ≤ cumVarEpsDelta F xBar A₁ S δ' ε s + cumVarEpsDelta F xBar A S δ ε t +
              ENNReal.ofReal (ρ : ℝ) :=
              add_le_add (add_le_add le_rfl (cumVarEpsDelta_add_le F xBar A δ ε hs hst)) le_rfl
    simpa only [ENNReal.coe_nnreal_eq] using le_of_tendsto_of_tendsto
      ((tendsto_cumVarEpsDelta F xBar A₁ S δ' t).add (tendsto_cumVarEpsDelta F xBar A S δ s))
      (((tendsto_cumVarEpsDelta F xBar A₁ S δ' s).add
        (tendsto_cumVarEpsDelta F xBar A S δ t)).add tendsto_const_nhds) h_ev
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_δ's.ne, hfin_δt.ne⟩) h_add_le
  rw [ENNReal.toReal_add hfin_δ't.ne hfin_δs.ne,
    ENNReal.toReal_add hfin_δ's.ne hfin_δt.ne] at hreal; linarith

private lemma ennreal_sub_le_of_toReal_sub_le {a b c d : ℝ≥0∞}
    (ha : a < ⊤) (hb : b ≤ a) (hc : c < ⊤) (hd : d ≤ c)
    (hreal : a.toReal - b.toReal ≤ c.toReal - d.toReal) :
    a - b ≤ c - d := by
  rw [← ENNReal.ofReal_toReal ha.ne, ← ENNReal.ofReal_toReal (lt_of_le_of_lt hb ha).ne,
    ← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_toReal (lt_of_le_of_lt hd hc).ne,
    ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Extended-real parameter-monotonicity increment inequality for `0 < δ' < δBar` and
`δ' ≤ δ ≤ δBar`. -/
theorem cumVarDelta_sub_le_of_subset {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A₁ A : Set P}
    {S δ' δ δBar s t T : ℝ} {γ : ℝ → ℝ}
    (hA₁ : A₁ ⊆ A) (hxBar : ContinuousOn xBar (Icc S T))
    (hδ'lt : δ' < δBar) (hδ'le : δ' ≤ δ) (hδle : δ ≤ δBar)
    (hs : S ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVarDelta F xBar A₁ S δ' t - cumVarDelta F xBar A₁ S δ' s ≤
      cumVarDelta F xBar A S δ t - cumVarDelta F xBar A S δ s :=
  ennreal_sub_le_of_toReal_sub_le
    (lt_of_le_of_lt (cumVarDelta_mono_params F xBar hA₁ (hδ'le.trans hδle) S t)
      (HasBoundedVariationAlong.cumVarDelta_lt_top hfin le_rfl ⟨hs.trans hst, ht⟩))
    (cumVarDelta_monotoneOn F xBar A₁ S δ' hs (hs.trans hst) hst)
    (HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδle ⟨hs.trans hst, ht⟩)
    (cumVarDelta_monotoneOn F xBar A S δ hs (hs.trans hst) hst)
    (toReal_cumVarDelta_sub_le_of_subset hA₁ hxBar hδ'lt hδ'le hδle hs hst ht hfin hcont hγ_lim)

/-- Real-valued comparison between cumulative variation increments and `δ'`-perturbed increments.
-/
theorem toReal_cumVar_sub_le_cumVarDelta_sub {E P V : Type*} [NormedAddCommGroup E]
    [MetricSpace P] [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S δ' δBar s t T : ℝ} {γ : ℝ → ℝ}
    (hxBar : ContinuousOn xBar (Icc S T))
    (hδ'pos : 0 < δ') (hδ'le : δ' ≤ δBar)
    (hs : S ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    (cumVar F xBar A S t).toReal - (cumVar F xBar A S s).toReal ≤
      (cumVarDelta F xBar A S δ' t).toReal - (cumVarDelta F xBar A S δ' s).toReal := by
  have hfin_δ't := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ'le ⟨hs.trans hst, ht⟩
  have hfin_δ's := HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ'le ⟨hs, hst.trans ht⟩
  refine le_of_tendsto ((tendsto_toReal_cumVarDelta hδ'pos hfin_δ't).sub
    (tendsto_toReal_cumVarDelta hδ'pos hfin_δ's)) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ'pos] with δ'' hδ''
  exact toReal_cumVarDelta_sub_le_of_subset Subset.rfl hxBar (hδ''.2.trans_le hδ'le)
    hδ''.2.le hδ'le hs hst ht hfin hcont hγ_lim

/-- Extended-real comparison between cumulative variation increments and `δ'`-perturbed
increments. -/
theorem cumVar_sub_le_cumVarDelta_sub {E P V : Type*} [NormedAddCommGroup E] [MetricSpace P]
    [NormedAddCommGroup V] {F : ℝ → E → P → Set V} {xBar : ℝ → E} {A : Set P}
    {S δ' δBar s t T : ℝ} {γ : ℝ → ℝ}
    (hxBar : ContinuousOn xBar (Icc S T))
    (hδ'pos : 0 < δ') (hδ'le : δ' ≤ δBar)
    (hs : S ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hfin : cumVarDelta F xBar A S δBar T < ⊤)
    (hcont : ∀ t ∈ Icc S T, ∀ x ∈ Metric.closedBall (xBar t) δBar,
      ∀ x' ∈ Metric.closedBall (xBar t) δBar, ∀ a ∈ A, ∀ a' ∈ A,
        F t x a ⊆ F t x' a' + Metric.closedBall (0 : V) (γ (dist x x' + dist a a')))
    (hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 0)) :
    cumVar F xBar A S t - cumVar F xBar A S s ≤
      cumVarDelta F xBar A S δ' t - cumVarDelta F xBar A S δ' s :=
  ennreal_sub_le_of_toReal_sub_le
    ((cumVar_le_cumVarDelta F xBar A S hδ'pos t).trans_lt
      (HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ'le ⟨hs.trans hst, ht⟩))
    (cumVar_monotoneOn F xBar A S hs (hs.trans hst) hst)
    (HasBoundedVariationAlong.cumVarDelta_lt_top hfin hδ'le ⟨hs.trans hst, ht⟩)
    (cumVarDelta_monotoneOn F xBar A S δ' hs (hs.trans hst) hst)
    (toReal_cumVar_sub_le_cumVarDelta_sub hxBar hδ'pos hδ'le hs hst ht hfin hcont hγ_lim)

end PropTwo

/-! ### 4. Boundary counterexample at `δ' = δ = δBar` -/

section BoundaryCounterexample

/-- Boundary counterexample multifunction showing failure of parameter monotonicity when
`δ' = δ = δBar`. -/
def counterexampleMF (t x a : ℝ) : Set ℝ :=
  if a = 0 ∧ t < 1 ∧ 2 < x then {1} else if a ≠ 0 ∧ 1 ≤ t then {2} else {0}

theorem counterexampleMF_def (t x a : ℝ) :
    counterexampleMF t x a =
      if a = 0 ∧ t < 1 ∧ 2 < x then {1} else if a ≠ 0 ∧ 1 ≤ t then {2} else {0} := by
  rw [counterexampleMF]

/-- Modulus of continuity `r ↦ 2 * min r 1` for `counterexampleMF`. -/
def counterexampleModulus (r : ℝ) : ℝ := 2 * min r 1

theorem counterexampleModulus_def (r : ℝ) : counterexampleModulus r = 2 * min r 1 := by
  rw [counterexampleModulus]

private lemma counterexampleMF_mem_012 (t x a : ℝ) :
    counterexampleMF t x a = {1} ∨ counterexampleMF t x a = {2} ∨
      counterexampleMF t x a = {0} := by
  rw [counterexampleMF_def]; split_ifs <;> simp

private lemma counterexampleMF_zero_mem_01 (t x : ℝ) :
    counterexampleMF t x 0 = {1} ∨ counterexampleMF t x 0 = {0} := by
  rw [counterexampleMF_def]; by_cases h : t < 1 ∧ 2 < x <;> simp [h]

private lemma counterexampleMF_zero_eq_zero_of_le {t x : ℝ} (h : ¬ (t < 1 ∧ 2 < x)) :
    counterexampleMF t x 0 = {0} := by
  rw [counterexampleMF_def]; simp [h]

private lemma counterexampleMF_one_eq (t x : ℝ) :
    counterexampleMF t x 1 = if 1 ≤ t then {2} else {0} := by
  rw [counterexampleMF_def]; simp

private lemma exists_split_index_one {t : ℝ} (ht1 : 1 ≤ t) (Ppart : IntervalPartition 0 t) :
    ∃ i : Fin Ppart.n, Ppart.pts i.castSucc < 1 ∧ 1 ≤ Ppart.pts i.succ := by
  have hn_pos : 0 < Ppart.n := by
    by_contra h0
    have hlast := Ppart.pts_last
    rw [show Fin.last Ppart.n = 0 from Fin.ext (by simp [Nat.eq_zero_of_not_pos h0]),
      Ppart.pts_zero] at hlast
    linarith
  let idxSet := Finset.univ.filter fun j : Fin Ppart.n ↦ Ppart.pts j.castSucc < 1
  have hidx_ne : idxSet.Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change Ppart.pts 0 < 1; rw [Ppart.pts_zero]; norm_num⟩⟩
  let i := idxSet.max' hidx_ne
  refine ⟨i, (Finset.mem_filter.mp (idxSet.max'_mem hidx_ne)).2, ?_⟩
  by_cases hlast : i.1 + 1 = Ppart.n
  · rwa [show i.succ = Fin.last Ppart.n from Fin.ext (by simp [Fin.val_succ, hlast]),
      Ppart.pts_last]
  · let j : Fin Ppart.n := ⟨i.1 + 1, Nat.lt_of_le_of_ne i.isLt hlast⟩
    exact not_lt.mp fun hlt ↦ not_lt_of_ge (idxSet.le_max' j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hlt⟩)) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))

private lemma counterexampleMF_zero_eq_of_off_split {t : ℝ} (Ppart : IntervalPartition 0 t)
    {i j : Fin Ppart.n} (hij : j ≠ i) (hi_lt : Ppart.pts i.castSucc < 1)
    (hi_ge : 1 ≤ Ppart.pts i.succ) {x : ℝ}
    (hx : x ∈ trajectoryTube id (Ppart.pts j.castSucc) (Ppart.pts j.succ) 1) :
    counterexampleMF (Ppart.pts j.succ) x 0 = {0} ∧
      counterexampleMF (Ppart.pts j.castSucc) x 0 = {0} := by
  rcases lt_or_gt_of_ne hij with hji | hij_gt
  · have hlt1 := (Ppart.monotone (show j.succ ≤ i.castSucc from hji)).trans_lt hi_lt
    obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
    have hxs' := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hxs)
    have hx_le : x ≤ 2 := by linarith [hs.2, hlt1, hxs'.2]
    exact ⟨counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith),
      counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith)⟩
  · have hge0 := hi_ge.trans (Ppart.monotone (show i.succ ≤ j.castSucc from hij_gt))
    have hge1 := hge0.trans (Ppart.step_lt j).le
    exact ⟨counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith),
      counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith)⟩

private lemma cumVarDelta_counterexample_eq_of_eps {A : Set ℝ} {t : ℝ} {v : ℝ≥0∞}
    (heps : ∀ ε > 0, cumVarEpsDelta counterexampleMF id A 0 1 ε t = v) :
    cumVarDelta counterexampleMF id A 0 1 t = v := by
  rw [cumVarDelta_def]
  exact le_antisymm ((iInf₂_le (1 : ℝ) one_pos).trans (by rw [heps 1 one_pos]))
    (le_iInf₂ fun ε hε ↦ by rw [heps ε hε])

private lemma partVarSum_counterexample_A_eq_two {t : ℝ} (ht1 : 1 ≤ t)
    (Ppart : IntervalPartition 0 t) :
    partVarSum counterexampleMF id ({0, 1} : Set ℝ) 1 Ppart = 2 := by
  obtain ⟨i, hi_lt, hi_ge⟩ := exists_split_index_one ht1 Ppart
  have hterm : ∀ j : Fin Ppart.n,
      (⨆ x ∈ trajectoryTube id (Ppart.pts j.castSucc) (Ppart.pts j.succ) 1,
        ⨆ a ∈ ({0, 1} : Set ℝ),
          Metric.hausdorffEDist (counterexampleMF (Ppart.pts j.succ) x a)
            (counterexampleMF (Ppart.pts j.castSucc) x a)) = if j = i then 2 else 0 := by
    intro j; by_cases hj : j = i
    · subst j; rw [ite_eq_left rfl]
      refine le_antisymm (iSup₂_le fun x _ ↦ iSup₂_le fun a ha ↦ ?_) ?_
      · rcases ha with rfl | rfl
        · rcases counterexampleMF_zero_mem_01 (Ppart.pts i.succ) x with h1 | h1 <;>
            rcases counterexampleMF_zero_mem_01 (Ppart.pts i.castSucc) x with h2 | h2 <;>
            rw [h1, h2, Metric.hausdorffEDist_singleton, edist_dist, Real.dist_eq] <;> norm_num
        · rw [counterexampleMF_one_eq, counterexampleMF_one_eq, ite_eq_left hi_ge,
            ite_eq_right (not_le_of_gt hi_lt), Metric.hausdorffEDist_singleton, edist_dist,
            Real.dist_eq]; norm_num
      · have hx_mem : Ppart.pts i.castSucc ∈
            trajectoryTube id (Ppart.pts i.castSucc) (Ppart.pts i.succ) 1 :=
          closedBall_subset_trajectoryTube (xBar := id)
            (left_mem_Icc.mpr (Ppart.step_lt i).le) 1 (Metric.mem_closedBall_self zero_le_one)
        refine le_iSup₂_of_le (Ppart.pts i.castSucc) hx_mem (le_iSup₂_of_le (1 : ℝ) (by simp) ?_)
        rw [counterexampleMF_one_eq, counterexampleMF_one_eq, ite_eq_left hi_ge,
          ite_eq_right (not_le_of_gt hi_lt), Metric.hausdorffEDist_singleton, edist_dist,
          Real.dist_eq]; norm_num
    · rw [ite_eq_right hj]; simp only [ENNReal.iSup_eq_zero]; intro x hx a ha
      rcases ha with rfl | rfl
      · obtain ⟨h1, h2⟩ := counterexampleMF_zero_eq_of_off_split Ppart hj hi_lt hi_ge hx
        rw [h1, h2, Metric.hausdorffEDist_self]
      · rcases lt_or_gt_of_ne hj with hji | hij_gt
        · have hlt1 := (Ppart.monotone (show j.succ ≤ i.castSucc from hji)).trans_lt hi_lt
          rw [counterexampleMF_one_eq, counterexampleMF_one_eq, ite_eq_right (not_le_of_gt hlt1),
            ite_eq_right (not_le_of_gt ((Ppart.step_lt j).trans hlt1)),
            Metric.hausdorffEDist_self]
        · have hge0 := hi_ge.trans (Ppart.monotone (show i.succ ≤ j.castSucc from hij_gt))
          rw [counterexampleMF_one_eq, counterexampleMF_one_eq,
            ite_eq_left (hge0.trans (Ppart.step_lt j).le), ite_eq_left hge0,
            Metric.hausdorffEDist_self]
  rw [partVarSum_def]; simp_rw [hterm]; simp

private lemma cumVarDelta_counterexample_A_eq_two {t : ℝ} (ht_pos : 0 < t) (ht1 : 1 ≤ t) :
    cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 t = 2 :=
  cumVarDelta_counterexample_eq_of_eps fun ε hε ↦ by
    rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ ht_pos]
    refine le_antisymm (iSup₂_le fun P _ ↦ ?_) ?_
    · rw [partVarSum_counterexample_A_eq_two ht1 P]
    · obtain ⟨P, hP⟩ := IntervalPartition.exists_mesh_le ht_pos.le hε
      exact le_iSup₂_of_le P hP (by rw [partVarSum_counterexample_A_eq_two ht1 P])

private lemma partVarSum_counterexample_A1_le_one (Ppart : IntervalPartition 0 2) :
    partVarSum counterexampleMF id ({0} : Set ℝ) 1 Ppart ≤ 1 := by
  obtain ⟨i, hi_lt, hi_ge⟩ := exists_split_index_one (by norm_num) Ppart
  have hterm : ∀ j : Fin Ppart.n,
      (⨆ x ∈ trajectoryTube id (Ppart.pts j.castSucc) (Ppart.pts j.succ) 1,
        ⨆ a ∈ ({0} : Set ℝ),
          Metric.hausdorffEDist (counterexampleMF (Ppart.pts j.succ) x a)
            (counterexampleMF (Ppart.pts j.castSucc) x a)) ≤ if j = i then 1 else 0 := by
    intro j; by_cases hj : j = i
    · subst j; rw [ite_eq_left rfl]
      refine iSup₂_le fun x _ ↦ iSup₂_le fun a ha ↦ ?_; rw [mem_singleton_iff.mp ha]
      rcases counterexampleMF_zero_mem_01 (Ppart.pts i.succ) x with h1 | h1 <;>
        rcases counterexampleMF_zero_mem_01 (Ppart.pts i.castSucc) x with h2 | h2 <;>
        rw [h1, h2, Metric.hausdorffEDist_singleton, edist_dist, Real.dist_eq] <;> norm_num
    · rw [ite_eq_right hj]; refine iSup₂_le fun x hx ↦ iSup₂_le fun a ha ↦ ?_
      rw [mem_singleton_iff.mp ha]
      obtain ⟨h1, h2⟩ := counterexampleMF_zero_eq_of_off_split Ppart hj hi_lt hi_ge hx
      rw [h1, h2, Metric.hausdorffEDist_self]
  rw [partVarSum_def]; exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp)

private lemma measurableSet_counterexample_ite {P : ℝ → Prop} [DecidablePred P] {u v : ℝ}
    (K : Set ℝ) (hP : MeasurableSet {t : ℝ | P t}) :
    MeasurableSet {t : ℝ | ((if P t then ({u} : Set ℝ) else {v}) ∩ K).Nonempty} := by
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)); split_ifs <;> simp [hu, hv]
  · convert hP; split_ifs with hPt <;> simp [hPt, hu, hv]
  · convert hP.compl; split_ifs with hPt <;> simp [hPt, hu, hv]
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ)); split_ifs <;> simp [hu, hv]

/-- Concrete counterexample showing failure of parameter-monotonicity for cumulative variation
increments when `δ' = δ = δBar` (`A₁ ⊊ A`), while closedness, nonemptiness,
Effros-measurability, uniform boundedness, uniform continuity with modulus `γ`, and bounded
variation along `id` all hold. -/
theorem counterexample_prop_simple_eq_deltaBar :
    IsCompact ({0, 1} : Set ℝ) ∧ ({0} : Set ℝ) ⊆ ({0, 1} : Set ℝ) ∧
    ContinuousOn (id : ℝ → ℝ) (Icc 0 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ∀ x : ℝ, ∀ a ∈ ({0, 1} : Set ℝ),
      IsClosed (counterexampleMF t x a) ∧ (counterexampleMF t x a).Nonempty) ∧
    (∀ x a : ℝ, ∀ K : Set ℝ, IsClosed K →
      MeasurableSet {t : ℝ | (counterexampleMF t x a ∩ K).Nonempty}) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0, 1} : Set ℝ),
      counterexampleMF t x a ⊆ Metric.closedBall (0 : ℝ) 2) ∧
    (∀ r ≥ 0, 0 ≤ counterexampleModulus r) ∧
    Tendsto counterexampleModulus (𝓝[>] 0) (𝓝 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1,
      ∀ x' ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0, 1} : Set ℝ), ∀ a' ∈ ({0, 1} : Set ℝ),
        counterexampleMF t x a ⊆ counterexampleMF t x' a' +
          Metric.closedBall (0 : ℝ) (counterexampleModulus (dist x x' + dist a a'))) ∧
    HasBoundedVariationAlong counterexampleMF id ({0, 1} : Set ℝ) 0 2 ∧
    cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 2 = 2 ∧
    cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 2 < ⊤ ∧
    cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 2 -
      cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 1 = 0 ∧
    cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 2 -
      cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 1 = 1 ∧
    cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 2 -
      cumVarDelta counterexampleMF id ({0, 1} : Set ℝ) 0 1 1 <
      cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 2 -
        cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 1 := by
  have hc1_cl : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x : ℝ, ∀ a ∈ ({0, 1} : Set ℝ),
      IsClosed (counterexampleMF t x a) ∧ (counterexampleMF t x a).Nonempty := fun t _ x a _ ↦ by
    rcases counterexampleMF_mem_012 t x a with h | h | h <;> simp [h, singleton_nonempty]
  have hc1_meas : ∀ x a : ℝ, ∀ K : Set ℝ, IsClosed K →
      MeasurableSet {t : ℝ | (counterexampleMF t x a ∩ K).Nonempty} := fun x a K _ ↦ by
    by_cases ha0 : a = 0
    · subst ha0; by_cases hx2 : 2 < x
      · simp_rw [show ∀ t, counterexampleMF t x 0 = if t < 1 then {1} else {0} from fun t ↦ by
          rw [counterexampleMF_def]; by_cases ht1 : t < 1 <;> simp [hx2, ht1]]
        exact measurableSet_counterexample_ite K measurableSet_Iio
      · simp_rw [show ∀ t, counterexampleMF t x 0 = {0} from fun t ↦
          counterexampleMF_zero_eq_zero_of_le fun h ↦ hx2 h.2]
        by_cases h0K : (0 : ℝ) ∈ K <;> simp [h0K]
    · simp_rw [show ∀ t, counterexampleMF t x a = if 1 ≤ t then {2} else {0} from fun t ↦ by
        rw [counterexampleMF_def]; by_cases ht1 : 1 ≤ t <;> simp [ha0, ht1]]
      exact measurableSet_counterexample_ite K measurableSet_Ici
  have hc1_bdd : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0, 1} : Set ℝ),
      counterexampleMF t x a ⊆ Metric.closedBall (0 : ℝ) 2 := fun t _ x _ a _ ↦ by
    rcases counterexampleMF_mem_012 t x a with h | h | h <;> rw [h] <;>
      simp [Metric.closedBall, Real.dist_eq]
  have hγ_nn : ∀ r ≥ 0, 0 ≤ counterexampleModulus r := fun _ _ ↦ by
    rw [counterexampleModulus_def]; positivity
  have hγ_lim : Tendsto counterexampleModulus (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous counterexampleModulus := by
      rw [show counterexampleModulus = fun r ↦ 2 * min r 1 from funext counterexampleModulus_def]
      fun_prop
    simpa [counterexampleModulus_def] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hc2 : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x ∈ Metric.closedBall (id t) 1,
      ∀ x' ∈ Metric.closedBall (id t) 1, ∀ a ∈ ({0, 1} : Set ℝ), ∀ a' ∈ ({0, 1} : Set ℝ),
        counterexampleMF t x a ⊆ counterexampleMF t x' a' +
          Metric.closedBall (0 : ℝ) (counterexampleModulus (dist x x' + dist a a')) := by
    intro t _ x hx x' hx' a ha a' ha'
    by_cases haa' : a = a'
    · subst haa'
      have h_eq : counterexampleMF t x a = counterexampleMF t x' a := by
        rcases ha with rfl | rfl
        · have hbd : ∀ z ∈ Metric.closedBall (id t) 1, ¬ (t < 1 ∧ 2 < z) := fun z hz hlt ↦ by
            have hz' := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hz)
            linarith [hz'.2, hlt.1, hlt.2]
          rw [counterexampleMF_zero_eq_zero_of_le (hbd x hx),
            counterexampleMF_zero_eq_zero_of_le (hbd x' hx')]
        · rw [counterexampleMF_one_eq, counterexampleMF_one_eq]
      rw [h_eq]; exact fun y hy ↦
        ⟨y, hy, 0, Metric.mem_closedBall_self (hγ_nn _ (by positivity)), add_zero y⟩
    · have hda : dist a a' = 1 := by
        rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> simp_all [Real.dist_eq]
      rw [show counterexampleModulus (dist x x' + dist a a') = 2 by
        rw [counterexampleModulus_def, hda,
          min_eq_right (by linarith [dist_nonneg (x := x) (y := x')])]; norm_num]
      intro y hy
      rcases counterexampleMF_mem_012 t x a with h1 | h1 | h1 <;>
        rcases counterexampleMF_mem_012 t x' a' with h2 | h2 | h2 <;>
        rw [h1] at hy <;> rw [h2]
      all_goals
        obtain rfl := mem_singleton_iff.mp hy
        refine ⟨_, mem_singleton _, _ - _, ?_, add_sub_cancel _ _⟩
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]; norm_num
  have hcumA1 := cumVarDelta_counterexample_A_eq_two zero_lt_one le_rfl
  have hcumA2 := cumVarDelta_counterexample_A_eq_two (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hbv : HasBoundedVariationAlong counterexampleMF id ({0, 1} : Set ℝ) 0 2 :=
    (hasBoundedVariationAlong_iff _ _ _ _ _).mpr
      ((cumVar_le_cumVarDelta _ _ _ _ one_pos 2).trans_lt (by rw [hcumA2]; norm_num))
  have hcumA1_1 : cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 1 = 0 :=
    cumVarDelta_counterexample_eq_of_eps fun ε _ ↦ by
      rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ zero_lt_one]
      refine le_antisymm (iSup₂_le fun Ppart _ ↦ le_of_eq ?_) bot_le
      rw [partVarSum_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [ENNReal.iSup_eq_zero]; intro x hx a ha; rw [mem_singleton_iff.mp ha]
      obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
      have hxs' := abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hxs)
      have hx_le : x ≤ 2 := by linarith [hs.2, (Ppart.pts_mem_Icc j.succ).2, hxs'.2]
      rw [counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith),
        counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith), Metric.hausdorffEDist_self]
  have hcumA1_2 : cumVarDelta counterexampleMF id ({0} : Set ℝ) 0 1 2 = 1 :=
    cumVarDelta_counterexample_eq_of_eps fun ε hε ↦ by
      rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ (by norm_num : (0 : ℝ) < 2)]
      refine le_antisymm (iSup₂_le fun Ppart _ ↦ partVarSum_counterexample_A1_le_one Ppart) ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
      let N : ℕ := 2 * (k + 1) + 1; have hN_pos : 0 < N := by omega
      let Ppart := IntervalPartition.uniform (by norm_num : (0 : ℝ) < 2) N hN_pos
      have hmesh : Ppart.mesh ≤ ε := by
        rw [IntervalPartition.mesh_uniform (by norm_num : (0 : ℝ) < 2) hN_pos]
        have hN_real : (2 : ℝ) / ε < (N : ℝ) := hk.trans (by exact_mod_cast (by omega : k < N))
        rw [div_lt_iff₀ hε] at hN_real
        exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith)
      refine le_iSup₂_of_le Ppart hmesh ?_
      let idx : Fin Ppart.n := ⟨k + 1, by change k + 1 < N; omega⟩
      have hN_cast : (N : ℝ) = 2 * ((k : ℝ) + 1) + 1 := by push_cast [N]; ring
      have h_lt : Ppart.pts idx.castSucc < 1 := by
        change (if idx.1 = N then (2 : ℝ) else 0 + (idx.1 : ℝ) / N * (2 - 0)) < 1
        rw [ite_eq_right (by simp [idx, N]; omega), zero_add, sub_zero, div_mul_eq_mul_div,
          div_lt_one (Nat.cast_pos.mpr hN_pos)]; simp only [idx]; push_cast; linarith
      have h_gt : 1 < Ppart.pts idx.succ := by
        change 1 < (if idx.1 + 1 = N then (2 : ℝ) else 0 + ((idx.1 + 1 : ℕ) : ℝ) / N * (2 - 0))
        rw [ite_eq_right (by simp [idx, N]), zero_add, sub_zero, div_mul_eq_mul_div,
          one_lt_div (Nat.cast_pos.mpr hN_pos)]; simp only [idx]; push_cast; linarith
      let x₀ : ℝ := Ppart.pts idx.succ + 1
      have hx₀_tube : x₀ ∈ trajectoryTube id (Ppart.pts idx.castSucc) (Ppart.pts idx.succ) 1 :=
        closedBall_subset_trajectoryTube (xBar := id)
          (right_mem_Icc.mpr (Ppart.step_lt idx).le) 1
          (Metric.mem_closedBall.mpr (by simp [x₀, Real.dist_eq]))
      let g : Fin Ppart.n → ℝ≥0∞ := fun j ↦
        ⨆ x ∈ trajectoryTube id (Ppart.pts j.castSucc) (Ppart.pts j.succ) 1,
          ⨆ a ∈ ({0} : Set ℝ), Metric.hausdorffEDist
            (counterexampleMF (Ppart.pts j.succ) x a)
            (counterexampleMF (Ppart.pts j.castSucc) x a)
      calc (1 : ℝ≥0∞) ≤ g idx := by
            refine le_iSup₂_of_le x₀ hx₀_tube (le_iSup₂_of_le (0 : ℝ) (mem_singleton (0 : ℝ)) ?_)
            rw [counterexampleMF_zero_eq_zero_of_le (fun h ↦ by linarith), counterexampleMF_def,
              ite_eq_left ⟨rfl, h_lt, by linarith⟩, Metric.hausdorffEDist_singleton, edist_dist,
              Real.dist_eq]; norm_num
        _ ≤ partVarSum counterexampleMF id ({0} : Set ℝ) 1 Ppart := by
            rw [partVarSum_def]
            exact Finset.single_le_sum (f := g) (fun _ _ ↦ zero_le) (Finset.mem_univ idx)
  refine ⟨(Set.finite_singleton 1 |>.insert 0).isCompact, by simp, continuousOn_id, hc1_cl,
    hc1_meas, hc1_bdd, hγ_nn, hγ_lim, hc2, hbv, hcumA2, by rw [hcumA2]; norm_num,
    by rw [hcumA2, hcumA1]; norm_num, by rw [hcumA1_2, hcumA1_1]; norm_num,
    by rw [hcumA2, hcumA1, hcumA1_2, hcumA1_1]; norm_num⟩

end BoundaryCounterexample

end
end
end Papers.arxiv_1411_0155
