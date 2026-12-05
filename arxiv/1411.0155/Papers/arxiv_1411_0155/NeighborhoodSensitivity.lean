module

public import Papers.arxiv_1411_0155.OneSidedSensitivity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighborhood Delay Sensitivity Along Perturbed Trajectories

Repairs the neighborhood-of-`0` claims of Proposition `\ref{5.1}` from R. B. Vinter,
*Multifunctions of Bounded Variation* (`arXiv:1411.0155v1`, `CC0 1.0`), building on
`Papers.«arxiv-1411.0155».OneSidedSensitivity`:

1. Congruence of `partialVarMeasure` under agreement of `m` and `x̄` on `[S, T]`
   (`partialVarMeasure_congr_Icc`).
2. Repaired neighborhood-of-`0` one-sided sensitivity theorems evaluated along the perturbed state
   trajectory `x^h`:
   - `exists_pos_incremental_oneSided_deriv`: incremental one-sided derivatives of `d ↦ J((u^h)^d)`
     at `d = 0` for all `h ∈ [-hBar, hBar]`, together with bounded variation of `m^h` and `D_x m^h`
     along `x^h`.
   - `exists_pos_outward_oneSided_deriv`: outward one-sided derivatives of `h' ↦ J(u^{h'})` at
     `h ∈ [-hBar, hBar]` (`h' ↓ h` for `h ≥ 0` and `h' ↑ h` for `h ≤ 0`).
   - `exists_pos_const_endpoints_oneSided_deriv` and `exists_pos_const_endpoints_hasDerivAt`: full
     two-sided one-sided and Fréchet differentiability in a neighborhood of `0` when `ū` is
     constant on neighborhoods of the endpoints `S` and `T`.
3. Non-degenerate bang-bang witness `bangBang_sensitivity_nondegenerate` jointly inhabiting all
   hypotheses of `exists_pos_const_endpoints_hasDerivAt` with a discontinuous switching control
   `ū` and strictly non-zero derivative `2 ≠ 0` on `(-1/2, 1/2)`.

Counterexamples refuting the literal `h ≠ 0` claims of Proposition `\ref{5.1}` (both evaluation
along `x̄` and loss of differentiability / left-derivative failure due to clamping when `ū` is
merely continuous at `S` and `T`) are formalized in
`Papers.«arxiv-1411.0155».Prop51Counterexamples`.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1411.0155».partialVarMeasure_congr_Icc`
- `Papers.«arxiv-1411.0155».exists_pos_incremental_oneSided_deriv`
- `Papers.«arxiv-1411.0155».exists_pos_outward_oneSided_deriv`
- `Papers.«arxiv-1411.0155».exists_pos_const_endpoints_oneSided_deriv`
- `Papers.«arxiv-1411.0155».exists_pos_const_endpoints_hasDerivAt`
- `Papers.«arxiv-1411.0155».bangBang_sensitivity_nondegenerate`

## Source correspondence

- `main.tex` (Section 5, lines 1594–1638, Proposition `\ref{5.1}`,
  Eqs. `\eqref{sensitivity_1}`–`\eqref{sensitivity_3}`): sharp neighborhood-of-`0` repairs along
  `x^h` (`exists_pos_incremental_oneSided_deriv`, `exists_pos_outward_oneSided_deriv`,
  `exists_pos_const_endpoints_oneSided_deriv`, `exists_pos_const_endpoints_hasDerivAt`).

## Formalization notes

See `Papers.«arxiv-1411.0155».Prop51Counterexamples` and `README.md#formalization-notes` for the two
`h ≠ 0` discrepancies in Proposition 5.1(b)–(c).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_1411_0155

/-! ### 1. Congruence of variation functionals and `partialVarMeasure` on `[S, T]` -/

section MeasureCongr

private lemma trajectoryTube_congr_Icc {X : Type*} [PseudoMetricSpace X]
    {x₁ x₂ : ℝ → X} {S T a b : ℝ} (hx : EqOn x₁ x₂ (Icc S T))
    (ha : S ≤ a) (hb : b ≤ T) (δ : ℝ) :
    trajectoryTube x₁ a b δ = trajectoryTube x₂ a b δ := by
  ext y; simp only [mem_trajectoryTube]
  refine ⟨fun ⟨s, hs, hys⟩ ↦ ?_, fun ⟨s, hs, hys⟩ ↦ ?_⟩
  · exact ⟨s, hs, hx ⟨ha.trans hs.1, hs.2.trans hb⟩ ▸ hys⟩
  · exact ⟨s, hs, hx ⟨ha.trans hs.1, hs.2.trans hb⟩ ▸ hys⟩

private lemma partVarSum_congr_Icc {X P V : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace V]
    {F₁ F₂ : ℝ → X → P → Set V} {x₁ x₂ : ℝ → X} {A : Set P} {S t T : ℝ}
    (hF : ∀ s ∈ Icc S T, ∀ x a, F₁ s x a = F₂ s x a) (hx : EqOn x₁ x₂ (Icc S T))
    (ht : t ≤ T) (δ : ℝ) (Ppart : IntervalPartition S t) :
    partVarSum F₁ x₁ A δ Ppart = partVarSum F₂ x₂ A δ Ppart := by
  rw [partVarSum_def, partVarSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := Ppart.pts_mem_Icc i.castSucc
  have hs := Ppart.pts_mem_Icc i.succ
  rw [trajectoryTube_congr_Icc hx hc.1 (hs.2.trans ht) δ]
  congr 1; ext x; congr 1; ext _; congr 1; ext a; congr 1; ext _
  rw [hF _ ⟨hs.1, hs.2.trans ht⟩, hF _ ⟨hc.1, hc.2.trans ht⟩]

private lemma cumVarEpsDelta_congr_Icc {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] {F₁ F₂ : ℝ → X → P → Set V} {x₁ x₂ : ℝ → X} {A : Set P}
    {S t T : ℝ} (hF : ∀ s ∈ Icc S T, ∀ x a, F₁ s x a = F₂ s x a) (hx : EqOn x₁ x₂ (Icc S T))
    (ht : t ≤ T) (δ ε : ℝ) :
    cumVarEpsDelta F₁ x₁ A S δ ε t = cumVarEpsDelta F₂ x₂ A S δ ε t := by
  rw [cumVarEpsDelta_def, cumVarEpsDelta_def]
  split_ifs with hle
  · rfl
  · refine iSup_congr fun Ppart ↦ iSup_congr fun _ ↦ ?_
    exact partVarSum_congr_Icc hF hx ht δ Ppart

private lemma cumVarDelta_congr_Icc {X P V : Type*} [PseudoMetricSpace X]
    [PseudoEMetricSpace V] {F₁ F₂ : ℝ → X → P → Set V} {x₁ x₂ : ℝ → X} {A : Set P}
    {S t T : ℝ} (hF : ∀ s ∈ Icc S T, ∀ x a, F₁ s x a = F₂ s x a) (hx : EqOn x₁ x₂ (Icc S T))
    (ht : t ≤ T) (δ : ℝ) :
    cumVarDelta F₁ x₁ A S δ t = cumVarDelta F₂ x₂ A S δ t := by
  rw [cumVarDelta_def, cumVarDelta_def]
  exact iInf_congr fun ε ↦ iInf_congr fun _ ↦ cumVarEpsDelta_congr_Icc hF hx ht δ ε

private lemma cumVar_congr_Icc {X P V : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace V]
    {F₁ F₂ : ℝ → X → P → Set V} {x₁ x₂ : ℝ → X} {A : Set P} {S t T : ℝ}
    (hF : ∀ s ∈ Icc S T, ∀ x a, F₁ s x a = F₂ s x a) (hx : EqOn x₁ x₂ (Icc S T))
    (ht : t ≤ T) :
    cumVar F₁ x₁ A S t = cumVar F₂ x₂ A S t := by
  rw [cumVar_def, cumVar_def]
  exact iInf_congr fun δ ↦ iInf_congr fun _ ↦ cumVarDelta_congr_Icc hF hx ht δ

/-- Congruence of `partialVarMeasure` when `m₁`, `m₂` and `x₁`, `x₂` agree on `Icc S T`. -/
theorem partialVarMeasure_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {m₁ m₂ : ℝ → E → EuclideanSpace ℝ (Fin r)} {x₁ x₂ : ℝ → E} {S T : ℝ}
    (hm : ∀ t ∈ Icc S T, ∀ x, m₁ t x = m₂ t x) (hx : EqOn x₁ x₂ (Icc S T)) :
    partialVarMeasure m₁ x₁ S T = partialVarMeasure m₂ x₂ S T := by
  have hm_fun : ∀ t ∈ Icc S T, m₁ t = m₂ t := fun t ht ↦ funext (hm t ht)
  have hcond_iff : (ContinuousOn x₁ (Icc S T) ∧
        (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₁ t) (Metric.ball (x₁ t) δ')) ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₁ t x}) x₁ univ S T ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₁ t) x}) x₁ univ S T ∧
        S < T) ↔
      (ContinuousOn x₂ (Icc S T) ∧
        (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₂ t) (Metric.ball (x₂ t) δ')) ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₂ t x}) x₂ univ S T ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₂ t) x}) x₂ univ S T ∧
        S < T) := by
    have h1 : ContinuousOn x₁ (Icc S T) ↔ ContinuousOn x₂ (Icc S T) :=
      ⟨fun hc ↦ hc.congr fun t ht ↦ (hx ht).symm, fun hc ↦ hc.congr fun t ht ↦ hx ht⟩
    have h2 : (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₁ t) (Metric.ball (x₁ t) δ')) ↔
        (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₂ t) (Metric.ball (x₂ t) δ')) := by
      refine exists_congr fun δ' ↦ and_congr_right fun _ ↦
        forall₂_congr fun t ht ↦ ?_
      rw [hm_fun t ht, hx ht]
    have h3 : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₁ t x}) x₁ univ S T ↔
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₂ t x}) x₂ univ S T := by
      simp_rw [hasBoundedVariationAlong_iff]
      rw [cumVar_congr_Icc (fun s hs x _ ↦ congrArg singleton (hm s hs x)) hx le_rfl]
    have h4 : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₁ t) x}) x₁ univ S T ↔
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₂ t) x}) x₂ univ S T := by
      simp_rw [hasBoundedVariationAlong_iff]
      rw [cumVar_congr_Icc (fun s hs x _ ↦ by rw [hm_fun s hs]) hx le_rfl]
    exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 Iff.rfl)))
  by_cases hcond : ContinuousOn x₁ (Icc S T) ∧
      (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₁ t) (Metric.ball (x₁ t) δ')) ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₁ t x}) x₁ univ S T ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₁ t) x}) x₁ univ S T ∧
      S < T
  · obtain ⟨hx₁, ⟨δ', hδ', hm₁_c1⟩, hm₁_bv, hDm₁_bv, hST⟩ := hcond
    have hcond₂ := hcond_iff.mp ⟨hx₁, ⟨δ', hδ', hm₁_c1⟩, hm₁_bv, hDm₁_bv, hST⟩
    obtain ⟨hx₂, ⟨δ₂', hδ₂', hm₂_c1⟩, hm₂_bv, hDm₂_bv, _⟩ := hcond₂
    let Pu : ℕ → IntervalPartition S T :=
      fun j ↦ IntervalPartition.uniform hST (j + 1) (Nat.succ_pos j)
    have ht1 := tendsto_pairVecMeasure_partialVarMeasure m₁ x₁ hx₁ hδ' hm₁_c1 hm₁_bv hDm₁_bv
      Pu (tendsto_mesh_uniform hST) (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
      (fun j i ↦ x₁ ((Pu j).pts i.castSucc))
      (fun j i ↦ mem_trajectoryTube.mpr
        ⟨(Pu j).pts i.castSucc, ⟨le_rfl, ((Pu j).step_lt i).le⟩, by simp⟩)
    have hdisc : ∀ j,
        discretePartialMeasure m₁ (Pu j) (fun i ↦ x₁ ((Pu j).pts i.castSucc)) =
        discretePartialMeasure m₂ (Pu j) (fun i ↦ x₂ ((Pu j).pts i.castSucc)) := fun j ↦ by
      funext k; simp only [discretePartialMeasure_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := (Pu j).pts_mem_Icc i.castSucc
      have hs := (Pu j).pts_mem_Icc i.succ
      rw [hx hc, hm _ hs, hm _ hc]
    exact partialVarMeasure_unique m₂ x₂ hx₂ hδ₂' hm₂_c1 hm₂_bv hDm₂_bv Pu
      (tendsto_mesh_uniform hST) (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
      (fun j i ↦ x₂ ((Pu j).pts i.castSucc))
      (fun j i ↦ mem_trajectoryTube.mpr
        ⟨(Pu j).pts i.castSucc, ⟨le_rfl, ((Pu j).step_lt i).le⟩, by simp⟩)
      (fun g ↦ by simpa only [hdisc] using ht1 g)
  · have hnot₂ : ¬ (ContinuousOn x₂ (Icc S T) ∧
        (∃ δ' > 0, ∀ t ∈ Icc S T, ContDiffOn ℝ 1 (m₂ t) (Metric.ball (x₂ t) δ')) ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {m₂ t x}) x₂ univ S T ∧
        HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (m₂ t) x}) x₂ univ S T ∧
        S < T) := fun h2 ↦ hcond (hcond_iff.mpr h2)
    rw [partialVarMeasure_eq_zero_of_not m₁ x₁ S T hcond,
      partialVarMeasure_eq_zero_of_not m₂ x₂ S T hnot₂]

end MeasureCongr

/-! ### 2. Repaired neighborhood-of-`0` sensitivity theorems along `x^h` -/

section RepairedNeighborhood

variable {U : Type*} [NormedAddCommGroup U] {n : ℕ}

omit [NormedAddCommGroup U] in
private lemma delayedField_shift_zero_eqOn
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    (uBar : ℝ → U) {S T : ℝ} (h : ℝ) {t : ℝ} (ht : t ∈ Icc S T)
    (x : EuclideanSpace ℝ (Fin n)) :
    delayedField f (delayedControl uBar S T h) S T 0 t x =
      delayedField f uBar S T h t x := by
  rw [delayedField_apply, delayedControl_zero_of_mem _ ht, delayedField_apply]

private lemma shifted_hypotheses_of_mem_Icc
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hf_cont : Continuous (Function.uncurry f)) (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K) (hδ : 0 < δ)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hBar > 0, ∀ h ∈ Icc (-hBar) hBar,
      (∀ t ∈ Icc S T, stateSol f (delayedControl uBar S T h) S T x₀ t ∈
        Metric.closedBall (stateSol f uBar S T x₀ t) (δ / 2)) ∧
      (∀ t ∈ Icc S T,
        Metric.closedBall (stateSol f (delayedControl uBar S T h) S T x₀ t) (δ / 2) ⊆
          Metric.closedBall (stateSol f uBar S T x₀ t) δ) ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S T ∧
      HasBoundedVariationAlong
        (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x})
        (stateSol f (delayedControl uBar S T h) S T x₀) univ S T := by
  obtain ⟨hBar, hhBar, hprops⟩ := exists_pos_hasBoundedVariationAlong_delayedField_stateSol
    hST hu_mem hu_bv hf_cont hf_c1 hf_growth hf_df_bdd hδ hf_s3
  refine ⟨hBar, hhBar, fun h hh ↦ ?_⟩
  obtain ⟨hball, _, hbv, _, hDbv⟩ := hprops h hh
  refine ⟨hball, fun t ht z hz ↦ ?_, hbv, hDbv⟩
  rw [Metric.mem_closedBall] at hz ⊢
  exact (dist_triangle z _ (stateSol f uBar S T x₀ t)).trans
    (by linarith [Metric.mem_closedBall.mp (hball t ht)])

/-- Repaired Proposition `\ref{5.1}`(a)–(b) in incremental form around every `h ∈ [-hBar, hBar]`:
both `m^h` and `D_x m^h` have bounded variation along `x^h`, and the incremental perturbation
`d ↦ J((u^h)^d)` admits one-sided derivatives at `d = 0` over `[S, T)` and `(S, T]` evaluated along
`x^h`. -/
theorem exists_pos_incremental_oneSided_deriv
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hBar > 0, ∀ h ∈ Icc (-hBar) hBar,
      let uh := delayedControl uBar S T h
      let xh := stateSol f uh S T x₀
      let ph := costateSol f g uh xh S T
      let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {delayedField f uBar S T h t x})
        xh univ S T ∧
      HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (delayedField f uBar S T h t) x})
        xh univ S T ∧
      HasDerivWithinAt (fun d ↦ controlCost g f (delayedControl uh S T d) S T x₀)
        (- integralVecMeasure μh ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ ph s.1))
        (Ici 0) 0 ∧
      HasDerivWithinAt (fun d ↦ controlCost g f (delayedControl uh S T d) S T x₀)
        (- integralVecMeasure μh ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ ph s.1))
        (Iic 0) 0 := by
  obtain ⟨hBar, hhBar, hprops⟩ := shifted_hypotheses_of_mem_Icc hST hu_mem hu_bv hf_cont hf_c1
    hf_growth hf_df_bdd hδ hf_s3
  refine ⟨hBar, hhBar, fun h hh ↦ ?_⟩
  obtain ⟨_, hsub, hbv, hDbv⟩ := hprops h hh
  let uh := delayedControl uBar S T h
  let xh := stateSol f uh S T x₀
  let ph := costateSol f g uh xh S T
  let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
  have huh_mem : ∀ t ∈ Icc S T, uh t ∈ Ω := fun t _ ↦ delayedControl_mem hST hu_mem h t
  have huh_bv : BoundedVariationOn uh (Icc S T) := boundedVariationOn_delayedControl_Icc hST hu_bv h
  have hμ_eq : partialVarMeasure (delayedField f uh S T 0) xh S T = μh :=
    partialVarMeasure_congr_Icc (fun t ht x ↦ delayedField_shift_zero_eqOn uBar h ht x)
      (fun _ _ ↦ rfl)
  have hR := hasDerivWithinAt_controlCost_Ici_zero (δ := δ / 2) (x₀ := x₀) hST huh_mem huh_bv hg
    hf_cont hf_c1 hf_growth hf_df_bdd (half_pos hδ) hθ
    (fun t ht x hx x' hx' v hv ↦ hf_taylor t ht x (hsub t ht hx) x' (hsub t ht hx') v hv)
    (fun t ht x hx v hv v' hv' ↦ hf_s3 t ht x (hsub t ht hx) v hv v' hv')
  have hL := hasDerivWithinAt_controlCost_Iic_zero (δ := δ / 2) (x₀ := x₀) hST huh_mem huh_bv hg
    hf_cont hf_c1 hf_growth hf_df_bdd (half_pos hδ) hθ
    (fun t ht x hx x' hx' v hv ↦ hf_taylor t ht x (hsub t ht hx) x' (hsub t ht hx') v hv)
    (fun t ht x hx v hv v' hv' ↦ hf_s3 t ht x (hsub t ht hx) v hv v' hv')
  rw [hμ_eq] at hR hL
  exact ⟨hbv, hDbv, hR, hL⟩

/-- Repaired Proposition `\ref{5.1}`(b) for outward shifts `h' ↦ J(u^{h'})` along `x^h`:
for `h ∈ [0, hBar]`, the right derivative on `Ici h` equals `- ∫_{[S, T)} ⟪p_h, d_t m^h(t, x^h)⟫`;
for `h ∈ [-hBar, 0]`, the left derivative on `Iic h` equals `- ∫_{(S, T]} ⟪p_h, d_t m^h(t, x^h)⟫`.
-/
theorem exists_pos_outward_oneSided_deriv
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hST : S ≤ T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hBar > 0, ∀ h ∈ Icc (-hBar) hBar,
      let uh := delayedControl uBar S T h
      let xh := stateSol f uh S T x₀
      let ph := costateSol f g uh xh S T
      let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
      (0 ≤ h →
        HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar S T h') S T x₀)
          (- integralVecMeasure μh ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ ph s.1))
          (Ici h) h) ∧
      (h ≤ 0 →
        HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar S T h') S T x₀)
          (- integralVecMeasure μh ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ ph s.1))
          (Iic h) h) := by
  obtain ⟨hBar, hhBar, hinc⟩ := exists_pos_incremental_oneSided_deriv hST hu_mem hu_bv hg hf_cont
    hf_c1 hf_growth hf_df_bdd hδ hθ hf_taylor hf_s3
  refine ⟨hBar, hhBar, fun h hh ↦ ?_⟩
  obtain ⟨_, _, hR, hL⟩ := hinc h hh
  refine ⟨fun hh0 ↦ ?_, fun hh0 ↦ ?_⟩
  · have hshift : HasDerivWithinAt (fun h' : ℝ ↦ h' - h) 1 (Ici h) h := by
      simpa using ((hasDerivAt_id h).sub_const h).hasDerivWithinAt
    have hcomp := hR.comp_of_eq h hshift (fun h' (hh' : h ≤ h') ↦ sub_nonneg.mpr hh')
      (sub_self h).symm
    simp only [mul_one] at hcomp
    refine hcomp.congr (fun h' (hh' : h ≤ h') ↦ ?_) ?_
    · dsimp only [Function.comp_def]
      rw [controlCost_apply, controlCost_apply,
        stateSol_congr_Icc f (fun t ht ↦ by
          simpa only [add_sub_cancel] using
            (delayedControl_add_of_nonneg uBar hST hh0 (sub_nonneg.mpr hh') ht).symm) x₀]
    · dsimp only [Function.comp_def]
      rw [sub_self]
      rw [controlCost_apply, controlCost_apply,
        stateSol_congr_Icc f (fun t ht ↦ by
          simpa only [add_zero] using
            (delayedControl_add_of_nonneg uBar hST hh0 le_rfl ht).symm) x₀]
  · have hshift : HasDerivWithinAt (fun h' : ℝ ↦ h' - h) 1 (Iic h) h := by
      simpa using ((hasDerivAt_id h).sub_const h).hasDerivWithinAt
    have hcomp := hL.comp_of_eq h hshift (fun h' (hh' : h' ≤ h) ↦ sub_nonpos.mpr hh')
      (sub_self h).symm
    simp only [mul_one] at hcomp
    refine hcomp.congr (fun h' (hh' : h' ≤ h) ↦ ?_) ?_
    · dsimp only [Function.comp_def]
      rw [controlCost_apply, controlCost_apply,
        stateSol_congr_Icc f (fun t ht ↦ by
          simpa only [add_sub_cancel] using
            (delayedControl_add_of_nonpos uBar hST hh0 (sub_nonpos.mpr hh') ht).symm) x₀]
    · dsimp only [Function.comp_def]
      rw [sub_self]
      rw [controlCost_apply, controlCost_apply,
        stateSol_congr_Icc f (fun t ht ↦ by
          simpa only [add_zero] using
            (delayedControl_add_of_nonpos uBar hST hh0 le_rfl ht).symm) x₀]

/-- Repaired Proposition `\ref{5.1}`(b) on a full neighborhood `(-hStar, hStar)` of `0` when `ū`
is constant near both endpoints `S` and `T` (`S + 2 * h₀ ≤ T`): both one-sided derivatives hold at
every `h ∈ (-hStar, hStar)` evaluated along `x^h`. -/
theorem exists_pos_const_endpoints_oneSided_deriv
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T h₀ c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hh₀ : 0 < h₀) (hST : S + 2 * h₀ ≤ T)
    (hS : ∀ s ∈ Icc S (S + h₀), uBar s = uBar S)
    (hT : ∀ s ∈ Icc (T - h₀) T, uBar s = uBar T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hStar > 0, ∀ h ∈ Ioo (-hStar) hStar,
      let uh := delayedControl uBar S T h
      let xh := stateSol f uh S T x₀
      let ph := costateSol f g uh xh S T
      let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
      HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar S T h') S T x₀)
        (- integralVecMeasure μh ((Subtype.val ⁻¹' Ico S T).indicator fun s ↦ ph s.1))
        (Ici h) h ∧
      HasDerivWithinAt (fun h' ↦ controlCost g f (delayedControl uBar S T h') S T x₀)
        (- integralVecMeasure μh ((Subtype.val ⁻¹' Ioc S T).indicator fun s ↦ ph s.1))
        (Iic h) h := by
  have hST_le : S ≤ T := by linarith
  obtain ⟨hBar, hhBar, hinc⟩ := exists_pos_incremental_oneSided_deriv hST_le hu_mem hu_bv hg hf_cont
    hf_c1 hf_growth hf_df_bdd hδ hθ hf_taylor hf_s3
  refine ⟨min hBar (h₀ / 2), lt_min hhBar (half_pos hh₀), fun h hh ↦ ?_⟩
  have hh_icc : h ∈ Icc (-hBar) hBar :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hh.1.le, hh.2.le.trans (min_le_left _ _)⟩
  have hh_abs : |h| ≤ h₀ / 2 := abs_le.mpr
    ⟨(neg_le_neg (min_le_right _ _)).trans hh.1.le, hh.2.le.trans (min_le_right _ _)⟩
  obtain ⟨_, _, hR, hL⟩ := hinc h hh_icc
  have hev : ∀ᶠ h' in 𝓝 h,
      controlCost g f (delayedControl uBar S T h') S T x₀ =
        controlCost g f (delayedControl (delayedControl uBar S T h) S T (h' - h)) S T x₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : h - h₀ / 2 < h)
      (by linarith : h < h + h₀ / 2)] with h' hh'
    have hd_abs : |h' - h| ≤ h₀ / 2 := abs_le.mpr ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    rw [show delayedControl uBar S T h' =
        delayedControl (delayedControl uBar S T h) S T (h' - h) from by
      ext t; simpa only [add_sub_cancel] using
        (delayedControl_add_of_const_endpoints hST hS hT hh_abs hd_abs t).symm]
  have hshiftR : HasDerivWithinAt (fun h' : ℝ ↦ h' - h) 1 (Ici h) h := by
    simpa using ((hasDerivAt_id h).sub_const h).hasDerivWithinAt
  have hshiftL : HasDerivWithinAt (fun h' : ℝ ↦ h' - h) 1 (Iic h) h := by
    simpa using ((hasDerivAt_id h).sub_const h).hasDerivWithinAt
  have hcompR := hR.comp_of_eq h hshiftR (fun h' (hh' : h ≤ h') ↦ sub_nonneg.mpr hh')
    (sub_self h).symm
  have hcompL := hL.comp_of_eq h hshiftL (fun h' (hh' : h' ≤ h) ↦ sub_nonpos.mpr hh')
    (sub_self h).symm
  simp only [mul_one] at hcompR hcompL
  exact ⟨hcompR.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by simp),
    hcompL.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by simp)⟩

/-- Repaired Proposition `\ref{5.1}`(c) on a full neighborhood `(-hStar, hStar)` of `0` when `ū`
is constant near both endpoints `S` and `T` (`S + 2 * h₀ ≤ T`): `h' ↦ J(u^{h'})` is
differentiable at every `h ∈ (-hStar, hStar)` with derivative `- ∫_{[S, T]} ⟪p_h, d_t m^h(t, x^h)⟫`.
-/
theorem exists_pos_const_endpoints_hasDerivAt
    {f : EuclideanSpace ℝ (Fin n) → U → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {uBar : ℝ → U} {Ω : Set U} {S T h₀ c K δ k₁ : ℝ} {θ : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hh₀ : 0 < h₀) (hST : S + 2 * h₀ ≤ T)
    (hS : ∀ s ∈ Icc S (S + h₀), uBar s = uBar S)
    (hT : ∀ s ∈ Icc (T - h₀) T, uBar s = uBar T)
    (hu_mem : ∀ t ∈ Icc S T, uBar t ∈ Ω) (hu_bv : BoundedVariationOn uBar (Icc S T))
    (hg : ContDiff ℝ 1 g) (hf_cont : Continuous (Function.uncurry f))
    (hf_c1 : ∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v))
    (hf_growth : ∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ c * (1 + ‖x‖))
    (hf_df_bdd : ∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ K)
    (hδ : 0 < δ) (hθ : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hf_taylor : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤ θ ‖x - x'‖ * ‖x - x'‖)
    (hf_s3 : ∀ t ∈ Icc S T,
      ∀ x ∈ Metric.closedBall (stateSol f uBar S T x₀ t) δ, ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ + ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        k₁ * ‖v - v'‖) :
    ∃ hStar > 0, ∀ h ∈ Ioo (-hStar) hStar,
      let uh := delayedControl uBar S T h
      let xh := stateSol f uh S T x₀
      let ph := costateSol f g uh xh S T
      let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
      HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar S T h') S T x₀)
        (- integralVecMeasure μh fun s ↦ ph s.1) h := by
  have hST_le : S ≤ T := by linarith
  obtain ⟨hBar, hhBar, hprops⟩ := shifted_hypotheses_of_mem_Icc hST_le hu_mem hu_bv hf_cont hf_c1
    hf_growth hf_df_bdd hδ hf_s3
  refine ⟨min hBar (h₀ / 2), lt_min hhBar (half_pos hh₀), fun h hh ↦ ?_⟩
  have hh_icc : h ∈ Icc (-hBar) hBar :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hh.1.le, hh.2.le.trans (min_le_left _ _)⟩
  have hh_abs : |h| ≤ h₀ / 2 := abs_le.mpr
    ⟨(neg_le_neg (min_le_right _ _)).trans hh.1.le, hh.2.le.trans (min_le_right _ _)⟩
  have hh' := abs_le.mp hh_abs
  obtain ⟨_, hsub, _, _⟩ := hprops h hh_icc
  let uh := delayedControl uBar S T h
  let xh := stateSol f uh S T x₀
  let ph := costateSol f g uh xh S T
  let μh := partialVarMeasure (delayedField f uBar S T h) xh S T
  have huh_mem : ∀ t ∈ Icc S T, uh t ∈ Ω := fun t _ ↦ delayedControl_mem hST_le hu_mem h t
  have huh_bv : BoundedVariationOn uh (Icc S T) :=
    boundedVariationOn_delayedControl_Icc hST_le hu_bv h
  have huh_S : ContinuousWithinAt uh (Icc S T) S := by
    have heq : EqOn uh (fun _ ↦ uBar S) (Icc S (S + h₀ / 2)) := fun s hs ↦ by
      dsimp only [uh]
      rw [delayedControl_eq_clamp uBar hST_le h s]
      exact hS _ ⟨le_min (le_max_right _ _) hST_le,
        (min_le_left _ _).trans (max_le (by linarith [hs.2]) (by linarith))⟩
    have hconst : ContinuousWithinAt (fun _ : ℝ ↦ uBar S) (Icc S T) S := continuousWithinAt_const
    refine hconst.congr_of_eventuallyEq ?_ (heq ⟨le_rfl, by linarith⟩)
    exact eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Iio_mem_nhds (by linarith : S < S + h₀ / 2))
        fun s hs hs_icc ↦ heq ⟨hs_icc.1, hs.le⟩)
  have huh_T : ContinuousWithinAt uh (Icc S T) T := by
    have heq : EqOn uh (fun _ ↦ uBar T) (Icc (T - h₀ / 2) T) := fun s hs ↦ by
      dsimp only [uh]
      rw [delayedControl_eq_clamp uBar hST_le h s]
      exact hT _ ⟨le_min ((le_max_left _ _).trans' (by linarith [hs.1])) (by linarith),
        min_le_right _ _⟩
    have hconst : ContinuousWithinAt (fun _ : ℝ ↦ uBar T) (Icc S T) T := continuousWithinAt_const
    refine hconst.congr_of_eventuallyEq ?_ (heq ⟨by linarith, le_rfl⟩)
    exact eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.mono (Ioi_mem_nhds (by linarith : T - h₀ / 2 < T))
        fun s hs hs_icc ↦ heq ⟨hs.le, hs_icc.2⟩)
  have hd0 := hasDerivAt_controlCost_zero (δ := δ / 2) (x₀ := x₀) hST_le huh_mem huh_bv huh_S
    huh_T hg hf_cont hf_c1 hf_growth hf_df_bdd (half_pos hδ) hθ
    (fun t ht x hx x' hx' v hv ↦ hf_taylor t ht x (hsub t ht hx) x' (hsub t ht hx') v hv)
    (fun t ht x hx v hv v' hv' ↦ hf_s3 t ht x (hsub t ht hx) v hv v' hv')
  have hμ_eq : partialVarMeasure (delayedField f uh S T 0) xh S T = μh :=
    partialVarMeasure_congr_Icc (fun t ht x ↦ delayedField_shift_zero_eqOn uBar h ht x)
      (fun _ _ ↦ rfl)
  rw [hμ_eq] at hd0
  have hev : ∀ᶠ h' in 𝓝 h,
      controlCost g f (delayedControl uBar S T h') S T x₀ =
        controlCost g f (delayedControl uh S T (h' - h)) S T x₀ := by
    filter_upwards [Ioo_mem_nhds (by linarith : h - h₀ / 2 < h)
      (by linarith : h < h + h₀ / 2)] with h' hh'
    have hd_abs : |h' - h| ≤ h₀ / 2 := abs_le.mpr ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
    rw [show delayedControl uBar S T h' = delayedControl uh S T (h' - h) from by
      ext t; simpa only [uh, add_sub_cancel] using
        (delayedControl_add_of_const_endpoints hST hS hT hh_abs hd_abs t).symm]
  have hsub_d : HasDerivAt (fun h' : ℝ ↦ h' - h) 1 h := by
    simpa using (hasDerivAt_id h).sub_const h
  have hcomp := hd0.comp_of_eq h hsub_d (sub_self h).symm
  simp only [mul_one] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

end RepairedNeighborhood

/-! ### 3. Non-degenerate bang-bang witness -/

section BangBangWitness

private noncomputable def bbControl (t : ℝ) : ℝ := if t < 1 then 1 else -1

private noncomputable def bbField (_ : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  u • EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def bbCost (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private lemma bbControl_mem (t : ℝ) : bbControl t ∈ Icc (-1 : ℝ) 1 := by
  dsimp [bbControl]; split_ifs <;> norm_num

private lemma antitone_boundedVariationOn_Icc {f : ℝ → ℝ} {S T C : ℝ}
    (hanti : Antitone f) (hbdd : ∀ t ∈ Icc S T, |f t| ≤ C) :
    BoundedVariationOn f (Icc S T) := by
  have hmono : MonotoneOn (fun t ↦ -f t) (Icc S T) := fun _ _ _ _ hab ↦ neg_le_neg (hanti hab)
  have hbv : BoundedVariationOn (fun t ↦ -f t) (Icc S T) :=
    hmono.boundedVariationOn (C := C) fun t ht ↦ by simpa only [abs_neg] using hbdd t ht
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) := fun x y ↦ by simp [edist_neg_neg]
  simpa only [Function.comp_def, neg_neg] using hlip.comp_boundedVariationOn hbv

private lemma bbControl_bv : BoundedVariationOn bbControl (Icc (0 : ℝ) 2) :=
  antitone_boundedVariationOn_Icc (C := 1)
    (fun a b hab ↦ by dsimp [bbControl]; split_ifs with h1 h2 <;> norm_num; linarith)
    (fun t _ ↦ by dsimp [bbControl]; split_ifs <;> norm_num)

private lemma delayedControl_bbControl_eq (h t : ℝ) :
    delayedControl bbControl 0 2 h t = if t < 1 + h then 1 else -1 := by
  rw [delayedControl_eq_clamp bbControl (by norm_num) h t, bbControl]
  by_cases hlt : t < 1 + h
  · have hcl : min (max (t - h) 0) 2 < 1 :=
      min_lt_iff.mpr (Or.inl (max_lt (by linarith) (by norm_num)))
    rw [ite_eq_left hlt, ite_eq_left hcl]
  · push Not at hlt
    have hcl : 1 ≤ min (max (t - h) 0) 2 :=
      le_min (le_max_of_le_left (by linarith)) (by norm_num)
    rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr hcl)]

private lemma controlCost_delayed_bbControl {h : ℝ} (hh : h ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    controlCost bbCost bbField (delayedControl bbControl 0 2 h) 0 2 0 = 2 * h := by
  let u := delayedControl bbControl 0 2 h
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 2, u t ∈ Icc (-1 : ℝ) 1 := fun t _ ↦
    delayedControl_mem (by norm_num) (fun s _ ↦ bbControl_mem s) h t
  have hf_cont : Continuous (Function.uncurry bbField) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 • EuclideanSpace.single 0 1)
    fun_prop
  have hf_c1 : ∀ v ∈ Icc (-1 : ℝ) 1, ContDiff ℝ 1 (fun x ↦ bbField x v) := fun v _ ↦ by
    change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ v • EuclideanSpace.single 0 1)
    exact contDiff_const
  have hf_growth : ∀ x, ∀ v ∈ Icc (-1 : ℝ) 1, ‖bbField x v‖ ≤ 1 * (1 + ‖x‖) := fun x v hv ↦ by
    rw [bbField, norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1
      by simp, mul_one, one_mul]
    exact (abs_le.mpr hv).trans (le_add_of_nonneg_right (norm_nonneg x))
  have hf_df : ∀ x, ∀ v ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ (fun z ↦ bbField z v) x‖ ≤ 0 := fun x v _ ↦ by
    rw [show (fun z ↦ bbField z v) = Function.const _ (v • EuclideanSpace.single 0 1) from rfl,
      fderiv_const, Pi.zero_apply, norm_zero]
  have hcara := isCaratheodoryLipschitzOn_of_s2 (by norm_num : (0 : ℝ) ≤ 2) hu_mem
    (stronglyMeasurable_delayedControl (by norm_num) bbControl_bv h).aestronglyMeasurable
    hf_cont hf_c1 hf_growth hf_df
  have hsol := stateSol_eq_add_intervalIntegral hcara 0 2 (by norm_num : (2 : ℝ) ∈ Icc 0 2)
  rw [controlCost_apply, bbCost, hsol, zero_add]
  have hint_fn : (∫ s in (0 : ℝ)..2, bbField (stateSol bbField u 0 2 0 s) (u s)) =
      (∫ s in (0 : ℝ)..2, u s) • EuclideanSpace.single 0 (1 : ℝ) := by
    simpa only [bbField] using intervalIntegral.integral_smul_const (μ := volume) (a := (0 : ℝ))
      (b := 2) u (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [hint_fn, PiLp.smul_apply, smul_eq_mul,
    show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1 by simp, mul_one]
  have h1h : (1 + h) ∈ uIcc (0 : ℝ) 2 := by
    rw [uIcc_of_le (by norm_num)]; constructor <;> linarith [hh.1, hh.2]
  have h_congr : (∫ s in (0 : ℝ)..2, u s) =
      ∫ s in (0 : ℝ)..2, (if s < 1 + h then (1 : ℝ) else -1) :=
    intervalIntegral.integral_congr fun s _ ↦ delayedControl_bbControl_eq h s
  have h_left : (∫ s in (0 : ℝ)..(1 + h), if s < 1 + h then (1 : ℝ) else -1) = 1 + h := by
    have h_ae : (∫ s in (0 : ℝ)..(1 + h), if s < 1 + h then (1 : ℝ) else -1) =
        ∫ _ in (0 : ℝ)..(1 + h), (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ 1 + h := ae_iff.mpr (by simp)
      filter_upwards [hne] with s hs_ne hs_mem
      rw [uIoc_of_le (by linarith [hh.1])] at hs_mem
      exact ite_eq_left (lt_of_le_of_ne hs_mem.2 hs_ne)
    rw [h_ae, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have h_right : (∫ s in (1 + h)..2, if s < 1 + h then (1 : ℝ) else -1) = -(1 - h) := by
    have h_eq : (∫ s in (1 + h)..2, if s < 1 + h then (1 : ℝ) else -1) =
        ∫ _ in (1 + h)..2, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs_mem
      rw [uIoc_of_le (by linarith [hh.2])] at hs_mem
      exact ite_eq_right (not_lt.mpr hs_mem.1.le)
    rw [h_eq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hiv : IntervalIntegrable (fun s : ℝ ↦ if s < 1 + h then (1 : ℝ) else -1) volume 0 2 := by
    have hv_bv : BoundedVariationOn (fun s : ℝ ↦ if s < 1 + h then (1 : ℝ) else -1) (Icc 0 2) :=
      antitone_boundedVariationOn_Icc (C := 1)
        (fun a b hab ↦ by split_ifs <;> norm_num; linarith)
        (fun s _ ↦ by split_ifs <;> norm_num)
    exact hv_bv.intervalIntegrable (by simp)
  rw [h_congr, ← intervalIntegral.integral_add_adjacent_intervals (hiv.mono_set
    (uIcc_subset_uIcc_left h1h)) (hiv.mono_set (uIcc_subset_uIcc_right h1h)), h_left, h_right]
  ring

/-- Non-degenerate bang-bang witness jointly satisfying every hypothesis of
`exists_pos_const_endpoints_hasDerivAt` on `[0, 2]` with discontinuous switching control
`ū(t) = if t < 1 then 1 else -1`, exact cost `J(u^h) = 2 h` for `|h| < 1/2`, and non-zero
sensitivity derivative `2 ≠ 0` everywhere on `(-1/2, 1/2)`. -/
theorem bangBang_sensitivity_nondegenerate :
    let uBar : ℝ → ℝ := fun t ↦ if t < 1 then 1 else -1
    let Ω : Set ℝ := Icc (-1) 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ u • EuclideanSpace.single 0 (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    (∀ s ∈ Icc (0 : ℝ) (0 + 1 / 2), uBar s = uBar 0) ∧
    (∀ s ∈ Icc ((2 : ℝ) - 1 / 2) 2, uBar s = uBar 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, uBar t ∈ Ω) ∧
    BoundedVariationOn uBar (Icc 0 2) ∧
    ContDiff ℝ 1 g ∧
    Continuous (Function.uncurry f) ∧
    (∀ v ∈ Ω, ContDiff ℝ 1 (fun x ↦ f x v)) ∧
    (∀ x, ∀ v ∈ Ω, ‖f x v‖ ≤ 1 * (1 + ‖x‖)) ∧
    (∀ x, ∀ v ∈ Ω, ‖fderiv ℝ (fun z ↦ f z v) x‖ ≤ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol f uBar 0 2 0 t) 1,
      ∀ x' ∈ Metric.closedBall (stateSol f uBar 0 2 0 t) 1,
      ∀ v ∈ Ω,
      ‖f x v - f x' v - fderiv ℝ (fun z ↦ f z v) x' (x - x')‖ ≤
        (0 : ℝ → ℝ) ‖x - x'‖ * ‖x - x'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol f uBar 0 2 0 t) 1,
      ∀ v ∈ Ω, ∀ v' ∈ Ω,
      ‖f x v - f x v'‖ +
          ‖fderiv ℝ (fun z ↦ f z v) x - fderiv ℝ (fun z ↦ f z v') x‖ ≤
        1 * ‖v - v'‖) ∧
    (∃ hStar > 0, ∀ h ∈ Ioo (-hStar) hStar,
      let uh := delayedControl uBar 0 2 h
      let xh := stateSol f uh 0 2 0
      let ph := costateSol f g uh xh 0 2
      let μh := partialVarMeasure (delayedField f uBar 0 2 h) xh 0 2
      HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0)
        (- integralVecMeasure μh fun s ↦ ph s.1) h) ∧
    (∀ h ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      controlCost g f (delayedControl uBar 0 2 h) 0 2 0 = 2 * h ∧
      HasDerivAt (fun h' ↦ controlCost g f (delayedControl uBar 0 2 h') 0 2 0) 2 h ∧
      - integralVecMeasure
        (partialVarMeasure (delayedField f uBar 0 2 h)
          (stateSol f (delayedControl uBar 0 2 h) 0 2 0) 0 2)
        (fun s ↦ costateSol f g (delayedControl uBar 0 2 h)
          (stateSol f (delayedControl uBar 0 2 h) 0 2 0) 0 2 s.1) = 2) := by
  have hS : ∀ s ∈ Icc (0 : ℝ) (0 + 1 / 2), bbControl s = bbControl 0 := fun s hs ↦ by
    dsimp [bbControl]
    rw [ite_eq_left (by linarith [hs.2] : s < 1), ite_eq_left (by norm_num : (0 : ℝ) < 1)]
  have hT : ∀ s ∈ Icc ((2 : ℝ) - 1 / 2) 2, bbControl s = bbControl 2 := fun s hs ↦ by
    dsimp [bbControl]
    rw [ite_eq_right (by linarith [hs.1] : ¬ s < 1), ite_eq_right (by norm_num : ¬ (2 : ℝ) < 1)]
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 2, bbControl t ∈ Icc (-1 : ℝ) 1 := fun t _ ↦ bbControl_mem t
  have hg : ContDiff ℝ 1 bbCost :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_cont : Continuous (Function.uncurry bbField) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2 • EuclideanSpace.single 0 1)
    fun_prop
  have hf_c1 : ∀ v ∈ Icc (-1 : ℝ) 1, ContDiff ℝ 1 (fun x ↦ bbField x v) := fun v _ ↦ by
    change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ v • EuclideanSpace.single 0 1)
    exact contDiff_const
  have hf_growth : ∀ x, ∀ v ∈ Icc (-1 : ℝ) 1, ‖bbField x v‖ ≤ 1 * (1 + ‖x‖) := fun x v hv ↦ by
    rw [bbField, norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1
      by simp, mul_one, one_mul]
    exact (abs_le.mpr hv).trans (le_add_of_nonneg_right (norm_nonneg x))
  have hf_df : ∀ x, ∀ v ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (fun z ↦ bbField z v) x‖ ≤ 0 := fun x v _ ↦ by
    rw [show (fun z ↦ bbField z v) = Function.const _ (v • EuclideanSpace.single 0 1) from rfl,
      fderiv_const, Pi.zero_apply, norm_zero]
  have hf_taylor : ∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol bbField bbControl 0 2 0 t) 1,
      ∀ x' ∈ Metric.closedBall (stateSol bbField bbControl 0 2 0 t) 1,
      ∀ v ∈ Icc (-1 : ℝ) 1,
      ‖bbField x v - bbField x' v - fderiv ℝ (fun z ↦ bbField z v) x' (x - x')‖ ≤
        (0 : ℝ → ℝ) ‖x - x'‖ * ‖x - x'‖ := fun _ _ x _ x' _ v _ ↦ by
    rw [show (fun z ↦ bbField z v) = Function.const _ (v • EuclideanSpace.single 0 1) from rfl,
      fderiv_const, Pi.zero_apply, zero_apply, sub_zero]
    dsimp only [bbField]
    rw [sub_self, norm_zero]
    norm_num
  have hf_s3 : ∀ t ∈ Icc (0 : ℝ) 2,
      ∀ x ∈ Metric.closedBall (stateSol bbField bbControl 0 2 0 t) 1,
      ∀ v ∈ Icc (-1 : ℝ) 1, ∀ v' ∈ Icc (-1 : ℝ) 1,
      ‖bbField x v - bbField x v'‖ +
          ‖fderiv ℝ (fun z ↦ bbField z v) x - fderiv ℝ (fun z ↦ bbField z v') x‖ ≤
        1 * ‖v - v'‖ := fun _ _ x _ v _ v' _ ↦ by
    rw [show (fun z ↦ bbField z v) = Function.const _ (v • EuclideanSpace.single 0 1) from rfl,
      show (fun z ↦ bbField z v') = Function.const _ (v' • EuclideanSpace.single 0 1) from rfl,
      fderiv_const, fderiv_const, Pi.zero_apply, sub_self, norm_zero, add_zero, bbField, bbField,
      ← sub_smul, norm_smul, Real.norm_eq_abs,
      show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one, one_mul]
  have hhasDeriv := exists_pos_const_endpoints_hasDerivAt (x₀ := 0)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hS hT hu_mem bbControl_bv hg hf_cont hf_c1
    hf_growth hf_df one_pos tendsto_const_nhds hf_taylor hf_s3
  refine ⟨hS, hT, hu_mem, bbControl_bv, hg, hf_cont, hf_c1, hf_growth, hf_df,
    hf_taylor, hf_s3, hhasDeriv, fun h hh ↦ ?_⟩
  have hJ : controlCost bbCost bbField (delayedControl bbControl 0 2 h) 0 2 0 = 2 * h :=
    controlCost_delayed_bbControl hh
  have hd_two : HasDerivAt (fun h' ↦ controlCost bbCost bbField
      (delayedControl bbControl 0 2 h') 0 2 0) 2 h := by
    have hd_lin : HasDerivAt (fun h' : ℝ ↦ 2 * h') 2 h := by
      simpa using (hasDerivAt_id h).const_mul (2 : ℝ)
    refine hd_lin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with h' hh'
    exact controlCost_delayed_bbControl hh'
  refine ⟨hJ, hd_two, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let uh := delayedControl bbControl 0 2 h
  let xh := stateSol bbField uh 0 2 0
  let ph := costateSol bbField bbCost uh xh 0 2
  let mh := delayedField bbField bbControl 0 2 h
  have huh_mem : ∀ t ∈ Icc (0 : ℝ) 2, uh t ∈ Icc (-1 : ℝ) 1 := fun t _ ↦
    delayedControl_mem (by norm_num) (fun s _ ↦ bbControl_mem s) h t
  have huh_bv : BoundedVariationOn uh (Icc 0 2) :=
    boundedVariationOn_delayedControl_Icc (by norm_num) bbControl_bv h
  have huh_meas : AEStronglyMeasurable uh (volume.restrict (Icc 0 2)) :=
    (stronglyMeasurable_delayedControl (by norm_num) bbControl_bv h).aestronglyMeasurable
  have hxh_cont : ContinuousOn xh (Icc 0 2) := continuousOn_stateSol bbField uh 0 2 0
  have hA := aestronglyMeasurable_fderiv_comp huh_mem huh_meas hxh_cont hf_cont hf_c1
  have hAnorm := integrableOn_norm_fderiv_comp huh_mem huh_meas hxh_cont hf_cont hf_c1 hf_df
  have hpT_eq : ph 2 = e₀ := by
    apply ext_inner_right ℝ; intro v
    change inner ℝ (costateSol bbField bbCost uh xh 0 2 2) v = inner ℝ e₀ v
    rw [costateSol_terminal]
    have hbb_clm : bbCost = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
    rw [hbb_clm, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
    simpa [e₀] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 1) 1 v).symm
  have hph_eq : ∀ s : Icc (0 : ℝ) 2, ph s.1 = e₀ := fun s ↦ by
    dsimp only [ph]
    rw [costateSol_eq_add_intervalIntegral bbCost (by norm_num : (0 : ℝ) ≤ 2) hA hAnorm s.1 s.2]
    have hint0 : (∫ r in s.1..2,
        (fderiv ℝ (fun z ↦ bbField z (uh r)) (xh r)).adjoint
          (costateSol bbField bbCost uh xh 0 2 r)) = 0 := by
      refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [show (fun z ↦ bbField z (uh r)) = Function.const _ (uh r • e₀) from rfl, fderiv_const,
        Pi.zero_apply, map_zero, zero_apply]
    rw [hint0, add_zero]; exact hpT_eq
  let g_const : C(Icc (0 : ℝ) 2, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ e₀
  have hint_eq : integralVecMeasure (partialVarMeasure mh xh 0 2) (fun s ↦ ph s.1) =
      pairVecMeasure (partialVarMeasure mh xh 0 2) g_const := by
    rw [show (fun s : Icc (0 : ℝ) 2 ↦ ph s.1) = ⇑g_const from funext hph_eq,
      integralVecMeasure_continuous]
  have hm_c1 : ∀ t ∈ Icc (0 : ℝ) 2, ContDiffOn ℝ 1 (mh t) (Metric.ball (xh t) 1) := fun t _ ↦
    (contDiff_delayedField (by norm_num) hu_mem hf_c1 h t).contDiffOn
  have hm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {mh t x}) xh univ 0 2 :=
    hasBoundedVariationAlong_delayedField_xBar (by norm_num) hu_mem bbControl_bv one_pos
      (fun _ _ x _ v _ v' _ ↦ by
        rw [bbField, bbField, ← sub_smul, norm_smul, Real.norm_eq_abs,
          show ‖e₀‖ = 1 by simp [e₀], mul_one, one_mul]) h
  have hDm_bv : HasBoundedVariationAlong (fun t x (_ : Unit) ↦ {fderiv ℝ (mh t) x}) xh univ 0 2 :=
    hasBoundedVariationAlong_fderiv_delayedField_xBar (by norm_num) hu_mem bbControl_bv one_pos
      (fun _ _ x _ v _ v' _ ↦ by
        rw [show (fun z ↦ bbField z v) = Function.const _ (v • e₀) from rfl,
          show (fun z ↦ bbField z v') = Function.const _ (v' • e₀) from rfl,
          fderiv_const, fderiv_const, Pi.zero_apply, sub_self, norm_zero]
        exact mul_nonneg zero_le_one (norm_nonneg _)) h
  have h02 : (0 : ℝ) < 2 := by norm_num
  let P : ℕ → IntervalPartition 0 2 :=
    fun j ↦ IntervalPartition.uniform h02 (j + 1) (Nat.succ_pos j)
  have hweak := tendsto_pairVecMeasure_partialVarMeasure mh xh hxh_cont one_pos hm_c1 hm_bv hDm_bv
    P (tendsto_mesh_uniform h02) (fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
    (fun j i ↦ xh ((P j).pts i.castSucc))
    (fun j i ↦ mem_trajectoryTube.mpr
      ⟨(P j).pts i.castSucc, ⟨le_rfl, ((P j).step_lt i).le⟩, by simp⟩) g_const
  have hconst_pair : ∀ j : ℕ, pairVecMeasure (discretePartialMeasure mh (P j)
      (fun i ↦ xh ((P j).pts i.castSucc))) g_const = -2 := fun j ↦ by
    rw [pairVecMeasure_discretePartialMeasure]
    have hterm : ∀ i : Fin (P j).n,
        inner ℝ (mh ((P j).pts i.succ) (xh ((P j).pts i.castSucc)) -
          mh ((P j).pts i.castSucc) (xh ((P j).pts i.castSucc)))
          (g_const ⟨(P j).pts i.castSucc, (P j).pts_mem_Icc i.castSucc⟩) =
        uh ((P j).pts i.succ) - uh ((P j).pts i.castSucc) := fun i ↦ by
      dsimp only [mh, uh, g_const, ContinuousMap.const_apply]
      rw [delayedField_apply, delayedField_apply, bbField, bbField, ← sub_smul, inner_smul_left,
        show inner ℝ e₀ e₀ = 1 by simp [e₀], mul_one, conj_trivial]
    simp_rw [hterm]
    rw [sum_pts_sub (P j) uh]
    have hu2 : uh 2 = -1 := by
      dsimp only [uh]
      rw [delayedControl_bbControl_eq h 2, ite_eq_right (not_lt.mpr (by linarith [hh.2]))]
    have hu0 : uh 0 = 1 := by
      dsimp only [uh]
      rw [delayedControl_bbControl_eq h 0, ite_eq_left (by linarith [hh.1])]
    rw [hu2, hu0]; norm_num
  have hpair_eq : pairVecMeasure (partialVarMeasure mh xh 0 2) g_const = -2 :=
    tendsto_nhds_unique hweak (by simp_rw [hconst_pair]; exact tendsto_const_nhds)
  change - integralVecMeasure (partialVarMeasure mh xh 0 2) (fun s ↦ ph s.1) = 2
  rw [hint_eq, hpair_eq]; norm_num

end BangBangWitness

end Papers.arxiv_1411_0155

end
