module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Papers.arxiv_1411_0155.CumVar

import Mathlib.Tactic.Positivity

/-!
# Cumulative Variation Example and Induced Borel Measures

Formalizes the illustrative example in Section 2 of R. B. Vinter, *Multifunctions of Bounded
Variation* (`arXiv:1411.0155`, `CC0 1.0`), comparing the simple global cumulative variation
`η_simple(t) = t` on `[0, 1]` against the trajectory-localized cumulative variation
`η(t) = t² / 2` for `f(t, x) = t * x` along `x̄(t) = t`.

## Main declarations

- `Papers.«arxiv-1411.0155».exampleMap`, `Papers.«arxiv-1411.0155».exampleMF`: the map
  `(t, x) ↦ t * x` and its singleton set-valued lift.
- `Papers.«arxiv-1411.0155».exampleSimpleVar`, `exampleSimpleVar_eq`,
  `toReal_exampleSimpleVar_eq`: the unlocalized cumulative variation over `[0, 1]` and its value
  `t` on `[0, 1]`.
- `partVarSum_exampleMF_le`, `partVarSum_exampleMF_uniform_ge`, `cumVarDelta_exampleMF_eq`,
  `cumVar_exampleMF_eq`, `toReal_cumVar_exampleMF_eq`, `hasBoundedVariationAlong_exampleMF`:
  upper/lower partition bounds and exact evaluation `cumVar exampleMF id univ 0 t = t² / 2`.
- `exampleSimpleVar_sub_cumVar_eq`, `exampleSimpleVar_sub_cumVar_pos`: strict increment gap
  `(t - s) * (1 - (t + s) / 2) > 0` for `0 ≤ s < t ≤ 1`.
- `etaSimpleStieltjes`, `etaRefinedStieltjes`, `etaDiffStieltjes`,
  `etaSimpleStieltjes_measure_Icc`, `etaRefinedStieltjes_measure_Icc`,
  `etaSimpleStieltjes_measure_Ioc`, `etaRefinedStieltjes_measure_Ioc`,
  `etaRefinedStieltjes_measure_lt_etaSimpleStieltjes`, `etaSimpleStieltjes_measureReal_sub_pos`,
  `setIntegral_one_etaSimpleStieltjes_sub_etaRefinedStieltjes_pos`: induced Stieltjes Borel
  measures, agreement on `[0, 1]`, and strict domination on every subset `D ⊆ [0, 1]` with
  nonempty interior.

## Source correspondence

- `main.tex` (Section 2, `Example`, lines 402–442; referencing
  Eq. (`\ref{bounded_var}`) and Definition `\label{definition}`):
  - Map and reference trajectory `f(t, x) = t x`, `\bar x(t) = t`: `exampleMap`, `exampleMF`, `id`.
  - `\eta_{\mathrm{simple}}(t) = t`: `exampleSimpleVar`, `exampleSimpleVar_eq`,
    `toReal_exampleSimpleVar_eq`.
  - `\eta(t) = t^2 / 2`: `cumVar_exampleMF_eq`, `toReal_cumVar_exampleMF_eq`,
    `hasBoundedVariationAlong_exampleMF`.
  - Increment comparison: `exampleSimpleVar_sub_cumVar_eq`, `exampleSimpleVar_sub_cumVar_pos`.
  - Induced Borel measures: `etaSimpleStieltjes`, `etaRefinedStieltjes`, `etaDiffStieltjes`,
    `etaRefinedStieltjes_measure_lt_etaSimpleStieltjes`,
    `etaSimpleStieltjes_measureReal_sub_pos`,
    `setIntegral_one_etaSimpleStieltjes_sub_etaRefinedStieltjes_pos`.

## Formalization notes

Minor LaTeX label/subscript slips in the source prose — referencing Proposition 3.2 for
Definition 2.1 at line 424 and `\eta_{\mathrm{strict}}` for `\eta_{\mathrm{simple}}` at
line 437 — do not affect the mathematical statements.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1411_0155

/-! ### 1. Example map and unlocalized simple cumulative variation -/

/-- The real-valued map `(t, x) ↦ t * x` on `ℝ × ℝ`. -/
def exampleMap (t x : ℝ) : ℝ := t * x

theorem exampleMap_def (t x : ℝ) : exampleMap t x = t * x := by rw [exampleMap]

/-- The singleton-valued multifunction lift `F(t, x, _) = {t * x}` of `exampleMap`. -/
def exampleMF (t x : ℝ) (_ : Unit) : Set ℝ := {exampleMap t x}

theorem exampleMF_def (t x : ℝ) (u : Unit) : exampleMF t x u = {t * x} := by
  rw [exampleMF, exampleMap]

private lemma hausdorffEDist_mul_singleton (b a x : ℝ) :
    Metric.hausdorffEDist {b * x} {a * x} = ENNReal.ofReal |(b - a) * x| := by
  rw [Metric.hausdorffEDist_singleton, edist_dist, Real.dist_eq, ← sub_mul]

private lemma sum_fin_sub_eq {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc from fun _ ↦ Fin.ext rfl]
    rw [ih (fun i ↦ f i.castSucc)]
    have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    have hzero : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
    rw [hsucc, hzero]
    ring

/-- The unlocalized simple cumulative variation `η_simple(t)` over `X = [0, 1]`, equal to `0` for
`t ≤ 0` and the supremum over all partitions of `[0, t]` of the uniform-on-`[0, 1]` variation sum
for `t > 0`. -/
def exampleSimpleVar (t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then 0 else
    ⨆ T : IntervalPartition 0 t,
      ∑ i : Fin T.n, ⨆ x ∈ Icc (0 : ℝ) 1,
        Metric.hausdorffEDist {T.pts i.succ * x} {T.pts i.castSucc * x}

theorem exampleSimpleVar_def (t : ℝ) :
    exampleSimpleVar t = if t ≤ 0 then 0 else
      ⨆ T : IntervalPartition 0 t,
        ∑ i : Fin T.n, ⨆ x ∈ Icc (0 : ℝ) 1,
          Metric.hausdorffEDist {T.pts i.succ * x} {T.pts i.castSucc * x} := by
  rw [exampleSimpleVar]

@[simp]
theorem exampleSimpleVar_of_nonpos {t : ℝ} (ht : t ≤ 0) : exampleSimpleVar t = 0 := by
  rw [exampleSimpleVar_def, ite_eq_left ht]

private lemma exampleSimpleVar_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    exampleSimpleVar t = ENNReal.ofReal t := by
  rcases ht.eq_or_lt with rfl | h0t
  · simp
  rw [exampleSimpleVar_def, ite_eq_right (not_le_of_gt h0t)]
  have hpart : ∀ T : IntervalPartition 0 t,
      (∑ i : Fin T.n, ⨆ x ∈ Icc (0 : ℝ) 1,
        Metric.hausdorffEDist {T.pts i.succ * x} {T.pts i.castSucc * x}) = ENNReal.ofReal t := by
    intro T
    have hterm : ∀ i : Fin T.n,
        (⨆ x ∈ Icc (0 : ℝ) 1,
          Metric.hausdorffEDist {T.pts i.succ * x} {T.pts i.castSucc * x}) =
          ENNReal.ofReal (T.pts i.succ - T.pts i.castSucc) := by
      intro i
      have hstep : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun x hx ↦ ?_
        rw [hausdorffEDist_mul_singleton]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_pos hstep, abs_of_nonneg hx.1]
        nlinarith [hx.2]
      · refine le_iSup₂_of_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩ ?_
        rw [hausdorffEDist_mul_singleton, mul_one, abs_of_pos hstep]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (T.step_pos i).le]
    rw [sum_fin_sub_eq T.pts, T.pts_last, T.pts_zero, sub_zero]
  have hne : Nonempty (IntervalPartition 0 t) := ⟨IntervalPartition.single h0t⟩
  simp_rw [hpart]
  exact iSup_const

/-- On `[0, 1]`, the unlocalized cumulative variation equals `ENNReal.ofReal t`. -/
theorem exampleSimpleVar_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    exampleSimpleVar t = ENNReal.ofReal t :=
  exampleSimpleVar_eq_of_nonneg ht.1

/-- On `[0, 1]`, the real-valued unlocalized cumulative variation equals `t`. -/
theorem toReal_exampleSimpleVar_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (exampleSimpleVar t).toReal = t := by
  rw [exampleSimpleVar_eq ht, ENNReal.toReal_ofReal ht.1]

/-! ### 2. Trajectory-localized cumulative variation of `exampleMF` along `id` -/

/-- Upper bound on `partVarSum exampleMF id univ δ T` for any partition `T` of `[0, t]` and
perturbation radius `δ ≥ 0`. -/
theorem partVarSum_exampleMF_le {t δ : ℝ} (hδ : 0 ≤ δ) (T : IntervalPartition 0 t) :
    partVarSum exampleMF id univ δ T ≤ ENNReal.ofReal (t ^ 2 / 2 + (T.mesh / 2 + δ) * t) := by
  rw [partVarSum_def]
  have hterm : ∀ i : Fin T.n,
      (⨆ x ∈ trajectoryTube id (T.pts i.castSucc) (T.pts i.succ) δ,
        ⨆ a ∈ (univ : Set Unit),
          Metric.hausdorffEDist (exampleMF (T.pts i.succ) x a)
            (exampleMF (T.pts i.castSucc) x a)) ≤
        ENNReal.ofReal ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
          (T.mesh / 2 + δ) * (T.pts i.succ - T.pts i.castSucc)) := by
    intro i
    refine iSup₂_le fun x hx ↦ iSup₂_le fun a _ ↦ ?_
    rw [exampleMF_def, exampleMF_def, hausdorffEDist_mul_singleton]
    obtain ⟨s, hs, hxs⟩ := mem_trajectoryTube.mp hx
    have ha0 : 0 ≤ T.pts i.castSucc := (T.pts_mem_Icc i.castSucc).1
    have hs0 : 0 ≤ s := ha0.trans hs.1
    rw [Metric.mem_closedBall, id_eq, Real.dist_eq] at hxs
    have hxb : |x| ≤ T.pts i.succ + δ := by
      have htri : |x| ≤ |x - s| + |s| := by
        simpa [sub_add_cancel] using abs_add_le (x - s) s
      rw [abs_of_nonneg hs0] at htri
      linarith [hs.2]
    have hstep_pos : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
    have hmesh : T.pts i.succ - T.pts i.castSucc ≤ T.mesh := T.step_le_mesh i
    have hsq : (T.pts i.succ - T.pts i.castSucc) ^ 2 ≤
        T.mesh * (T.pts i.succ - T.pts i.castSucc) := by
      nlinarith
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_pos hstep_pos]
    have hmul : (T.pts i.succ - T.pts i.castSucc) * |x| ≤
        (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) :=
      mul_le_mul_of_nonneg_left hxb hstep_pos.le
    have hid : (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) =
        (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
          (T.pts i.succ - T.pts i.castSucc) ^ 2 / 2 +
          δ * (T.pts i.succ - T.pts i.castSucc) := by
      ring
    linarith
  have hnonneg : ∀ i : Fin T.n,
      0 ≤ (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
        (T.mesh / 2 + δ) * (T.pts i.succ - T.pts i.castSucc) := by
    intro i
    have ha0 : 0 ≤ T.pts i.castSucc := (T.pts_mem_Icc i.castSucc).1
    have hstep_pos : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
    have hmesh0 : 0 ≤ T.mesh := T.mesh_nonneg
    nlinarith
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i]
  have hsum : (∑ i : Fin T.n, ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
      (T.mesh / 2 + δ) * (T.pts i.succ - T.pts i.castSucc))) =
      t ^ 2 / 2 + (T.mesh / 2 + δ) * t := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [sum_fin_sub_eq (fun k ↦ T.pts k ^ 2), sum_fin_sub_eq T.pts]
    simp only [T.pts_last, T.pts_zero]
    ring
  rw [hsum]

private lemma partVarSum_exampleMF_ge {t δ : ℝ} (hδ : 0 ≤ δ) (T : IntervalPartition 0 t) :
    ENNReal.ofReal (t ^ 2 / 2 - (T.mesh / 2) * t) ≤ partVarSum exampleMF id univ δ T := by
  rw [partVarSum_def]
  have hterm : ∀ i : Fin T.n,
      ENNReal.ofReal ((T.pts i.succ - T.pts i.castSucc) * T.pts i.castSucc) ≤
        ⨆ x ∈ trajectoryTube id (T.pts i.castSucc) (T.pts i.succ) δ,
          ⨆ a ∈ (univ : Set Unit),
            Metric.hausdorffEDist (exampleMF (T.pts i.succ) x a)
              (exampleMF (T.pts i.castSucc) x a) := by
    intro i
    have hx_mem : T.pts i.castSucc ∈ trajectoryTube id (T.pts i.castSucc) (T.pts i.succ) δ := by
      refine mem_trajectoryTube.mpr ⟨T.pts i.castSucc, ⟨le_rfl, (T.step_lt i).le⟩, ?_⟩
      simpa [Metric.mem_closedBall] using hδ
    refine le_iSup₂_of_le (T.pts i.castSucc) hx_mem (le_iSup₂_of_le () (mem_univ ()) ?_)
    rw [exampleMF_def, exampleMF_def, hausdorffEDist_mul_singleton]
    have ha0 : 0 ≤ T.pts i.castSucc := (T.pts_mem_Icc i.castSucc).1
    have hstep_pos : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
    rw [abs_of_nonneg (mul_nonneg hstep_pos.le ha0)]
  have hnonneg : ∀ i : Fin T.n,
      0 ≤ (T.pts i.succ - T.pts i.castSucc) * T.pts i.castSucc := by
    intro i
    exact mul_nonneg (T.step_pos i).le (T.pts_mem_Icc i.castSucc).1
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ∀ i : Fin T.n,
      (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 -
        (T.mesh / 2) * (T.pts i.succ - T.pts i.castSucc) ≤
        (T.pts i.succ - T.pts i.castSucc) * T.pts i.castSucc := by
    intro i
    have hstep_pos : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
    have hmesh : T.pts i.succ - T.pts i.castSucc ≤ T.mesh := T.step_le_mesh i
    have hsq : (T.pts i.succ - T.pts i.castSucc) ^ 2 ≤
        T.mesh * (T.pts i.succ - T.pts i.castSucc) := by
      nlinarith
    have hid : (T.pts i.succ - T.pts i.castSucc) * T.pts i.castSucc =
        (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 -
          (T.pts i.succ - T.pts i.castSucc) ^ 2 / 2 := by
      ring
    linarith
  have hsum : (∑ i : Fin T.n, ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 -
      (T.mesh / 2) * (T.pts i.succ - T.pts i.castSucc))) =
      t ^ 2 / 2 - (T.mesh / 2) * t := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [sum_fin_sub_eq (fun k ↦ T.pts k ^ 2), sum_fin_sub_eq T.pts]
    simp only [T.pts_last, T.pts_zero]
    ring
  calc t ^ 2 / 2 - (T.mesh / 2) * t
      = ∑ i : Fin T.n, ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 -
          (T.mesh / 2) * (T.pts i.succ - T.pts i.castSucc)) := hsum.symm
    _ ≤ ∑ i : Fin T.n, (T.pts i.succ - T.pts i.castSucc) * T.pts i.castSucc :=
        Finset.sum_le_sum fun i _ ↦ hle i

/-- Lower bound on `partVarSum exampleMF id univ δ` for the uniform `N`-step partition of
`[0, t]` when `0 < t`, `0 ≤ δ`, and `0 < N`. -/
theorem partVarSum_exampleMF_uniform_ge {t δ : ℝ} (h0t : 0 < t) (hδ : 0 ≤ δ) {N : ℕ}
    (hN : 0 < N) :
    ENNReal.ofReal (t ^ 2 / 2 - t ^ 2 / (2 * N)) ≤
      partVarSum exampleMF id univ δ (IntervalPartition.uniform h0t N hN) := by
  have h := partVarSum_exampleMF_ge hδ (IntervalPartition.uniform h0t N hN)
  rw [IntervalPartition.mesh_uniform h0t hN] at h
  convert h using 2
  ring

private lemma cumVarEpsDelta_exampleMF_le {t δ ε : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    cumVarEpsDelta exampleMF id univ 0 δ ε t ≤ ENNReal.ofReal (t ^ 2 / 2 + (ε / 2 + δ) * t) := by
  rcases ht.eq_or_lt with rfl | h0t
  · simp
  rw [cumVarEpsDelta_eq_iSup_of_lt _ _ _ h0t]
  refine iSup₂_le fun T hT ↦ (partVarSum_exampleMF_le hδ T).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : T.mesh / 2 * t ≤ ε / 2 * t := by nlinarith [ht, hT]
  linarith

/-- Upper bound on the `δ`-perturbed cumulative variation `η^δ(t)` for `0 ≤ t` and `0 ≤ δ`. -/
theorem cumVarDelta_exampleMF_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    cumVarDelta exampleMF id univ 0 δ t ≤ ENNReal.ofReal (t ^ 2 / 2 + δ * t) := by
  have hlim1 : Tendsto (fun ε ↦ cumVarEpsDelta exampleMF id univ 0 δ ε t) (𝓝[>] (0 : ℝ))
      (𝓝 (cumVarDelta exampleMF id univ 0 δ t)) :=
    tendsto_cumVarEpsDelta exampleMF id univ 0 δ t
  have hcont : Continuous fun ε : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2 + (ε / 2 + δ) * t) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim2 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2 + (ε / 2 + δ) * t))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (t ^ 2 / 2 + δ * t))) := by
    have h0 : ENNReal.ofReal (t ^ 2 / 2 + ((0 : ℝ) / 2 + δ) * t) =
        ENNReal.ofReal (t ^ 2 / 2 + δ * t) := by
      ring_nf
    rw [← h0]
    exact hcont.continuousWithinAt
  exact le_of_tendsto_of_tendsto' hlim1 hlim2 fun ε ↦ cumVarEpsDelta_exampleMF_le ht hδ

/-- Lower bound `ENNReal.ofReal (t ^ 2 / 2) ≤ cumVarDelta exampleMF id univ 0 δ t` via uniform
partitions for `0 ≤ t` and `0 ≤ δ`. -/
theorem le_cumVarDelta_exampleMF {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    ENNReal.ofReal (t ^ 2 / 2) ≤ cumVarDelta exampleMF id univ 0 δ t := by
  rcases ht.eq_or_lt with rfl | h0t
  · simp
  rw [cumVarDelta_def]
  refine le_iInf₂ fun ε hε ↦ ?_
  have hev : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (t ^ 2 / 2 - t ^ 2 / (2 * (N : ℝ))) ≤
        cumVarEpsDelta exampleMF id univ 0 δ ε t := by
    obtain ⟨M, hM⟩ := exists_nat_gt (t / ε)
    rw [eventually_atTop]
    refine ⟨max M 1, fun N hN ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hN)
    have hNgt : t / ε < (N : ℝ) := hM.trans_le (by exact_mod_cast le_of_max_le_left hN)
    have hmesh : (IntervalPartition.uniform h0t N hNpos).mesh ≤ ε := by
      rw [IntervalPartition.mesh_uniform h0t hNpos, sub_zero]
      have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      rw [div_le_iff₀ hNposR]
      rw [div_lt_iff₀ hε] at hNgt
      linarith
    exact (partVarSum_exampleMF_uniform_ge h0t hδ hNpos).trans
      (partVarSum_le_cumVarEpsDelta _ hmesh)
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (t ^ 2 / 2 - t ^ 2 / (2 * (N : ℝ))))
      atTop (𝓝 (ENNReal.ofReal (t ^ 2 / 2))) := by
    have hlimR : Tendsto (fun N : ℕ ↦ t ^ 2 / 2 - t ^ 2 / (2 * (N : ℝ)))
        atTop (𝓝 (t ^ 2 / 2)) := by
      have hdiv : Tendsto (fun N : ℕ ↦ t ^ 2 / (2 * (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      simpa using tendsto_const_nhds.sub hdiv
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlimR
  exact le_of_tendsto hlim hev

/-- Exact formula `η^δ(t) = ENNReal.ofReal (t ^ 2 / 2 + δ * t)` for the `δ`-perturbed
cumulative variation of `exampleMF` along `id` for `0 ≤ t` and `0 ≤ δ`. -/
theorem cumVarDelta_exampleMF_eq {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    cumVarDelta exampleMF id univ 0 δ t = ENNReal.ofReal (t ^ 2 / 2 + δ * t) := by
  refine le_antisymm (cumVarDelta_exampleMF_le ht hδ) ?_
  rcases ht.eq_or_lt with rfl | h0t
  · simp
  rw [cumVarDelta_def]
  refine le_iInf₂ fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := IntervalPartition.exists_mesh_le h0t.le hε
  refine le_trans ?_ (partVarSum_le_cumVarEpsDelta T hT)
  rw [partVarSum_def]
  have hterm : ∀ i : Fin T.n,
      ENNReal.ofReal ((T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ)) ≤
        ⨆ x ∈ trajectoryTube id (T.pts i.castSucc) (T.pts i.succ) δ,
          ⨆ a ∈ (univ : Set Unit),
            Metric.hausdorffEDist (exampleMF (T.pts i.succ) x a)
              (exampleMF (T.pts i.castSucc) x a) := by
    intro i
    have hx_mem : T.pts i.succ + δ ∈ trajectoryTube id (T.pts i.castSucc) (T.pts i.succ) δ := by
      refine mem_trajectoryTube.mpr ⟨T.pts i.succ, ⟨(T.step_lt i).le, le_rfl⟩, ?_⟩
      simp [Metric.mem_closedBall, abs_of_nonneg hδ]
    refine le_iSup₂_of_le (T.pts i.succ + δ) hx_mem (le_iSup₂_of_le () (mem_univ ()) ?_)
    rw [exampleMF_def, exampleMF_def, hausdorffEDist_mul_singleton]
    have hb0 : 0 ≤ T.pts i.succ := (T.pts_mem_Icc i.succ).1
    have hstep_pos : 0 < T.pts i.succ - T.pts i.castSucc := T.step_pos i
    rw [abs_of_nonneg (mul_nonneg hstep_pos.le (add_nonneg hb0 hδ))]
  have hnonneg : ∀ i : Fin T.n,
      0 ≤ (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) := by
    intro i
    exact mul_nonneg (T.step_pos i).le (add_nonneg (T.pts_mem_Icc i.succ).1 hδ)
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ∀ i : Fin T.n,
      (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
        δ * (T.pts i.succ - T.pts i.castSucc) ≤
        (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) := by
    intro i
    have hid : (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) =
        (T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
          (T.pts i.succ - T.pts i.castSucc) ^ 2 / 2 +
          δ * (T.pts i.succ - T.pts i.castSucc) := by
      ring
    linarith [sq_nonneg (T.pts i.succ - T.pts i.castSucc)]
  have hsum : (∑ i : Fin T.n, ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
      δ * (T.pts i.succ - T.pts i.castSucc))) =
      t ^ 2 / 2 + δ * t := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [sum_fin_sub_eq (fun k ↦ T.pts k ^ 2), sum_fin_sub_eq T.pts]
    simp only [T.pts_last, T.pts_zero]
    ring
  calc t ^ 2 / 2 + δ * t
      = ∑ i : Fin T.n, ((T.pts i.succ ^ 2 - T.pts i.castSucc ^ 2) / 2 +
          δ * (T.pts i.succ - T.pts i.castSucc)) := hsum.symm
    _ ≤ ∑ i : Fin T.n, (T.pts i.succ - T.pts i.castSucc) * (T.pts i.succ + δ) :=
        Finset.sum_le_sum fun i _ ↦ hle i

/-- For `t ∈ [0, 1]`, the localized cumulative variation of `exampleMF` along `id` equals
`ENNReal.ofReal (t ^ 2 / 2)`. -/
theorem cumVar_exampleMF_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cumVar exampleMF id univ 0 t = ENNReal.ofReal (t ^ 2 / 2) := by
  refine le_antisymm ?_ ?_
  · have hlim1 : Tendsto (fun δ ↦ cumVarDelta exampleMF id univ 0 δ t) (𝓝[>] (0 : ℝ))
        (𝓝 (cumVar exampleMF id univ 0 t)) :=
      tendsto_cumVarDelta exampleMF id univ 0 t
    have hcont : Continuous fun δ : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2 + δ * t) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim2 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (t ^ 2 / 2 + δ * t)) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (t ^ 2 / 2))) := by
      have h0 : ENNReal.ofReal (t ^ 2 / 2 + (0 : ℝ) * t) = ENNReal.ofReal (t ^ 2 / 2) := by
        ring_nf
      rw [← h0]
      exact hcont.continuousWithinAt
    refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact cumVarDelta_exampleMF_le ht.1 hδ.le
  · rw [cumVar_def]
    exact le_iInf₂ fun δ hδ ↦ le_cumVarDelta_exampleMF ht.1 hδ.le

/-- For `t ∈ [0, 1]`, the real-valued localized cumulative variation of `exampleMF` along `id`
equals `t ^ 2 / 2`. -/
theorem toReal_cumVar_exampleMF_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (cumVar exampleMF id univ 0 t).toReal = t ^ 2 / 2 := by
  rw [cumVar_exampleMF_eq ht, ENNReal.toReal_ofReal (by positivity)]

/-- The multifunction `exampleMF` has bounded variation along `id` on `[0, 1]`. -/
theorem hasBoundedVariationAlong_exampleMF : HasBoundedVariationAlong exampleMF id univ 0 1 := by
  rw [hasBoundedVariationAlong_iff, cumVar_exampleMF_eq ⟨zero_le_one, le_rfl⟩]
  exact ENNReal.ofReal_lt_top

/-! ### 3. Increment comparison on `[0, 1]` -/

/-- Exact formula for the increment difference between the unlocalized and trajectory-localized
cumulative variations on any nontrivial subinterval `[s, t] ⊆ [0, 1]`. -/
theorem exampleSimpleVar_sub_cumVar_eq {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ((exampleSimpleVar t).toReal - (exampleSimpleVar s).toReal) -
      ((cumVar exampleMF id univ 0 t).toReal - (cumVar exampleMF id univ 0 s).toReal) =
      (t - s) * (1 - (t + s) / 2) := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.le.trans ht⟩
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst.le, ht⟩
  rw [toReal_exampleSimpleVar_eq htIcc, toReal_exampleSimpleVar_eq hsIcc,
    toReal_cumVar_exampleMF_eq htIcc, toReal_cumVar_exampleMF_eq hsIcc]
  ring

/-- The unlocalized cumulative variation strictly exceeds the trajectory-localized cumulative
variation in increment on every nontrivial subinterval `[s, t] ⊆ [0, 1]`. -/
theorem exampleSimpleVar_sub_cumVar_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    0 < ((exampleSimpleVar t).toReal - (exampleSimpleVar s).toReal) -
      ((cumVar exampleMF id univ 0 t).toReal - (cumVar exampleMF id univ 0 s).toReal) := by
  rw [exampleSimpleVar_sub_cumVar_eq hs hst ht]
  exact mul_pos (sub_pos.mpr hst) (by linarith)

/-! ### 4. Induced Stieltjes Borel measures and strict minorization -/

/-- The Stieltjes function `t ↦ max 0 (min t 1)` extending `exampleSimpleVar` to `ℝ`. -/
def etaSimpleStieltjes : StieltjesFunction ℝ where
  toFun := fun t ↦ max 0 (min t 1)
  mono' := fun _ _ hab ↦ max_le_max le_rfl (min_le_min hab le_rfl)
  right_continuous' := fun _ ↦
    (continuous_const.max (continuous_id.min continuous_const)).continuousWithinAt

/-- The Stieltjes function `t ↦ (max 0 (min t 1)) ^ 2 / 2` extending `cumVar exampleMF id univ 0`
to `ℝ`. -/
def etaRefinedStieltjes : StieltjesFunction ℝ where
  toFun := fun t ↦ (max 0 (min t 1)) ^ 2 / 2
  mono' := fun a b hab ↦ by
    dsimp only
    have hle : max (0 : ℝ) (min a 1) ≤ max 0 (min b 1) :=
      max_le_max le_rfl (min_le_min hab le_rfl)
    have h0 : 0 ≤ max (0 : ℝ) (min a 1) := le_max_left 0 _
    nlinarith
  right_continuous' := fun _ ↦ by fun_prop

/-- The Stieltjes function representing the excess variation `η_simple - η` on `ℝ`. -/
def etaDiffStieltjes : StieltjesFunction ℝ where
  toFun := fun t ↦ max 0 (min t 1) - (max 0 (min t 1)) ^ 2 / 2
  mono' := fun a b hab ↦ by
    let u := max (0 : ℝ) (min a 1)
    let v := max (0 : ℝ) (min b 1)
    have huv : u ≤ v := max_le_max le_rfl (min_le_min hab le_rfl)
    have hv1 : v ≤ 1 := max_le zero_le_one (min_le_right b 1)
    have hdiff : (v - v ^ 2 / 2) - (u - u ^ 2 / 2) = (v - u) * (1 - (u + v) / 2) := by ring
    have hnonneg : 0 ≤ (v - u) * (1 - (u + v) / 2) :=
      mul_nonneg (sub_nonneg.mpr huv) (by linarith)
    linarith
  right_continuous' := fun _ ↦ by fun_prop

@[simp]
theorem etaSimpleStieltjes_apply (t : ℝ) : etaSimpleStieltjes t = max 0 (min t 1) := by
  rw [etaSimpleStieltjes]

@[simp]
theorem etaRefinedStieltjes_apply (t : ℝ) :
    etaRefinedStieltjes t = (max 0 (min t 1)) ^ 2 / 2 := by
  rw [etaRefinedStieltjes]

@[simp]
theorem etaDiffStieltjes_apply (t : ℝ) :
    etaDiffStieltjes t = max 0 (min t 1) - (max 0 (min t 1)) ^ 2 / 2 := by
  rw [etaDiffStieltjes]

/-- `etaSimpleStieltjes` is continuous on `ℝ`. -/
theorem continuous_etaSimpleStieltjes : Continuous etaSimpleStieltjes :=
  continuous_const.max (continuous_id.min continuous_const)

/-- `etaRefinedStieltjes` is continuous on `ℝ`. -/
theorem continuous_etaRefinedStieltjes : Continuous etaRefinedStieltjes := by
  change Continuous fun t : ℝ ↦ (max 0 (min t 1)) ^ 2 / 2
  fun_prop

/-- `etaDiffStieltjes` is continuous on `ℝ`. -/
theorem continuous_etaDiffStieltjes : Continuous etaDiffStieltjes := by
  change Continuous fun t : ℝ ↦ max 0 (min t 1) - (max 0 (min t 1)) ^ 2 / 2
  fun_prop

/-- Additive decomposition `etaSimpleStieltjes = etaRefinedStieltjes + etaDiffStieltjes`. -/
theorem etaSimpleStieltjes_eq_add :
    etaSimpleStieltjes = etaRefinedStieltjes + etaDiffStieltjes := by
  ext t
  simp only [StieltjesFunction.add_apply, etaSimpleStieltjes_apply, etaRefinedStieltjes_apply,
    etaDiffStieltjes_apply]
  ring

/-- Additive decomposition of the induced Borel measures. -/
theorem etaSimpleStieltjes_measure_eq_add :
    etaSimpleStieltjes.measure = etaRefinedStieltjes.measure + etaDiffStieltjes.measure := by
  rw [etaSimpleStieltjes_eq_add, StieltjesFunction.measure_add]

/-- The Stieltjes measure of `etaSimpleStieltjes` is finite. -/
instance instIsFiniteMeasureEtaSimpleStieltjes : IsFiniteMeasure etaSimpleStieltjes.measure :=
  etaSimpleStieltjes.isFiniteMeasure_of_forall_abs_le (C := 1) fun t ↦ by
    rw [etaSimpleStieltjes_apply, abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_right t 1)

/-- The Stieltjes measure of `etaRefinedStieltjes` is finite. -/
instance instIsFiniteMeasureEtaRefinedStieltjes : IsFiniteMeasure etaRefinedStieltjes.measure :=
  etaRefinedStieltjes.isFiniteMeasure_of_forall_abs_le (C := 1) fun t ↦ by
    have h0 : 0 ≤ max (0 : ℝ) (min t 1) := le_max_left 0 _
    have h1 : max (0 : ℝ) (min t 1) ≤ 1 := max_le zero_le_one (min_le_right t 1)
    rw [etaRefinedStieltjes_apply, abs_of_nonneg (by positivity)]
    nlinarith

/-- The Stieltjes measure of `etaDiffStieltjes` is finite. -/
instance instIsFiniteMeasureEtaDiffStieltjes : IsFiniteMeasure etaDiffStieltjes.measure :=
  etaDiffStieltjes.isFiniteMeasure_of_forall_abs_le (C := 1) fun t ↦ by
    have h0 : 0 ≤ max (0 : ℝ) (min t 1) := le_max_left 0 _
    have h1 : max (0 : ℝ) (min t 1) ≤ 1 := max_le zero_le_one (min_le_right t 1)
    rw [etaDiffStieltjes_apply, abs_of_nonneg (by nlinarith)]
    nlinarith

/-- On `[0, 1]`, `etaSimpleStieltjes t = t`. -/
theorem etaSimpleStieltjes_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaSimpleStieltjes t = t := by
  rw [etaSimpleStieltjes_apply, min_eq_left ht.2, max_eq_right ht.1]

/-- On `[0, 1]`, `etaSimpleStieltjes` agrees with `(exampleSimpleVar t).toReal`. -/
theorem etaSimpleStieltjes_eq_toReal_exampleSimpleVar {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaSimpleStieltjes t = (exampleSimpleVar t).toReal := by
  rw [etaSimpleStieltjes_eq_of_mem_Icc ht, toReal_exampleSimpleVar_eq ht]

/-- On `[0, 1]`, `ENNReal.ofReal (etaSimpleStieltjes t) = exampleSimpleVar t`. -/
theorem ofReal_etaSimpleStieltjes_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (etaSimpleStieltjes t) = exampleSimpleVar t := by
  rw [etaSimpleStieltjes_eq_of_mem_Icc ht, exampleSimpleVar_eq ht]

/-- On `[0, 1]`, `etaRefinedStieltjes t = t ^ 2 / 2`. -/
theorem etaRefinedStieltjes_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaRefinedStieltjes t = t ^ 2 / 2 := by
  rw [etaRefinedStieltjes_apply, min_eq_left ht.2, max_eq_right ht.1]

/-- On `[0, 1]`, `etaRefinedStieltjes` agrees with `(cumVar exampleMF id univ 0 t).toReal`. -/
theorem etaRefinedStieltjes_eq_toReal_cumVar {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaRefinedStieltjes t = (cumVar exampleMF id univ 0 t).toReal := by
  rw [etaRefinedStieltjes_eq_of_mem_Icc ht, toReal_cumVar_exampleMF_eq ht]

/-- On `[0, 1]`, `ENNReal.ofReal (etaRefinedStieltjes t) = cumVar exampleMF id univ 0 t`. -/
theorem ofReal_etaRefinedStieltjes_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (etaRefinedStieltjes t) = cumVar exampleMF id univ 0 t := by
  rw [etaRefinedStieltjes_eq_of_mem_Icc ht, cumVar_exampleMF_eq ht]

/-- On `[0, 1]`, `etaDiffStieltjes t = t - t ^ 2 / 2`. -/
theorem etaDiffStieltjes_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaDiffStieltjes t = t - t ^ 2 / 2 := by
  rw [etaDiffStieltjes_apply, min_eq_left ht.2, max_eq_right ht.1]

/-- On `[0, 1]`, the measure `etaSimpleStieltjes.measure (Icc 0 t)` agrees with
`exampleSimpleVar t`. -/
theorem etaSimpleStieltjes_measure_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaSimpleStieltjes.measure (Icc 0 t) = exampleSimpleVar t := by
  rw [StieltjesFunction.measure_Icc,
    (continuous_etaSimpleStieltjes.continuousWithinAt (s := Iic 0) (x := 0)).leftLim_eq,
    etaSimpleStieltjes_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩, sub_zero,
    ofReal_etaSimpleStieltjes_eq ht]

/-- On `[0, 1]`, the measure `etaRefinedStieltjes.measure (Icc 0 t)` agrees with
`cumVar exampleMF id univ 0 t`. -/
theorem etaRefinedStieltjes_measure_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    etaRefinedStieltjes.measure (Icc 0 t) = cumVar exampleMF id univ 0 t := by
  rw [StieltjesFunction.measure_Icc,
    (continuous_etaRefinedStieltjes.continuousWithinAt (s := Iic 0) (x := 0)).leftLim_eq,
    etaRefinedStieltjes_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩, zero_pow two_ne_zero, zero_div,
    sub_zero, ofReal_etaRefinedStieltjes_eq ht]

private lemma etaDiffStieltjes_measure_pos_of_interior_nonempty {D : Set ℝ}
    (hD : D ⊆ Icc (0 : ℝ) 1) (hD_int : (interior D).Nonempty) :
    0 < etaDiffStieltjes.measure D := by
  obtain ⟨x₀, hx₀⟩ := hD_int
  obtain ⟨a, b, hx₀_mem, hIoo⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hx₀)
  have hIoo_D : Ioo a b ⊆ D := hIoo.trans interior_subset
  have hIoo_Icc : Ioo a b ⊆ Icc (0 : ℝ) 1 := hIoo_D.trans hD
  have hab : a < b := hx₀_mem.1.trans hx₀_mem.2
  have ha0 : 0 ≤ a := by
    by_contra ha
    push Not at ha
    have hc : (a + min b 0) / 2 ∈ Ioo a b :=
      ⟨by linarith [lt_min hab ha], by linarith [min_le_left b 0]⟩
    have hc0 : (a + min b 0) / 2 < 0 := by linarith [min_le_right b 0]
    exact hc0.not_ge (hIoo_Icc hc).1
  have hb1 : b ≤ 1 := by
    by_contra hb
    push Not at hb
    have hc : (max a 1 + b) / 2 ∈ Ioo a b :=
      ⟨by linarith [le_max_left a 1], by linarith [max_lt hab hb]⟩
    have hc1 : 1 < (max a 1 + b) / 2 := by linarith [le_max_right a 1]
    exact hc1.not_ge (hIoo_Icc hc).2
  have hpos : 0 < etaDiffStieltjes.measure (Ioo a b) := by
    rw [StieltjesFunction.measure_Ioo,
      (continuous_etaDiffStieltjes.continuousWithinAt (s := Iic b) (x := b)).leftLim_eq,
      etaDiffStieltjes_eq_of_mem_Icc ⟨ha0.trans hab.le, hb1⟩,
      etaDiffStieltjes_eq_of_mem_Icc ⟨ha0, hab.le.trans hb1⟩]
    have hfac : (b - b ^ 2 / 2) - (a - a ^ 2 / 2) = (b - a) * (1 - (a + b) / 2) := by ring
    rw [hfac, ENNReal.ofReal_pos]
    exact mul_pos (sub_pos.mpr hab) (by linarith)
  exact lt_of_lt_of_le hpos (measure_mono hIoo_D)

/-- For any subset `D ⊆ [0, 1]` with nonempty interior (in particular, any Borel subset), the
refined Stieltjes measure strictly minorizes the simple Stieltjes measure on `D`. -/
theorem etaRefinedStieltjes_measure_lt_etaSimpleStieltjes {D : Set ℝ}
    (hD : D ⊆ Icc (0 : ℝ) 1) (hD_int : (interior D).Nonempty) :
    etaRefinedStieltjes.measure D < etaSimpleStieltjes.measure D := by
  have hpos : 0 < etaDiffStieltjes.measure D :=
    etaDiffStieltjes_measure_pos_of_interior_nonempty hD hD_int
  rw [etaSimpleStieltjes_measure_eq_add, add_apply]
  exact ENNReal.lt_add_right (measure_ne_top etaRefinedStieltjes.measure D) hpos.ne'

/-- For any subset `D ⊆ [0, 1]` with nonempty interior (in particular, any Borel subset), the
real-valued measure difference `etaSimpleStieltjes.measure.real D -
etaRefinedStieltjes.measure.real D` is strictly positive. -/
theorem etaSimpleStieltjes_measureReal_sub_pos {D : Set ℝ}
    (hD : D ⊆ Icc (0 : ℝ) 1) (hD_int : (interior D).Nonempty) :
    0 < etaSimpleStieltjes.measure.real D - etaRefinedStieltjes.measure.real D := by
  have hlt := etaRefinedStieltjes_measure_lt_etaSimpleStieltjes hD hD_int
  have hreal := ENNReal.toReal_strict_mono (measure_ne_top etaSimpleStieltjes.measure D) hlt
  exact sub_pos.mpr hreal

/-- For any subset `D ⊆ [0, 1]` with nonempty interior (in particular, any Borel subset),
`∫ t in D, 1 dη_simple - ∫ t in D, 1 dη > 0`. -/
theorem setIntegral_one_etaSimpleStieltjes_sub_etaRefinedStieltjes_pos {D : Set ℝ}
    (hD : D ⊆ Icc (0 : ℝ) 1) (hD_int : (interior D).Nonempty) :
    0 < (∫ _ in D, (1 : ℝ) ∂etaSimpleStieltjes.measure) -
      (∫ _ in D, (1 : ℝ) ∂etaRefinedStieltjes.measure) := by
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  exact etaSimpleStieltjes_measureReal_sub_pos hD hD_int

/-- For `0 ≤ s ≤ t ≤ 1`, `etaSimpleStieltjes.measure (Ioc s t)` agrees with
`exampleSimpleVar t - exampleSimpleVar s`. -/
theorem etaSimpleStieltjes_measure_Ioc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    etaSimpleStieltjes.measure (Ioc s t) = exampleSimpleVar t - exampleSimpleVar s := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  rw [StieltjesFunction.measure_Ioc, etaSimpleStieltjes_eq_of_mem_Icc htIcc,
    etaSimpleStieltjes_eq_of_mem_Icc hsIcc, exampleSimpleVar_eq htIcc,
    exampleSimpleVar_eq hsIcc, ENNReal.ofReal_sub _ hs]

/-- For `0 ≤ s ≤ t ≤ 1`, `etaRefinedStieltjes.measure (Ioc s t)` agrees with
`cumVar exampleMF id univ 0 t - cumVar exampleMF id univ 0 s`. -/
theorem etaRefinedStieltjes_measure_Ioc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    etaRefinedStieltjes.measure (Ioc s t) =
      cumVar exampleMF id univ 0 t - cumVar exampleMF id univ 0 s := by
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
  rw [StieltjesFunction.measure_Ioc, etaRefinedStieltjes_eq_of_mem_Icc htIcc,
    etaRefinedStieltjes_eq_of_mem_Icc hsIcc, cumVar_exampleMF_eq htIcc,
    cumVar_exampleMF_eq hsIcc, ENNReal.ofReal_sub _ (by positivity)]

end Papers.arxiv_1411_0155
