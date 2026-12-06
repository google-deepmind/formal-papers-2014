module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Ding, Fode Zhang, Shiqing Zhang, "New
   Quantitative Deformation Lemma and New Mountain Pass Theorem", arXiv:1402.4602 (submitted
   2014-02-19, updated 2014-08-21), https://arxiv.org/abs/1402.4602. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_1402_4602.MountainPass

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Source Discrepancies and Obstruction Counterexamples

This module formalizes concrete counterexamples and structural obstruction lemmas on `ℝ` and
general topological spaces documenting the mathematical statement discrepancies in Liang Ding,
Fode Zhang, and Shiqing Zhang, *New Quantitative Deformation Lemma and New Mountain Pass Theorem*
(`arXiv:1402.4602`), under standard Lean axioms:

- **Section 3 unguarded exceptional set and ODE equilibrium obstruction**:
  - `erratum_thm3_1_unguarded_D`: when `D` is permitted inside `φ ⁻¹' [c - (1 / 2) * ε, c + ε]`,
    it overlaps `[c + (3 / 5) * ε, c + ε]`, making the fixing condition on `D` incompatible with
    lowering `[c + (3 / 5) * ε, c + ε]` below `c - ε` (witnessed on `ℝ` with `φ = id`, `c = 0`,
    `ε = 1 / 2`).
  - `erratum_thm3_1_ode_equilibrium_obstruction`: if an autonomous locally Lipschitz vector field
    `f` vanishes on `D = φ ⁻¹' {c}` (`c = 0`), uniqueness of ODE solutions traps any trajectory
    starting below `c` strictly below `c` on `[0, 2 * ε]`.
- **Remark 3.1 non-critical points on a `supinf` critical level set**:
  - `remark31Counterexample` (`x ↦ x * (x - 2) * (x - 3) * (x - 20)`): a $C^2$ functional on `ℝ`
    satisfying the global Palais--Smale condition whose `supinf` level `c₁` relative to `e = 2`
    is attained at a critical point yet also contains a non-critical point `x₀ ∈ [3, 4]` in
    `φ ⁻¹' {c₁}`.
- **Section 4 minimax endpoint obstruction and linear/quadratic counterexamples**:
  - `erratum_sec4_linear_counterexample`: `φ = id` on `ℝ` with `e = 2`, `r = 1` satisfies all
    explicit hypotheses of Section 4 (`φ 0 = c₁ ≠ c₂ = φ e` and Palais--Smale), yet has
    `‖fderiv ℝ φ u‖ = 1` everywhere so no approximate critical point exists for `ε = 1 / 4`.
  - `erratum_sec4_quadratic_barrier_counterexample`: `φ(x) = x ^ 2` on `ℝ` with `e = 2`, `r = 1`
    satisfies the Section 4 hypotheses together with the sphere barrier `φ 0 < inf_{‖u‖=1} φ`
    and Palais--Smale, yet fails approximate criticality around `c₂ = φ e = 4` for `ε = 1 / 4`.
  - `erratum_sec4_deformation_obstruction`: any continuous deformation `η` fixing `0` and `e`
    preserves `midpointMountainPassPaths e` and therefore cannot raise `pathInfimum` above `φ 0`
    or lower `TauCeti.pathSupremum` below `φ e`.

## Main declarations

- `Papers.arxiv_1402_4602.erratum_thm3_1_unguarded_D`
- `Papers.arxiv_1402_4602.erratum_thm3_1_ode_equilibrium_obstruction`
- `Papers.arxiv_1402_4602.remark31Counterexample`,
  `Papers.arxiv_1402_4602.remark31Counterexample_def`,
  `Papers.arxiv_1402_4602.contDiff_remark31Counterexample`,
  `Papers.arxiv_1402_4602.isPalaisSmale_remark31Counterexample`,
  `Papers.arxiv_1402_4602.erratum_remark3_1_level_set_not_all_critical`
- `Papers.arxiv_1402_4602.erratum_sec4_linear_counterexample`
- `Papers.arxiv_1402_4602.erratum_sec4_quadratic_barrier_counterexample`
- `Papers.arxiv_1402_4602.erratum_sec4_deformation_obstruction`

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Theorem 3.1 (`main.tex:166–255`): `erratum_thm3_1_unguarded_D`,
  `erratum_thm3_1_ode_equilibrium_obstruction`
- Section 3, Remark 3.1 (`main.tex:256–261`): `remark31Counterexample`,
  `erratum_remark3_1_level_set_not_all_critical`
- Section 4 (`main.tex:269–297, 339–498`) and Remark 4.4 (`main.tex:555–559`):
  `erratum_sec4_linear_counterexample`, `erratum_sec4_quadratic_barrier_counterexample`,
  `erratum_sec4_deformation_obstruction`

This module contains the Lean counterexamples and obstruction lemmas accompanying
`README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_1402_4602

/-! ### Private helpers -/

private lemma abs_deriv_le_norm_fderiv {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) :
    |d| ≤ ‖fderiv ℝ f x‖ := by
  have h1 : fderiv ℝ f x 1 = d := by
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hnorm := (fderiv ℝ f x).le_opNorm (1 : ℝ)
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hnorm
  exact hnorm

private lemma fderiv_ne_zero_of_hasDerivAt {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) : fderiv ℝ f x ≠ 0 := by
  intro hzero
  have hle := abs_deriv_le_norm_fderiv hd
  rw [hzero, norm_zero] at hle
  exact hd0 (abs_nonpos_iff.mp hle)

private noncomputable def clampedLinearPath : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ max 0 (min 2 (8 * (t : ℝ) - 2)),
    continuous_const.max
      (continuous_const.min ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩

private lemma clampedLinearPath_apply (t : Icc (0 : ℝ) 1) :
    clampedLinearPath t = max 0 (min 2 (8 * (t : ℝ) - 2)) := rfl

private lemma clampedLinearPath_mem : clampedLinearPath ∈ midpointMountainPassPaths (2 : ℝ) := by
  refine mem_midpointMountainPassPaths_iff.mpr ⟨?_, ?_⟩
  · rw [clampedLinearPath_apply, coe_quarterIcc]
    norm_num
  · rw [clampedLinearPath_apply, coe_halfIcc]
    norm_num

private lemma clampedLinearPath_bounds (t : Icc (0 : ℝ) 1) :
    0 ≤ clampedLinearPath t ∧ clampedLinearPath t ≤ 2 := by
  rw [clampedLinearPath_apply]
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 2 _)⟩

private lemma exists_critical_point_of_approx {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ}
    (hps : TauCeti.IsPalaisSmaleAt φ c)
    (happrox : ∀ {ε : ℝ}, 0 < ε →
      ∃ u : X, c - 2 * ε ≤ φ u ∧ φ u ≤ c + 2 * ε ∧ ‖fderiv ℝ φ u‖ < 2 * ε) :
    ∃ u : X, φ u = c ∧ fderiv ℝ φ u = 0 := by
  have hstep : ∀ n : ℕ, ∃ x : X,
      |φ x - c| ≤ 1 / ((n : ℝ) + 1) ∧ ‖fderiv ℝ φ x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨x, hlo, hhi, hdf⟩ := happrox hε
    have h2 : 2 * ((1 : ℝ) / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
      field_simp
    rw [h2] at hlo hhi hdf
    exact ⟨x, abs_le.mpr ⟨by linarith, by linarith⟩, hdf⟩
  choose u hu_val hu_df using hstep
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hval_lim : Tendsto (φ ∘ u) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n)
  have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_df n).le)
  have hps_seq : TauCeti.IsPalaisSmaleSeqAt φ c u :=
    TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hval_lim, hdf_lim⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp hps u hps_seq
  have hsub := hps_seq.comp_strictMono hσ
  have hφx : φ x₀ = c :=
    tendsto_nhds_unique ((hφ.continuous.tendsto x₀).comp hlim) hsub.tendsto_apply
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdf_zero : ‖fderiv ℝ φ x₀‖ = 0 := tendsto_nhds_unique
    (((hφ1.continuous_fderiv one_ne_zero).norm.tendsto x₀).comp hlim) hsub.tendsto_norm_fderiv
  exact ⟨x₀, hφx, norm_eq_zero.mp hdf_zero⟩

/-! ### Section 3: Unguarded D Counterexample and ODE Equilibrium Obstruction -/

/-- Counterexample showing that permitting `D` inside `φ ⁻¹' Set.Icc (c - (1 / 2) * ε) (c + ε)`
violates the deformation theorem: on `ℝ` with `φ = id`, `c = 0`, `ε = 1 / 2`, and
`D = φ ⁻¹' Set.Icc (-1 / 4) (1 / 2)`, all hypotheses hold yet no continuous map `η : C(ℝ, ℝ)` can
fix the complement of `φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε) \ D` while pushing
`φ ⁻¹' Set.Icc (c + (3 / 5) * ε) (c + ε)` into `φ ⁻¹' Set.Iic (c - ε)`. -/
theorem erratum_thm3_1_unguarded_D :
    let φ : ℝ → ℝ := id
    let c : ℝ := 0
    let ε : ℝ := 1 / 2
    let D : Set ℝ := φ ⁻¹' Set.Icc (c - (1 / 2 : ℝ) * ε) (c + ε)
    ContDiff ℝ 2 φ ∧ 0 < ε ∧
      (∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖) ∧
      D ⊆ φ ⁻¹' Set.Icc (c - (1 / 2 : ℝ) * ε) (c + ε) ∧
      ¬ ∃ η : C(ℝ, ℝ),
        (∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε) \ D, η u = u) ∧
        η '' (φ ⁻¹' Set.Icc (c - ε) (c - (3 / 5 : ℝ) * ε)) ⊆ φ ⁻¹' Set.Ici (c + ε) ∧
        η '' (φ ⁻¹' Set.Icc (c + (3 / 5 : ℝ) * ε) (c + ε)) ⊆ φ ⁻¹' Set.Iic (c - ε) := by
  dsimp only
  refine ⟨contDiff_id, by norm_num, fun u _ ↦ ?_, Subset.rfl, ?_⟩
  · have hle := abs_deriv_le_norm_fderiv (hasDerivAt_id u)
    rw [abs_one] at hle
    linarith
  · rintro ⟨η, hfix, -, hdown⟩
    have hu_not_mem : (1 / 2 : ℝ) ∉
        (id : ℝ → ℝ) ⁻¹' Set.Icc (0 - 2 * (1 / 2 : ℝ)) (0 + 2 * (1 / 2 : ℝ)) \
          (id : ℝ → ℝ) ⁻¹' Set.Icc (0 - (1 / 2 : ℝ) * (1 / 2 : ℝ)) (0 + (1 / 2 : ℝ)) := by
      intro hmem
      apply hmem.2
      change (1 / 2 : ℝ) ∈ Set.Icc _ _
      norm_num
    have hfix_val : η (1 / 2 : ℝ) = 1 / 2 := hfix (1 / 2) hu_not_mem
    have hu_in_upper : (1 / 2 : ℝ) ∈
        (id : ℝ → ℝ) ⁻¹' Set.Icc (0 + (3 / 5 : ℝ) * (1 / 2 : ℝ)) (0 + (1 / 2 : ℝ)) := by
      change (1 / 2 : ℝ) ∈ Set.Icc _ _
      norm_num
    have hdown_val : η (1 / 2 : ℝ) ∈ (id : ℝ → ℝ) ⁻¹' Set.Iic (0 - (1 / 2 : ℝ)) :=
      hdown ⟨1 / 2, hu_in_upper, rfl⟩
    change η (1 / 2 : ℝ) ≤ 0 - (1 / 2 : ℝ) at hdown_val
    linarith

/-- Equilibrium obstruction for the autonomous ODE argument when `f` vanishes on `D = φ ⁻¹' {c}`:
on `ℝ` with `φ = id`, `c = 0`, `ε = 1 / 2`, if `f 0 = 0` and `f` is Lipschitz on a neighborhood of
`0`, then any trajectory `σ` solving `σ'(t) = f(σ(t))` on `[0, 2 * ε]` from an initial point
`σ 0 ∈ φ ⁻¹' Set.Icc (c - ε) (c - (3 / 5) * ε)` satisfies `σ t < c + ε` (in fact `σ t < 0`)
throughout `[0, 2 * ε]`. -/
theorem erratum_thm3_1_ode_equilibrium_obstruction {f σ : ℝ → ℝ} :
    let φ : ℝ → ℝ := id
    let c : ℝ := 0
    let ε : ℝ := 1 / 2
    f 0 = 0 →
    (∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.ball 0 r)) →
    (∀ t ∈ Set.Icc (0 : ℝ) (2 * ε), HasDerivAt σ (f (σ t)) t) →
    σ 0 ∈ φ ⁻¹' Set.Icc (c - ε) (c - (3 / 5 : ℝ) * ε) →
    ∀ t ∈ Set.Icc (0 : ℝ) (2 * ε), σ t < c + ε := by
  dsimp only
  intro hf0 ⟨r, hr_pos, L, hL⟩ hode hinit
  have hinit_neg : σ 0 < 0 := by
    have hhi : σ 0 ≤ 0 - (3 / 5 : ℝ) * (1 / 2 : ℝ) := hinit.2
    linarith
  have hneg : ∀ t ∈ Set.Icc (0 : ℝ) (2 * (1 / 2 : ℝ)), σ t < 0 := by
    by_contra! hnonneg
    obtain ⟨t₁, ht₁_mem, ht₁_ge⟩ := hnonneg
    have hcont : ContinuousOn σ (Set.Icc (0 : ℝ) (2 * (1 / 2 : ℝ))) := fun t ht ↦
      (hode t ht).continuousAt.continuousWithinAt
    have h0_le_t₁ : (0 : ℝ) ≤ t₁ := ht₁_mem.1
    have h0_mem : (0 : ℝ) ∈ Set.Icc (σ 0) (σ t₁) := ⟨hinit_neg.le, ht₁_ge⟩
    obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc h0_le_t₁
      (hcont.mono (Set.Icc_subset_Icc_right ht₁_mem.2)) h0_mem
    let Z : Set ℝ := Set.Icc (0 : ℝ) (2 * (1 / 2 : ℝ)) ∩ σ ⁻¹' {0}
    have hZ_ne : Z.Nonempty := ⟨t₂, ⟨ht₂_mem.1, ht₂_mem.2.trans ht₁_mem.2⟩, ht₂_zero⟩
    have hZ_closed : IsClosed Z :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf Z
    have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) (2 * (1 / 2 : ℝ)) := ht₀_mem.1
    have ht₀_zero : σ t₀ = 0 := ht₀_mem.2
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_icc.1 ?_
      intro heq
      rw [← heq] at ht₀_zero
      linarith
    have hcont_t₀ : ContinuousAt σ t₀ := (hode t₀ ht₀_icc).continuousAt
    have hball_nhds : σ ⁻¹' Metric.ball 0 r ∈ 𝓝 t₀ :=
      hcont_t₀.preimage_mem_nhds (by rw [ht₀_zero]; exact Metric.ball_mem_nhds 0 hr_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hball_nhds
    let δ : ℝ := min t₀ (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min ht₀_pos (half_pos hδ₁_pos)
    have hsub_icc : Set.Icc (t₀ - δ) t₀ ⊆ Set.Icc (0 : ℝ) (2 * (1 / 2 : ℝ)) := by
      intro t ht
      exact ⟨by linarith [ht.1, min_le_left t₀ (δ₁ / 2)], ht.2.trans ht₀_icc.2⟩
    have hsub_ball : ∀ t ∈ Set.Ioc (t₀ - δ) t₀, σ t ∈ Metric.ball 0 r := by
      intro t ht
      have hdist : t ∈ Metric.ball t₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hδ_le : δ ≤ δ₁ / 2 := min_le_right t₀ (δ₁ / 2)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hδ₁_ball hdist
    have heq_on : Set.EqOn σ (fun _ ↦ (0 : ℝ)) (Set.Icc (t₀ - δ) t₀) :=
      ODE_solution_unique_of_mem_Icc_left (v := fun _ y ↦ f y) (s := fun _ ↦ Metric.ball 0 r)
        (K := L) (fun _ _ ↦ hL) (hcont.mono hsub_icc)
        (fun t ht ↦ (hode t (hsub_icc (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
        hsub_ball continuousOn_const
        (fun t _ ↦ by simpa only [hf0] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
        (fun _ _ ↦ Metric.mem_ball_self hr_pos) ht₀_zero
    have hleft_mem : t₀ - δ ∈ Set.Icc (t₀ - δ) t₀ := ⟨le_rfl, by linarith⟩
    have hleft_Z : t₀ - δ ∈ Z := ⟨hsub_icc hleft_mem, heq_on hleft_mem⟩
    have ht₀_le : t₀ ≤ t₀ - δ := csInf_le hZ_bdd hleft_Z
    linarith
  intro t ht
  linarith [hneg t ht]

/-! ### Remark 3.1: Non-Critical Points on a `supinf` Level Set -/

/-- Explicit polynomial $C^2$ Palais--Smale functional on `ℝ` refuting the claim that every point
of a `supinf` critical level set is a critical point. -/
@[expose] def remark31Counterexample (x : ℝ) : ℝ :=
  x * (x - 2) * (x - 3) * (x - 20)

/-- Definitional equality for `remark31Counterexample`. -/
theorem remark31Counterexample_def (x : ℝ) :
    remark31Counterexample x = x * (x - 2) * (x - 3) * (x - 20) := rfl

/-- `remark31Counterexample` is of class $C^2$. -/
theorem contDiff_remark31Counterexample : ContDiff ℝ 2 remark31Counterexample := by
  have heq : remark31Counterexample = fun x : ℝ ↦ x * (x - 2) * (x - 3) * (x - 20) := by
    ext x
    exact remark31Counterexample_def x
  rw [heq]
  exact ((contDiff_id.mul (contDiff_id.sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)

/-- `remark31Counterexample` satisfies the global Palais--Smale condition on `ℝ`. -/
theorem isPalaisSmale_remark31Counterexample :
    TauCeti.IsPalaisSmale remark31Counterexample := by
  refine TauCeti.isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 30 c, fun x hx ↦ ?_⟩
  rcases le_total ‖x‖ 30 with hle | hge
  · exact hle.trans (le_max_left 30 c)
  · rw [Real.norm_eq_abs] at hge
    have hval_ge : ‖x‖ ≤ remark31Counterexample x := by
      rw [remark31Counterexample_def, Real.norm_eq_abs]
      rcases le_or_gt 0 x with hx0 | hx0
      · have hx30 : 30 ≤ x := by rwa [abs_of_nonneg hx0] at hge
        have h1 : x ≤ x * (x - 2) := le_mul_of_one_le_right hx0 (by linarith)
        have h2 : x ≤ x * (x - 2) * (x - 3) :=
          h1.trans (le_mul_of_one_le_right (hx0.trans h1) (by linarith))
        have h3 : x ≤ x * (x - 2) * (x - 3) * (x - 20) :=
          h2.trans (le_mul_of_one_le_right (hx0.trans h2) (by linarith))
        rwa [abs_of_nonneg hx0]
      · have hy30 : 30 ≤ -x := by rwa [abs_of_neg hx0] at hge
        have hy0 : 0 ≤ -x := by linarith
        have hprod : x * (x - 2) * (x - 3) * (x - 20) =
            (-x) * (-x + 2) * (-x + 3) * (-x + 20) := by ring
        rw [hprod, abs_of_neg hx0]
        have h1 : -x ≤ (-x) * (-x + 2) := le_mul_of_one_le_right hy0 (by linarith)
        have h2 : -x ≤ (-x) * (-x + 2) * (-x + 3) :=
          h1.trans (le_mul_of_one_le_right (hy0.trans h1) (by linarith))
        exact h2.trans (le_mul_of_one_le_right (hy0.trans h2) (by linarith))
    exact (hval_ge.trans hx).trans (le_max_right 30 c)

private lemma remark31Counterexample_lower_bound :
    -60 ≤ midpointSupInfLevel remark31Counterexample 2 := by
  have hinf_ge : -60 ≤ pathInfimum remark31Counterexample clampedLinearPath := by
    refine (le_pathInfimum_iff contDiff_remark31Counterexample.continuous).mpr fun t ↦ ?_
    obtain ⟨ht0, ht2⟩ := clampedLinearPath_bounds t
    let u : ℝ := clampedLinearPath t
    have h1a : -1 ≤ u * (u - 2) := by nlinarith [sq_nonneg (u - 1)]
    have h1b : u * (u - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
    have h2a : 0 ≤ (u - 3) * (u - 20) := by nlinarith
    have h2b : (u - 3) * (u - 20) ≤ 60 := by nlinarith
    have hmul : -60 ≤ u * (u - 2) * ((u - 3) * (u - 20)) := by nlinarith
    rw [remark31Counterexample_def]
    linarith
  have hle : pathInfimum remark31Counterexample clampedLinearPath ≤
      midpointSupInfLevel remark31Counterexample 2 :=
    le_csSup
      (bddAbove_pathInfimum_midpointMountainPassPaths contDiff_remark31Counterexample.continuous 2)
      ⟨clampedLinearPath, clampedLinearPath_mem, rfl⟩
  exact hinf_ge.trans hle

private lemma remark31Counterexample_upper_bound :
    midpointSupInfLevel remark31Counterexample 2 ≤ -38 := by
  refine csSup_le ((nonempty_midpointMountainPassPaths (2 : ℝ)).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  let g : ℝ → ℝ := fun s ↦ γ (projIcc 0 1 zero_le_one s)
  have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
  have hgq : g (1 / 4) = 0 := by
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (1 / 4) = quarterIcc := by
      rw [projIcc_of_mem zero_le_one (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1)]
      exact Subtype.ext rfl
    change γ (projIcc (0 : ℝ) 1 zero_le_one (1 / 4)) = 0
    rw [hproj, hq]
  have hgh : g (1 / 2) = 2 := by
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = halfIcc := by
      rw [projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)]
      exact Subtype.ext rfl
    change γ (projIcc (0 : ℝ) 1 zero_le_one (1 / 2)) = 2
    rw [hproj, hh]
  have hmem : (1 : ℝ) ∈ Set.Icc (g (1 / 4)) (g (1 / 2)) := by
    rw [hgq, hgh]
    norm_num
  obtain ⟨s, hs, hgs⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hg_cont.continuousOn hmem
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hval : γ ⟨s, hs01⟩ = 1 := by
    simpa only [g, projIcc_of_mem zero_le_one hs01] using hgs
  have hle : pathInfimum remark31Counterexample γ ≤ remark31Counterexample (γ ⟨s, hs01⟩) :=
    pathInfimum_le contDiff_remark31Counterexample.continuous γ ⟨s, hs01⟩
  rw [hval, remark31Counterexample_def] at hle
  linarith

/-- At the `supinf` critical value `c₁ = midpointSupInfLevel remark31Counterexample 2`, `c₁` lies
strictly below `min (φ 0) (φ 2)` and is attained by a critical point, yet the level set
`φ ⁻¹' {c₁}` also contains a non-critical point `x₀`. -/
theorem erratum_remark3_1_level_set_not_all_critical :
    let c₁ : ℝ := midpointSupInfLevel remark31Counterexample 2
    c₁ < min (remark31Counterexample 0) (remark31Counterexample 2) ∧
      (∃ u : ℝ, remark31Counterexample u = c₁ ∧ fderiv ℝ remark31Counterexample u = 0) ∧
      (∃ x₀ : ℝ, remark31Counterexample x₀ = c₁ ∧ fderiv ℝ remark31Counterexample x₀ ≠ 0) := by
  dsimp only
  have hc₁_lo : -60 ≤ midpointSupInfLevel remark31Counterexample 2 :=
    remark31Counterexample_lower_bound
  have hc₁_hi : midpointSupInfLevel remark31Counterexample 2 ≤ -38 :=
    remark31Counterexample_upper_bound
  have h0 : remark31Counterexample 0 = 0 := by rw [remark31Counterexample_def]; norm_num
  have h2 : remark31Counterexample 2 = 0 := by rw [remark31Counterexample_def]; norm_num
  have hc₁_lt : midpointSupInfLevel remark31Counterexample 2 <
      min (remark31Counterexample 0) (remark31Counterexample 2) := by
    rw [h0, h2, min_self]
    linarith
  have hcrit : ∃ u : ℝ, remark31Counterexample u = midpointSupInfLevel remark31Counterexample 2 ∧
      fderiv ℝ remark31Counterexample u = 0 :=
    exists_critical_point_of_approx contDiff_remark31Counterexample
      (isPalaisSmale_remark31Counterexample.isPalaisSmaleAt _)
      (fun hε ↦ exists_approx_critical_midpointSupInfLevel contDiff_remark31Counterexample
        hc₁_lt hε)
  have h3 : remark31Counterexample 3 = 0 := by rw [remark31Counterexample_def]; norm_num
  have h4 : remark31Counterexample 4 = -128 := by rw [remark31Counterexample_def]; norm_num
  have hmem : midpointSupInfLevel remark31Counterexample 2 ∈
      Set.Icc (remark31Counterexample 4) (remark31Counterexample 3) := by
    rw [h3, h4]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
    contDiff_remark31Counterexample.continuous.continuousOn hmem
  let d : ℝ := (x₀ - 3) * (4 * x₀ ^ 2 - 63 * x₀ + 23) - 51
  have hderiv : HasDerivAt remark31Counterexample d x₀ := by
    rw [show remark31Counterexample = fun x : ℝ ↦ x * (x - 2) * (x - 3) * (x - 20) from
      funext remark31Counterexample_def]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 x₀ := (hasDerivAt_id x₀).sub_const 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ x - 3) 1 x₀ := (hasDerivAt_id x₀).sub_const 3
    have hd3 : HasDerivAt (fun x : ℝ ↦ x - 20) 1 x₀ := (hasDerivAt_id x₀).sub_const 20
    refine ((((hasDerivAt_id x₀).mul hd1).mul hd2).mul hd3).congr_deriv ?_
    dsimp only [d]
    simp only [Pi.mul_apply, id_eq]
    ring
  have hd_neg : d ≤ -51 := by
    have h1 : 0 ≤ x₀ - 3 := by linarith [hx₀_mem.1]
    have h2 : 4 * x₀ ^ 2 - 63 * x₀ + 23 ≤ 0 := by nlinarith [hx₀_mem.1, hx₀_mem.2]
    have hmul : (x₀ - 3) * (4 * x₀ ^ 2 - 63 * x₀ + 23) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    dsimp only [d]
    linarith
  have hd_ne : d ≠ 0 := by linarith
  exact ⟨hc₁_lt, hcrit, ⟨x₀, hx₀_eq, fderiv_ne_zero_of_hasDerivAt hderiv hd_ne⟩⟩

/-! ### Section 4: Linear and Quadratic Counterexamples and Deformation Obstruction -/

/-- Linear counterexample showing that the literal equal-endpoint hypotheses (`φ 0 = c₁`,
`φ e = c₂`, `c₁ ≠ c₂`, and `IsPalaisSmale φ`) are jointly satisfied by `φ = id` on `ℝ` with
`e = 2`, `r = 1`, while approximate critical points fail for `ε = 1 / 4` and both `0` and `e`
are non-critical. -/
theorem erratum_sec4_linear_counterexample :
    let φ : ℝ → ℝ := id
    let e : ℝ := 2
    let r : ℝ := 1
    let ε : ℝ := 1 / 4
    ContDiff ℝ 2 φ ∧ 0 < r ∧ r < ‖e‖ ∧
      φ 0 = midpointSupInfLevel φ e ∧
      φ e = midpointInfMaxLevel φ e ∧
      midpointSupInfLevel φ e ≠ midpointInfMaxLevel φ e ∧
      TauCeti.IsPalaisSmale φ ∧
      0 < ε ∧
      (¬ ∃ u : ℝ, ‖fderiv ℝ φ u‖ < 2 * ε) ∧
      fderiv ℝ φ 0 ≠ 0 ∧ fderiv ℝ φ e ≠ 0 := by
  dsimp only
  have hc₁ : midpointSupInfLevel (id : ℝ → ℝ) 2 = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := midpointSupInfLevel_le_min_endpoints (continuous_id : Continuous (id : ℝ → ℝ)) 2
      simpa using hle
    · have hinf : 0 ≤ pathInfimum (id : ℝ → ℝ) clampedLinearPath :=
        (le_pathInfimum_iff continuous_id).mpr fun t ↦ (clampedLinearPath_bounds t).1
      exact hinf.trans (le_csSup
        (bddAbove_pathInfimum_midpointMountainPassPaths continuous_id 2)
        ⟨clampedLinearPath, clampedLinearPath_mem, rfl⟩)
  have hc₂ : midpointInfMaxLevel (id : ℝ → ℝ) 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hsup : TauCeti.pathSupremum (id : ℝ → ℝ) clampedLinearPath ≤ 2 :=
        (TauCeti.pathSupremum_le_iff continuous_id).mpr fun t ↦ (clampedLinearPath_bounds t).2
      exact (csInf_le (bddBelow_pathSupremum_midpointMountainPassPaths continuous_id 2)
        ⟨clampedLinearPath, clampedLinearPath_mem, rfl⟩).trans hsup
    · have hle := max_endpoints_le_midpointInfMaxLevel (continuous_id : Continuous (id : ℝ → ℝ)) 2
      simpa using hle
  have hps : TauCeti.IsPalaisSmale (id : ℝ → ℝ) := by
    intro c u hu
    have hnorm : ∀ n : ℕ, 1 ≤ ‖fderiv ℝ (id : ℝ → ℝ) (u n)‖ := fun n ↦ by
      have hle := abs_deriv_le_norm_fderiv (hasDerivAt_id (u n))
      rwa [abs_one] at hle
    have hge : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      hu.tendsto_norm_fderiv (Eventually.of_forall hnorm)
    linarith
  refine ⟨contDiff_id, by norm_num, by norm_num, hc₁.symm, hc₂.symm, ?_, hps, by norm_num, ?_,
    ?_, ?_⟩
  · rw [hc₁, hc₂]
    norm_num
  · rintro ⟨u, hu⟩
    have hle := abs_deriv_le_norm_fderiv (hasDerivAt_id u)
    rw [abs_one] at hle
    linarith
  · exact fderiv_ne_zero_of_hasDerivAt (hasDerivAt_id (0 : ℝ)) one_ne_zero
  · exact fderiv_ne_zero_of_hasDerivAt (hasDerivAt_id (2 : ℝ)) one_ne_zero

/-- Quadratic barrier counterexample showing that even with the sphere barrier
`φ 0 < sInf (φ '' {u | ‖u‖ = r})`, `φ(x) = x ^ 2` on `ℝ` with `e = 2`, `r = 1` satisfies
`φ 0 = c₁ ≠ c₂ = φ e` and `IsPalaisSmale φ`, yet fails approximate criticality near `c₂` for
`ε = 1 / 4` and has `fderiv ℝ φ e ≠ 0`. -/
theorem erratum_sec4_quadratic_barrier_counterexample :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let e : ℝ := 2
    let r : ℝ := 1
    let ε : ℝ := 1 / 4
    ContDiff ℝ 2 φ ∧ 0 < r ∧ r < ‖e‖ ∧
      BddBelow (φ '' {u : ℝ | ‖u‖ = r}) ∧
      φ 0 < sInf (φ '' {u : ℝ | ‖u‖ = r}) ∧
      φ 0 = midpointSupInfLevel φ e ∧
      φ e = midpointInfMaxLevel φ e ∧
      midpointSupInfLevel φ e ≠ midpointInfMaxLevel φ e ∧
      TauCeti.IsPalaisSmale φ ∧
      0 < ε ∧
      (¬ ∃ u : ℝ, midpointInfMaxLevel φ e - 2 * ε ≤ φ u ∧
        φ u ≤ midpointInfMaxLevel φ e + 2 * ε ∧ ‖fderiv ℝ φ u‖ < 2 * ε) ∧
      fderiv ℝ φ e ≠ 0 := by
  dsimp only
  have hφ : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hbdd_sph : BddBelow ((fun x : ℝ ↦ x ^ 2) '' {u : ℝ | ‖u‖ = 1}) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact sq_nonneg u⟩
  have hsph_eq : (1 : ℝ) ≤ sInf ((fun x : ℝ ↦ x ^ 2) '' {u : ℝ | ‖u‖ = 1}) := by
    refine le_csInf ⟨1, 1, by simp, by norm_num⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hu
    nlinarith [sq_abs u]
  have hc₁ : midpointSupInfLevel (fun x : ℝ ↦ x ^ 2) 2 = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := midpointSupInfLevel_le_min_endpoints hφ.continuous 2
      norm_num at hle
      exact hle
    · have hinf : 0 ≤ pathInfimum (fun x : ℝ ↦ x ^ 2) clampedLinearPath :=
        (le_pathInfimum_iff hφ.continuous).mpr fun t ↦ sq_nonneg (clampedLinearPath t)
      exact hinf.trans (le_csSup
        (bddAbove_pathInfimum_midpointMountainPassPaths hφ.continuous 2)
        ⟨clampedLinearPath, clampedLinearPath_mem, rfl⟩)
  have hc₂ : midpointInfMaxLevel (fun x : ℝ ↦ x ^ 2) 2 = 4 := by
    refine le_antisymm ?_ ?_
    · have hsup : TauCeti.pathSupremum (fun x : ℝ ↦ x ^ 2) clampedLinearPath ≤ 4 :=
        (TauCeti.pathSupremum_le_iff hφ.continuous).mpr fun t ↦ by
          obtain ⟨ht0, ht2⟩ := clampedLinearPath_bounds t
          change (clampedLinearPath t) ^ 2 ≤ 4
          nlinarith
      exact (csInf_le (bddBelow_pathSupremum_midpointMountainPassPaths hφ.continuous 2)
        ⟨clampedLinearPath, clampedLinearPath_mem, rfl⟩).trans hsup
    · have hle := max_endpoints_le_midpointInfMaxLevel hφ.continuous 2
      norm_num at hle
      exact hle
  have hps : TauCeti.IsPalaisSmale (fun x : ℝ ↦ x ^ 2) := by
    refine TauCeti.isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 1 c, fun x hx ↦ ?_⟩
    rcases le_total ‖x‖ 1 with hle | hge
    · exact hle.trans (le_max_left 1 c)
    · rw [Real.norm_eq_abs] at hge
      have hsq : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
      have hnorm : ‖x‖ ≤ c := by
        rw [Real.norm_eq_abs]
        exact hsq.trans hx
      exact hnorm.trans (le_max_right 1 c)
  have hderiv_sq : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := fun x ↦ by
    convert hasDerivAt_pow 2 x using 1
    ring
  refine ⟨hφ, by norm_num, by norm_num, hbdd_sph,
    by rw [show (0 : ℝ) ^ 2 = 0 by norm_num]; linarith [hsph_eq],
    by norm_num [hc₁], by norm_num [hc₂], ?_, hps, by norm_num, ?_, ?_⟩
  · rw [hc₁, hc₂]
    norm_num
  · rintro ⟨u, hlo, -, hdf⟩
    rw [hc₂] at hlo
    have hsq_ge : (7 / 2 : ℝ) ≤ u ^ 2 := by linarith
    have habs_ge : 1 ≤ |u| := by
      by_contra! hlt
      have hsq_lt : u ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      linarith
    have hnorm_ge := abs_deriv_le_norm_fderiv (hderiv_sq u)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm_ge
    linarith
  · exact fderiv_ne_zero_of_hasDerivAt (hderiv_sq 2) (by norm_num)

/-- General endpoint deformation obstruction for `midpointMountainPassPaths`: any continuous map
`η : C(E, E)` fixing `0` and `e` maps `γ ∈ midpointMountainPassPaths e` back into
`midpointMountainPassPaths e`, so `pathInfimum φ (η.comp γ) ≤ φ 0` and
`φ e ≤ TauCeti.pathSupremum φ (η.comp γ)` automatically. -/
theorem erratum_sec4_deformation_obstruction {E : Type*} [TopologicalSpace E] [Zero E]
    {φ : E → ℝ} (hφ : Continuous φ) {e : E} {η : C(E, E)} (hη0 : η 0 = 0) (hηe : η e = e)
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : γ ∈ midpointMountainPassPaths e) :
    η.comp γ ∈ midpointMountainPassPaths e ∧
      pathInfimum φ (η.comp γ) ≤ φ 0 ∧
      φ e ≤ TauCeti.pathSupremum φ (η.comp γ) := by
  have hcomp : η.comp γ ∈ midpointMountainPassPaths e :=
    comp_mem_midpointMountainPassPaths hη0 hηe hγ
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hcomp
  refine ⟨hcomp, ?_, ?_⟩
  · simpa only [hq] using pathInfimum_le hφ (η.comp γ) quarterIcc
  · simpa only [hh] using TauCeti.le_pathSupremum hφ (η.comp γ) halfIcc

end Papers.arxiv_1402_4602
