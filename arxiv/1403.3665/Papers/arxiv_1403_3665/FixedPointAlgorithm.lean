module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Sun, Gang Zhu, Chao Shen, Xuan Li,
   Zhangdui Zhong, "A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered
   Communication Networks", arXiv:1403.3665 (v1), https://arxiv.org/abs/1403.3665. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_1403_3665.MinThroughput
public import Papers.arxiv_1403_3665.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fixed-Point Iteration and Two-Level Search Algorithm for Min-Throughput Maximization

Formalizes Section III-B (Part 2) of `arXiv:1403.3665v1`: solvability of the equal-throughput
equation Eq. (15b), global convergence and contraction rate of the fixed-point iteration
Eq. (16) (Lemma 2), and invariants and convergence of the bisection and golden-section search
algorithm (Algorithm 1).

## Main declarations

- `userThroughput_lt_div_log_two`, `exists_throughput_inv_iff`,
  `existsUnique_throughput_inv_iff`: solvability criterion
  $0 < \bar{R} < \frac{\gamma \tau_0}{\ln 2}$ for Eq. (15b).
- `throughputInv`, `strictMonoOn_throughputInv`, `continuousOn_throughputInv`: unique positive
  root $\tau^*(\gamma, \tau_0, \bar{R}) > 0$ and its monotonicity and continuity.
- `fpStep`, `fpStepLipschitz`, `fpStep_contractingWith`, `fpStep_linear_convergence`,
  `fpStep_tendsto`: Lemma 2 (Eq. (16)), contraction on $[x^*, \infty)$ with factor
  $L = f'(x^*) < 1$, linear convergence for $x_0 \ge x^*$, and global convergence for all $x_0 > 0$.
- `totalUlTime`, `maxTargetRate`, `strictMonoOn_totalUlTime`, `totalUlTime_at_maxMinThroughput`,
  `bisectionIter`, `bisection_bracket_invariant`, `bisection_search_maxMinThroughput`,
  `exists_bisection_upper_bound`, `goldenIter`, `golden_search_invariant`,
  `golden_search_maxMinThroughput`: Algorithm 1, guarded bracket invariants, exponential width
  bounds, and convergence guarantees.

## Source correspondence

- `IGBSG_V7.tex:264-286` (Problem (15), Eq. (15b), Lemma 2, Eq. (16))
- `IGBSG_V7.tex:298-323` (Algorithm 1)

## Formalization notes

See `Papers/arxiv-1403.3665/README.md` (`## Formalization Notes`) for the target-rate upper bound
$0 < \bar{R} < \gamma_i \tau_0 / \ln 2$ and positivity hypotheses in Lemma 2 and Algorithm 1.
-/

public section

namespace Papers.arxiv_1403_3665

open scoped BigOperators NNReal

/-! ### Throughput Equation Solvability (Eq. (15b)) -/

/-- Strict asymptotic upper bound $R(\gamma, \tau_0, \tau) < \frac{\gamma \tau_0}{\ln 2}$ for
$\gamma, \tau_0, \tau > 0$. -/
theorem userThroughput_lt_div_log_two {γ τ₀ τ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hτ : 0 < τ) :
    userThroughput γ τ₀ τ < γ * τ₀ / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_pos : 0 < γ * τ₀ / τ := div_pos (mul_pos hγ hτ₀) hτ
  have hlog_lt : Real.log (1 + γ * τ₀ / τ) < γ * τ₀ / τ := by
    linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + γ * τ₀ / τ) (by linarith)]
  rw [userThroughput_def, Real.logb]
  calc
    τ * (Real.log (1 + γ * τ₀ / τ) / Real.log 2)
      < τ * ((γ * τ₀ / τ) / Real.log 2) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlog_lt hlog2) hτ
    _ = γ * τ₀ / Real.log 2 := by field_simp [hτ.ne']

/-- Solvability equivalence for Eq. (15b) (`IGBSG_V7.tex:267`): for $\gamma > 0$ and $\tau_0 > 0$,
there exists $\tau > 0$ with $R(\gamma, \tau_0, \tau) = \bar{R}$ iff
$0 < \bar{R} < \frac{\gamma \tau_0}{\ln 2}$. -/
theorem exists_throughput_inv_iff {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    (∃ τ : ℝ, 0 < τ ∧ userThroughput γ τ₀ τ = Rbar) ↔
      0 < Rbar ∧ Rbar < γ * τ₀ / Real.log 2 := by
  refine ⟨fun ⟨τ, hτ, hEq⟩ ↦ hEq ▸ ⟨userThroughput_pos hγ hτ₀ hτ,
    userThroughput_lt_div_log_two hγ hτ₀ hτ⟩, fun ⟨hR_pos, hR_ub⟩ ↦ ?_⟩
  set c : ℝ := γ * τ₀
  have hc : 0 < c := mul_pos hγ hτ₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < c - Rbar * Real.log 2 := by
    have := (lt_div_iff₀ hlog2).mp hR_ub; linarith
  set τ₁ : ℝ := c * Rbar * Real.log 2 / (c - Rbar * Real.log 2) + 1
  have hτ₁ : 0 < τ₁ := by positivity
  have hlog_ge : c / (τ₁ + c) ≤ Real.log (1 + c / τ₁) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (add_pos zero_lt_one (div_pos hc hτ₁)))
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + c / τ₁)⁻¹ = c / (τ₁ + c) := by
      field_simp [hτ₁.ne', (add_pos hτ₁ hc).ne']; linarith
    linarith
  have hthr_gt : Rbar < userThroughput γ τ₀ τ₁ := by
    have hgt : Rbar < c * τ₁ / ((τ₁ + c) * Real.log 2) := by
      rw [lt_div_iff₀ (mul_pos (add_pos hτ₁ hc) hlog2)]
      have hmul : (c - Rbar * Real.log 2) * τ₁ =
          c * Rbar * Real.log 2 + (c - Rbar * Real.log 2) := by
        dsimp only [τ₁]; field_simp [hδ.ne']
      nlinarith
    rw [userThroughput_def, Real.logb]
    calc
      Rbar < c * τ₁ / ((τ₁ + c) * Real.log 2) := hgt
      _ = τ₁ * (c / (τ₁ + c) / Real.log 2) := by field_simp
      _ ≤ τ₁ * (Real.log (1 + γ * τ₀ / τ₁) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge hlog2.le) hτ₁.le
  have hcont : ContinuousOn (fun τ : ℝ ↦ userThroughput γ τ₀ τ) (Set.Icc 0 τ₁) :=
    (continuousOn_userThroughput hγ.le).comp (f := fun τ : ℝ ↦ (τ₀, τ))
      (continuous_const.prodMk continuous_id).continuousOn (fun τ hτ ↦ ⟨hτ₀.le, hτ.1⟩)
  obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hτ₁.le hcont
    ⟨by simp [hR_pos.le], hthr_gt.le⟩
  refine ⟨τ, lt_of_le_of_ne hτ_mem.1 ?_, hτ_eq⟩
  rintro rfl; simp at hτ_eq; linarith

/-- Existence and uniqueness of the positive root $\tau > 0$ of Eq. (15b) (Lemma 2,
`IGBSG_V7.tex:278`). -/
theorem existsUnique_throughput_inv_iff {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    (∃! τ : ℝ, 0 < τ ∧ userThroughput γ τ₀ τ = Rbar) ↔
      0 < Rbar ∧ Rbar < γ * τ₀ / Real.log 2 := by
  refine ⟨fun ⟨τ, hτ, _⟩ ↦ (exists_throughput_inv_iff hγ hτ₀).mp ⟨τ, hτ⟩, fun h ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ_eq⟩ := (exists_throughput_inv_iff hγ hτ₀).mpr h
  exact ⟨τ, ⟨hτ_pos, hτ_eq⟩, fun τ' ⟨hτ'_pos, hτ'_eq⟩ ↦
    (strictMonoOn_userThroughput_right hγ hτ₀).injOn hτ'_pos.le hτ_pos.le
      (hτ'_eq.trans hτ_eq.symm)⟩

/-- Unique positive uplink slot duration $\tau^*(\gamma, \tau_0, \bar{R}) > 0$ solving
$R(\gamma, \tau_0, \tau) = \bar{R}$ (Eq. (15b)) when $0 < \gamma$, $0 < \tau_0$, and
$0 < \bar{R} < \frac{\gamma \tau_0}{\ln 2}$, and $0$ otherwise. -/
noncomputable def throughputInv (γ τ₀ Rbar : ℝ) : ℝ :=
  if h : 0 < γ ∧ 0 < τ₀ ∧ 0 < Rbar ∧ Rbar < γ * τ₀ / Real.log 2 then
    Classical.choose ((exists_throughput_inv_iff h.1 h.2.1).mpr h.2.2)
  else 0

theorem throughputInv_pos {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    0 < throughputInv γ τ₀ Rbar := by
  have h : 0 < γ ∧ 0 < τ₀ ∧ 0 < Rbar ∧ Rbar < γ * τ₀ / Real.log 2 := ⟨hγ, hτ₀, hR₀, hR₁⟩
  simp only [throughputInv, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec ((exists_throughput_inv_iff hγ hτ₀).mpr h.2.2)).1

theorem throughputInv_spec {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    userThroughput γ τ₀ (throughputInv γ τ₀ Rbar) = Rbar := by
  have h : 0 < γ ∧ 0 < τ₀ ∧ 0 < Rbar ∧ Rbar < γ * τ₀ / Real.log 2 := ⟨hγ, hτ₀, hR₀, hR₁⟩
  simp only [throughputInv, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec ((exists_throughput_inv_iff hγ hτ₀).mpr h.2.2)).2

theorem throughputInv_unique {γ τ₀ Rbar τ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hτ : 0 < τ) (hEq : userThroughput γ τ₀ τ = Rbar) :
    throughputInv γ τ₀ Rbar = τ := by
  obtain ⟨hR₀, hR₁⟩ := (exists_throughput_inv_iff hγ hτ₀).mp ⟨τ, hτ, hEq⟩
  exact (strictMonoOn_userThroughput_right hγ hτ₀).injOn
    (throughputInv_pos hγ hτ₀ hR₀ hR₁).le hτ.le
    ((throughputInv_spec hγ hτ₀ hR₀ hR₁).trans hEq.symm)

theorem throughputInv_of_userThroughput {γ τ₀ τ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hτ : 0 < τ) :
    throughputInv γ τ₀ (userThroughput γ τ₀ τ) = τ :=
  throughputInv_unique hγ hτ₀ hτ rfl

@[simp]
theorem throughputInv_zero (γ τ₀ : ℝ) : throughputInv γ τ₀ 0 = 0 := by
  simp [throughputInv]

/-- Strict monotonicity of $\bar{R} \mapsto \tau^*(\gamma, \tau_0, \bar{R})$ on
$(0, \frac{\gamma \tau_0}{\ln 2})$. -/
theorem strictMonoOn_throughputInv {γ τ₀ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    StrictMonoOn (throughputInv γ τ₀) (Set.Ioo 0 (γ * τ₀ / Real.log 2)) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  by_contra hle; push Not at hle
  have h1 := throughputInv_spec hγ hτ₀ hR₁.1 hR₁.2
  have h2 := throughputInv_spec hγ hτ₀ hR₂.1 hR₂.2
  have hmono := (strictMonoOn_userThroughput_right hγ hτ₀).monotoneOn
    (throughputInv_pos hγ hτ₀ hR₂.1 hR₂.2).le
    (throughputInv_pos hγ hτ₀ hR₁.1 hR₁.2).le hle
  linarith

/-- Continuity of $\bar{R} \mapsto \tau^*(\gamma, \tau_0, \bar{R})$ on
$(0, \frac{\gamma \tau_0}{\ln 2})$. -/
theorem continuousOn_throughputInv {γ τ₀ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    ContinuousOn (throughputInv γ τ₀) (Set.Ioo 0 (γ * τ₀ / Real.log 2)) := by
  intro R₀ hR₀
  have ha₀ : 0 < R₀ / 2 := half_pos hR₀.1
  have hab : R₀ / 2 < (R₀ + γ * τ₀ / Real.log 2) / 2 := by linarith [hR₀.1, hR₀.2]
  have hb₁ : (R₀ + γ * τ₀ / Real.log 2) / 2 < γ * τ₀ / Real.log 2 := by linarith [hR₀.2]
  set a : ℝ := R₀ / 2
  set b : ℝ := (R₀ + γ * τ₀ / Real.log 2) / 2
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (γ * τ₀ / Real.log 2) :=
    fun r hr ↦ ⟨lt_of_lt_of_le ha₀ hr.1, lt_of_le_of_lt hr.2 hb₁⟩
  set τa : ℝ := throughputInv γ τ₀ a
  set τb : ℝ := throughputInv γ τ₀ b
  have hτa_pos : 0 < τa := throughputInv_pos hγ hτ₀ ha₀ (lt_trans hab hb₁)
  have hτab : τa ≤ τb := (strictMonoOn_throughputInv hγ hτ₀).monotoneOn
    ⟨ha₀, lt_trans hab hb₁⟩ ⟨lt_trans ha₀ hab, hb₁⟩ hab.le
  have hcont_f : ContinuousOn (fun τ : ℝ ↦ userThroughput γ τ₀ τ) (Set.Icc τa τb) :=
    (continuousOn_userThroughput hγ.le).comp (f := fun τ : ℝ ↦ (τ₀, τ))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ ↦ ⟨hτ₀.le, le_trans hτa_pos.le hτ.1⟩)
  let f : Set.Icc τa τb → Set.Icc a b := fun x ↦ ⟨userThroughput γ τ₀ x.1,
    ⟨(throughputInv_spec hγ hτ₀ ha₀ (lt_trans hab hb₁)) ▸
      (strictMonoOn_userThroughput_right hγ hτ₀).monotoneOn
        hτa_pos.le (le_trans hτa_pos.le x.2.1) x.2.1,
     (throughputInv_spec hγ hτ₀ (lt_trans ha₀ hab) hb₁) ▸
      (strictMonoOn_userThroughput_right hγ hτ₀).monotoneOn
        (le_trans hτa_pos.le x.2.1) (le_trans hτa_pos.le hτab) x.2.2⟩⟩
  let g : Set.Icc a b → Set.Icc τa τb := fun y ↦ ⟨throughputInv γ τ₀ y.1,
    ⟨(strictMonoOn_throughputInv hγ hτ₀).monotoneOn ⟨ha₀, lt_trans hab hb₁⟩ (hsub y.2) y.2.1,
     (strictMonoOn_throughputInv hγ hτ₀).monotoneOn (hsub y.2) ⟨lt_trans ha₀ hab, hb₁⟩ y.2.2⟩⟩
  have : CompactSpace (Set.Icc τa τb) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Set.Icc τa τb ≃ₜ Set.Icc a b := Continuous.homeoOfEquivCompactToT2
    (f := ⟨f, g,
      fun x ↦ Subtype.ext <|
        throughputInv_of_userThroughput hγ hτ₀ (lt_of_lt_of_le hτa_pos x.2.1),
      fun y ↦ Subtype.ext <| throughputInv_spec hγ hτ₀ (hsub y.2).1 (hsub y.2).2⟩)
    ((continuousOn_iff_continuous_domRestrict.mp hcont_f).subtype_mk _)
  have hg_cont : ContinuousOn (throughputInv γ τ₀) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.symm.continuous
  refine (hg_cont.continuousAt (Icc_mem_nhds ?_ ?_)).continuousWithinAt
  · change R₀ / 2 < R₀; linarith [hR₀.1]
  · change R₀ < (R₀ + γ * τ₀ / Real.log 2) / 2; linarith [hR₀.2]

/-! ### Fixed-Point Map and Lemma 2 (Eq. (16)) -/

/-- Fixed-point operator $f(x) = \frac{\bar{R}}{\log_2(1 + \gamma \tau_0 / x)}$ for solving
Eq. (15b) (Lemma 2, Eq. (16), `IGBSG_V7.tex:279-286`). -/
@[expose] noncomputable def fpStep (γ τ₀ Rbar x : ℝ) : ℝ :=
  Rbar / Real.logb 2 (1 + γ * τ₀ / x)

theorem fpStep_def (γ τ₀ Rbar x : ℝ) :
    fpStep γ τ₀ Rbar x = Rbar / Real.logb 2 (1 + γ * τ₀ / x) := rfl

theorem fpStep_pos {γ τ₀ Rbar x : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hR₀ : 0 < Rbar) (hx : 0 < x) :
    0 < fpStep γ τ₀ Rbar x :=
  div_pos hR₀ (Real.logb_pos (by norm_num) (by linarith [div_pos (mul_pos hγ hτ₀) hx]))

/-- Fixed points of `fpStep γ τ₀ Rbar` on $(0, \infty)$ coincide with roots of Eq. (15b). -/
theorem fpStep_fixedPoint_iff {γ τ₀ Rbar x : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hx : 0 < x) :
    Function.IsFixedPt (fpStep γ τ₀ Rbar) x ↔ userThroughput γ τ₀ x = Rbar := by
  rw [Function.IsFixedPt, fpStep_def, userThroughput_def]
  have hlog : 0 < Real.logb 2 (1 + γ * τ₀ / x) :=
    Real.logb_pos (by norm_num) (by linarith [div_pos (mul_pos hγ hτ₀) hx])
  rw [div_eq_iff hlog.ne', eq_comm]

@[simp]
theorem fpStep_at_throughputInv {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    fpStep γ τ₀ Rbar (throughputInv γ τ₀ Rbar) = throughputInv γ τ₀ Rbar :=
  (fpStep_fixedPoint_iff hγ hτ₀ (throughputInv_pos hγ hτ₀ hR₀ hR₁)).mpr
    (throughputInv_spec hγ hτ₀ hR₀ hR₁)

/-- Strict monotonicity of `fpStep γ τ₀ Rbar` on $(0, \infty)$ for $\gamma, \tau_0, \bar{R} > 0$. -/
theorem fpStep_strictMonoOn {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hR₀ : 0 < Rbar) :
    StrictMonoOn (fpStep γ τ₀ Rbar) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [fpStep_def, fpStep_def]
  have hc : 0 < γ * τ₀ := mul_pos hγ hτ₀
  have hdiv : γ * τ₀ / y < γ * τ₀ / x := div_lt_div_of_pos_left hc hx hxy
  exact div_lt_div_of_pos_left hR₀
    (Real.logb_pos (by norm_num) (by linarith [div_pos hc hy]))
    (Real.logb_lt_logb (by norm_num) (by linarith [div_pos hc hy]) (by linarith))

/-- Contraction factor $L = f'(x^*) = \frac{\gamma \tau_0}{(x^* + \gamma \tau_0)
\ln(1 + \gamma \tau_0 / x^*)}$ (`IGBSG_V7.tex:285-296`). -/
@[expose] noncomputable def fpStepLipschitz (γ τ₀ Rbar : ℝ) : ℝ :=
  (γ * τ₀) / ((throughputInv γ τ₀ Rbar + γ * τ₀) *
    Real.log (1 + γ * τ₀ / throughputInv γ τ₀ Rbar))

theorem fpStepLipschitz_pos {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    0 < fpStepLipschitz γ τ₀ Rbar := by
  have hc : 0 < γ * τ₀ := mul_pos hγ hτ₀
  have hx : 0 < throughputInv γ τ₀ Rbar := throughputInv_pos hγ hτ₀ hR₀ hR₁
  exact div_pos hc
    (mul_pos (add_pos hx hc) (Real.log_pos (by linarith [div_pos hc hx])))

theorem fpStepLipschitz_lt_one {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    fpStepLipschitz γ τ₀ Rbar < 1 := by
  set c : ℝ := γ * τ₀
  set x : ℝ := throughputInv γ τ₀ Rbar
  have hc : 0 < c := mul_pos hγ hτ₀
  have hx : 0 < x := throughputInv_pos hγ hτ₀ hR₀ hR₁
  have hlog_pos : 0 < Real.log (1 + c / x) := Real.log_pos (by linarith [div_pos hc hx])
  have hinv_ne : (1 + c / x)⁻¹ ≠ 1 := fun h ↦ by
    have : 1 + c / x = 1 := inv_eq_one.mp h; linarith [div_pos hc hx]
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr (add_pos zero_lt_one (div_pos hc hx))) hinv_ne
  rw [Real.log_inv] at hlt
  have h1 : (1 + c / x)⁻¹ - 1 = -(c / (x + c)) := by
    field_simp [hx.ne', (add_pos hx hc).ne']; ring
  rw [h1] at hlt
  have hmul : c < (x + c) * Real.log (1 + c / x) := by
    have h2 := mul_lt_mul_of_pos_left (by linarith : c / (x + c) < Real.log (1 + c / x))
      (add_pos hx hc)
    rwa [mul_div_cancel₀ _ (add_pos hx hc).ne'] at h2
  rw [fpStepLipschitz]
  exact (div_lt_one (mul_pos (add_pos hx hc) hlog_pos)).mpr hmul

/-- Derivative formula for `fpStep γ τ₀ Rbar` on $(0, \infty)$. -/
private lemma hasDerivAt_fpStep {γ τ₀ : ℝ} (Rbar : ℝ) {x : ℝ}
    (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hx : 0 < x) :
    HasDerivAt (fpStep γ τ₀ Rbar)
      (Rbar * Real.log 2 * (γ * τ₀) /
        (x * (x + γ * τ₀) * Real.log (1 + γ * τ₀ / x) ^ 2)) x := by
  set c : ℝ := γ * τ₀
  have hc : 0 < c := mul_pos hγ hτ₀
  have hlog_ne : Real.log (1 + c / x) ≠ 0 := (Real.log_pos (by linarith [div_pos hc hx])).ne'
  have h2 : HasDerivAt (fun t ↦ 1 + c / t) (-c / x ^ 2) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hx.ne').const_mul c).const_add 1
  have h4 := (hasDerivAt_const x (Rbar * Real.log 2)).div
    (h2.log (add_pos zero_lt_one (div_pos hc hx)).ne') hlog_ne
  have hfun : fpStep γ τ₀ Rbar = fun t ↦ (Rbar * Real.log 2) / Real.log (1 + c / t) := by
    ext t; rw [fpStep_def, Real.logb, div_div_eq_mul_div]
  rw [hfun]; convert h4 using 1; field_simp [hx.ne', (add_pos hx hc).ne', hlog_ne]; ring

/-- Elementary bound $\frac{2u}{2 + u} < \ln(1 + u)$ for $u > 0$. -/
private lemma two_mul_div_two_add_lt_log {u : ℝ} (hu : 0 < u) :
    2 * u / (2 + u) < Real.log (1 + u) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ Real.log (1 + s) - 2 * s / (2 + s))
        (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht; change 0 < t at ht
    have ht1 : (0 : ℝ) < 1 + t := add_pos zero_lt_one ht
    have ht2 : (0 : ℝ) < 2 + t := by linarith
    have h1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have h2 : HasDerivAt (fun s ↦ 2 * s / (2 + s))
        ((2 * 1 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
      have hd := ((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2) ht2.ne'
      convert hd using 1
      · ext s; simp [mul_comm, add_comm]
      · simp [add_comm]
    convert h1.sub h2 using 1; field_simp [ht1.ne', ht2.ne']; ring
  have hmono : StrictMonoOn (fun s ↦ Real.log (1 + s) - 2 * s / (2 + s)) (Set.Ici (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ ((hasDerivAt_id t).const_add 1).log
        (add_pos_of_pos_of_nonneg zero_lt_one ht).ne'
        |>.sub (((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 2)
          (add_pos_of_pos_of_nonneg zero_lt_two ht).ne') |>.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hderiv t ht).deriv]; change 0 < t at ht
        exact div_pos (sq_pos_of_pos ht)
          (mul_pos (add_pos zero_lt_one ht) (sq_pos_of_pos (by linarith))))
  have hlt := hmono (le_refl 0) hu.le hu
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_self, sub_pos] at hlt
  exact hlt

/-- Monotonicity of $x \mapsto x (x + c) (\ln(1 + c / x))^2$ on $(0, \infty)$ for $c > 0$. -/
private lemma mono_denom_fpStep_deriv {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    x * (x + c) * Real.log (1 + c / x) ^ 2 ≤ y * (y + c) * Real.log (1 + c / y) ^ 2 := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ s * (s + c) * Real.log (1 + c / s) ^ 2)
        (Real.log (1 + c / t) * ((2 * t + c) * Real.log (1 + c / t) - 2 * c)) t := by
    intro t ht; change 0 < t at ht
    have h1 : HasDerivAt (fun s ↦ s * (s + c)) (1 * (t + c) + t * 1) t := by
      convert (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add c) using 1
      · ext s; simp [add_comm]
      · simp [add_comm]
    have hinv : HasDerivAt (fun s ↦ 1 + c / s) (-c / t ^ 2) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv ht.ne').const_mul c).const_add 1
    have hsq : HasDerivAt (fun s ↦ Real.log (1 + c / s) ^ 2)
        ((2 : ℕ) * Real.log (1 + c / t) ^ 1 * ((-c / t ^ 2) / (1 + c / t))) t :=
      (hinv.log (add_pos zero_lt_one (div_pos hc ht)).ne').pow 2
    convert h1.mul hsq using 1; field_simp [ht.ne', (add_pos ht hc).ne']; ring
  have hmono : StrictMonoOn (fun s ↦ s * (s + c) * Real.log (1 + c / s) ^ 2) (Set.Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hderiv t ht).deriv]; change 0 < t at ht
        have hlt := two_mul_div_two_add_lt_log (div_pos hc ht)
        have h2t : 0 < 2 * t + c := by linarith
        rw [show 2 * (c / t) / (2 + c / t) = 2 * c / (2 * t + c) by
          field_simp [ht.ne', h2t.ne']] at hlt
        have h2 := mul_lt_mul_of_pos_left hlt h2t
        rw [mul_div_cancel₀ _ h2t.ne'] at h2
        exact mul_pos (Real.log_pos (by linarith [div_pos hc ht])) (by linarith))
  exact hmono.monotoneOn hx (lt_of_lt_of_le hx hxy) hxy

/-- Forward invariance of $[x^*, \infty)$ under `fpStep γ τ₀ Rbar`. -/
theorem fpStep_mapsTo_Ici {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    Set.MapsTo (fpStep γ τ₀ Rbar) (Set.Ici (throughputInv γ τ₀ Rbar))
      (Set.Ici (throughputInv γ τ₀ Rbar)) := by
  intro x hx
  set xstar := throughputInv γ τ₀ Rbar
  have hxstar_pos : 0 < xstar := throughputInv_pos hγ hτ₀ hR₀ hR₁
  rw [Set.mem_Ici, ← show fpStep γ τ₀ Rbar xstar = xstar from
    fpStep_at_throughputInv hγ hτ₀ hR₀ hR₁]
  exact (fpStep_strictMonoOn hγ hτ₀ hR₀).monotoneOn hxstar_pos (lt_of_lt_of_le hxstar_pos hx) hx

/-- On $[x^*, \infty)$, `fpStep γ τ₀ Rbar` is a contraction with Lipschitz constant
$L = \mathrm{fpStepLipschitz}(\gamma, \tau_0, \bar{R}) < 1$ (Lemma 2,
`IGBSG_V7.tex:278-286`). -/
theorem fpStep_contractingWith {γ τ₀ Rbar : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) :
    ContractingWith
      ⟨fpStepLipschitz γ τ₀ Rbar, (fpStepLipschitz_pos hγ hτ₀ hR₀ hR₁).le⟩
      ((fpStep_mapsTo_Ici hγ hτ₀ hR₀ hR₁).restrict (fpStep γ τ₀ Rbar) _ _) := by
  refine ⟨NNReal.coe_lt_one.mp (fpStepLipschitz_lt_one hγ hτ₀ hR₀ hR₁), ?_⟩
  set xstar := throughputInv γ τ₀ Rbar
  set L := fpStepLipschitz γ τ₀ Rbar
  have hxstar_pos : 0 < xstar := throughputInv_pos hγ hτ₀ hR₀ hR₁
  have hRlog2 : Rbar * Real.log 2 = xstar * Real.log (1 + γ * τ₀ / xstar) := by
    have hsp := throughputInv_spec hγ hτ₀ hR₀ hR₁
    rw [userThroughput_def, Real.logb] at hsp
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    calc
      Rbar * Real.log 2 = (xstar * (Real.log (1 + γ * τ₀ / xstar) / Real.log 2)) * Real.log 2 := by
        rw [hsp]
      _ = xstar * Real.log (1 + γ * τ₀ / xstar) := by field_simp [hlog2_ne]
  have hderiv_bound : ∀ ξ : ℝ, xstar < ξ →
      0 ≤ Rbar * Real.log 2 * (γ * τ₀) /
        (ξ * (ξ + γ * τ₀) * Real.log (1 + γ * τ₀ / ξ) ^ 2) ∧
      Rbar * Real.log 2 * (γ * τ₀) /
        (ξ * (ξ + γ * τ₀) * Real.log (1 + γ * τ₀ / ξ) ^ 2) ≤ L := by
    intro ξ hξ
    have hc : 0 < γ * τ₀ := mul_pos hγ hτ₀
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hden_star : 0 < xstar * (xstar + γ * τ₀) * Real.log (1 + γ * τ₀ / xstar) ^ 2 :=
      mul_pos (mul_pos hxstar_pos (add_pos hxstar_pos hc))
        (sq_pos_of_pos (Real.log_pos (by linarith [div_pos hc hxstar_pos])))
    have hden_le := mono_denom_fpStep_deriv hc hxstar_pos hξ.le
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg hR₀.le hlog2.le) hc.le)
      (le_trans hden_star.le hden_le), ?_⟩
    calc
      Rbar * Real.log 2 * (γ * τ₀) / (ξ * (ξ + γ * τ₀) * Real.log (1 + γ * τ₀ / ξ) ^ 2)
        ≤ Rbar * Real.log 2 * (γ * τ₀) /
            (xstar * (xstar + γ * τ₀) * Real.log (1 + γ * τ₀ / xstar) ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hR₀.le hlog2.le) hc.le)
            hden_star hden_le
      _ = L := by
          rw [hRlog2]
          change xstar * Real.log (1 + γ * τ₀ / xstar) * (γ * τ₀) /
              (xstar * (xstar + γ * τ₀) * Real.log (1 + γ * τ₀ / xstar) ^ 2) =
            (γ * τ₀) / ((xstar + γ * τ₀) * Real.log (1 + γ * τ₀ / xstar))
          have hlog_ne : Real.log (1 + γ * τ₀ / xstar) ≠ 0 :=
            (Real.log_pos (by linarith [div_pos hc hxstar_pos])).ne'
          field_simp [hxstar_pos.ne', (add_pos hxstar_pos hc).ne', hlog_ne]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy_le : x.1 ≤ y.1 generalizing x y
  · simpa only [dist_comm, NNReal.coe_mk] using this y x (le_of_not_ge hxy_le)
  rcases hxy_le.eq_or_lt with heq | hxy
  · have : x = y := Subtype.ext heq; subst this; simp
  have hcont : ContinuousOn (fpStep γ τ₀ Rbar) (Set.Icc x.1 y.1) := fun z hz ↦
    (HasDerivAt.continuousAt (hasDerivAt_fpStep Rbar hγ hτ₀
      (lt_of_lt_of_le (lt_of_lt_of_le hxstar_pos x.2) hz.1))).continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fpStep γ τ₀ Rbar) _ hxy hcont
    (fun z hz ↦ hasDerivAt_fpStep Rbar hγ hτ₀ (lt_trans (lt_of_lt_of_le hxstar_pos x.2) hz.1))
  obtain ⟨h0, hL⟩ := hderiv_bound ξ (lt_of_le_of_lt x.2 hξ_mem.1)
  have hdiff : fpStep γ τ₀ Rbar y.1 - fpStep γ τ₀ Rbar x.1 =
      (Rbar * Real.log 2 * (γ * τ₀) /
        (ξ * (ξ + γ * τ₀) * Real.log (1 + γ * τ₀ / ξ) ^ 2)) * (y.1 - x.1) :=
    (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hξ_eq.symm
  change |fpStep γ τ₀ Rbar x.1 - fpStep γ τ₀ Rbar y.1| ≤ L * |x.1 - y.1|
  rw [abs_sub_comm, abs_sub_comm x.1 y.1, hdiff, abs_mul,
    abs_of_nonneg h0, abs_of_pos (sub_pos.mpr hxy)]
  exact mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy.le)

/-- Linear convergence rate estimate for `fpStep γ τ₀ Rbar` starting from any
$x_0 \ge x^*(\gamma, \tau_0, \bar{R})$ (Lemma 2, `IGBSG_V7.tex:278-286`). -/
theorem fpStep_linear_convergence {γ τ₀ Rbar x₀ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2)
    (hx₀ : throughputInv γ τ₀ Rbar ≤ x₀) (n : ℕ) :
    |(fpStep γ τ₀ Rbar)^[n + 1] x₀ - throughputInv γ τ₀ Rbar| ≤
      (fpStepLipschitz γ τ₀ Rbar) ^ n *
        |fpStep γ τ₀ Rbar x₀ - throughputInv γ τ₀ Rbar| := by
  set xstar := throughputInv γ τ₀ Rbar
  set L := fpStepLipschitz γ τ₀ Rbar
  have hmaps := fpStep_mapsTo_Ici hγ hτ₀ hR₀ hR₁
  have hcw := fpStep_contractingWith hγ hτ₀ hR₀ hR₁
  have hstep : ∀ y ∈ Set.Ici xstar, |fpStep γ τ₀ Rbar y - xstar| ≤ L * |y - xstar| := by
    intro y hy
    have hdist := hcw.dist_le_mul ⟨y, hy⟩ ⟨xstar, le_rfl⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    have hfix := fpStep_at_throughputInv hγ hτ₀ hR₀ hR₁
    change |fpStep γ τ₀ Rbar y - fpStep γ τ₀ Rbar xstar| ≤ L * |y - xstar| at hdist
    rwa [hfix] at hdist
  have hiter_mem : ∀ k : ℕ, (fpStep γ τ₀ Rbar)^[k] x₀ ∈ Set.Ici xstar := by
    intro k; induction k with
    | zero => exact hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' (fpStep γ τ₀ Rbar) (n + 1) x₀]
    calc
      |fpStep γ τ₀ Rbar ((fpStep γ τ₀ Rbar)^[n + 1] x₀) - xstar|
        ≤ L * |(fpStep γ τ₀ Rbar)^[n + 1] x₀ - xstar| := hstep _ (hiter_mem (n + 1))
      _ ≤ L * (L ^ n * |fpStep γ τ₀ Rbar x₀ - xstar|) :=
          mul_le_mul_of_nonneg_left ih (fpStepLipschitz_pos hγ hτ₀ hR₀ hR₁).le
      _ = L ^ (n + 1) * |fpStep γ τ₀ Rbar x₀ - xstar| := by ring

/-- **Lemma 2** (Eq. (16), `IGBSG_V7.tex:277-286`): for every
$0 < \bar{R} < \frac{\gamma \tau_0}{\ln 2}$ and every positive initial value $x_0 > 0$, the
fixed-point iteration $x_{n+1} = \bar{R} / \log_2(1 + \gamma \tau_0 / x_n)$ converges to the
unique positive solution $\tau^*(\gamma, \tau_0, \bar{R})$ of Eq. (15b). -/
theorem fpStep_tendsto {γ τ₀ Rbar x₀ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀)
    (hR₀ : 0 < Rbar) (hR₁ : Rbar < γ * τ₀ / Real.log 2) (hx₀ : 0 < x₀) :
    Filter.Tendsto (fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀) Filter.atTop
      (nhds (throughputInv γ τ₀ Rbar)) := by
  set xstar := throughputInv γ τ₀ Rbar
  have hxstar_pos : 0 < xstar := throughputInv_pos hγ hτ₀ hR₀ hR₁
  by_cases hge : xstar ≤ x₀
  · set L := fpStepLipschitz γ τ₀ Rbar
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ L ^ n * |fpStep γ τ₀ Rbar x₀ - xstar|)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (fpStepLipschitz_pos hγ hτ₀ hR₀ hR₁).le
        (fpStepLipschitz_lt_one hγ hτ₀ hR₀ hR₁)).mul_const |fpStep γ τ₀ Rbar x₀ - xstar|
    have htend_shift : Filter.Tendsto (fun n ↦ (fpStep γ τ₀ Rbar)^[n + 1] x₀)
        Filter.atTop (nhds xstar) :=
      tendsto_sub_nhds_zero_iff.mp
        (squeeze_zero_norm (f := fun n ↦ (fpStep γ τ₀ Rbar)^[n + 1] x₀ - xstar)
          (fun n ↦ by
            rw [Real.norm_eq_abs]; exact fpStep_linear_convergence hγ hτ₀ hR₀ hR₁ hge n) htend0)
    exact (Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀) 1).mp
      htend_shift
  · push Not at hge
    have hstep_below : ∀ y : ℝ, 0 < y → y < xstar →
        y < fpStep γ τ₀ Rbar y ∧ fpStep γ τ₀ Rbar y < xstar := by
      intro y hy hy_lt
      refine ⟨?_, ?_⟩
      · have hthr_lt : userThroughput γ τ₀ y < Rbar :=
          (throughputInv_spec hγ hτ₀ hR₀ hR₁) ▸
            strictMonoOn_userThroughput_right hγ hτ₀ hy.le hxstar_pos.le hy_lt
        rw [fpStep_def, lt_div_iff₀ (Real.logb_pos (by norm_num)
          (by linarith [div_pos (mul_pos hγ hτ₀) hy]))]
        simpa [userThroughput_def] using hthr_lt
      · rw [← show fpStep γ τ₀ Rbar xstar = xstar from
          fpStep_at_throughputInv hγ hτ₀ hR₀ hR₁]
        exact fpStep_strictMonoOn hγ hτ₀ hR₀ hy hxstar_pos hy_lt
    have hseq_props : ∀ n : ℕ,
        0 < (fpStep γ τ₀ Rbar)^[n] x₀ ∧
        (fpStep γ τ₀ Rbar)^[n] x₀ < (fpStep γ τ₀ Rbar)^[n + 1] x₀ ∧
        (fpStep γ τ₀ Rbar)^[n] x₀ < xstar := by
      intro n; induction n with
      | zero => exact ⟨hx₀, (hstep_below x₀ hx₀ hge).1, hge⟩
      | succ n ih =>
        obtain ⟨hn_pos, hn_step, hn_lt⟩ := ih
        have hsucc_pos : 0 < (fpStep γ τ₀ Rbar)^[n + 1] x₀ := lt_trans hn_pos hn_step
        have hsucc_lt : (fpStep γ τ₀ Rbar)^[n + 1] x₀ < xstar := by
          rw [Function.iterate_succ_apply']; exact (hstep_below _ hn_pos hn_lt).2
        obtain ⟨h1, _⟩ := hstep_below _ hsucc_pos hsucc_lt
        rw [← Function.iterate_succ_apply' (fpStep γ τ₀ Rbar) (n + 1) x₀] at h1
        exact ⟨hsucc_pos, h1, hsucc_lt⟩
    have hmono : Monotone (fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀) :=
      strictMono_nat_of_lt_succ (fun n ↦ (hseq_props n).2.1) |>.monotone
    have hbdd : BddAbove (Set.range (fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀)) :=
      ⟨xstar, by rintro _ ⟨n, rfl⟩; exact (hseq_props n).2.2.le⟩
    set xlim := ⨆ n : ℕ, (fpStep γ τ₀ Rbar)^[n] x₀
    have htend : Filter.Tendsto (fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀) Filter.atTop (nhds xlim) :=
      tendsto_atTop_ciSup hmono hbdd
    have hxlim_pos : 0 < xlim := lt_of_lt_of_le hx₀ (le_ciSup hbdd 0)
    have hfix : fpStep γ τ₀ Rbar xlim = xlim := tendsto_nhds_unique
      (by
        have hc := (HasDerivAt.continuousAt (hasDerivAt_fpStep Rbar hγ hτ₀ hxlim_pos))
          |>.tendsto.comp htend
        simpa [Function.comp_def, Function.iterate_succ_apply'] using hc)
      ((Filter.tendsto_add_atTop_iff_nat (f := fun n ↦ (fpStep γ τ₀ Rbar)^[n] x₀) 1).mpr htend)
    rwa [← show xlim = xstar from (throughputInv_unique hγ hτ₀ hxlim_pos
      ((fpStep_fixedPoint_iff hγ hτ₀ hxlim_pos).mp hfix)).symm]

/-! ### Algorithm 1: Inner Bisection and Outer Golden-Section Search -/

/-- Total uplink slot time $T(\tau_0, \bar{R}) = \sum_{i=1}^K \tau_i^*(\gamma_i, \tau_0, \bar{R})$
required to achieve common target throughput $\bar{R}$ (`IGBSG_V7.tex:298`, `314-319`). -/
@[expose] noncomputable def totalUlTime {K : ℕ} (γ : Fin K → ℝ) (τ₀ Rbar : ℝ) : ℝ :=
  ∑ i : Fin K, throughputInv (γ i) τ₀ Rbar

@[simp]
theorem totalUlTime_zero {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ) :
    totalUlTime γ τ₀ 0 = 0 := by
  simp [totalUlTime, throughputInv_zero]

/-- Strict upper bound $\min_{1 \le i \le K} \frac{\gamma_i \tau_0}{\ln 2}$ on achievable common
target rates for downlink time $\tau_0 > 0$. -/
@[expose] noncomputable def maxTargetRate {K : ℕ} [Nonempty (Fin K)]
    (γ : Fin K → ℝ) (τ₀ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i * τ₀ / Real.log 2)

/-- Strict monotonicity of the total required uplink time
$\bar{R} \mapsto \sum_{i=1}^K \tau_i^*(\gamma_i, \tau_0, \bar{R})$ on
$[0, \mathrm{maxTargetRate}(\gamma, \tau_0))$ for $\gamma_i > 0$ and $\tau_0 > 0$. -/
theorem strictMonoOn_totalUlTime {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    StrictMonoOn (totalUlTime γ τ₀) (Set.Ico 0 (maxTargetRate γ τ₀)) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hcoord : ∀ i : Fin K, throughputInv (γ i) τ₀ R₁ < throughputInv (γ i) τ₀ R₂ := by
    intro i
    have hi_ub : maxTargetRate γ τ₀ ≤ γ i * τ₀ / Real.log 2 :=
      Finset.inf'_le (f := fun j ↦ γ j * τ₀ / Real.log 2) (Finset.mem_univ i)
    have hR₂_lt : R₂ < γ i * τ₀ / Real.log 2 := lt_of_lt_of_le hR₂.2 hi_ub
    rcases hR₁.1.eq_or_lt with h0 | hR₁_pos
    · rw [← h0, throughputInv_zero]
      exact throughputInv_pos (hγ i) hτ₀ (lt_of_le_of_lt hR₁.1 hlt) hR₂_lt
    · exact strictMonoOn_throughputInv (hγ i) hτ₀
        ⟨hR₁_pos, lt_of_lt_of_le hR₁.2 hi_ub⟩
        ⟨lt_trans hR₁_pos hlt, hR₂_lt⟩ hlt
  rw [totalUlTime, totalUlTime]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i

/-- At $\bar{R}^* = g(\tau_0)$, $0 < g(\tau_0) < \mathrm{maxTargetRate}(\gamma, \tau_0)$ and the
total uplink time constraint holds with exact equality $\sum_{i=1}^K \tau_i^*(g(\tau_0)) =
1 - \tau_0$ (`IGBSG_V7.tex:267-268`, `IGBSG_V7.tex:298`). -/
theorem totalUlTime_at_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) :
    0 < maxMinThroughput γ τ₀ ∧
      maxMinThroughput γ τ₀ < maxTargetRate γ τ₀ ∧
      totalUlTime γ τ₀ (maxMinThroughput γ τ₀) = 1 - τ₀ := by
  have hpos : 0 < maxMinThroughput γ τ₀ := maxMinThroughput_pos hγ hτ₀ hτ₁
  obtain ⟨τ, hτ_mem, hτ_max⟩ :=
    exists_maxMinThroughput_maximizer (fun i ↦ (hγ i).le) hτ₀.le hτ₁.le
  obtain ⟨hsum, huser⟩ := maxMinThroughput_active_constraints hγ hτ₀ hτ₁ hτ_mem hτ_max
  have hτ_pos : ∀ i : Fin K, 0 < τ i := by
    intro i; by_contra hle
    have h0 : τ i = 0 := le_antisymm (not_lt.mp hle) (hτ_mem.1 i).1
    have hi := huser i; rw [h0, userThroughput_zero_right] at hi; linarith
  have hub : maxMinThroughput γ τ₀ < maxTargetRate γ τ₀ := by
    rw [maxTargetRate, Finset.lt_inf'_iff]
    intro i _; rw [← huser i]; exact userThroughput_lt_div_log_two (hγ i) hτ₀ (hτ_pos i)
  have htot : totalUlTime γ τ₀ (maxMinThroughput γ τ₀) = 1 - τ₀ := by
    rw [totalUlTime]
    have hcoord : ∀ i : Fin K, throughputInv (γ i) τ₀ (maxMinThroughput γ τ₀) = τ i :=
      fun i ↦ throughputInv_unique (hγ i) hτ₀ (hτ_pos i) (huser i)
    simp_rw [hcoord]; exact hsum
  exact ⟨hpos, hub, htot⟩

/-- One bisection update step of the inner target-rate search in Algorithm 1
(`IGBSG_V7.tex:312-318`). -/
@[expose] noncomputable def bisectionStep {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2
  if 1 - τ₀ < totalUlTime γ τ₀ mid then (p.1, mid) else (mid, p.2)

/-- $k$-step iterate of the inner bisection loop in Algorithm 1 (`IGBSG_V7.tex:310-319`). -/
@[expose] noncomputable def bisectionIter {K : ℕ} (γ : Fin K → ℝ) (τ₀ Rmin Rmax : ℝ) (k : ℕ) :
    ℝ × ℝ :=
  (bisectionStep γ τ₀)^[k] (Rmin, Rmax)

private lemma bisectionStep_spec {K : ℕ} (γ : Fin K → ℝ) (τ₀ : ℝ) (p : ℝ × ℝ) :
    (bisectionStep γ τ₀ p = (p.1, (p.1 + p.2) / 2) ∧
      1 - τ₀ < totalUlTime γ τ₀ ((p.1 + p.2) / 2)) ∨
    (bisectionStep γ τ₀ p = ((p.1 + p.2) / 2, p.2) ∧
      totalUlTime γ τ₀ ((p.1 + p.2) / 2) ≤ 1 - τ₀) := by
  dsimp only [bisectionStep]
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, not_lt.mp h⟩

/-- Guarded bracket invariant of the inner bisection loop in Algorithm 1 (`IGBSG_V7.tex:310-319`):
when $\gamma_i > 0$, $\tau_0 \in (0, 1)$, $0 \le R_{\min} \le R_{\max} <
\mathrm{maxTargetRate}(\gamma, \tau_0)$, and $T(\tau_0, R_{\min}) \le 1 - \tau_0 \le
T(\tau_0, R_{\max})$, every iterate $(a_k, b_k)$ stays inside $[R_{\min}, R_{\max}]$, preserves
$a_k \le b_k$ and $T(\tau_0, a_k) \le 1 - \tau_0 \le T(\tau_0, b_k)$, and brackets the true
max-min optimum `maxMinThroughput γ τ₀ ∈ Set.Icc a_k b_k`. -/
theorem bisection_bracket_invariant {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ Rmin Rmax : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1)
    (hRmin : 0 ≤ Rmin) (hRmax : Rmax < maxTargetRate γ τ₀) (hle : Rmin ≤ Rmax)
    (hlow : totalUlTime γ τ₀ Rmin ≤ 1 - τ₀) (hhigh : 1 - τ₀ ≤ totalUlTime γ τ₀ Rmax)
    (k : ℕ) :
    Set.Icc (bisectionIter γ τ₀ Rmin Rmax k).1 (bisectionIter γ τ₀ Rmin Rmax k).2 ⊆
        Set.Icc Rmin Rmax ∧
      (bisectionIter γ τ₀ Rmin Rmax k).1 ≤ (bisectionIter γ τ₀ Rmin Rmax k).2 ∧
      totalUlTime γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k).1 ≤ 1 - τ₀ ∧
      1 - τ₀ ≤ totalUlTime γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k).2 ∧
      maxMinThroughput γ τ₀ ∈
        Set.Icc (bisectionIter γ τ₀ Rmin Rmax k).1 (bisectionIter γ τ₀ Rmin Rmax k).2 := by
  have hstep_inv :
      Rmin ≤ (bisectionIter γ τ₀ Rmin Rmax k).1 ∧
      (bisectionIter γ τ₀ Rmin Rmax k).1 ≤ (bisectionIter γ τ₀ Rmin Rmax k).2 ∧
      (bisectionIter γ τ₀ Rmin Rmax k).2 ≤ Rmax ∧
      totalUlTime γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k).1 ≤ 1 - τ₀ ∧
      1 - τ₀ ≤ totalUlTime γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k).2 := by
    induction k with
    | zero => exact ⟨le_rfl, hle, le_rfl, hlow, hhigh⟩
    | succ k ih =>
      obtain ⟨ih_min, ih_le, ih_max, ih_low, ih_high⟩ := ih
      change Rmin ≤ ((bisectionStep γ τ₀)^[k] (Rmin, Rmax)).1 at ih_min
      change ((bisectionStep γ τ₀)^[k] (Rmin, Rmax)).1 ≤
        ((bisectionStep γ τ₀)^[k] (Rmin, Rmax)).2 at ih_le
      change ((bisectionStep γ τ₀)^[k] (Rmin, Rmax)).2 ≤ Rmax at ih_max
      simp_rw [bisectionIter, Function.iterate_succ_apply']
      rcases bisectionStep_spec γ τ₀ ((bisectionStep γ τ₀)^[k] (Rmin, Rmax)) with
        ⟨hstep, hcond⟩ | ⟨hstep, hcond⟩
      · rw [hstep]
        exact ⟨ih_min, by linarith, by linarith, ih_low, hcond.le⟩
      · rw [hstep]
        exact ⟨by linarith, by linarith, ih_max, hcond, ih_high⟩
  obtain ⟨hmin_le, hab_le, hle_max, ha_low, hb_high⟩ := hstep_inv
  obtain ⟨hopt_pos, hopt_ub, hopt_tot⟩ := totalUlTime_at_maxMinThroughput hγ hτ₀ hτ₁
  have hmono := strictMonoOn_totalUlTime hγ hτ₀
  have ha_mem : (bisectionIter γ τ₀ Rmin Rmax k).1 ∈ Set.Ico 0 (maxTargetRate γ τ₀) :=
    ⟨le_trans hRmin hmin_le, lt_of_le_of_lt (le_trans hab_le hle_max) hRmax⟩
  have hb_mem : (bisectionIter γ τ₀ Rmin Rmax k).2 ∈ Set.Ico 0 (maxTargetRate γ τ₀) :=
    ⟨le_trans hRmin (le_trans hmin_le hab_le), lt_of_le_of_lt hle_max hRmax⟩
  have hopt_mem : maxMinThroughput γ τ₀ ∈ Set.Ico 0 (maxTargetRate γ τ₀) :=
    ⟨hopt_pos.le, hopt_ub⟩
  have ha_le_opt : (bisectionIter γ τ₀ Rmin Rmax k).1 ≤ maxMinThroughput γ τ₀ := by
    by_contra hgt; push Not at hgt
    linarith [hmono hopt_mem ha_mem hgt]
  have hopt_le_b : maxMinThroughput γ τ₀ ≤ (bisectionIter γ τ₀ Rmin Rmax k).2 := by
    by_contra hgt; push Not at hgt
    linarith [hmono hb_mem hopt_mem hgt]
  exact ⟨fun t ht ↦ ⟨le_trans hmin_le ht.1, le_trans ht.2 hle_max⟩,
    hab_le, ha_low, hb_high, ⟨ha_le_opt, hopt_le_b⟩⟩

/-- For every $\gamma_i > 0$ and $\tau_0 \in (0, 1)$, there exists an in-domain upper bracket
$R_{\max} \in (g(\tau_0), \mathrm{maxTargetRate}(\gamma, \tau_0))$ satisfying
$1 - \tau_0 < T(\tau_0, R_{\max})$ for Algorithm 1 (`IGBSG_V7.tex:310`). -/
theorem exists_bisection_upper_bound {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1) :
    ∃ Rmax : ℝ, maxMinThroughput γ τ₀ < Rmax ∧ Rmax < maxTargetRate γ τ₀ ∧
      1 - τ₀ < totalUlTime γ τ₀ Rmax := by
  obtain ⟨hopt_pos, hopt_ub, hopt_tot⟩ := totalUlTime_at_maxMinThroughput hγ hτ₀ hτ₁
  refine ⟨(maxMinThroughput γ τ₀ + maxTargetRate γ τ₀) / 2, by linarith, by linarith, ?_⟩
  rw [← hopt_tot]
  exact strictMonoOn_totalUlTime hγ hτ₀ ⟨hopt_pos.le, hopt_ub⟩
    ⟨by linarith, by linarith⟩ (by linarith)

/-- Exponential halving of the inner bisection interval width after $k$ iterations:
$b_k - a_k = (R_{\max} - R_{\min}) / 2^k$. -/
theorem bisection_width {K : ℕ} (γ : Fin K → ℝ) (τ₀ Rmin Rmax : ℝ) (k : ℕ) :
    (bisectionIter γ τ₀ Rmin Rmax k).2 - (bisectionIter γ τ₀ Rmin Rmax k).1 =
      (Rmax - Rmin) / 2 ^ k := by
  induction k with
  | zero => simp [bisectionIter]
  | succ k ih =>
    simp_rw [bisectionIter, Function.iterate_succ_apply']
    change (bisectionStep γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k)).2 -
      (bisectionStep γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k)).1 = _
    rcases bisectionStep_spec γ τ₀ (bisectionIter γ τ₀ Rmin Rmax k) with
      ⟨hstep, _⟩ | ⟨hstep, _⟩
    · rw [hstep]
      calc
        ((bisectionIter γ τ₀ Rmin Rmax k).1 + (bisectionIter γ τ₀ Rmin Rmax k).2) / 2 -
            (bisectionIter γ τ₀ Rmin Rmax k).1
          = ((bisectionIter γ τ₀ Rmin Rmax k).2 -
              (bisectionIter γ τ₀ Rmin Rmax k).1) / 2 := by ring
        _ = ((Rmax - Rmin) / 2 ^ k) / 2 := by rw [ih]
        _ = (Rmax - Rmin) / 2 ^ (k + 1) := by rw [pow_succ]; ring
    · rw [hstep]
      calc
        (bisectionIter γ τ₀ Rmin Rmax k).2 -
            ((bisectionIter γ τ₀ Rmin Rmax k).1 + (bisectionIter γ τ₀ Rmin Rmax k).2) / 2
          = ((bisectionIter γ τ₀ Rmin Rmax k).2 -
              (bisectionIter γ τ₀ Rmin Rmax k).1) / 2 := by ring
        _ = ((Rmax - Rmin) / 2 ^ k) / 2 := by rw [ih]
        _ = (Rmax - Rmin) / 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Convergence guarantee of the inner bisection search in Algorithm 1 (`IGBSG_V7.tex:310-319`):
starting from $R_{\min} = 0$ and any $R_{\max} \in [g(\tau_0), \mathrm{maxTargetRate}(\gamma,
\tau_0))$, every iterate $(a_k, b_k)$ brackets $g(\tau_0)$ with width $R_{\max} / 2^k$, and both
endpoints converge to $g(\tau_0)$. -/
theorem bisection_search_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) {τ₀ Rmax : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < 1)
    (hRmax_ge : maxMinThroughput γ τ₀ ≤ Rmax) (hRmax_lt : Rmax < maxTargetRate γ τ₀) :
    (∀ k : ℕ,
      maxMinThroughput γ τ₀ ∈
        Set.Icc (bisectionIter γ τ₀ 0 Rmax k).1 (bisectionIter γ τ₀ 0 Rmax k).2 ∧
      (bisectionIter γ τ₀ 0 Rmax k).2 - (bisectionIter γ τ₀ 0 Rmax k).1 = Rmax / 2 ^ k) ∧
    Filter.Tendsto (fun k ↦ (bisectionIter γ τ₀ 0 Rmax k).1) Filter.atTop
      (nhds (maxMinThroughput γ τ₀)) ∧
    Filter.Tendsto (fun k ↦ (bisectionIter γ τ₀ 0 Rmax k).2) Filter.atTop
      (nhds (maxMinThroughput γ τ₀)) := by
  obtain ⟨hopt_pos, hopt_ub, hopt_tot⟩ := totalUlTime_at_maxMinThroughput hγ hτ₀ hτ₁
  have hRmax_nonneg : 0 ≤ Rmax := le_trans hopt_pos.le hRmax_ge
  have hlow : totalUlTime γ τ₀ 0 ≤ 1 - τ₀ := by
    rw [totalUlTime_zero]; linarith
  have hhigh : 1 - τ₀ ≤ totalUlTime γ τ₀ Rmax := by
    rw [← hopt_tot]
    exact (strictMonoOn_totalUlTime hγ hτ₀).monotoneOn
      ⟨hopt_pos.le, hopt_ub⟩ ⟨hRmax_nonneg, hRmax_lt⟩ hRmax_ge
  have hbrack : ∀ k : ℕ,
      maxMinThroughput γ τ₀ ∈
        Set.Icc (bisectionIter γ τ₀ 0 Rmax k).1 (bisectionIter γ τ₀ 0 Rmax k).2 ∧
      (bisectionIter γ τ₀ 0 Rmax k).2 - (bisectionIter γ τ₀ 0 Rmax k).1 = Rmax / 2 ^ k := by
    intro k
    have hinv :=
      bisection_bracket_invariant hγ hτ₀ hτ₁ le_rfl hRmax_lt hRmax_nonneg hlow hhigh k
    exact ⟨hinv.2.2.2.2, by simpa using bisection_width γ τ₀ 0 Rmax k⟩
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ Rmax / (2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, one_div, inv_pow] using hpow.const_mul Rmax
  refine ⟨hbrack, ?_, ?_⟩
  · refine tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm (f := fun k ↦ (bisectionIter γ τ₀ 0 Rmax k).1 - maxMinThroughput γ τ₀)
        (fun k ↦ ?_) htend0)
    obtain ⟨hmem, hwid⟩ := hbrack k
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    linarith [hmem.2]
  · refine tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm (f := fun k ↦ (bisectionIter γ τ₀ 0 Rmax k).2 - maxMinThroughput γ τ₀)
        (fun k ↦ ?_) htend0)
    obtain ⟨hmem, hwid⟩ := hbrack k
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
    linarith [hmem.1]

/-- Golden-section contraction factor $\rho = \frac{\sqrt{5} - 1}{2} \in (0, 1)$. -/
@[expose] noncomputable def goldenRatioInv : ℝ :=
  (Real.sqrt 5 - 1) / 2

theorem goldenRatioInv_pos : 0 < goldenRatioInv := by
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  dsimp only [goldenRatioInv]; linarith

theorem goldenRatioInv_lt_one : goldenRatioInv < 1 := by
  have h5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp only [goldenRatioInv]; linarith

theorem half_lt_goldenRatioInv : (1 : ℝ) / 2 < goldenRatioInv := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp only [goldenRatioInv]; linarith

/-- One golden-section search step for maximizing a unimodal/strictly concave objective $g$ on an
interval $[a, b]$ (`IGBSG_V7.tex:320`). -/
@[expose] noncomputable def goldenStep (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := p.2 - goldenRatioInv * (p.2 - p.1)
  let x₂ := p.1 + goldenRatioInv * (p.2 - p.1)
  if g x₁ < g x₂ then (x₁, p.2) else (p.1, x₂)

/-- $k$-step iterate of the outer golden-section search starting from $[a_0, b_0]$. -/
@[expose] noncomputable def goldenIter (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) : ℝ × ℝ :=
  (goldenStep g)^[k] (a₀, b₀)

private lemma goldenStep_spec (g : ℝ → ℝ) (p : ℝ × ℝ) :
    (goldenStep g p = (p.2 - goldenRatioInv * (p.2 - p.1), p.2) ∧
      g (p.2 - goldenRatioInv * (p.2 - p.1)) < g (p.1 + goldenRatioInv * (p.2 - p.1))) ∨
    (goldenStep g p = (p.1, p.1 + goldenRatioInv * (p.2 - p.1)) ∧
      g (p.1 + goldenRatioInv * (p.2 - p.1)) ≤ g (p.2 - goldenRatioInv * (p.2 - p.1))) := by
  dsimp only [goldenStep]
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, not_lt.mp h⟩

/-- Exponential width shrinkage $b_k - a_k = \left(\frac{\sqrt{5}-1}{2}\right)^k (b_0 - a_0)$
for the golden-section search (`IGBSG_V7.tex:320`). -/
theorem golden_width (g : ℝ → ℝ) (a₀ b₀ : ℝ) (k : ℕ) :
    (goldenIter g a₀ b₀ k).2 - (goldenIter g a₀ b₀ k).1 =
      goldenRatioInv ^ k * (b₀ - a₀) := by
  induction k with
  | zero => simp [goldenIter]
  | succ k ih =>
    simp_rw [goldenIter, Function.iterate_succ_apply']
    change (goldenStep g (goldenIter g a₀ b₀ k)).2 -
      (goldenStep g (goldenIter g a₀ b₀ k)).1 = _
    rcases goldenStep_spec g (goldenIter g a₀ b₀ k) with ⟨hstep, _⟩ | ⟨hstep, _⟩
    · rw [hstep]
      calc
        (goldenIter g a₀ b₀ k).2 - ((goldenIter g a₀ b₀ k).2 -
            goldenRatioInv * ((goldenIter g a₀ b₀ k).2 - (goldenIter g a₀ b₀ k).1))
          = goldenRatioInv * ((goldenIter g a₀ b₀ k).2 - (goldenIter g a₀ b₀ k).1) := by ring
        _ = goldenRatioInv * (goldenRatioInv ^ k * (b₀ - a₀)) := by rw [ih]
        _ = goldenRatioInv ^ (k + 1) * (b₀ - a₀) := by rw [pow_succ']; ring
    · rw [hstep]
      calc
        (goldenIter g a₀ b₀ k).1 +
            goldenRatioInv * ((goldenIter g a₀ b₀ k).2 - (goldenIter g a₀ b₀ k).1) -
            (goldenIter g a₀ b₀ k).1
          = goldenRatioInv * ((goldenIter g a₀ b₀ k).2 - (goldenIter g a₀ b₀ k).1) := by ring
        _ = goldenRatioInv * (goldenRatioInv ^ k * (b₀ - a₀)) := by rw [ih]
        _ = goldenRatioInv ^ (k + 1) * (b₀ - a₀) := by rw [pow_succ']; ring

/-- Bracketing invariant of golden-section search for any strictly concave function $g$ on
$[a_0, b_0]$ (`IGBSG_V7.tex:299`, `IGBSG_V7.tex:320`): if $a_0 < b_0$ and $x^* \in [a_0, b_0]$ is a
global maximizer of $g$ on $[a_0, b_0]$, then every iterate $(a_k, b_k)$ satisfies
$[a_k, b_k] \subseteq [a_0, b_0]$, $a_k < b_k$, and $x^* \in [a_k, b_k]$. -/
theorem golden_search_invariant {g : ℝ → ℝ} {a₀ b₀ xstar : ℝ}
    (hg : StrictConcaveOn ℝ (Set.Icc a₀ b₀) g) (hab : a₀ < b₀)
    (hxstar_mem : xstar ∈ Set.Icc a₀ b₀) (hxstar_max : IsMaxOn g (Set.Icc a₀ b₀) xstar)
    (k : ℕ) :
    Set.Icc (goldenIter g a₀ b₀ k).1 (goldenIter g a₀ b₀ k).2 ⊆ Set.Icc a₀ b₀ ∧
      (goldenIter g a₀ b₀ k).1 < (goldenIter g a₀ b₀ k).2 ∧
      xstar ∈ Set.Icc (goldenIter g a₀ b₀ k).1 (goldenIter g a₀ b₀ k).2 := by
  have hρ₀ : 0 < goldenRatioInv := goldenRatioInv_pos
  have hρ₁ : goldenRatioInv < 1 := goldenRatioInv_lt_one
  have hρ_half : (1 : ℝ) / 2 < goldenRatioInv := half_lt_goldenRatioInv
  induction k with
  | zero => exact ⟨Set.Subset.rfl, hab, hxstar_mem⟩
  | succ k ih =>
    obtain ⟨ih_sub, ih_lt, ih_mem⟩ := ih
    simp_rw [goldenIter, Function.iterate_succ_apply']
    set a := ((goldenStep g)^[k] (a₀, b₀)).1
    set b := ((goldenStep g)^[k] (a₀, b₀)).2
    change a < b at ih_lt
    set x₁ := b - goldenRatioInv * (b - a)
    set x₂ := a + goldenRatioInv * (b - a)
    have hx₁_gt : a < x₁ := by nlinarith [sub_pos.mpr ih_lt]
    have hx₁_lt_x₂ : x₁ < x₂ := by nlinarith [sub_pos.mpr ih_lt]
    have hx₂_lt : x₂ < b := by nlinarith [sub_pos.mpr ih_lt]
    have hx₁_mem : x₁ ∈ Set.Icc a₀ b₀ := ih_sub ⟨hx₁_gt.le, (lt_trans hx₁_lt_x₂ hx₂_lt).le⟩
    have hx₂_mem : x₂ ∈ Set.Icc a₀ b₀ := ih_sub ⟨(lt_trans hx₁_gt hx₁_lt_x₂).le, hx₂_lt.le⟩
    rcases goldenStep_spec g ((goldenStep g)^[k] (a₀, b₀)) with ⟨hstep, hlt⟩ | ⟨hstep, hle⟩
    · rw [hstep]
      refine ⟨fun t ht ↦ ih_sub ⟨le_trans hx₁_gt.le ht.1, ht.2⟩,
        lt_trans hx₁_lt_x₂ hx₂_lt, ⟨?_, ih_mem.2⟩⟩
      by_contra hnot; push Not at hnot
      have hden : 0 < x₂ - xstar := by linarith
      set θ : ℝ := (x₂ - x₁) / (x₂ - xstar)
      have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hx₁_lt_x₂) hden
      have hθ₁ : θ < 1 := (div_lt_one hden).mpr (by linarith)
      have hcomb : θ * xstar + (1 - θ) * x₂ = x₁ := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      have hsc := hg.2 hxstar_mem hx₂_mem (ne_of_lt (lt_trans hnot hx₁_lt_x₂))
        hθ₀ (sub_pos.mpr hθ₁) (add_sub_cancel θ 1)
      simp only [smul_eq_mul, hcomb] at hsc
      have hle_max : g x₂ ≤ g xstar := isMaxOn_iff.mp hxstar_max _ hx₂_mem
      nlinarith
    · rw [hstep]
      refine ⟨fun t ht ↦ ih_sub ⟨ht.1, le_trans ht.2 hx₂_lt.le⟩,
        lt_trans hx₁_gt hx₁_lt_x₂, ⟨ih_mem.1, ?_⟩⟩
      by_contra hnot; push Not at hnot
      have hden : 0 < xstar - x₁ := by linarith
      set θ : ℝ := (xstar - x₂) / (xstar - x₁)
      have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hnot) hden
      have hθ₁ : θ < 1 := (div_lt_one hden).mpr (by linarith)
      have hcomb : θ * x₁ + (1 - θ) * xstar = x₂ := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      have hsc := hg.2 hx₁_mem hxstar_mem (ne_of_lt (lt_trans hx₁_lt_x₂ hnot))
        hθ₀ (sub_pos.mpr hθ₁) (add_sub_cancel θ 1)
      simp only [smul_eq_mul, hcomb] at hsc
      have hle_max : g x₁ ≤ g xstar := isMaxOn_iff.mp hxstar_max _ hx₁_mem
      nlinarith

/-- Convergence guarantee of the outer golden-section search in Algorithm 1
(`IGBSG_V7.tex:299`, `IGBSG_V7.tex:320`) applied to $g(\tau_0) = \mathrm{maxMinThroughput}(\gamma,
\tau_0)$ on $[0, 1]$: the unique optimal downlink WPT time fraction $\tau_0^* \in (0, 1)$ stays
bracketed in $[a_k, b_k]$ with $b_k - a_k = ((\sqrt{5} - 1)/2)^k$. -/
theorem golden_search_maxMinThroughput {K : ℕ} [Nonempty (Fin K)]
    {γ : Fin K → ℝ} (hγ : ∀ i, 0 < γ i) :
    ∃! τ₀star ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (maxMinThroughput γ) (Set.Icc 0 1) τ₀star ∧
      ∀ k : ℕ,
        τ₀star ∈ Set.Icc (goldenIter (maxMinThroughput γ) 0 1 k).1
          (goldenIter (maxMinThroughput γ) 0 1 k).2 ∧
        (goldenIter (maxMinThroughput γ) 0 1 k).2 -
          (goldenIter (maxMinThroughput γ) 0 1 k).1 = goldenRatioInv ^ k := by
  obtain ⟨τ₀star, ⟨hmem, hmax⟩, huniq⟩ := existsUnique_maxMin_opt hγ
  refine ⟨τ₀star, ⟨hmem, hmax, fun k ↦ ?_⟩, fun t ⟨ht_mem, ht_max, _⟩ ↦ huniq t ⟨ht_mem, ht_max⟩⟩
  refine ⟨(golden_search_invariant (strictConcaveOn_maxMinThroughput hγ)
    zero_lt_one hmem hmax k).2.2, ?_⟩
  simpa using golden_width (maxMinThroughput γ) 0 1 k

end Papers.arxiv_1403_3665
