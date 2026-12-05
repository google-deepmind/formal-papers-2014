module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjiang Lin, Gangsong Leng, Lujun Guo, "A
   new approach to Steiner symmetrization of coercive convex functions", arXiv:1403.0319v1,
   https://arxiv.org/abs/1403.0319. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1403_0319.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Real-Valued Functional Steiner Symmetrization

Formalization of Lemma 1, Claim 1, and Case (1) (`\mathrm{dom}\,f = \mathbb{R}`) of Theorem 1
from Youjiang Lin, Gangsong Leng, and Lujun Guo, *A new approach to Steiner symmetrization of
coercive convex functions* (`arXiv:1403.0319v1`), using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».coerciveConvexReal_inf_attained`,
  `Papers.«arxiv-1403.0319».coerciveConvexReal_strictAntiOn_and_strictMonoOn`,
  `Papers.«arxiv-1403.0319».coerciveConvexReal_bounds_of_eq`,
  `Papers.«arxiv-1403.0319».coerciveConvexReal_rightDeriv_signs`,
  `Papers.«arxiv-1403.0319».coerciveConvexReal_same_length_interval_ge`,
  `Papers.«arxiv-1403.0319».lemma_b14`: Lemma 1 (structure of minimizers, strict monotonicity,
  right-derivative signs, and equal-length chord comparison for coercive convex `f : ℝ → ℝ`).
- `Papers.«arxiv-1403.0319».exists_weight_rightDeriv_eq_zero`: Claim 1 (convex weight cancelling
  the right derivatives at an equal-value chord).
- `Papers.«arxiv-1403.0319».steinerSymm1DReal`: real-valued specialization of `steinerSymm1D`.
- `Papers.«arxiv-1403.0319».steinerSymm1D_real_zero`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_eq_pair`: First Step of Theorem 1 Case (1).
- `Papers.«arxiv-1403.0319».steinerSymm1D_real_even`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_coercive`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_monotoneOn_nonneg`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_isCoerciveConvex`,
  `Papers.«arxiv-1403.0319».steinerSymm1DReal_isCoerciveConvexReal`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_volume_sublevel`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_real_volume_strictSublevel`: Second Step of Theorem 1
  Case (1) (evenness, coercivity, convexity, and equimeasurability of sublevel sets).

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Lemma 1: `lemma_b14` and component lemmas
  - Claim 1 (eq. (2.9)): `exists_weight_rightDeriv_eq_zero`
  - Theorem 1, Case (1) (`\mathrm{dom}\,f = \mathbb{R}`):
    First Step (eqs. (2.4)–(2.5)): `steinerSymm1D_real_zero`, `steinerSymm1D_real_eq_pair`;
    Second Step (eq. (2.2)): `steinerSymm1D_real_even`, `steinerSymm1D_real_coercive`,
    `steinerSymm1D_real_monotoneOn_nonneg`, `steinerSymm1D_real_isCoerciveConvex`,
    `steinerSymm1D_real_volume_sublevel`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1403_0319

section Lemma1

/-- A real-valued coercive convex function on `ℝ` is continuous. -/
theorem coerciveConvexReal_continuous {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    Continuous f :=
  ((isCoerciveConvexReal_def f).mp hf).1.locallyLipschitz.continuous

/-- Every sublevel set `{x : ℝ | f x ≤ t}` of a real-valued coercive convex function is bounded. -/
theorem coerciveConvexReal_isBounded_sublevel {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) (t : ℝ) :
    Bornology.IsBounded {x : ℝ | f x ≤ t} := by
  have hcoerc := ((isCoerciveConvexReal_def f).mp hf).2 t
  convert hcoerc using 1
  ext x
  simp

/-- A real-valued coercive convex function on `ℝ` attains its global minimum. -/
theorem coerciveConvexReal_exists_isMin {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    ∃ x₀ : ℝ, IsMinOn f univ x₀ := by
  have hcont : Continuous f := coerciveConvexReal_continuous hf
  set K : Set ℝ := {x : ℝ | f x ≤ f 0}
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hK_closed : IsClosed K := isClosed_le hcont continuous_const
  have hK_bdd : Bornology.IsBounded K := coerciveConvexReal_isBounded_sublevel hf (f 0)
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : f y ≤ f 0
  · exact hx₀min hy
  · push Not at hy
    exact le_trans hx₀K hy.le

/-- The range of a real-valued coercive convex function on `ℝ` is bounded below. -/
theorem coerciveConvexReal_bddBelow {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    BddBelow (range f) := by
  obtain ⟨x₀, hx₀⟩ := coerciveConvexReal_exists_isMin hf
  refine ⟨f x₀, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hx₀ (mem_univ y)

/-- Lemma 1 (i): the infimum of a real-valued coercive convex function on `ℝ` is finite and the
set of minimizers is a nonempty finite closed interval `[μ, ν]`. -/
theorem coerciveConvexReal_inf_attained {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    ∃ μ ν : ℝ, μ ≤ ν ∧ BddBelow (range f) ∧ {x : ℝ | f x = sInf (range f)} = Icc μ ν := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hcont : Continuous f := coerciveConvexReal_continuous hf
  have hbdd : BddBelow (range f) := coerciveConvexReal_bddBelow hf
  obtain ⟨x₀, hx₀⟩ := coerciveConvexReal_exists_isMin hf
  set a : ℝ := sInf (range f)
  have hfa : f x₀ = a := by
    apply le_antisymm
    · exact le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hx₀ (mem_univ y))
    · exact csInf_le hbdd ⟨x₀, rfl⟩
  set M : Set ℝ := {x : ℝ | f x = a}
  have hM_ne : M.Nonempty := ⟨x₀, hfa⟩
  have hM_eq_le : M = {x : ℝ | f x ≤ a} := by
    ext x
    constructor
    · intro hx; exact le_of_eq hx
    · intro hx; exact le_antisymm hx (csInf_le hbdd ⟨x, rfl⟩)
  have hM_closed : IsClosed M := isClosed_eq hcont continuous_const
  have hM_bdd : Bornology.IsBounded M := by
    rw [hM_eq_le]
    exact coerciveConvexReal_isBounded_sublevel hf a
  have hM_conv : Convex ℝ M := by
    rw [hM_eq_le]
    simpa only [mem_univ, true_and] using hconv.convex_le a
  have hM_bddBelow : BddBelow M := hM_bdd.bddBelow
  have hM_bddAbove : BddAbove M := hM_bdd.bddAbove
  refine ⟨sInf M, sSup M,
    le_trans (csInf_le hM_bddBelow hM_ne.some_mem) (le_csSup hM_bddAbove hM_ne.some_mem),
    hbdd, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hM_bddBelow hx, le_csSup hM_bddAbove hx⟩
  · intro hx
    have hinf_mem : sInf M ∈ M := hM_closed.csInf_mem hM_ne hM_bddBelow
    have hsup_mem : sSup M ∈ M := hM_closed.csSup_mem hM_ne hM_bddAbove
    exact hM_conv.ordConnected.out hinf_mem hsup_mem hx

/-- Lemma 1 (ii): if `{x | f x = sInf (range f)} = Icc μ ν`, then `f` is strictly decreasing on
`(-∞, μ]` and strictly increasing on `[ν, +∞)`. -/
theorem coerciveConvexReal_strictAntiOn_and_strictMonoOn {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {μ ν : ℝ} (hμν : μ ≤ ν)
    (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν) :
    StrictAntiOn f (Iic μ) ∧ StrictMonoOn f (Ici ν) := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hbdd : BddBelow (range f) := coerciveConvexReal_bddBelow hf
  set a : ℝ := sInf (range f)
  have ha_le : ∀ x : ℝ, a ≤ f x := fun x ↦ csInf_le hbdd ⟨x, rfl⟩
  have hf_eq_iff : ∀ x : ℝ, f x = a ↔ x ∈ Icc μ ν := fun x ↦ by
    change x ∈ {y : ℝ | f y = a} ↔ x ∈ Icc μ ν
    rw [hmin]
  have hfμ : f μ = a := (hf_eq_iff μ).mpr ⟨le_rfl, hμν⟩
  have hfν : f ν = a := (hf_eq_iff ν).mpr ⟨hμν, le_rfl⟩
  constructor
  · intro x hx y hy hxy
    change x ≤ μ at hx
    change y ≤ μ at hy
    have hax : a < f x := lt_of_le_of_ne (ha_le x) fun h ↦ by
      have hxIcc := (hf_eq_iff x).mp h.symm
      linarith [hxIcc.1]
    rcases eq_or_lt_of_le hy with rfl | hyμ
    · rw [hfμ]; exact hax
    · have hay : a < f y := lt_of_le_of_ne (ha_le y) fun h ↦ by
        have hyIcc := (hf_eq_iff y).mp h.symm
        linarith [hyIcc.1]
      set t : ℝ := (μ - y) / (μ - x)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1t : 0 ≤ 1 - t := by linarith
      have hcomb : t • x + (1 - t) • μ = y := by
        simp only [smul_eq_mul, t]
        have hne : μ - x ≠ 0 := by linarith
        field_simp [hne]
        ring
      have hineq : f y ≤ t * f x + (1 - t) * f μ := by
        rw [← hcomb]
        simpa only [smul_eq_mul] using
          hconv.2 (mem_univ x) (mem_univ μ) ht0.le h1t (by ring)
      rw [hfμ] at hineq
      by_contra hle
      push Not at hle
      have hlt : t * f x + (1 - t) * a < t * f y + (1 - t) * f y := by
        have h1 : t * f x ≤ t * f y := mul_le_mul_of_nonneg_left hle ht0.le
        have h2 : (1 - t) * a < (1 - t) * f y := mul_lt_mul_of_pos_left hay (by linarith)
        linarith
      linarith
  · intro x hx y hy hxy
    change ν ≤ x at hx
    change ν ≤ y at hy
    have hay : a < f y := lt_of_le_of_ne (ha_le y) fun h ↦ by
      have hyIcc := (hf_eq_iff y).mp h.symm
      linarith [hyIcc.2]
    rcases eq_or_lt_of_le hx with rfl | hνx
    · rw [hfν]; exact hay
    · have hax : a < f x := lt_of_le_of_ne (ha_le x) fun h ↦ by
        have hxIcc := (hf_eq_iff x).mp h.symm
        linarith [hxIcc.2]
      set t : ℝ := (x - ν) / (y - ν)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1t : 0 ≤ 1 - t := by linarith
      have hcomb : (1 - t) • ν + t • y = x := by
        simp only [smul_eq_mul, t]
        have hne : y - ν ≠ 0 := by linarith
        field_simp [hne]
        ring
      have hineq : f x ≤ (1 - t) * f ν + t * f y := by
        rw [← hcomb]
        simpa only [smul_eq_mul] using
          hconv.2 (mem_univ ν) (mem_univ y) h1t ht0.le (by ring)
      rw [hfν] at hineq
      by_contra hle
      push Not at hle
      have hlt : (1 - t) * a + t * f y < (1 - t) * f x + t * f x := by
        have h1 : (1 - t) * a < (1 - t) * f x := mul_lt_mul_of_pos_left hax (by linarith)
        have h2 : t * f y ≤ t * f x := mul_le_mul_of_nonneg_left hle ht0.le
        linarith
      linarith

/-- Non-strict antitonicity on `(-∞, ν]` following from Lemma 1 (ii). -/
theorem coerciveConvexReal_antitoneOn_Iic {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {μ ν : ℝ} (hμν : μ ≤ ν)
    (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν) :
    AntitoneOn f (Iic ν) := by
  have hanti := (coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin).1.antitoneOn
  have hbdd : BddBelow (range f) := coerciveConvexReal_bddBelow hf
  intro x hx y hy hxy
  by_cases hyμ : y ≤ μ
  · exact hanti (le_trans hxy hyμ) hyμ hxy
  · push Not at hyμ
    have hy_min : f y = sInf (range f) := by
      change y ∈ {z : ℝ | f z = sInf (range f)}
      rw [hmin]
      exact ⟨hyμ.le, hy⟩
    rw [hy_min]
    exact csInf_le hbdd ⟨x, rfl⟩

/-- Non-strict monotonicity on `[μ, +∞)` following from Lemma 1 (ii). -/
theorem coerciveConvexReal_monotoneOn_Ici {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {μ ν : ℝ} (hμν : μ ≤ ν)
    (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν) :
    MonotoneOn f (Ici μ) := by
  have hmono := (coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin).2.monotoneOn
  have hbdd : BddBelow (range f) := coerciveConvexReal_bddBelow hf
  intro x hx y hy hxy
  by_cases hνx : ν ≤ x
  · exact hmono hνx (le_trans hνx hxy) hxy
  · push Not at hνx
    have hx_min : f x = sInf (range f) := by
      change x ∈ {z : ℝ | f z = sInf (range f)}
      rw [hmin]
      exact ⟨hx, hνx.le⟩
    rw [hx_min]
    exact csInf_le hbdd ⟨y, rfl⟩

/-- Lemma 1 (iii): if `f c = f d` with `c < d`, then `μ < d` and `c < ν`. -/
theorem coerciveConvexReal_bounds_of_eq {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {μ ν : ℝ} (hμν : μ ≤ ν)
    (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν)
    {c d : ℝ} (heq : f c = f d) (hcd : c < d) :
    μ < d ∧ c < ν := by
  obtain ⟨hanti, hmono⟩ := coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin
  constructor
  · by_contra hd
    push Not at hd
    have hlt : f d < f c := hanti (le_trans hcd.le hd) hd hcd
    linarith
  · by_contra hc
    push Not at hc
    have hlt : f c < f d := hmono hc (le_trans hc hcd.le) hcd
    linarith

/-- Lemma 1 (iv): if `f c = f d` with `c < d`, then the right derivatives satisfy
`f'_r(d) ≥ 0` and `f'_r(c) ≤ 0`. -/
theorem coerciveConvexReal_rightDeriv_signs {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {c d : ℝ} (heq : f c = f d) (hcd : c < d) :
    0 ≤ derivWithin f (Ioi d) d ∧ derivWithin f (Ioi c) c ≤ 0 := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  obtain ⟨μ, ν, hμν, _, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨hμd, hcν⟩ := coerciveConvexReal_bounds_of_eq hf hμν hmin heq hcd
  have hanti : AntitoneOn f (Iic ν) := coerciveConvexReal_antitoneOn_Iic hf hμν hmin
  have hmono : MonotoneOn f (Ici μ) := coerciveConvexReal_monotoneOn_Ici hf hμν hmin
  have hd_int : d ∈ interior (univ : Set ℝ) := by simp
  have hc_int : c ∈ interior (univ : Set ℝ) := by simp
  constructor
  · rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hd_int]
    apply le_csInf
    · exact ⟨slope f d (d + 1), d + 1, ⟨mem_univ _, by linarith⟩, rfl⟩
    · rintro _ ⟨y, ⟨_, hdy⟩, rfl⟩
      rw [slope_def_field]
      have hfy : f d ≤ f y := hmono hμd.le (le_trans hμd.le hdy.le) hdy.le
      exact div_nonneg (sub_nonneg.mpr hfy) (sub_nonneg.mpr hdy.le)
  · set y : ℝ := (c + ν) / 2
    have hcy : c < y := by dsimp only [y]; linarith
    have hyν : y ≤ ν := by dsimp only [y]; linarith
    have hle : derivWithin f (Ioi c) c ≤ slope f c y :=
      hconv.rightDeriv_le_slope_of_mem_interior hc_int (mem_univ y) hcy
    have hslope : slope f c y ≤ 0 := by
      rw [slope_def_field]
      have hfy : f y ≤ f c := hanti hcν.le hyν hcy.le
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfy) (sub_nonneg.mpr hcy.le)
    exact le_trans hle hslope

/-- Lemma 1 (v): for two equal-length intervals `[a, a + t₀]` and `[b, b + t₀]` with `t₀ > 0`,
if `f a = f (a + t₀)`, then `f a ≤ f b` or `f (a + t₀) ≤ f (b + t₀)`. -/
theorem coerciveConvexReal_same_length_interval_ge {f : ℝ → ℝ}
    (hf : IsCoerciveConvexReal f) {a b t₀ : ℝ} (ht₀ : 0 < t₀) (heq : f a = f (a + t₀)) :
    f a ≤ f b ∨ f (a + t₀) ≤ f (b + t₀) := by
  obtain ⟨μ, ν, hμν, _, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨hμ, hν⟩ := coerciveConvexReal_bounds_of_eq hf hμν hmin heq (by linarith)
  have hanti : AntitoneOn f (Iic ν) := coerciveConvexReal_antitoneOn_Iic hf hμν hmin
  have hmono : MonotoneOn f (Ici μ) := coerciveConvexReal_monotoneOn_Ici hf hμν hmin
  rcases le_total b a with hba | hab
  · exact Or.inl (hanti (le_trans hba hν.le) hν.le hba)
  · exact Or.inr (hmono hμ.le (show μ ≤ b + t₀ by linarith) (by linarith))

/-- Bundled statement of Lemma 1 (`\label{b14}`) for a real-valued coercive convex function
`f : ℝ → ℝ`. -/
theorem lemma_b14 {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    ∃ μ ν : ℝ, μ ≤ ν ∧ BddBelow (range f) ∧
      {x : ℝ | f x = sInf (range f)} = Icc μ ν ∧
      StrictAntiOn f (Iic μ) ∧ StrictMonoOn f (Ici ν) ∧
      (∀ c d : ℝ, f c = f d → c < d → μ < d ∧ c < ν) ∧
      (∀ c d : ℝ, f c = f d → c < d →
        0 ≤ derivWithin f (Ioi d) d ∧ derivWithin f (Ioi c) c ≤ 0) ∧
      (∀ a b t₀ : ℝ, 0 < t₀ → f a = f (a + t₀) →
        f a ≤ f b ∨ f (a + t₀) ≤ f (b + t₀)) := by
  obtain ⟨μ, ν, hμν, hbdd, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨hanti, hmono⟩ := coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin
  exact ⟨μ, ν, hμν, hbdd, hmin, hanti, hmono,
    fun _ _ heq hcd ↦ coerciveConvexReal_bounds_of_eq hf hμν hmin heq hcd,
    fun _ _ heq hcd ↦ coerciveConvexReal_rightDeriv_signs hf heq hcd,
    fun _ _ _ ht₀ heq ↦ coerciveConvexReal_same_length_interval_ge hf ht₀ heq⟩

end Lemma1

section Claim1

/-- Claim 1 (`\label{d45}`, eq. `\label{b1}`): if `f : ℝ → ℝ` is coercive convex, `x > 0`, and
`f x' = f (x' - 2 * x)`, then there exists `λ ∈ [0, 1]` such that
`λ f'_r(x') + (1 - λ) f'_r(x' - 2x) = 0`. -/
theorem exists_weight_rightDeriv_eq_zero {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {x x' : ℝ} (hx : 0 < x) (hx' : f x' = f (x' - 2 * x)) :
    ∃ lam ∈ Icc (0 : ℝ) 1,
      lam * derivWithin f (Ioi x') x' +
        (1 - lam) * derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x) = 0 := by
  set r₁ : ℝ := derivWithin f (Ioi x') x'
  set r₂ : ℝ := derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x)
  obtain ⟨hr₁, hr₂⟩ := coerciveConvexReal_rightDeriv_signs hf hx'.symm (by linarith)
  have hdiff_nonneg : 0 ≤ r₁ - r₂ := sub_nonneg.mpr (le_trans hr₂ hr₁)
  rcases eq_or_lt_of_le hdiff_nonneg with hdiff_zero | hdiff_pos
  · have hr₁0 : r₁ = 0 := by linarith
    have hr₂0 : r₂ = 0 := by linarith
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [hr₁0, hr₂0]
  · refine ⟨-r₂ / (r₁ - r₂), ⟨div_nonneg (neg_nonneg.mpr hr₂) hdiff_pos.le,
      (div_le_one hdiff_pos).mpr (by linarith)⟩, ?_⟩
    have hne : r₁ - r₂ ≠ 0 := hdiff_pos.ne'
    field_simp [hne]
    ring

end Claim1

section Theorem1Case1

/-- Real-valued specialization of the 1D functional Steiner symmetrization `steinerSymm1D`. -/
def steinerSymm1DReal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (steinerSymm1D (fun t ↦ (f t : EReal)) x).toReal

theorem steinerSymm1DReal_def (f : ℝ → ℝ) (x : ℝ) :
    steinerSymm1DReal f x = (steinerSymm1D (fun t ↦ (f t : EReal)) x).toReal := by rfl

/-- First Step of Theorem 1 Case (1) (eq. `\label{c10}`): `S f(0) = inf f`. -/
theorem steinerSymm1D_real_zero {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    steinerSymm1D (fun t ↦ (f t : EReal)) 0 = ((sInf (range f) : ℝ) : EReal) := by
  rw [steinerSymm1D_zero]
  obtain ⟨x₀, hx₀⟩ := coerciveConvexReal_exists_isMin hf
  have hbdd : BddBelow (range f) := coerciveConvexReal_bddBelow hf
  have hfa : f x₀ = sInf (range f) :=
    le_antisymm (le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hx₀ (mem_univ y)))
      (csInf_le hbdd ⟨x₀, rfl⟩)
  apply le_antisymm
  · rw [← hfa]
    exact iInf_le (fun s : ℝ ↦ (f s : EReal)) x₀
  · refine le_iInf fun s ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨s, rfl⟩)

/-- For `x > 0` and any `x'` satisfying `f x' = f (x' - 2 * x)`, we have `S f(x) = f(x')`. -/
theorem steinerSymm1D_real_eq_of_eq {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {x x' : ℝ} (hx : 0 < x) (hx' : f x' = f (x' - 2 * x)) :
    steinerSymm1D (fun t ↦ (f t : EReal)) x = (f x' : EReal) := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  apply le_antisymm
  · rw [steinerSymm1D_def]
    refine iSup_le fun lam ↦ ?_
    refine le_trans (iInf_le _ (x' / 2)) ?_
    have hmul : 2 * (x' / 2) = x' := by ring
    rw [hmul, ← hx', ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)
  · obtain ⟨lam, hlam, hderiv0⟩ := exists_weight_rightDeriv_eq_zero hf hx hx'
    set Φ : ℝ → ℝ := fun t₁ ↦ lam * f (2 * t₁) + (1 - lam) * f (2 * t₁ - 2 * x)
    have hΦ_conv : ConvexOn ℝ univ Φ := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [Φ, smul_eq_mul]
      have h1 : f (2 * (a * u + b * v)) ≤ a * f (2 * u) + b * f (2 * v) := by
        have harg : 2 * (a * u + b * v) = a • (2 * u) + b • (2 * v) := by
          simp only [smul_eq_mul]; ring
        rw [harg]
        simpa only [smul_eq_mul] using hconv.2 (mem_univ (2 * u)) (mem_univ (2 * v)) ha hb hab
      have h2 : f (2 * (a * u + b * v) - 2 * x) ≤
          a * f (2 * u - 2 * x) + b * f (2 * v - 2 * x) := by
        have harg : 2 * (a * u + b * v) - 2 * x =
            a • (2 * u - 2 * x) + b • (2 * v - 2 * x) := by
          simp only [smul_eq_mul]
          calc 2 * (a * u + b * v) - 2 * x
              = 2 * (a * u + b * v) - (a + b) * (2 * x) := by rw [hab, one_mul]
            _ = a * (2 * u - 2 * x) + b * (2 * v - 2 * x) := by ring
        rw [harg]
        simpa only [smul_eq_mul] using
          hconv.2 (mem_univ (2 * u - 2 * x)) (mem_univ (2 * v - 2 * x)) ha hb hab
      have hm1 : lam * f (2 * (a * u + b * v)) ≤
          lam * (a * f (2 * u) + b * f (2 * v)) :=
        mul_le_mul_of_nonneg_left h1 hlam.1
      have hm2 : (1 - lam) * f (2 * (a * u + b * v) - 2 * x) ≤
          (1 - lam) * (a * f (2 * u - 2 * x) + b * f (2 * v - 2 * x)) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlam.2)
      linarith
    have hderiv_f1 : HasDerivWithinAt f (derivWithin f (Ioi x') x') (Ioi x') x' :=
      hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    have hderiv_f2 :
        HasDerivWithinAt f (derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x))
          (Ioi (x' - 2 * x)) (x' - 2 * x) :=
      hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    have hg1_deriv : HasDerivWithinAt (fun t₁ : ℝ ↦ 2 * t₁) 2 (Ioi (x' / 2)) (x' / 2) := by
      simpa using ((hasDerivWithinAt_id (x' / 2) (Ioi (x' / 2))).const_mul (2 : ℝ))
    have hg1_maps : MapsTo (fun t₁ : ℝ ↦ 2 * t₁) (Ioi (x' / 2)) (Ioi x') := by
      intro t₁ ht₁
      change x' < 2 * t₁
      change x' / 2 < t₁ at ht₁
      linarith
    have hg2_deriv :
        HasDerivWithinAt (fun t₁ : ℝ ↦ 2 * t₁ - 2 * x) 2 (Ioi (x' / 2)) (x' / 2) := by
      simpa using hg1_deriv.sub_const (2 * x)
    have hg2_maps :
        MapsTo (fun t₁ : ℝ ↦ 2 * t₁ - 2 * x) (Ioi (x' / 2)) (Ioi (x' - 2 * x)) := by
      intro t₁ ht₁
      change x' - 2 * x < 2 * t₁ - 2 * x
      change x' / 2 < t₁ at ht₁
      linarith
    have hcomp1 : HasDerivWithinAt (fun t₁ : ℝ ↦ f (2 * t₁))
        (derivWithin f (Ioi x') x' * 2) (Ioi (x' / 2)) (x' / 2) := by
      have h1' : HasDerivWithinAt f (derivWithin f (Ioi x') x') (Ioi x') (2 * (x' / 2)) := by
        simpa [show 2 * (x' / 2) = x' by ring] using hderiv_f1
      exact h1'.comp (x' / 2) hg1_deriv hg1_maps
    have hcomp2 : HasDerivWithinAt (fun t₁ : ℝ ↦ f (2 * t₁ - 2 * x))
        (derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x) * 2) (Ioi (x' / 2)) (x' / 2) := by
      have h2' : HasDerivWithinAt f (derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x))
          (Ioi (x' - 2 * x)) (2 * (x' / 2) - 2 * x) := by
        simpa [show 2 * (x' / 2) - 2 * x = x' - 2 * x by ring] using hderiv_f2
      exact h2'.comp (x' / 2) hg2_deriv hg2_maps
    have hΦ_deriv : HasDerivWithinAt Φ 0 (Ioi (x' / 2)) (x' / 2) := by
      have hsum := (hcomp1.const_mul lam).add (hcomp2.const_mul (1 - lam))
      have hval : lam * (derivWithin f (Ioi x') x' * 2) +
          (1 - lam) * (derivWithin f (Ioi (x' - 2 * x)) (x' - 2 * x) * 2) = 0 := by
        linarith
      rw [hval] at hsum
      exact hsum.congr (fun _ _ ↦ rfl) rfl
    have hΦ_rd : derivWithin Φ (Ioi (x' / 2)) (x' / 2) = 0 :=
      hΦ_deriv.derivWithin (uniqueDiffWithinAt_Ioi (x' / 2))
    have hΦ_min : IsMinOn Φ univ (x' / 2) :=
      hΦ_conv.isMinOn_of_rightDeriv_eq_zero (by simp) hΦ_rd
    have hΦ_val : Φ (x' / 2) = f x' := by
      simp only [Φ, show 2 * (x' / 2) = x' by ring, ← hx']
      ring
    rw [steinerSymm1D_def]
    refine le_trans ?_ (le_iSup _ (⟨lam, hlam⟩ : Icc (0 : ℝ) 1))
    refine le_iInf fun t₁ ↦ ?_
    have hle : f x' ≤ Φ t₁ := hΦ_val ▸ hΦ_min (mem_univ t₁)
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hle

/-- First Step of Theorem 1 Case (1) (eq. `\label{26}`): for every `x > 0`, there exists `x' ∈ ℝ`
such that `f x' = f (x' - 2 * x)` and `S f(x) = f(x')`. -/
theorem steinerSymm1D_real_eq_pair {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {x : ℝ} (hx : 0 < x) :
    ∃ x' : ℝ, f x' = f (x' - 2 * x) ∧
      steinerSymm1D (fun t ↦ (f t : EReal)) x = (f x' : EReal) := by
  obtain ⟨μ, ν, hμν, _, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨hanti, hmono⟩ := coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin
  have hcont : Continuous f := coerciveConvexReal_continuous hf
  set g : ℝ → ℝ := fun t ↦ f t - f (t - 2 * x)
  have hg_cont : Continuous g := hcont.sub (hcont.comp (continuous_id.sub continuous_const))
  have hgμ : g μ < 0 := by
    simp only [g, sub_neg]
    exact hanti (show μ - 2 * x ≤ μ by linarith) le_rfl (by linarith)
  have hgν : 0 < g (ν + 2 * x) := by
    simp only [g, sub_pos, add_sub_cancel_right]
    exact hmono le_rfl (show ν ≤ ν + 2 * x by linarith) (by linarith)
  have hμ_le : μ ≤ ν + 2 * x := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc (g μ) (g (ν + 2 * x)) := ⟨hgμ.le, hgν.le⟩
  obtain ⟨x', _, hx'0⟩ := intermediate_value_Icc hμ_le hg_cont.continuousOn h0_mem
  have hx'_eq : f x' = f (x' - 2 * x) := sub_eq_zero.mp hx'0
  exact ⟨x', hx'_eq, steinerSymm1D_real_eq_of_eq hf hx hx'_eq⟩

/-- Extension of `steinerSymm1D_real_eq_pair` to all `x ≥ 0`. -/
private lemma steinerSymm1D_real_eq_pair_nonneg {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ x' : ℝ, f x' = f (x' - 2 * x) ∧
      steinerSymm1D (fun t ↦ (f t : EReal)) x = (f x' : EReal) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · obtain ⟨μ, ν, hμν, _, hmin⟩ := coerciveConvexReal_inf_attained hf
    have hfμ : f μ = sInf (range f) := by
      change μ ∈ {y : ℝ | f y = sInf (range f)}
      rw [hmin]
      exact ⟨le_rfl, hμν⟩
    refine ⟨μ, by simp, ?_⟩
    rw [steinerSymm1D_real_zero hf, hfμ]
  · exact steinerSymm1D_real_eq_pair hf hx_pos

/-- For a real-valued coercive convex `f : ℝ → ℝ`, `steinerSymm1D f x` is finite (`≠ ⊤`). -/
theorem steinerSymm1D_real_ne_top {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) (x : ℝ) :
    steinerSymm1D (fun t ↦ (f t : EReal)) x ≠ ⊤ := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨x', _, hx'⟩ := steinerSymm1D_real_eq_pair_nonneg hf hx
    rw [hx']
    exact EReal.coe_ne_top _
  · rw [← steinerSymm1D_neg]
    obtain ⟨x', _, hx'⟩ := steinerSymm1D_real_eq_pair_nonneg hf (neg_nonneg.mpr hx)
    rw [hx']
    exact EReal.coe_ne_top _

/-- For a real-valued coercive convex `f : ℝ → ℝ`, `steinerSymm1D f x` is finite (`≠ ⊥`). -/
theorem steinerSymm1D_real_ne_bot {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) (x : ℝ) :
    steinerSymm1D (fun t ↦ (f t : EReal)) x ≠ ⊥ := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨x', _, hx'⟩ := steinerSymm1D_real_eq_pair_nonneg hf hx
    rw [hx']
    exact EReal.coe_ne_bot _
  · rw [← steinerSymm1D_neg]
    obtain ⟨x', _, hx'⟩ := steinerSymm1D_real_eq_pair_nonneg hf (neg_nonneg.mpr hx)
    rw [hx']
    exact EReal.coe_ne_bot _

/-- Coercion of `steinerSymm1DReal f x` recovers `steinerSymm1D (fun t ↦ (f t : EReal)) x`. -/
theorem steinerSymm1D_coe_eq {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) (x : ℝ) :
    steinerSymm1D (fun t ↦ (f t : EReal)) x = (steinerSymm1DReal f x : EReal) := by
  rw [steinerSymm1DReal_def]
  exact (EReal.coe_toReal (steinerSymm1D_real_ne_top hf x) (steinerSymm1D_real_ne_bot hf x)).symm

/-- Evenness of `steinerSymm1D` on real-valued functions. -/
theorem steinerSymm1D_real_even (f : ℝ → ℝ) :
    Function.Even (steinerSymm1D (fun t ↦ (f t : EReal))) :=
  fun x ↦ steinerSymm1D_neg (fun t ↦ (f t : EReal)) x

/-- Evenness of `steinerSymm1DReal`. -/
theorem steinerSymm1DReal_even (f : ℝ → ℝ) : Function.Even (steinerSymm1DReal f) := fun x ↦ by
  rw [steinerSymm1DReal_def, steinerSymm1DReal_def, steinerSymm1D_neg]

/-- Coercivity of `steinerSymm1D` for a real-valued coercive convex function (Theorem 1 Case (1),
Second Step). -/
theorem steinerSymm1D_real_coercive {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    ∀ t : ℝ, Bornology.IsBounded
      {x : ℝ | steinerSymm1D (fun s ↦ (f s : EReal)) x ≤ (t : EReal)} := by
  intro t
  have hbdd : Bornology.IsBounded {y : ℝ | f y ≤ t} :=
    coerciveConvexReal_isBounded_sublevel hf t
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max R 0)).subset ?_
  intro x hx
  simp only [mem_ofPred_eq] at hx
  have hx_abs : steinerSymm1D (fun s ↦ (f s : EReal)) |x| ≤ (t : EReal) := by
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, steinerSymm1D_neg]
      exact hx
  obtain ⟨x', hx'_eq, hx'_val⟩ := steinerSymm1D_real_eq_pair_nonneg hf (abs_nonneg x)
  rw [hx'_val, EReal.coe_le_coe_iff] at hx_abs
  have h1 : x' ∈ Metric.closedBall (0 : ℝ) R := hR hx_abs
  have h2 : x' - 2 * |x| ∈ Metric.closedBall (0 : ℝ) R :=
    hR (show f (x' - 2 * |x|) ≤ t by rwa [← hx'_eq])
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1 h2 ⊢
  set y' : ℝ := x' - 2 * |x|
  have htri : 2 * |x| ≤ |x'| + |y'| := by
    have hdiff : x' - y' = 2 * |x| := by simp only [y']; ring
    have hle_abs : 2 * |x| ≤ abs (x' - y') := by
      rw [hdiff]
      exact le_abs_self (2 * |x|)
    exact le_trans hle_abs (abs_sub x' y')
  have hleR : |x| ≤ R := by linarith
  exact le_trans hleR (le_max_left R 0)

/-- Monotonicity of `steinerSymm1D` on `[0, +∞)` (Theorem 1 Case (1), Second Step). -/
theorem steinerSymm1D_real_monotoneOn_nonneg {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    MonotoneOn (steinerSymm1D (fun t ↦ (f t : EReal))) (Ici 0) := by
  obtain ⟨μ, ν, hμν, hbdd, hmin⟩ := coerciveConvexReal_inf_attained hf
  have hanti : AntitoneOn f (Iic ν) := coerciveConvexReal_antitoneOn_Iic hf hμν hmin
  have hmono : MonotoneOn f (Ici μ) := coerciveConvexReal_monotoneOn_Ici hf hμν hmin
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
  · rw [steinerSymm1D_real_zero hf]
    obtain ⟨x₂', _, hx₂'⟩ := steinerSymm1D_real_eq_pair hf hlt
    rw [hx₂', EReal.coe_le_coe_iff]
    exact csInf_le hbdd ⟨x₂', rfl⟩
  · have hx₂_pos : 0 < x₂ := lt_trans hx₁_pos hlt
    obtain ⟨x₁', hx₁'_eq, hx₁'_val⟩ := steinerSymm1D_real_eq_pair hf hx₁_pos
    obtain ⟨x₂', hx₂'_eq, hx₂'_val⟩ := steinerSymm1D_real_eq_pair hf hx₂_pos
    rw [hx₁'_val, hx₂'_val, EReal.coe_le_coe_iff]
    obtain ⟨hμ1, hν1⟩ := coerciveConvexReal_bounds_of_eq hf hμν hmin hx₁'_eq.symm (by linarith)
    obtain ⟨hμ2, hν2⟩ := coerciveConvexReal_bounds_of_eq hf hμν hmin hx₂'_eq.symm (by linarith)
    by_contra hgt
    push Not at hgt
    have hx₂'_lt : x₂' < x₁' := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hgt (hmono hμ1.le hμ2.le hle)
    have hshift : x₂' - 2 * x₂ < x₁' - 2 * x₁ := by linarith
    have hle_shift : f (x₁' - 2 * x₁) ≤ f (x₂' - 2 * x₂) :=
      hanti hν2.le hν1.le hshift.le
    rw [← hx₁'_eq, ← hx₂'_eq] at hle_shift
    exact not_le_of_gt hgt hle_shift

/-- Monotonicity of `steinerSymm1DReal` on `[0, +∞)`. -/
private lemma steinerSymm1DReal_monotoneOn_nonneg {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    MonotoneOn (steinerSymm1DReal f) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hle := steinerSymm1D_real_monotoneOn_nonneg hf hx₁ hx₂ hx₁₂
  rw [steinerSymm1D_coe_eq hf x₁, steinerSymm1D_coe_eq hf x₂, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Convexity of `steinerSymm1DReal f` on `[0, +∞)` via Lemma 1 (v). -/
private lemma steinerSymm1DReal_convexOn_nonneg {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    ConvexOn ℝ (Ici 0) (steinerSymm1DReal f) := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hval : ∀ {x x' : ℝ}, steinerSymm1D (fun t ↦ (f t : EReal)) x = (f x' : EReal) →
      steinerSymm1DReal f x = f x' := fun h ↦ by
    rw [steinerSymm1DReal_def, h, EReal.toReal_coe]
  refine ⟨convex_Ici 0, fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hβ1 : β = 1 := by linarith
    subst hβ1
    simp
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hα1 : α = 1 := by linarith
    subst hα1
    simp
  by_cases heq : x₁ = x₂
  · subst heq
    have hcomb : α * x₁ + β * x₁ = x₁ := by
      calc α * x₁ + β * x₁ = (α + β) * x₁ := by ring
        _ = x₁ := by rw [hαβ, one_mul]
    rw [hcomb]
    have hval_eq : α * steinerSymm1DReal f x₁ + β * steinerSymm1DReal f x₁ =
        steinerSymm1DReal f x₁ := by
      calc α * steinerSymm1DReal f x₁ + β * steinerSymm1DReal f x₁
          = (α + β) * steinerSymm1DReal f x₁ := by ring
        _ = steinerSymm1DReal f x₁ := by rw [hαβ, one_mul]
    exact le_of_eq hval_eq.symm
  have hpos : 0 < α * x₁ + β * x₂ := by
    change 0 ≤ x₁ at hx₁
    change 0 ≤ x₂ at hx₂
    rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
    · have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂ heq
      nlinarith
    · nlinarith
  obtain ⟨x₁', hx₁'_eq, hx₁'_val⟩ := steinerSymm1D_real_eq_pair_nonneg hf hx₁
  obtain ⟨x₂', hx₂'_eq, hx₂'_val⟩ := steinerSymm1D_real_eq_pair_nonneg hf hx₂
  obtain ⟨x₀, hx₀_eq, hx₀_val⟩ := steinerSymm1D_real_eq_pair hf hpos
  have hg1 : steinerSymm1DReal f x₁ = f x₁' := hval hx₁'_val
  have hg2 : steinerSymm1DReal f x₂ = f x₂' := hval hx₂'_val
  have hg0 : steinerSymm1DReal f (α * x₁ + β * x₂) = f x₀ := hval hx₀_val
  rw [hg1, hg2, hg0]
  have hc1 : f (α * x₁' + β * x₂') ≤ α * f x₁' + β * f x₂' := by
    simpa only [smul_eq_mul] using hconv.2 (mem_univ x₁') (mem_univ x₂') hα hβ hαβ
  have hc2 : f (α * x₁' + β * x₂' - 2 * (α * x₁ + β * x₂)) ≤ α * f x₁' + β * f x₂' := by
    have harg : α * x₁' + β * x₂' - 2 * (α * x₁ + β * x₂) =
        α • (x₁' - 2 * x₁) + β • (x₂' - 2 * x₂) := by
      simp only [smul_eq_mul]; ring
    rw [harg, hx₁'_eq, hx₂'_eq]
    simpa only [smul_eq_mul] using
      hconv.2 (mem_univ (x₁' - 2 * x₁)) (mem_univ (x₂' - 2 * x₂)) hα hβ hαβ
  set t₀ : ℝ := 2 * (α * x₁ + β * x₂)
  have ht₀ : 0 < t₀ := by positivity
  have ha_eq : f (x₀ - t₀) = f (x₀ - t₀ + t₀) := by
    simpa only [sub_add_cancel] using hx₀_eq.symm
  have hcomp := coerciveConvexReal_same_length_interval_ge hf ht₀
    (b := α * x₁' + β * x₂' - t₀) ha_eq
  rcases hcomp with hleft | hright
  · rw [show x₀ - t₀ = x₀ - 2 * (α * x₁ + β * x₂) by rfl, ← hx₀_eq] at hleft
    exact le_trans hleft hc2
  · rw [sub_add_cancel, sub_add_cancel] at hright
    exact le_trans hright hc1

/-- Even functions that are monotone and convex on `[0, +∞)` are convex on all of `ℝ`. -/
private lemma convexOn_univ_of_even_monotoneOn_convexOn {g : ℝ → ℝ}
    (heven : Function.Even g) (hmono : MonotoneOn g (Ici 0)) (hconv : ConvexOn ℝ (Ici 0) g) :
    ConvexOn ℝ univ g := by
  have hg_abs : ∀ t : ℝ, g |t| = g t := fun t ↦ by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven t]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y|
        ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hnonneg : 0 ≤ a * |x| + b * |y| := by positivity
  calc g (a * x + b * y)
      = g |a * x + b * y| := (hg_abs _).symm
    _ ≤ g (a * |x| + b * |y|) := hmono (abs_nonneg _) hnonneg htri
    _ ≤ a * g |x| + b * g |y| := by
        simpa only [smul_eq_mul] using hconv.2 (abs_nonneg x) (abs_nonneg y) ha hb hab
    _ = a * g x + b * g y := by rw [hg_abs x, hg_abs y]

/-- `steinerSymm1DReal f` is a real-valued coercive convex function on `ℝ` (Theorem 1 Case (1),
Second Step). -/
theorem steinerSymm1DReal_isCoerciveConvexReal {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    IsCoerciveConvexReal (steinerSymm1DReal f) := by
  rw [isCoerciveConvexReal_def]
  refine ⟨convexOn_univ_of_even_monotoneOn_convexOn (steinerSymm1DReal_even f)
    (steinerSymm1DReal_monotoneOn_nonneg hf) (steinerSymm1DReal_convexOn_nonneg hf), fun t ↦ ?_⟩
  have heq : {x : ℝ | (steinerSymm1DReal f x : EReal) ≤ (t : EReal)} =
      {x : ℝ | steinerSymm1D (fun s ↦ (f s : EReal)) x ≤ (t : EReal)} := by
    ext x
    simp only [mem_ofPred_eq, ← steinerSymm1D_coe_eq hf x]
  simpa only [heq] using steinerSymm1D_real_coercive hf t

/-- Coercive convexity of `fun x ↦ (steinerSymm1D (fun t ↦ (f t : EReal)) x).toReal`
(Theorem 1 Case (1), Second Step). -/
theorem steinerSymm1D_real_toReal_isCoerciveConvexReal {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    IsCoerciveConvexReal (fun x ↦ (steinerSymm1D (fun t ↦ (f t : EReal)) x).toReal) := by
  have heq : (fun x ↦ (steinerSymm1D (fun t ↦ (f t : EReal)) x).toReal) =
      steinerSymm1DReal f := by
    ext x
    exact (steinerSymm1DReal_def f x).symm
  rw [heq]
  exact steinerSymm1DReal_isCoerciveConvexReal hf

/-- Coercive convexity of `steinerSymm1D (fun t ↦ (f t : EReal))` as an `EReal`-valued function
(Theorem 1 Case (1), Second Step). -/
theorem steinerSymm1D_real_isCoerciveConvex {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) :
    IsCoerciveConvex (steinerSymm1D (fun t ↦ (f t : EReal))) := by
  have heq : steinerSymm1D (fun t ↦ (f t : EReal)) =
      fun x ↦ (steinerSymm1DReal f x : EReal) := by
    ext x
    exact steinerSymm1D_coe_eq hf x
  rw [heq]
  exact (steinerSymm1DReal_isCoerciveConvexReal hf).toEReal

/-- Helper: minimizer interval of `steinerSymm1DReal f` is `[-δ, δ]` with `2 * δ = ν - μ`. -/
private lemma steinerSymm1DReal_min_interval {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {μ ν : ℝ} (hμν : μ ≤ ν) (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν) :
    ∃ δ : ℝ, 0 ≤ δ ∧ sInf (range (steinerSymm1DReal f)) = sInf (range f) ∧
      {x : ℝ | steinerSymm1DReal f x = sInf (range f)} = Icc (-δ) δ ∧
      ν - μ = 2 * δ := by
  set g : ℝ → ℝ := steinerSymm1DReal f
  set a : ℝ := sInf (range f)
  have hg_cc : IsCoerciveConvexReal g := steinerSymm1DReal_isCoerciveConvexReal hf
  have hg_even : Function.Even g := steinerSymm1DReal_even f
  have hg_mono : MonotoneOn g (Ici 0) := steinerSymm1DReal_monotoneOn_nonneg hf
  have hg0 : g 0 = a := by
    change steinerSymm1DReal f 0 = a
    rw [steinerSymm1DReal_def, steinerSymm1D_real_zero hf, EReal.toReal_coe]
  have hg_ge : ∀ x : ℝ, a ≤ g x := fun x ↦ by
    have h1 : g 0 ≤ g |x| := hg_mono le_rfl (abs_nonneg x) (abs_nonneg x)
    have h2 : g |x| = g x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hg_even x]
    rw [h2, hg0] at h1
    exact h1
  have hga : sInf (range g) = a := by
    apply le_antisymm
    · rw [← hg0]
      exact csInf_le (coerciveConvexReal_bddBelow hg_cc) ⟨0, rfl⟩
    · exact le_csInf (range_nonempty g) (by rintro _ ⟨x, rfl⟩; exact hg_ge x)
  obtain ⟨δ₁, δ₂, hδ₁₂, _, hmin_g⟩ := coerciveConvexReal_inf_attained hg_cc
  rw [hga] at hmin_g
  have h0_mem : (0 : ℝ) ∈ Icc δ₁ δ₂ := by
    rw [← hmin_g]
    exact hg0
  have hδ₂_nonneg : 0 ≤ δ₂ := h0_mem.2
  have hδ₁_eq : δ₁ = -δ₂ := by
    have hneg_mem : ∀ x, x ∈ Icc δ₁ δ₂ ↔ -x ∈ Icc δ₁ δ₂ := fun x ↦ by
      simp only [← hmin_g, mem_ofPred_eq, hg_even x]
    have h1 : -δ₂ ∈ Icc δ₁ δ₂ := (hneg_mem δ₂).mp ⟨hδ₁₂, le_rfl⟩
    have h2 : -δ₁ ∈ Icc δ₁ δ₂ := (hneg_mem δ₁).mp ⟨le_rfl, hδ₁₂⟩
    linarith [h1.1, h2.2]
  rw [hδ₁_eq] at hmin_g hδ₁₂
  have hstrict_g : StrictMonoOn g (Ici δ₂) :=
    (coerciveConvexReal_strictAntiOn_and_strictMonoOn hg_cc hδ₁₂ (hga.symm ▸ hmin_g)).2
  have hle_2δ : ν - μ ≤ 2 * δ₂ := by
    by_contra hgt
    push Not at hgt
    set x₀ : ℝ := (ν - μ) / 2
    have hδ₂_lt : δ₂ < x₀ := by dsimp only [x₀]; linarith
    have hg_δ₂ : g δ₂ = a := by
      change δ₂ ∈ {x : ℝ | g x = a}
      rw [hmin_g]
      exact ⟨by linarith, le_rfl⟩
    have hg_x₀_gt : a < g x₀ := by
      rw [← hg_δ₂]
      exact hstrict_g le_rfl hδ₂_lt.le hδ₂_lt
    have hfμ : f μ = a := by
      change μ ∈ {x : ℝ | f x = a}
      rw [hmin]
      exact ⟨le_rfl, hμν⟩
    have hfν : f ν = a := by
      change ν ∈ {x : ℝ | f x = a}
      rw [hmin]
      exact ⟨hμν, le_rfl⟩
    have hS_le : steinerSymm1D (fun t ↦ (f t : EReal)) x₀ ≤ (a : EReal) := by
      rw [steinerSymm1D_def]
      refine iSup_le fun lam ↦ ?_
      refine le_trans (iInf_le _ (ν / 2)) ?_
      have h1 : 2 * (ν / 2) = ν := by ring
      have h2 : ν - 2 * x₀ = μ := by simp only [x₀]; ring
      rw [h1, h2, hfν, hfμ, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)
    rw [steinerSymm1D_coe_eq hf x₀, EReal.coe_le_coe_iff] at hS_le
    exact not_lt_of_ge hS_le hg_x₀_gt
  have hge_2δ : 2 * δ₂ ≤ ν - μ := by
    rcases eq_or_lt_of_le hδ₂_nonneg with h0 | hδ₂_pos
    · linarith
    · obtain ⟨δ', hδ'_eq, hδ'_val⟩ := steinerSymm1D_real_eq_pair hf hδ₂_pos
      have hg_δ₂ : g δ₂ = a := by
        change δ₂ ∈ {x : ℝ | g x = a}
        rw [hmin_g]
        exact ⟨by linarith, le_rfl⟩
      have hf_δ' : f δ' = a := by
        have h : (g δ₂ : EReal) = (f δ' : EReal) := by
          rw [← steinerSymm1D_coe_eq hf δ₂, hδ'_val]
        rw [EReal.coe_eq_coe_iff] at h
        linarith
      have h1 : δ' ∈ Icc μ ν := by
        rw [← hmin]
        exact hf_δ'
      have h2 : δ' - 2 * δ₂ ∈ Icc μ ν := by
        rw [← hmin]
        exact hδ'_eq.symm.trans hf_δ'
      linarith [h1.2, h2.1]
  exact ⟨δ₂, hδ₂_nonneg, hga, hmin_g, le_antisymm hle_2δ hge_2δ⟩

/-- Helper: for `s > sInf (range f)`, find `x > δ ≥ 0` and `x'` with `x' - 2x < μ ≤ ν < x'` and
`steinerSymm1DReal f x = f x' = f (x' - 2x) = s`. -/
private lemma steinerSymm1DReal_level_endpoints {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    {μ ν δ s : ℝ} (hμν : μ ≤ ν) (hmin : {x : ℝ | f x = sInf (range f)} = Icc μ ν)
    (hδ_nonneg : 0 ≤ δ)
    (hmin_g : {x : ℝ | steinerSymm1DReal f x = sInf (range f)} = Icc (-δ) δ)
    (has : sInf (range f) < s) :
    ∃ x x' : ℝ, δ < x ∧ 0 < x ∧ x' - 2 * x < μ ∧ ν < x' ∧
      steinerSymm1DReal f x = s ∧ f x' = s ∧ f (x' - 2 * x) = s := by
  set g : ℝ → ℝ := steinerSymm1DReal f
  set a : ℝ := sInf (range f)
  have hg_cc : IsCoerciveConvexReal g := steinerSymm1DReal_isCoerciveConvexReal hf
  have hg_cont : Continuous g := coerciveConvexReal_continuous hg_cc
  have hgbdd : Bornology.IsBounded {y : ℝ | g y ≤ s} :=
    coerciveConvexReal_isBounded_sublevel hg_cc s
  obtain ⟨R, hR⟩ := hgbdd.subset_closedBall (0 : ℝ)
  set M : ℝ := max (max R δ) 0 + 1
  have hδM : δ ≤ M := by
    have : δ ≤ max (max R δ) 0 := le_trans (le_max_right R δ) (le_max_left _ 0)
    dsimp only [M]; linarith
  have hgM : s < g M := by
    by_contra hle
    push Not at hle
    have hmem : M ∈ Metric.closedBall (0 : ℝ) R := hR hle
    have hM0 : 0 ≤ M := by dsimp only [M]; linarith [le_max_right (max R δ) 0]
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hM0] at hmem
    have : R ≤ max (max R δ) 0 := le_trans (le_max_left R δ) (le_max_left _ 0)
    dsimp only [M] at hmem; linarith
  have hgδ : g δ = a := by
    change δ ∈ {y : ℝ | g y = a}
    rw [hmin_g]
    exact ⟨by linarith, le_rfl⟩
  obtain ⟨x, hxIcc, hgx⟩ :=
    intermediate_value_Icc hδM hg_cont.continuousOn ⟨hgδ ▸ has.le, hgM.le⟩
  have hδx : δ < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
    rw [← h, hgδ] at hgx
    linarith
  have hx_pos : 0 < x := lt_of_le_of_lt hδ_nonneg hδx
  obtain ⟨x', hx'_eq, hx'_val⟩ := steinerSymm1D_real_eq_pair hf hx_pos
  have hfx' : f x' = s := by
    have h : (g x : EReal) = (f x' : EReal) := by
      rw [← steinerSymm1D_coe_eq hf x, hx'_val]
    rw [EReal.coe_eq_coe_iff] at h
    linarith
  have hfx'_shift : f (x' - 2 * x) = s := hx'_eq.symm.trans hfx'
  obtain ⟨hμx', hx'ν⟩ := coerciveConvexReal_bounds_of_eq hf hμν hmin hx'_eq.symm (by linarith)
  have hνx' : ν < x' := by
    by_contra hle
    push Not at hle
    have : f x' = a := by
      change x' ∈ {y : ℝ | f y = a}
      rw [hmin]
      exact ⟨hμx'.le, hle⟩
    linarith
  have hx'μ : x' - 2 * x < μ := by
    by_contra hle
    push Not at hle
    have : f (x' - 2 * x) = a := by
      change x' - 2 * x ∈ {y : ℝ | f y = a}
      rw [hmin]
      exact ⟨hle, hx'ν.le⟩
    linarith
  exact ⟨x, x', hδx, hx_pos, hx'μ, hνx', hgx, hfx', hfx'_shift⟩

/-- Equimeasurability of closed sublevel sets (Theorem 1 Case (1), eq. `\label{a2}`):
`volume {x | S f(x) ≤ s} = volume {x | f(x) ≤ s}` for every `s : ℝ`. -/
theorem steinerSymm1D_real_volume_sublevel {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f) (s : ℝ) :
    volume {x : ℝ | steinerSymm1D (fun t ↦ (f t : EReal)) x ≤ (s : EReal)} =
      volume {x : ℝ | (f x : EReal) ≤ (s : EReal)} := by
  set g : ℝ → ℝ := steinerSymm1DReal f
  have hS_set : {x : ℝ | steinerSymm1D (fun t ↦ (f t : EReal)) x ≤ (s : EReal)} =
      {x : ℝ | g x ≤ s} := by
    ext x
    simp only [mem_ofPred_eq, steinerSymm1D_coe_eq hf x, EReal.coe_le_coe_iff, g]
  have hf_set : {x : ℝ | (f x : EReal) ≤ (s : EReal)} = {x : ℝ | f x ≤ s} := by
    ext x
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff]
  rw [hS_set, hf_set]
  set a : ℝ := sInf (range f)
  obtain ⟨μ, ν, hμν, hbdd, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨δ, hδ_nonneg, hga, hmin_g, hlen⟩ := steinerSymm1DReal_min_interval hf hμν hmin
  have hg_cc : IsCoerciveConvexReal g := steinerSymm1DReal_isCoerciveConvexReal hf
  have hg_even : Function.Even g := steinerSymm1DReal_even f
  have hg_mono : MonotoneOn g (Ici 0) := steinerSymm1DReal_monotoneOn_nonneg hf
  have hfa_le : ∀ y : ℝ, a ≤ f y := fun y ↦ csInf_le hbdd ⟨y, rfl⟩
  have hga_le : ∀ y : ℝ, a ≤ g y := fun y ↦ by
    change sInf (range f) ≤ g y
    rw [← hga]
    exact csInf_le (coerciveConvexReal_bddBelow hg_cc) ⟨y, rfl⟩
  rcases lt_trichotomy s a with hsa | rfl | has
  · have h1 : {x : ℝ | g x ≤ s} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      not_lt_of_ge (le_trans (hga_le x) hx) hsa
    have h2 : {x : ℝ | f x ≤ s} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      not_lt_of_ge (le_trans (hfa_le x) hx) hsa
    rw [h1, h2]
  · have h1 : {x : ℝ | g x ≤ a} = Icc (-δ) δ := by
      rw [← hmin_g]
      ext x
      exact ⟨fun hx ↦ le_antisymm hx (hga_le x), fun hx ↦ le_of_eq hx⟩
    have h2 : {x : ℝ | f x ≤ a} = Icc μ ν := by
      rw [← hmin]
      ext x
      exact ⟨fun hx ↦ le_antisymm hx (hfa_le x), fun hx ↦ le_of_eq hx⟩
    rw [h1, h2, Real.volume_Icc, Real.volume_Icc]
    congr 1
    linarith
  · obtain ⟨x, x', hδx, hx_pos, hx'μ, hνx', hgx, hfx', hfx'_shift⟩ :=
      steinerSymm1DReal_level_endpoints hf hμν hmin hδ_nonneg hmin_g has
    have hstrict_g : StrictMonoOn g (Ici δ) :=
      (coerciveConvexReal_strictAntiOn_and_strictMonoOn hg_cc (by linarith)
        (hga.symm ▸ hmin_g)).2
    have h1 : {y : ℝ | g y ≤ s} = Icc (-x) x := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc]
      have hgy_abs : g |y| = g y := by
        rcases le_total 0 y with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, hg_even y]
      constructor
      · intro hy
        rw [← abs_le]
        by_contra hgt
        push Not at hgt
        have : s < g |y| := hgx ▸ hstrict_g hδx.le (le_trans hδx.le hgt.le) hgt
        rw [hgy_abs] at this
        exact not_lt_of_ge hy this
      · intro hy
        rw [← hgy_abs, ← hgx]
        exact hg_mono (abs_nonneg y) hx_pos.le (abs_le.mpr hy)
    obtain ⟨hanti_f, hmono_f⟩ := coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin
    have hanti_ν : AntitoneOn f (Iic ν) := coerciveConvexReal_antitoneOn_Iic hf hμν hmin
    have hmono_μ : MonotoneOn f (Ici μ) := coerciveConvexReal_monotoneOn_Ici hf hμν hmin
    have h2 : {y : ℝ | f y ≤ s} = Icc (x' - 2 * x) x' := by
      ext y
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · intro hy
        constructor
        · by_contra hlt
          push Not at hlt
          have : s < f y := hfx'_shift ▸ hanti_f (le_trans hlt.le hx'μ.le) hx'μ.le hlt
          exact not_lt_of_ge hy this
        · by_contra hlt
          push Not at hlt
          have : s < f y := hfx' ▸ hmono_f hνx'.le (le_trans hνx'.le hlt.le) hlt
          exact not_lt_of_ge hy this
      · intro ⟨hy1, hy2⟩
        rcases le_total y ν with hyν | hνy
        · exact hfx'_shift ▸ hanti_ν (le_trans hx'μ.le hμν) hyν hy1
        · exact hfx' ▸ hmono_μ (le_trans hμν hνy) (le_trans hμν hνx'.le) hy2
    rw [h1, h2, Real.volume_Icc, Real.volume_Icc]
    congr 1
    ring

/-- Equimeasurability of strict sublevel sets:
`volume {x | S f(x) < s} = volume {x | f(x) < s}` for every `s : ℝ`. -/
theorem steinerSymm1D_real_volume_strictSublevel {f : ℝ → ℝ} (hf : IsCoerciveConvexReal f)
    (s : ℝ) :
    volume {x : ℝ | steinerSymm1D (fun t ↦ (f t : EReal)) x < (s : EReal)} =
      volume {x : ℝ | (f x : EReal) < (s : EReal)} := by
  set g : ℝ → ℝ := steinerSymm1DReal f
  have hS_set : {x : ℝ | steinerSymm1D (fun t ↦ (f t : EReal)) x < (s : EReal)} =
      {x : ℝ | g x < s} := by
    ext x
    simp only [mem_ofPred_eq, steinerSymm1D_coe_eq hf x, EReal.coe_lt_coe_iff, g]
  have hf_set : {x : ℝ | (f x : EReal) < (s : EReal)} = {x : ℝ | f x < s} := by
    ext x
    simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
  rw [hS_set, hf_set]
  set a : ℝ := sInf (range f)
  obtain ⟨μ, ν, hμν, hbdd, hmin⟩ := coerciveConvexReal_inf_attained hf
  obtain ⟨δ, hδ_nonneg, hga, hmin_g, _⟩ := steinerSymm1DReal_min_interval hf hμν hmin
  have hg_cc : IsCoerciveConvexReal g := steinerSymm1DReal_isCoerciveConvexReal hf
  have hg_even : Function.Even g := steinerSymm1DReal_even f
  have hg_mono : MonotoneOn g (Ici 0) := steinerSymm1DReal_monotoneOn_nonneg hf
  have hfa_le : ∀ y : ℝ, a ≤ f y := fun y ↦ csInf_le hbdd ⟨y, rfl⟩
  have hga_le : ∀ y : ℝ, a ≤ g y := fun y ↦ by
    change sInf (range f) ≤ g y
    rw [← hga]
    exact csInf_le (coerciveConvexReal_bddBelow hg_cc) ⟨y, rfl⟩
  rcases le_or_gt s a with hsa | has
  · have h1 : {x : ℝ | g x < s} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      not_lt_of_ge (le_trans hsa (hga_le x)) hx
    have h2 : {x : ℝ | f x < s} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      not_lt_of_ge (le_trans hsa (hfa_le x)) hx
    rw [h1, h2]
  · obtain ⟨x, x', hδx, hx_pos, hx'μ, hνx', hgx, hfx', hfx'_shift⟩ :=
      steinerSymm1DReal_level_endpoints hf hμν hmin hδ_nonneg hmin_g has
    have hstrict_g : StrictMonoOn g (Ici δ) :=
      (coerciveConvexReal_strictAntiOn_and_strictMonoOn hg_cc (by linarith)
        (hga.symm ▸ hmin_g)).2
    have h1 : {y : ℝ | g y < s} = Ioo (-x) x := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioo]
      have hgy_abs : g |y| = g y := by
        rcases le_total 0 y with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, hg_even y]
      constructor
      · intro hy
        rw [← abs_lt]
        by_contra hge
        push Not at hge
        have : s ≤ g |y| := hgx ▸ hg_mono hx_pos.le (le_trans hx_pos.le hge) hge
        rw [hgy_abs] at this
        exact not_lt_of_ge this hy
      · intro hy
        have habs : |y| < x := abs_lt.mpr hy
        rw [← hgy_abs]
        rcases le_or_gt |y| δ with hle | hgt
        · have : g |y| = a := by
            change |y| ∈ {z : ℝ | g z = a}
            rw [hmin_g]
            exact ⟨by linarith [abs_nonneg y], hle⟩
          rw [this]
          exact has
        · exact hgx ▸ hstrict_g hgt.le hδx.le habs
    obtain ⟨hanti_f, hmono_f⟩ := coerciveConvexReal_strictAntiOn_and_strictMonoOn hf hμν hmin
    have h2 : {y : ℝ | f y < s} = Ioo (x' - 2 * x) x' := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioo]
      constructor
      · intro hy
        constructor
        · by_contra hle
          push Not at hle
          have : s ≤ f y := hfx'_shift ▸ hanti_f.antitoneOn (le_trans hle hx'μ.le) hx'μ.le hle
          exact not_lt_of_ge this hy
        · by_contra hle
          push Not at hle
          have : s ≤ f y := hfx' ▸ hmono_f.monotoneOn hνx'.le (le_trans hνx'.le hle) hle
          exact not_lt_of_ge this hy
      · intro ⟨hy1, hy2⟩
        rcases lt_or_ge y μ with hyμ | hμy
        · exact hfx'_shift ▸ hanti_f hx'μ.le hyμ.le hy1
        · rcases le_or_gt y ν with hyν | hνy
          · have : f y = a := by
              change y ∈ {z : ℝ | f z = a}
              rw [hmin]
              exact ⟨hμy, hyν⟩
            rw [this]
            exact has
          · exact hfx' ▸ hmono_f hνy.le hνx'.le hy2
    rw [h1, h2, Real.volume_Ioo, Real.volume_Ioo]
    congr 1
    ring

end Theorem1Case1

end Papers.arxiv_1403_0319
