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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1403_0319.Defs
public import Papers.arxiv_1403_0319.OneDimReal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Full One-Dimensional Extended-Real Functional Steiner Symmetrization

Formalization of the full extended-real one-dimensional Steiner symmetrization theory from Youjiang
Lin, Gangsong Leng, and Lujun Guo, *A new approach to Steiner symmetrization of coercive convex
functions* (`arXiv:1403.0319v1`), using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».IsCoerciveConvex.exists_lower_bound`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.iInf_ne_bot`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.iInf_ne_top`: lower boundedness and finite infimum of
  one-dimensional extended-real coercive convex functions.
- `Papers.«arxiv-1403.0319».steinerSymm1D_eq_iInf_max`: exact minimax representation
  `S f(x) = inf_{s ∈ ℝ} max(f(s), f(s - 2 x))` via Hahn–Banach separation.
- `Papers.«arxiv-1403.0319».claim_d38`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_eq_shift_of_asymmetric_Ioo`: monotonicity of weighted
  combinations and boundary shift formula in the asymmetric open-domain case (for all `b : EReal`
  with `(c : EReal) < b`, including `b = ⊤`).
- `Papers.«arxiv-1403.0319».steinerSymm1D_lt_iff`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_ne_bot`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_convex_epigraph`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_coercive`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_isCoerciveConvex`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_even`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_monotoneOn_nonneg`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_le_of_abs_le`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_volume_strictSublevel`,
  `Papers.«arxiv-1403.0319».steinerSymm1D_volume_sublevel`,
  `Papers.«arxiv-1403.0319».theorem_b10`: full extended-real Theorem 1 (coercive convexity,
  evenness, monotonicity on `[0, ∞)`, and equimeasurability of sublevel sets).
- `Papers.«arxiv-1403.0319».steinerSymm1D_remark1_cases`: classification of values of `S f(x)` for
  `x ≠ 0` (Section 2 Remark, item 1).
- `Papers.«arxiv-1403.0319».effectiveDomain_steinerSymm1D`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.slice`,
  `Papers.«arxiv-1403.0319».effectiveDomain_steinerSymm`: effective domain formula `dom(S_u f) =
  S_{u^\perp}(dom f)` and convexity (Section 2 Remark, item 2, eq. (2.36)).
- `Papers.«arxiv-1403.0319».closure_epigraph_steinerSymm1D`: closure of epigraph under
  one-dimensional Steiner symmetrization (Section 2 Remark, item 3, 1D case).

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Theorem 1 (eq. (2.2)): `theorem_b10` and component theorems
  - Case (2), Step 1 (eq. (2.25)): `steinerSymm1D_eq_shift_of_asymmetric_Ioo`
  - Claim 2 (eqs. (2.29), (2.31)): `claim_d38`
  - Remark, item 1: `steinerSymm1D_remark1_cases`
  - Remark, item 2 (eq. (2.36)): `effectiveDomain_steinerSymm1D`, `effectiveDomain_steinerSymm`
  - Remark, item 3 (1D case, lines 744–748): `closure_epigraph_steinerSymm1D`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1403_0319

section LowerBoundAndMinimax

private lemma cc_ne_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hf : IsCoerciveConvex f) (x : E) : f x ≠ ⊥ :=
  ((isCoerciveConvex_def f).mp hf).1 x

private lemma cc_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hf : IsCoerciveConvex f) : Convex ℝ (epigraph f) :=
  ((isCoerciveConvex_def f).mp hf).2.2.1

private lemma cc_coercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hf : IsCoerciveConvex f) :
    ∀ t : ℝ, Bornology.IsBounded {x : E | f x ≤ (t : EReal)} :=
  ((isCoerciveConvex_def f).mp hf).2.2.2

private lemma ereal_coe_mul_ne_bot' {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hx_top
    · rw [EReal.coe_mul_top_of_pos hc_pos]; exact top_ne_bot
    · rw [← EReal.coe_toReal hx_top hx, ← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_coe_mul_le {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · exact (EReal.coe_mul_le_coe_mul_iff hc_pos _ _).mpr hxy

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ r : ℝ, (r : EReal) < a → (r : EReal) ≤ b) : a ≤ b := by
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact bot_le
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · by_contra hlt; push Not at hlt
    have hb_top : b ≠ ⊤ := ne_top_of_lt hlt
    rcases eq_or_ne b ⊥ with rfl | hb_bot
    · exact EReal.coe_ne_bot 0 (le_antisymm (h 0 (EReal.coe_lt_top 0)) bot_le)
    · set br : ℝ := b.toReal
      have hb_eq : (br : EReal) = b := EReal.coe_toReal hb_top hb_bot
      have hle := h (br + 1) (EReal.coe_lt_top _)
      rw [← hb_eq, EReal.coe_le_coe_iff] at hle; linarith
  · by_contra hlt; push Not at hlt
    set ar : ℝ := a.toReal
    have ha_eq : (ar : EReal) = a := EReal.coe_toReal ha_top ha_bot
    rcases eq_or_ne b ⊥ with rfl | hb_bot
    · have hle := h (ar - 1) (by rw [← ha_eq, EReal.coe_lt_coe_iff]; linarith)
      exact EReal.coe_ne_bot _ (le_antisymm hle bot_le)
    · have hb_top : b ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
      set br : ℝ := b.toReal
      have hb_eq : (br : EReal) = b := EReal.coe_toReal hb_top hb_bot
      have hab : br < ar := by rw [← ha_eq, ← hb_eq, EReal.coe_lt_coe_iff] at hlt; exact hlt
      have hma : (((br + ar) / 2 : ℝ) : EReal) < a := by
        rw [← ha_eq, EReal.coe_lt_coe_iff]; linarith
      have hle := h ((br + ar) / 2) hma
      rw [← hb_eq, EReal.coe_le_coe_iff] at hle; linarith

private lemma convexOn_middle_lt_of_lt {D : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ D g)
    {u v w : ℝ} (hu : u ∈ D) (hw : w ∈ D) (huv : u < v) (hvw : v < w) {m : ℝ}
    (hgu : g u < m) (hgw : g w < m) : g v < m := by
  set θ : ℝ := (w - v) / (w - u)
  have hden : 0 < w - u := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hcomb : θ • u + (1 - θ) • w = v := by
    simp only [smul_eq_mul, θ]; field_simp [hden.ne']; ring
  have hineq : g v ≤ θ * g u + (1 - θ) * g w := by
    rw [← hcomb]; simpa only [smul_eq_mul] using hg.2 hu hw hθ0.le (by linarith) (by ring)
  have h1 : θ * g u < θ * m := mul_lt_mul_of_pos_left hgu hθ0
  have h2 : (1 - θ) * g w < (1 - θ) * m := mul_lt_mul_of_pos_left hgw (by linarith)
  linarith

/-- Every one-dimensional extended-real coercive convex function is bounded below by a real
constant. -/
theorem IsCoerciveConvex.exists_lower_bound {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    ∃ B : ℝ, ∀ x : ℝ, (B : EReal) ≤ f x := by
  obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain_iff] at hx₀
  set M : ℝ := (f x₀).toReal
  obtain ⟨R, hR⟩ := (cc_coercive hf M).subset_closedBall (0 : ℝ)
  by_cases hsing : ∀ y ∈ effectiveDomain f, y = x₀
  · refine ⟨M, fun x ↦ ?_⟩
    by_cases hx : f x = ⊤
    · rw [hx]; exact le_top
    · rw [hsing x ((mem_effectiveDomain_iff).mpr hx), ← EReal.coe_toReal hx₀ (cc_ne_bot hf x₀)]
  · push Not at hsing
    obtain ⟨y₀, hy₀_dom, hy₀_ne⟩ := hsing
    set p : ℝ := min x₀ y₀
    set q : ℝ := max x₀ y₀
    have hpq : p < q := by
      dsimp only [p, q]
      rcases lt_or_gt_of_ne hy₀_ne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    have hp_dom : p ∈ effectiveDomain f := by
      dsimp only [p]; rcases le_total x₀ y₀ with h | h
      · rw [min_eq_left h]; exact (mem_effectiveDomain_iff).mpr hx₀
      · rw [min_eq_right h]; exact hy₀_dom
    have hq_dom : q ∈ effectiveDomain f := by
      dsimp only [q]; rcases le_total x₀ y₀ with h | h
      · rw [max_eq_right h]; exact hy₀_dom
      · rw [max_eq_left h]; exact (mem_effectiveDomain_iff).mpr hx₀
    have hIoo_sub : Ioo p q ⊆ effectiveDomain f := fun t ht ↦
      hf.convex_effectiveDomain.ordConnected.out hp_dom hq_dom ⟨ht.1.le, ht.2.le⟩
    set c : ℝ := (p + q) / 2
    have hc_int : c ∈ interior (effectiveDomain f) :=
      mem_interior.mpr ⟨Ioo p q, hIoo_sub, isOpen_Ioo,
        ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩⟩
    set g : ℝ → ℝ := fun t ↦ (f t).toReal
    have hg_conv : ConvexOn ℝ (effectiveDomain f) g := hf.convexOn_toReal
    set m : ℝ := derivWithin g (Ioi c) c
    have hsupp : ∀ y ∈ effectiveDomain f, g c + m * (y - c) ≤ g y := by
      intro y hy
      rcases lt_trichotomy y c with hyc | rfl | hcy
      · have h3 : slope g y c ≤ m :=
          le_trans (hg_conv.slope_le_leftDeriv_of_mem_interior hy hc_int hyc)
            (hg_conv.leftDeriv_le_rightDeriv_of_mem_interior hc_int)
        rw [slope_def_field] at h3
        have := (div_le_iff₀ (sub_pos.mpr hyc)).mp h3; linarith
      · simp
      · have h1 := hg_conv.rightDeriv_le_slope_of_mem_interior hc_int hy hcy
        rw [slope_def_field] at h1
        have := (le_div_iff₀ (sub_pos.mpr hcy)).mp h1; linarith
    set B : ℝ := min M (g c - |m| * (max R 0 + |c|))
    refine ⟨B, fun x ↦ ?_⟩
    by_cases hfx : f x ≤ (M : EReal)
    · have hx_top : f x ≠ ⊤ := fun h ↦ EReal.coe_ne_top M (top_le_iff.mp (h ▸ hfx))
      have hx_ball : |x| ≤ R := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR hfx
      have hxc : |x - c| ≤ max R 0 + |c| :=
        le_trans (abs_sub x c) (add_le_add (le_trans hx_ball (le_max_left R 0)) le_rfl)
      have hneg : -(|m| * (max R 0 + |c|)) ≤ m * (x - c) :=
        neg_le_of_abs_le (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxc (abs_nonneg m))
      have hBle : B ≤ g x :=
        le_trans (min_le_right _ _)
          (le_trans (by linarith) (hsupp x ((mem_effectiveDomain_iff).mpr hx_top)))
      rw [← EReal.coe_toReal hx_top (cc_ne_bot hf x)]
      exact EReal.coe_le_coe_iff.mpr hBle
    · push Not at hfx
      exact le_trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _)) hfx.le

/-- The infimum of a one-dimensional extended-real coercive convex function is not `⊥`. -/
theorem IsCoerciveConvex.iInf_ne_bot {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    (⨅ x : ℝ, f x) ≠ ⊥ := by
  obtain ⟨B, hB⟩ := hf.exists_lower_bound
  have hle : (B : EReal) ≤ ⨅ x : ℝ, f x := le_iInf hB
  intro hbot; rw [hbot] at hle
  exact EReal.coe_ne_bot B (le_antisymm hle bot_le)

/-- The infimum of a one-dimensional extended-real coercive convex function is not `⊤`. -/
theorem IsCoerciveConvex.iInf_ne_top {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    (⨅ x : ℝ, f x) ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain_iff] at hx₀
  intro htop
  exact hx₀ (top_le_iff.mp (htop ▸ iInf_le f x₀))

/-- Exact minimax identity for one-dimensional functional Steiner symmetrization:
`S f(x) = inf_{s ∈ ℝ} max(f(s), f(s - 2 x))` for any convex extended-real function bounded below.
-/
theorem steinerSymm1D_eq_iInf_max {f : ℝ → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hconv : Convex ℝ (epigraph f))
    (hbdd : ∃ B : ℝ, ∀ x, (B : EReal) ≤ f x) (x : ℝ) :
    steinerSymm1D f x = ⨅ s : ℝ, max (f s) (f (s - 2 * x)) := by
  apply le_antisymm
  · rw [steinerSymm1D_eq_iSup_iInf_shift]
    refine iSup_le fun lam ↦ le_iInf fun s ↦ le_trans (iInf_le _ s) ?_
    rcases eq_or_ne (max (f s) (f (s - 2 * x))) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · have hs_top : f s ≠ ⊤ := fun h ↦ htop (top_le_iff.mp (h ▸ le_max_left _ _))
      have hsx_top : f (s - 2 * x) ≠ ⊤ := fun h ↦ htop (top_le_iff.mp (h ▸ le_max_right _ _))
      set y₁ : ℝ := (f s).toReal
      set y₂ : ℝ := (f (s - 2 * x)).toReal
      have hy₁ : (y₁ : EReal) = f s := EReal.coe_toReal hs_top (hbot s)
      have hy₂ : (y₂ : EReal) = f (s - 2 * x) := EReal.coe_toReal hsx_top (hbot (s - 2 * x))
      rw [← hy₁, ← hy₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left y₁ y₂) lam.2.1
      have h2 := mul_le_mul_of_nonneg_left (le_max_right y₁ y₂) (sub_nonneg.mpr lam.2.2)
      refine le_trans (EReal.coe_le_coe_iff.mpr (by linarith :
        lam.1 * y₁ + (1 - lam.1) * y₂ ≤ max y₁ y₂)) ?_
      rcases le_total y₁ y₂ with h12 | h21
      · rw [max_eq_right h12]; exact le_max_right _ _
      · rw [max_eq_left h21]; exact le_max_left _ _
  · apply ereal_le_of_forall_coe_lt
    intro r hr
    obtain ⟨r', hrr', hr'lt⟩ :
        ∃ r' : ℝ, r < r' ∧ (r' : EReal) < ⨅ s : ℝ, max (f s) (f (s - 2 * x)) := by
      set M : EReal := ⨅ s : ℝ, max (f s) (f (s - 2 * x))
      rcases eq_or_ne M ⊤ with htop | htop
      · exact ⟨r + 1, by linarith, htop ▸ EReal.coe_lt_top (r + 1)⟩
      · have hM_bot : M ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ hr)
        set mr : ℝ := M.toReal
        have hM_eq : (mr : EReal) = M := EReal.coe_toReal htop hM_bot
        have hrm : r < mr := by rw [← hM_eq, EReal.coe_lt_coe_iff] at hr; exact hr
        exact ⟨(r + mr) / 2, by linarith, by rw [← hM_eq, EReal.coe_lt_coe_iff]; linarith⟩
    set C : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | ∃ s : ℝ, f s ≤ (p.1 : EReal) ∧ f (s - 2 * x) ≤ (p.2 : EReal)}
    rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
    · rw [steinerSymm1D_eq_iSup_iInf_shift]
      refine le_trans ?_ (le_iSup _ (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
      refine le_iInf fun s ↦ ?_
      have hor : f s = ⊤ ∨ f (s - 2 * x) = ⊤ := by
        by_contra hboth; push Not at hboth
        have hmem : ((f s).toReal, (f (s - 2 * x)).toReal) ∈ C :=
          ⟨s, (EReal.coe_toReal hboth.1 (hbot s)).ge,
            (EReal.coe_toReal hboth.2 (hbot (s - 2 * x))).ge⟩
        rw [hC_empty] at hmem; exact hmem
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rcases hor with htop | htop
      · simp only [h12, htop, EReal.coe_mul_top_of_pos hpos]
        rw [EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot' hpos.le (hbot _))]; exact le_top
      · simp only [h12, htop, EReal.coe_mul_top_of_pos hpos]
        rw [EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot' hpos.le (hbot _))]; exact le_top
    · have hC_conv : Convex ℝ C := by
        have hj := (convex_epigraph_iff_jensen hbot).mp hconv
        rintro ⟨p₁, p₂⟩ ⟨s₁, hs₁, hs₁'⟩ ⟨q₁, q₂⟩ ⟨s₂, hs₂, hs₂'⟩ a b ha hb hab
        refine ⟨a * s₁ + b * s₂, ?_, ?_⟩
        · calc f (a * s₁ + b * s₂)
              ≤ (a : EReal) * f s₁ + (b : EReal) * f s₂ := by
                simpa only [smul_eq_mul] using hj s₁ s₂ a b ha hb hab
            _ ≤ (a : EReal) * (p₁ : EReal) + (b : EReal) * (q₁ : EReal) :=
                add_le_add (ereal_coe_mul_le ha hs₁) (ereal_coe_mul_le hb hs₂)
            _ = ((a * p₁ + b * q₁ : ℝ) : EReal) := by simp only [EReal.coe_add, EReal.coe_mul]
        · have harg : a * s₁ + b * s₂ - 2 * x = a * (s₁ - 2 * x) + b * (s₂ - 2 * x) := by
            calc a * s₁ + b * s₂ - 2 * x = a * s₁ + b * s₂ - (a + b) * (2 * x) := by
                  rw [hab, one_mul]
              _ = a * (s₁ - 2 * x) + b * (s₂ - 2 * x) := by ring
          rw [harg]
          calc f (a * (s₁ - 2 * x) + b * (s₂ - 2 * x))
              ≤ (a : EReal) * f (s₁ - 2 * x) + (b : EReal) * f (s₂ - 2 * x) := by
                simpa only [smul_eq_mul] using hj (s₁ - 2 * x) (s₂ - 2 * x) a b ha hb hab
            _ ≤ (a : EReal) * (p₂ : EReal) + (b : EReal) * (q₂ : EReal) :=
                add_le_add (ereal_coe_mul_le ha hs₁') (ereal_coe_mul_le hb hs₂')
            _ = ((a * p₂ + b * q₂ : ℝ) : EReal) := by simp only [EReal.coe_add, EReal.coe_mul]
      set Q : Set (ℝ × ℝ) := Iio r' ×ˢ Iio r'
      have hdisj : Disjoint Q C := by
        rw [Set.disjoint_left]
        rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩ ⟨s, hs₁, hs₂⟩
        have hmax : max (f s) (f (s - 2 * x)) < (r' : EReal) :=
          max_lt (lt_of_le_of_lt hs₁ (EReal.coe_lt_coe_iff.mpr hp₁))
            (lt_of_le_of_lt hs₂ (EReal.coe_lt_coe_iff.mpr hp₂))
        exact not_lt_of_ge (le_trans hr'lt.le (iInf_le _ s)) hmax
      obtain ⟨L, c, hLQ, hLC⟩ :=
        geometric_hahn_banach_open ((convex_Iio r').prod (convex_Iio r'))
          (isOpen_Iio.prod isOpen_Iio) hC_conv hdisj
      set a : ℝ := L (1, 0)
      set b : ℝ := L (0, 1)
      have hL_eval : ∀ u v : ℝ, L (u, v) = a * u + b * v := fun u v ↦ by
        have hd : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hnonneg : ∀ u v : ℝ, (∀ R : ℝ, 0 < R → (-u) * R + v < c) → 0 ≤ u := fun u v h ↦ by
        by_contra hneg; push Not at hneg
        have hu : 0 < -u := by linarith
        set R : ℝ := max 1 ((c - v) / (-u) + 1)
        have hlt := h R (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        have hR : (c - v) / (-u) + 1 ≤ R := le_max_right _ _
        have hmul := (mul_le_mul_iff_right₀ hu).mpr hR
        rw [mul_add, mul_div_cancel₀ _ hu.ne'] at hmul; linarith
      have ha_nonneg : 0 ≤ a := hnonneg a (a * r' + b * (r' - 1)) fun R hR ↦ by
        have := hLQ (r' - R, r' - 1) ⟨show r' - R < r' by linarith, show r' - 1 < r' by linarith⟩
        rw [hL_eval] at this; linarith
      have hb_nonneg : 0 ≤ b := hnonneg b (a * (r' - 1) + b * r') fun R hR ↦ by
        have := hLQ (r' - 1, r' - R) ⟨show r' - 1 < r' by linarith, show r' - R < r' by linarith⟩
        rw [hL_eval] at this; linarith
      have hab_pos : 0 < a + b := by
        obtain ⟨p, hpC⟩ := hC_ne
        have hlt : L (r' - 1, r' - 1) < L p :=
          lt_of_lt_of_le (hLQ _ ⟨show r' - 1 < r' by linarith, show r' - 1 < r' by linarith⟩)
            (hLC p hpC)
        rw [hL_eval, hL_eval] at hlt
        by_contra hle; push Not at hle
        have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [ha0, hb0] at hlt; linarith
      have hcr' : (a + b) * r' ≤ c := by
        by_contra hlt; push Not at hlt
        set ε : ℝ := ((a + b) * r' - c) / (2 * (a + b))
        have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
        have hQlt := hLQ (r' - ε, r' - ε)
          ⟨show r' - ε < r' by linarith, show r' - ε < r' by linarith⟩
        rw [hL_eval] at hQlt
        have hεmul : (a + b) * ε = ((a + b) * r' - c) / 2 := by
          dsimp only [ε]; field_simp [hab_pos.ne']
        linarith
      set α : ℝ := a / (a + b)
      set β : ℝ := b / (a + b)
      have hα0 : 0 ≤ α := div_nonneg ha_nonneg hab_pos.le
      have hβ0 : 0 ≤ β := div_nonneg hb_nonneg hab_pos.le
      have hαβ : α + β = 1 := by dsimp only [α, β]; rw [← add_div, div_self hab_pos.ne']
      have hsep : ∀ p ∈ C, r' ≤ α * p.1 + β * p.2 := fun p hpC ↦ by
        have hle := hLC p hpC; rw [hL_eval] at hle
        have h2 : r' ≤ (a * p.1 + b * p.2) / (a + b) :=
          (le_div_iff₀ hab_pos).mpr (by linarith [le_trans hcr' hle])
        have h3 : (a * p.1 + b * p.2) / (a + b) = α * p.1 + β * p.2 := by dsimp only [α, β]; ring
        rwa [h3] at h2
      obtain ⟨B, hB⟩ := hbdd
      obtain ⟨θ, hθ0, hθ1, hθr⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r ≤ (1 - θ) * r' + θ * B := by
        by_cases hBr' : r' ≤ B
        · exact ⟨1 / 2, by norm_num, by norm_num, by linarith⟩
        · push Not at hBr'
          set θ : ℝ := min (1 / 2) ((r' - r) / (r' - B))
          have hmul : θ * (r' - B) ≤ r' - r := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
          exact ⟨θ, lt_min (by norm_num) (div_pos (by linarith) (by linarith)),
            lt_of_le_of_lt (min_le_left _ _) (by norm_num), by linarith⟩
      set lam : ℝ := (1 - θ) * α + θ * (1 / 2)
      have hlam_pos : 0 < lam := by
        have : 0 ≤ (1 - θ) * α := mul_nonneg (by linarith) hα0
        dsimp only [lam]; linarith
      have h1lam_eq : 1 - lam = (1 - θ) * β + θ * (1 / 2) := by
        have : 1 = (1 - θ) * (α + β) + θ := by rw [hαβ]; ring
        dsimp only [lam]; linarith
      have h1lam_pos : 0 < 1 - lam := by
        rw [h1lam_eq]; have : 0 ≤ (1 - θ) * β := mul_nonneg (by linarith) hβ0; linarith
      rw [steinerSymm1D_eq_iSup_iInf_shift]
      refine le_trans ?_ (le_iSup _ (⟨lam, hlam_pos.le, by linarith⟩ : Icc (0 : ℝ) 1))
      refine le_iInf fun s ↦ ?_
      rcases eq_or_ne (f s) ⊤ with hs_top | hs_top
      · rw [hs_top, EReal.coe_mul_top_of_pos hlam_pos,
          EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot' h1lam_pos.le (hbot _))]; exact le_top
      rcases eq_or_ne (f (s - 2 * x)) ⊤ with hsx_top | hsx_top
      · rw [hsx_top, EReal.coe_mul_top_of_pos h1lam_pos,
          EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot' hlam_pos.le (hbot _))]; exact le_top
      set y₁ : ℝ := (f s).toReal
      set y₂ : ℝ := (f (s - 2 * x)).toReal
      have hy₁ : (y₁ : EReal) = f s := EReal.coe_toReal hs_top (hbot s)
      have hy₂ : (y₂ : EReal) = f (s - 2 * x) := EReal.coe_toReal hsx_top (hbot (s - 2 * x))
      have hsep_y : r' ≤ α * y₁ + β * y₂ := hsep (y₁, y₂) ⟨s, hy₁.ge, hy₂.ge⟩
      have hBy₁ : B ≤ y₁ := EReal.coe_le_coe_iff.mp (hy₁.symm ▸ hB s)
      have hBy₂ : B ≤ y₂ := EReal.coe_le_coe_iff.mp (hy₂.symm ▸ hB (s - 2 * x))
      rw [← hy₁, ← hy₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcomb : lam * y₁ + (1 - lam) * y₂ =
          (1 - θ) * (α * y₁ + β * y₂) + θ * ((y₁ + y₂) / 2) := by
        rw [h1lam_eq]; dsimp only [lam]; ring
      rw [hcomb]
      have h1 := mul_le_mul_of_nonneg_left hsep_y (show 0 ≤ 1 - θ by linarith)
      have h2 := mul_le_mul_of_nonneg_left (show B ≤ (y₁ + y₂) / 2 by linarith) hθ0.le
      linarith

end LowerBoundAndMinimax

section AsymmetricOpenDomain

private lemma asymmetric_Ioo_ge_min {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {α β a c μ ν : ℝ} {b : EReal} (hdom : effectiveDomain f = Ioo α β)
    (hac : a < c) (hcb : (c : EReal) < b)
    (hlimα : Tendsto f (𝓝[>] α) (𝓝 b))
    (hlimβ : Tendsto f (𝓝[<] β) (𝓝 (c : EReal)))
    (hμν : μ ≤ ν)
    (hmin : {t : ℝ | f t = (a : EReal)} = Icc μ ν) :
    ∀ t ∈ Ioo α β, a ≤ (f t).toReal := by
  set g : ℝ → ℝ := fun t ↦ (f t).toReal
  have hg_cont : ContinuousOn g (Ioo α β) := (hdom ▸ hf.convexOn_toReal).continuousOn isOpen_Ioo
  have hfg : ∀ t ∈ Ioo α β, (g t : EReal) = f t := fun t ht ↦
    EReal.coe_toReal ((mem_effectiveDomain_iff).mp (hdom ▸ ht)) (cc_ne_bot hf t)
  intro t ht
  by_contra hlt; push Not at hlt
  rcases lt_trichotomy t μ with htμ | rfl | hμt
  · obtain ⟨t₁, ht₁a, ht₁Ioo⟩ :=
      ((hlimα.eventually (Ioi_mem_nhds (lt_trans (EReal.coe_lt_coe_iff.mpr hac) hcb))).and
        (Ioo_mem_nhdsGT ht.1)).exists
    have hsub : Icc t₁ t ⊆ Ioo α β := fun u hu ↦
      ⟨lt_of_lt_of_le ht₁Ioo.1 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
    have ht₁g : a < g t₁ := by
      rw [← EReal.coe_lt_coe_iff, hfg t₁ (hsub (left_mem_Icc.mpr ht₁Ioo.2.le))]
      exact ht₁a
    obtain ⟨t₂, ht₂Icc, ht₂a⟩ :=
      intermediate_value_Icc' ht₁Ioo.2.le (hg_cont.mono hsub) ⟨hlt.le, ht₁g.le⟩
    have ht₂_min : t₂ ∈ Icc μ ν := by
      rw [← hmin]; exact (hfg t₂ (hsub ht₂Icc)).symm.trans (by rw [ht₂a])
    linarith [ht₂_min.1, ht₂Icc.2]
  · have ht_min : f t = (a : EReal) := by
      change t ∈ {s : ℝ | f s = (a : EReal)}; rw [hmin]; exact ⟨le_rfl, hμν⟩
    have : g t = a := by dsimp only [g]; rw [ht_min, EReal.toReal_coe]
    linarith
  · rcases le_or_gt t ν with htν | hνt
    · have ht_min : f t = (a : EReal) := by
        change t ∈ {s : ℝ | f s = (a : EReal)}; rw [hmin]; exact ⟨hμt.le, htν⟩
      have : g t = a := by dsimp only [g]; rw [ht_min, EReal.toReal_coe]
      linarith
    · obtain ⟨t₁, ht₁a, ht₁Ioo⟩ :=
        ((hlimβ.eventually (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr hac))).and
          (Ioo_mem_nhdsLT ht.2)).exists
      have hsub : Icc t t₁ ⊆ Ioo α β := fun u hu ↦
        ⟨lt_of_lt_of_le ht.1 hu.1, lt_of_le_of_lt hu.2 ht₁Ioo.2⟩
      have ht₁g : a < g t₁ := by
        rw [← EReal.coe_lt_coe_iff, hfg t₁ (hsub (right_mem_Icc.mpr ht₁Ioo.1.le))]
        exact ht₁a
      obtain ⟨t₂, ht₂Icc, ht₂a⟩ :=
        intermediate_value_Icc ht₁Ioo.1.le (hg_cont.mono hsub) ⟨hlt.le, ht₁g.le⟩
      have ht₂_min : t₂ ∈ Icc μ ν := by
        rw [← hmin]; exact (hfg t₂ (hsub ht₂Icc)).symm.trans (by rw [ht₂a])
      linarith [ht₂_min.2, ht₂Icc.1]

private lemma asymmetric_Ioo_antitoneOn {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {α β a c μ ν : ℝ} {b : EReal} (hdom : effectiveDomain f = Ioo α β)
    (hac : a < c) (hcb : (c : EReal) < b)
    (hlimα : Tendsto f (𝓝[>] α) (𝓝 b))
    (hlimβ : Tendsto f (𝓝[<] β) (𝓝 (c : EReal)))
    (hαμ : α < μ) (hμν : μ ≤ ν) (hνβ : ν < β)
    (hmin : {t : ℝ | f t = (a : EReal)} = Icc μ ν) :
    AntitoneOn (fun t ↦ (f t).toReal) (Ioc α μ) := by
  set g : ℝ → ℝ := fun t ↦ (f t).toReal
  have hg_conv : ConvexOn ℝ (Ioo α β) g := hdom ▸ hf.convexOn_toReal
  have hge := asymmetric_Ioo_ge_min hf hdom hac hcb hlimα hlimβ hμν hmin
  have hgμ : g μ = a := by
    have h : f μ = (a : EReal) := by
      change μ ∈ {s : ℝ | f s = (a : EReal)}; rw [hmin]; exact ⟨le_rfl, hμν⟩
    dsimp only [g]; rw [h, EReal.toReal_coe]
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact le_rfl
  rcases eq_or_lt_of_le hv.2 with rfl | hvμ
  · rw [hgμ]; exact hge u ⟨hu.1, lt_of_le_of_lt hu.2 (lt_of_le_of_lt hμν hνβ)⟩
  · set θ : ℝ := (μ - v) / (μ - u)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : θ • u + (1 - θ) • μ = v := by
      simp only [smul_eq_mul, θ]; field_simp [show μ - u ≠ 0 by linarith]; ring
    have hu_Ioo : u ∈ Ioo α β := ⟨hu.1, lt_of_le_of_lt hu.2 (lt_of_le_of_lt hμν hνβ)⟩
    have hμ_Ioo : μ ∈ Ioo α β := ⟨hαμ, lt_of_le_of_lt hμν hνβ⟩
    have hineq : g v ≤ θ * g u + (1 - θ) * g μ := by
      rw [← hcomb]
      simpa only [smul_eq_mul] using hg_conv.2 hu_Ioo hμ_Ioo hθ0.le (by linarith) (by ring)
    rw [hgμ] at hineq
    have := mul_le_mul_of_nonneg_left (hge u hu_Ioo) (show 0 ≤ 1 - θ by linarith)
    linarith

/-- In the asymmetric open-domain case (allowing left boundary limit `b = ⊤` in `EReal`), for any
fixed `β' ∈ (ν, β) ∩ (α + 2 x, β)` and `x ∈ [(β - γ)/2, (β - α)/2)`, there exists `δ ∈ (0, 1]`
such that `x₁ ↦ λ f(x₁) + (1 - λ) f(x₁ - 2 x)` is antitone on `(α + 2 x, β']` for every
`λ ∈ (0, δ)`. -/
theorem claim_d38 {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {α β a c μ ν γ x β' : ℝ} {b : EReal}
    (hdom : effectiveDomain f = Ioo α β)
    (hac : a < c) (hcb : (c : EReal) < b)
    (hlimα : Tendsto f (𝓝[>] α) (𝓝 b))
    (hlimβ : Tendsto f (𝓝[<] β) (𝓝 (c : EReal)))
    (hαμ : α < μ) (hμν : μ ≤ ν) (hνβ : ν < β)
    (hmin : {t : ℝ | f t = (a : EReal)} = Icc μ ν)
    (hγ : γ ∈ Ioo α μ)
    (hx : x ∈ Ico ((β - γ) / 2) ((β - α) / 2))
    (hβ' : β' ∈ Ioo ν β ∩ Ioo (α + 2 * x) β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ lam ∈ Ioo (0 : ℝ) δ,
        AntitoneOn (fun x₁ ↦ lam * (f x₁).toReal + (1 - lam) * (f (x₁ - 2 * x)).toReal)
          (Ioc (α + 2 * x) β') := by
  set g : ℝ → ℝ := fun t ↦ (f t).toReal
  have hg_conv : ConvexOn ℝ (Ioo α β) g := hdom ▸ hf.convexOn_toReal
  have hge := asymmetric_Ioo_ge_min hf hdom hac hcb hlimα hlimβ hμν hmin
  have hfg : ∀ t ∈ Ioo α β, (g t : EReal) = f t := fun t ht ↦
    EReal.coe_toReal ((mem_effectiveDomain_iff).mp (hdom ▸ ht)) (cc_ne_bot hf t)
  have hgμ : g μ = a := by
    have h : f μ = (a : EReal) := by
      change μ ∈ {s : ℝ | f s = (a : EReal)}; rw [hmin]; exact ⟨le_rfl, hμν⟩
    dsimp only [g]; rw [h, EReal.toReal_coe]
  have hgν : g ν = a := by
    have h : f ν = (a : EReal) := by
      change ν ∈ {s : ℝ | f s = (a : EReal)}; rw [hmin]; exact ⟨hμν, le_rfl⟩
    dsimp only [g]; rw [h, EReal.toReal_coe]
  have hβ'_Ioo : β' ∈ Ioo α β := ⟨lt_trans hαμ (lt_of_le_of_lt hμν hβ'.1.1), hβ'.1.2⟩
  have hβ'_int : β' ∈ interior (Ioo α β) := by rw [isOpen_Ioo.interior_eq]; exact hβ'_Ioo
  have hβ'x_Ioo : β' - 2 * x ∈ Ioo α β :=
    ⟨by linarith [hβ'.2.1], lt_trans (by linarith [hβ'.1.2, hx.1, hγ.2]) (lt_of_le_of_lt hμν hνβ)⟩
  have hβ'x_int : β' - 2 * x ∈ interior (Ioo α β) := by rw [isOpen_Ioo.interior_eq]; exact hβ'x_Ioo
  have hgβ'_gt : a < g β' := lt_of_le_of_ne (hge β' hβ'_Ioo) fun h ↦ by
    have hmem : β' ∈ Icc μ ν := by rw [← hmin]; exact (hfg β' hβ'_Ioo).symm.trans (by rw [← h])
    linarith [hmem.2, hβ'.1.1]
  have hgβ'x_gt : a < g (β' - 2 * x) := lt_of_le_of_ne (hge (β' - 2 * x) hβ'x_Ioo) fun h ↦ by
    have hmem : β' - 2 * x ∈ Icc μ ν := by
      rw [← hmin]; exact (hfg (β' - 2 * x) hβ'x_Ioo).symm.trans (by rw [← h])
    linarith [hmem.1, hβ'.1.2, hx.1, hγ.2]
  set r₁ : ℝ := derivWithin g (Ioi β') β'
  set r₂ : ℝ := derivWithin g (Ioi (β' - 2 * x)) (β' - 2 * x)
  have hr₁_pos : 0 < r₁ := by
    have hν_Ioo : ν ∈ Ioo α β := ⟨lt_of_lt_of_le hαμ hμν, hνβ⟩
    have hsl : 0 < slope g ν β' := by
      rw [slope_def_field, hgν]; exact div_pos (sub_pos.mpr hgβ'_gt) (sub_pos.mpr hβ'.1.1)
    exact lt_of_lt_of_le hsl (le_trans
      (hg_conv.slope_le_leftDeriv_of_mem_interior hν_Ioo hβ'_int hβ'.1.1)
      (hg_conv.leftDeriv_le_rightDeriv_of_mem_interior hβ'_int))
  have hr₂_neg : r₂ < 0 := by
    have hμ_Ioo : μ ∈ Ioo α β := ⟨hαμ, lt_of_le_of_lt hμν hνβ⟩
    have hltμ : β' - 2 * x < μ := by linarith [hβ'.1.2, hx.1, hγ.2]
    have hsl : slope g (β' - 2 * x) μ < 0 := by
      rw [slope_def_field, hgμ]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hgβ'x_gt) (sub_pos.mpr hltμ)
    exact lt_of_le_of_lt (hg_conv.rightDeriv_le_slope_of_mem_interior hβ'x_int hμ_Ioo hltμ) hsl
  set δ : ℝ := -r₂ / (r₁ - r₂)
  have hdiff_pos : 0 < r₁ - r₂ := by linarith
  have hδ_le : δ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
  refine ⟨δ, div_pos (by linarith) hdiff_pos, hδ_le, fun lam hlam ↦ ?_⟩
  set G : ℝ → ℝ := fun x₁ ↦ lam * g x₁ + (1 - lam) * g (x₁ - 2 * x)
  set S : Set ℝ := Ioo (α + 2 * x) β
  have hG_conv : ConvexOn ℝ S G := by
    refine ⟨convex_Ioo _ _, fun u hu v hv p q hp hq hpq ↦ ?_⟩
    have hx_pos : 0 < x := by
      have : γ < β := lt_trans hγ.2 (lt_of_le_of_lt hμν hνβ); linarith [hx.1]
    have hu1 : u ∈ Ioo α β := ⟨by linarith [hu.1], hu.2⟩
    have hv1 : v ∈ Ioo α β := ⟨by linarith [hv.1], hv.2⟩
    have hu2 : u - 2 * x ∈ Ioo α β := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv2 : v - 2 * x ∈ Ioo α β := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := hg_conv.2 hu1 hv1 hp hq hpq
    have h2 := hg_conv.2 hu2 hv2 hp hq hpq
    have harg : p * u + q * v - 2 * x = p * (u - 2 * x) + q * (v - 2 * x) := by
      calc p * u + q * v - 2 * x = p * u + q * v - (p + q) * (2 * x) := by rw [hpq, one_mul]
        _ = p * (u - 2 * x) + q * (v - 2 * x) := by ring
    simp only [G, smul_eq_mul] at h1 h2 ⊢; rw [harg]
    have hm1 := mul_le_mul_of_nonneg_left h1 hlam.1.le
    have hm2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - lam by linarith [hlam.2, hδ_le])
    linarith
  have hd1 := hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hβ'_int
  have hd2_base := hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hβ'x_int
  have hshift_deriv : HasDerivWithinAt (fun t : ℝ ↦ t - 2 * x) 1 (Ioi β') β' := by
    simpa using (hasDerivWithinAt_id β' (Ioi β')).sub_const (2 * x)
  have hshift_maps : MapsTo (fun t : ℝ ↦ t - 2 * x) (Ioi β') (Ioi (β' - 2 * x)) := fun t ht ↦ by
    change β' - 2 * x < t - 2 * x; change β' < t at ht; linarith
  have hd2 : HasDerivWithinAt (fun t : ℝ ↦ g (t - 2 * x)) r₂ (Ioi β') β' := by
    have hcomp := hd2_base.comp β' hshift_deriv hshift_maps
    rw [mul_one] at hcomp; exact hcomp.congr (fun _ _ ↦ rfl) rfl
  have hG_rd : derivWithin G (Ioi β') β' = lam * r₁ + (1 - lam) * r₂ :=
    ((hd1.const_mul lam).add (hd2.const_mul (1 - lam))).derivWithin (uniqueDiffWithinAt_Ioi β')
  have hG_rd_neg : derivWithin G (Ioi β') β' < 0 := by
    rw [hG_rd]
    have hlt := mul_lt_mul_of_pos_right hlam.2 hdiff_pos
    have hδmul : δ * (r₁ - r₂) = -r₂ := div_mul_cancel₀ (-r₂) hdiff_pos.ne'
    linarith
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact le_rfl
  have hv_int : v ∈ interior S := by
    rw [isOpen_Ioo.interior_eq]; exact ⟨hv.1, lt_of_le_of_lt hv.2 hβ'.2.2⟩
  have hβ'_intS : β' ∈ interior S := by rw [isOpen_Ioo.interior_eq]; exact hβ'.2
  have hsl : slope G u v < 0 := lt_of_le_of_lt
    (le_trans (hG_conv.slope_le_leftDeriv_of_mem_interior ⟨hu.1, lt_of_le_of_lt hu.2 hβ'.2.2⟩
        hv_int huv_lt)
      (le_trans (hG_conv.leftDeriv_le_rightDeriv_of_mem_interior hv_int)
        (hG_conv.monotoneOn_rightDeriv hv_int hβ'_intS hv.2))) hG_rd_neg
  rw [slope_def_field] at hsl
  have hneg : G v - G u < 0 :=
    ((div_neg_iff.mp hsl).resolve_left (fun h ↦ by linarith [h.2, sub_pos.mpr huv_lt])).1
  linarith

/-- Boundary shift formula in the asymmetric open-domain case (allowing left boundary limit
`b = ⊤` in `EReal`): for `|x| ∈ [(β - γ)/2, (β - α)/2)`, we have `S f(x) = f(β - 2 |x|)`. -/
theorem steinerSymm1D_eq_shift_of_asymmetric_Ioo {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {α β a c μ ν γ x : ℝ} {b : EReal}
    (hdom : effectiveDomain f = Ioo α β)
    (hac : a < c) (hcb : (c : EReal) < b)
    (hlimα : Tendsto f (𝓝[>] α) (𝓝 b))
    (hlimβ : Tendsto f (𝓝[<] β) (𝓝 (c : EReal)))
    (hαμ : α < μ) (hμν : μ ≤ ν) (hνβ : ν < β)
    (hmin : {t : ℝ | f t = (a : EReal)} = Icc μ ν)
    (hγ : γ ∈ Ioo α μ) (hγ_val : f γ = (c : EReal))
    (hx : |x| ∈ Ico ((β - γ) / 2) ((β - α) / 2)) :
    steinerSymm1D f x = f (β - 2 * |x|) := by
  have hS_abs : steinerSymm1D f x = steinerSymm1D f |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, steinerSymm1D_neg]
  rw [hS_abs, steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) hf.exists_lower_bound |x|]
  set g : ℝ → ℝ := fun t ↦ (f t).toReal
  have hg_cont : ContinuousOn g (Ioo α β) := (hdom ▸ hf.convexOn_toReal).continuousOn isOpen_Ioo
  have hanti := asymmetric_Ioo_antitoneOn hf hdom hac hcb hlimα hlimβ hαμ hμν hνβ hmin
  have hfg : ∀ t ∈ Ioo α β, (g t : EReal) = f t := fun t ht ↦
    EReal.coe_toReal ((mem_effectiveDomain_iff).mp (hdom ▸ ht)) (cc_ne_bot hf t)
  have hp_Ioo : β - 2 * |x| ∈ Ioo α β :=
    ⟨by linarith [hx.2],
      lt_of_le_of_lt (by linarith [hx.1]) (lt_trans hγ.2 (lt_of_le_of_lt hμν hνβ))⟩
  have hp_Ioc : β - 2 * |x| ∈ Ioc α μ := ⟨hp_Ioo.1, le_trans (by linarith [hx.1]) hγ.2.le⟩
  have hgc : g γ = c := by dsimp only [g]; rw [hγ_val, EReal.toReal_coe]
  have hc_le : c ≤ g (β - 2 * |x|) := hgc ▸ hanti hp_Ioc ⟨hγ.1, hγ.2.le⟩ (by linarith [hx.1])
  apply le_antisymm
  · rw [← hfg (β - 2 * |x|) hp_Ioo]
    apply ereal_le_of_forall_coe_lt
    intro r hr; by_contra hgt; push Not at hgt
    have hrg : g (β - 2 * |x|) < r := EReal.coe_lt_coe_iff.mp hgt
    have htend1 : Tendsto (fun t ↦ g (t - 2 * |x|)) (𝓝[<] β) (𝓝 (g (β - 2 * |x|))) :=
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hp_Ioo)).tendsto.comp
        (((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    have hmem3 : ∀ᶠ t in 𝓝[<] β, t ∈ Ioo (α + 2 * |x|) β :=
      Ioo_mem_nhdsLT (a := α + 2 * |x|) (by linarith [hx.2])
    obtain ⟨s, hs1, hs2, hs3⟩ :=
      ((htend1.eventually (Iio_mem_nhds hrg)).and
        ((hlimβ.eventually
          (Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt hc_le hrg)))).and hmem3)).exists
    have hsx_Ioo : s - 2 * |x| ∈ Ioo α β :=
      ⟨by linarith [hs3.1], by linarith [hs3.2, abs_nonneg x]⟩
    have hmax_lt : max (f s) (f (s - 2 * |x|)) < (r : EReal) := by
      rw [← hfg (s - 2 * |x|) hsx_Ioo]
      exact max_lt hs2 (EReal.coe_lt_coe_iff.mpr hs1)
    exact not_lt_of_ge (le_trans hr.le (iInf_le _ s)) hmax_lt
  · refine le_iInf fun s ↦ ?_
    by_cases hs : s ∈ Ioo α β ∧ s - 2 * |x| ∈ Ioo α β
    · have hgle :=
        hanti ⟨hs.2.1, le_trans (by linarith [hs.1.2]) hp_Ioc.2⟩ hp_Ioc (by linarith [hs.1.2])
      exact le_trans (by rw [← hfg _ hp_Ioo, ← hfg _ hs.2]; exact EReal.coe_le_coe_iff.mpr hgle)
        (le_max_right _ _)
    · push Not at hs
      by_cases hs1 : s ∈ Ioo α β
      · have hs2_top : f (s - 2 * |x|) = ⊤ := by
          by_contra hne; exact hs hs1 (hdom ▸ (mem_effectiveDomain_iff).mpr hne)
        rw [hs2_top, max_top_right]; exact le_top
      · have hs1_top : f s = ⊤ := by
          by_contra hne; exact hs1 (hdom ▸ (mem_effectiveDomain_iff).mpr hne)
        rw [hs1_top, max_top_left]; exact le_top

end AsymmetricOpenDomain

section FullTheorem1

/-- Strict sublevel characterization of `steinerSymm1D` via the minimax identity. -/
theorem steinerSymm1D_lt_iff {f : ℝ → EReal} (hf : IsCoerciveConvex f) (x s : ℝ) :
    steinerSymm1D f x < (s : EReal) ↔
      ∃ t : ℝ, f t < (s : EReal) ∧ f (t - 2 * x) < (s : EReal) := by
  rw [steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) hf.exists_lower_bound x, iInf_lt_iff]
  simp_rw [max_lt_iff]

/-- One-dimensional Steiner symmetrization of a coercive convex function never takes `⊥`. -/
theorem steinerSymm1D_ne_bot {f : ℝ → EReal} (hf : IsCoerciveConvex f) (x : ℝ) :
    steinerSymm1D f x ≠ ⊥ := by
  obtain ⟨B, hB⟩ := hf.exists_lower_bound
  rw [steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) ⟨B, hB⟩ x]
  have hle : (B : EReal) ≤ ⨅ s : ℝ, max (f s) (f (s - 2 * x)) :=
    le_iInf fun s ↦ le_trans (hB s) (le_max_left _ _)
  intro hbot; rw [hbot] at hle
  exact EReal.coe_ne_bot B (le_antisymm hle bot_le)

/-- Evenness of one-dimensional Steiner symmetrization. -/
theorem steinerSymm1D_even (f : ℝ → EReal) : Function.Even (steinerSymm1D f) :=
  steinerSymm1D_neg f

/-- Epigraph convexity of `steinerSymm1D f` for any coercive convex `f : ℝ → EReal`. -/
theorem steinerSymm1D_convex_epigraph {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    Convex ℝ (epigraph (steinerSymm1D f)) := by
  rw [convex_epigraph_iff_jensen (steinerSymm1D_ne_bot hf)]
  intro x y a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_ne (steinerSymm1D f x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot' hb (steinerSymm1D_ne_bot hf y))]; exact le_top
  rcases eq_or_ne (steinerSymm1D f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.coe_mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot' ha (steinerSymm1D_ne_bot hf x))]; exact le_top
  set u : ℝ := (steinerSymm1D f x).toReal
  set v : ℝ := (steinerSymm1D f y).toReal
  have hu : (u : EReal) = steinerSymm1D f x := EReal.coe_toReal hx_top (steinerSymm1D_ne_bot hf x)
  have hv : (v : EReal) = steinerSymm1D f y := EReal.coe_toReal hy_top (steinerSymm1D_ne_bot hf y)
  rw [← hu, ← hv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  apply ereal_le_of_forall_coe_lt
  intro r hr; by_contra hgt; push Not at hgt
  have hlt : a * u + b * v < r := EReal.coe_lt_coe_iff.mp hgt
  set ε : ℝ := r - (a * u + b * v)
  have hx_lt : steinerSymm1D f x < ((u + ε : ℝ) : EReal) := by
    rw [← hu, EReal.coe_lt_coe_iff]; linarith
  have hy_lt : steinerSymm1D f y < ((v + ε : ℝ) : EReal) := by
    rw [← hv, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨t₁, ht₁, ht₁'⟩ := (steinerSymm1D_lt_iff hf x (u + ε)).mp hx_lt
  obtain ⟨t₂, ht₂, ht₂'⟩ := (steinerSymm1D_lt_iff hf y (v + ε)).mp hy_lt
  have hft_lt : ∀ {z₁ z₂ : ℝ}, f z₁ < ((u + ε : ℝ) : EReal) → f z₂ < ((v + ε : ℝ) : EReal) →
      f (a * z₁ + b * z₂) < (r : EReal) := by
    intro z₁ z₂ hz₁ hz₂
    set r₁ : ℝ := (f z₁).toReal
    set r₂ : ℝ := (f z₂).toReal
    have hr₁ : (r₁ : EReal) = f z₁ := EReal.coe_toReal (ne_top_of_lt hz₁) (cc_ne_bot hf z₁)
    have hr₂ : (r₂ : EReal) = f z₂ := EReal.coe_toReal (ne_top_of_lt hz₂) (cc_ne_bot hf z₂)
    have hz₁r : r₁ < u + ε := by rw [← hr₁, EReal.coe_lt_coe_iff] at hz₁; exact hz₁
    have hz₂r : r₂ < v + ε := by rw [← hr₂, EReal.coe_lt_coe_iff] at hz₂; exact hz₂
    have h1 := hf.jensen (x := z₁) (y := z₂) ha hb hab
    simp only [smul_eq_mul] at h1
    rw [← hr₁, ← hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h1
    have hcomb : a * r₁ + b * r₂ < r := by
      have hm1 := mul_lt_mul_of_pos_left hz₁r ha_pos
      have hm2 := mul_lt_mul_of_pos_left hz₂r hb_pos
      have hsum : a * (u + ε) + b * (v + ε) = r := by
        calc a * (u + ε) + b * (v + ε) = a * u + b * v + (a + b) * ε := by ring
          _ = r := by rw [hab]; dsimp only [ε]; ring
      linarith
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hcomb)
  have harg : a * t₁ + b * t₂ - 2 * (a • x + b • y) = a * (t₁ - 2 * x) + b * (t₂ - 2 * y) := by
    simp only [smul_eq_mul]; ring
  exact not_lt_of_ge hr.le ((steinerSymm1D_lt_iff hf (a • x + b • y) r).mpr
    ⟨a * t₁ + b * t₂, hft_lt ht₁ ht₂, harg ▸ hft_lt ht₁' ht₂'⟩)

/-- Norm-coercivity of `steinerSymm1D f` for any coercive convex `f : ℝ → EReal`. -/
theorem steinerSymm1D_coercive {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    ∀ t : ℝ, Bornology.IsBounded {x : ℝ | steinerSymm1D f x ≤ (t : EReal)} := by
  intro t
  obtain ⟨R, hR⟩ := (cc_coercive hf (t + 1)).subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max R 0)).subset fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx
  obtain ⟨s, hs1, hs2⟩ := (steinerSymm1D_lt_iff hf x (t + 1)).mp
    (lt_of_le_of_lt hx (EReal.coe_lt_coe_iff.mpr (by linarith)))
  have h1 : |s| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR hs1.le
  have h2 : |s - 2 * x| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR hs2.le
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have htri : 2 * |x| ≤ |s| + |s - 2 * x| := by
    calc 2 * |x| = |2 * x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = |s - (s - 2 * x)| := by congr 1; ring
      _ ≤ |s| + |s - 2 * x| := abs_sub s (s - 2 * x)
  exact le_trans (by linarith) (le_max_left R 0)

/-- Coercive convexity of `steinerSymm1D f` for any coercive convex `f : ℝ → EReal`. -/
theorem steinerSymm1D_isCoerciveConvex {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    IsCoerciveConvex (steinerSymm1D f) := by
  rw [isCoerciveConvex_def]
  exact ⟨steinerSymm1D_ne_bot hf, ⟨0, by rw [steinerSymm1D_zero]; exact hf.iInf_ne_top⟩,
    steinerSymm1D_convex_epigraph hf, steinerSymm1D_coercive hf⟩

/-- Monotonicity of `steinerSymm1D f` on `[0, ∞)` for any coercive convex `f : ℝ → EReal`. -/
theorem steinerSymm1D_monotoneOn_nonneg {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    MonotoneOn (steinerSymm1D f) (Ici 0) := by
  have hS := steinerSymm1D_isCoerciveConvex hf
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
  · exact le_rfl
  have hx₂_pos : 0 < x₂ := lt_of_le_of_lt hx₁ hlt
  set a : ℝ := (x₂ + x₁) / (2 * x₂)
  set b : ℝ := (x₂ - x₁) / (2 * x₂)
  have ha : 0 ≤ a := div_nonneg (by linarith [show (0 : ℝ) ≤ x₁ from hx₁]) (by linarith)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← add_div]; field_simp [show 2 * x₂ ≠ 0 by linarith]; ring
  have hcomb : a • x₂ + b • (-x₂) = x₁ := by
    simp only [smul_eq_mul, a, b]; field_simp [show 2 * x₂ ≠ 0 by linarith]; ring
  have hj := hS.jensen (x := x₂) (y := -x₂) ha hb hab
  rw [hcomb, steinerSymm1D_neg] at hj
  rcases eq_or_ne (steinerSymm1D f x₂) ⊤ with htop | htop
  · rw [htop]; exact le_top
  · set v : ℝ := (steinerSymm1D f x₂).toReal
    have hv : (v : EReal) = steinerSymm1D f x₂ := EReal.coe_toReal htop (steinerSymm1D_ne_bot hf x₂)
    rw [← hv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hj
    have hsum : a * v + b * v = v := by
      calc a * v + b * v = (a + b) * v := by ring
        _ = v := by rw [hab, one_mul]
    rw [hsum] at hj; exact hj.trans hv.le

/-- Radial monotonicity of `steinerSymm1D f`: `|t₁| ≤ |t₂| → S f(t₁) ≤ S f(t₂)`. -/
theorem steinerSymm1D_le_of_abs_le {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {t₁ t₂ : ℝ} (h : |t₁| ≤ |t₂|) : steinerSymm1D f t₁ ≤ steinerSymm1D f t₂ := by
  have habs : ∀ t : ℝ, steinerSymm1D f |t| = steinerSymm1D f t := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, steinerSymm1D_neg]
  rw [← habs t₁, ← habs t₂]
  exact steinerSymm1D_monotoneOn_nonneg hf (abs_nonneg t₁) (abs_nonneg t₂) h

private lemma volume_half_sub_self_of_convex_bdd {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_bdd : Bornology.IsBounded I) :
    volume {x : ℝ | ∃ t₁ ∈ I, ∃ t₂ ∈ I, t₁ - t₂ = 2 * x} = volume I := by
  set J : Set ℝ := {x : ℝ | ∃ t₁ ∈ I, ∃ t₂ ∈ I, t₁ - t₂ = 2 * x}
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · have hJ : J = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, ht₁, _⟩ ↦ ht₁
    rw [hJ]
  · set a : ℝ := sInf I
    set b : ℝ := sSup I
    have hI_sub : I ⊆ Icc a b :=
      fun t ht ↦ ⟨csInf_le hI_bdd.bddBelow ht, le_csSup hI_bdd.bddAbove ht⟩
    have hIoo_sub : Ioo a b ⊆ I := fun z hz ↦ by
      obtain ⟨t₁, ht₁, ht₁z⟩ := exists_lt_of_csInf_lt hI_ne hz.1
      obtain ⟨t₂, ht₂, hzt₂⟩ := exists_lt_of_lt_csSup hI_ne hz.2
      exact hI_conv.ordConnected.out ht₁ ht₂ ⟨ht₁z.le, hzt₂.le⟩
    have hvol_I : volume I = ENNReal.ofReal (b - a) := le_antisymm
      (le_trans (measure_mono hI_sub) Real.volume_Icc.le)
      (le_trans Real.volume_Ioo.ge (measure_mono hIoo_sub))
    have hJ_sub : J ⊆ Icc (-(b - a) / 2) ((b - a) / 2) := by
      rintro x ⟨t₁, ht₁, t₂, ht₂, hdiff⟩
      exact ⟨by linarith [(hI_sub ht₁).1, (hI_sub ht₂).2],
        by linarith [(hI_sub ht₁).2, (hI_sub ht₂).1]⟩
    have hJoo_sub : Ioo (-(b - a) / 2) ((b - a) / 2) ⊆ J := fun x hx ↦ by
      have hx1 : -(b - a) / 2 < x := hx.1
      have hx2 : x < (b - a) / 2 := hx.2
      set ε : ℝ := (b - a - 2 * |x|) / 2
      have habs_lt : 2 * |x| < b - a := by linarith [abs_lt.mpr ⟨by linarith, hx2⟩]
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      rcases le_total 0 x with hx0 | hx0
      · have hax : |x| = x := abs_of_nonneg hx0
        exact ⟨a + ε / 2 + 2 * x, hIoo_sub ⟨by linarith, by dsimp only [ε]; linarith⟩,
          a + ε / 2, hIoo_sub ⟨by linarith, by dsimp only [ε]; linarith⟩, by ring⟩
      · have hax : |x| = -x := abs_of_nonpos hx0
        exact ⟨a + ε / 2, hIoo_sub ⟨by linarith, by dsimp only [ε]; linarith⟩,
          a + ε / 2 - 2 * x, hIoo_sub ⟨by linarith, by dsimp only [ε]; linarith⟩, by ring⟩
    rw [hvol_I]
    have hba_eq : (b - a) / 2 - -(b - a) / 2 = b - a := by ring
    have hIoo_vol : volume (Ioo (-(b - a) / 2) ((b - a) / 2)) = ENNReal.ofReal (b - a) := by
      rw [Real.volume_Ioo, hba_eq]
    exact le_antisymm
      (le_trans (measure_mono hJ_sub) (by rw [Real.volume_Icc, hba_eq]))
      (hIoo_vol ▸ measure_mono hJoo_sub)

private lemma convex_strictSublevel {f : ℝ → EReal} (hf : IsCoerciveConvex f) (s : ℝ) :
    Convex ℝ {x : ℝ | f x < (s : EReal)} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  set rx : ℝ := (f x).toReal
  set ry : ℝ := (f y).toReal
  have hrx : (rx : EReal) = f x := EReal.coe_toReal (ne_top_of_lt hx) (cc_ne_bot hf x)
  have hry : (ry : EReal) = f y := EReal.coe_toReal (ne_top_of_lt hy) (cc_ne_bot hf y)
  have hxr : rx < s := by rw [← hrx, EReal.coe_lt_coe_iff] at hx; exact hx
  have hyr : ry < s := by rw [← hry, EReal.coe_lt_coe_iff] at hy; exact hy
  have hj := hf.jensen (x := x) (y := y) ha hb hab
  rw [← hrx, ← hry, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hj
  have hcomb : a * rx + b * ry < s := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hyr
    · have h1 := mul_lt_mul_of_pos_left hxr ha_pos
      have h2 := mul_le_mul_of_nonneg_left hyr.le hb
      have h3 : a * s + b * s = s := by calc a * s + b * s = (a + b) * s := by ring
        _ = s := by rw [hab, one_mul]
      linarith
  exact lt_of_le_of_lt hj (EReal.coe_lt_coe_iff.mpr hcomb)

/-- Equimeasurability of strict sublevel sets for all extended-real coercive convex functions on
`ℝ`. -/
theorem steinerSymm1D_volume_strictSublevel {f : ℝ → EReal} (hf : IsCoerciveConvex f) (s : ℝ) :
    volume {x : ℝ | steinerSymm1D f x < (s : EReal)} = volume {x : ℝ | f x < (s : EReal)} := by
  set I : Set ℝ := {y : ℝ | f y < (s : EReal)}
  have hI_bdd : Bornology.IsBounded I :=
    (cc_coercive hf s).subset fun y hy ↦ (le_of_lt hy : f y ≤ (s : EReal))
  have hset : {x : ℝ | steinerSymm1D f x < (s : EReal)} =
      {x : ℝ | ∃ t₁ ∈ I, ∃ t₂ ∈ I, t₁ - t₂ = 2 * x} := by
    ext x
    simp only [mem_ofPred_eq, steinerSymm1D_lt_iff hf x s]
    exact ⟨fun ⟨t, ht1, ht2⟩ ↦ ⟨t, ht1, t - 2 * x, ht2, by ring⟩,
      fun ⟨t₁, ht1, t₂, ht2, hdiff⟩ ↦ ⟨t₁, ht1, (show t₁ - 2 * x = t₂ by linarith) ▸ ht2⟩⟩
  rw [hset]
  exact volume_half_sub_self_of_convex_bdd (convex_strictSublevel hf s) hI_bdd

private lemma tendsto_volume_strictSublevel {g : ℝ → EReal} (hg : IsCoerciveConvex g) (s : ℝ) :
    Tendsto (fun k : ℕ ↦ volume {x : ℝ | g x < ((s + 1 / ((k : ℝ) + 1) : ℝ) : EReal)})
      atTop (𝓝 (volume {x : ℝ | g x ≤ (s : EReal)})) := by
  set A : ℕ → Set ℝ := fun k ↦ {x : ℝ | g x < ((s + 1 / ((k : ℝ) + 1) : ℝ) : EReal)}
  have hinter : (⋂ k : ℕ, A k) = {x : ℝ | g x ≤ (s : EReal)} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, A]
    constructor
    · intro hx
      have hx0 : g x < ((s + 1 : ℝ) : EReal) := by simpa using hx 0
      set gx : ℝ := (g x).toReal
      have hgx : (gx : EReal) = g x := EReal.coe_toReal (ne_top_of_lt hx0) (cc_ne_bot hg x)
      rw [← hgx, EReal.coe_le_coe_iff]
      apply le_of_forall_pos_le_add; intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hxk := hx k; rw [← hgx, EReal.coe_lt_coe_iff] at hxk; linarith
    · intro hx k
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt hx (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hmeas : ∀ k : ℕ, NullMeasurableSet (A k) volume := fun k ↦
    (convex_strictSublevel hg (s + 1 / ((k : ℝ) + 1))).ordConnected.measurableSet.nullMeasurableSet
  have hanti : Antitone A := fun k m hkm x hx ↦ by
    simp only [mem_ofPred_eq, A] at hx ⊢
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    exact lt_of_lt_of_le hx (EReal.coe_le_coe_iff.mpr (by linarith))
  have hfin : ∃ k : ℕ, volume (A k) ≠ ∞ := by
    refine ⟨0, ?_⟩
    obtain ⟨R, hR⟩ := (cc_coercive hg (s + 1)).subset_closedBall (0 : ℝ)
    have hsub : A 0 ⊆ Metric.closedBall (0 : ℝ) R := fun x hx ↦
      hR (le_of_lt (by simpa [A] using hx))
    exact ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub)
  rw [← hinter]
  exact tendsto_measure_iInter_atTop hmeas hanti hfin

/-- Equimeasurability of closed sublevel sets for all extended-real coercive convex functions on
`ℝ`. -/
theorem steinerSymm1D_volume_sublevel {f : ℝ → EReal} (hf : IsCoerciveConvex f) (s : ℝ) :
    volume {x : ℝ | f x ≤ (s : EReal)} = volume {x : ℝ | steinerSymm1D f x ≤ (s : EReal)} := by
  have ht1 := tendsto_volume_strictSublevel hf s
  have ht2 := tendsto_volume_strictSublevel (steinerSymm1D_isCoerciveConvex hf) s
  have heq :
      (fun k : ℕ ↦ volume {x : ℝ | steinerSymm1D f x < ((s + 1 / ((k : ℝ) + 1) : ℝ) : EReal)}) =
        fun k : ℕ ↦ volume {x : ℝ | f x < ((s + 1 / ((k : ℝ) + 1) : ℝ) : EReal)} := by
    ext k; exact steinerSymm1D_volume_strictSublevel hf (s + 1 / ((k : ℝ) + 1))
  rw [heq] at ht2
  exact tendsto_nhds_unique ht1 ht2

/-- Full one-dimensional extended-real Steiner symmetrization theorem: if `f : ℝ → EReal` is
coercive convex, then `S f` is coercive convex and even, and all closed sublevel sets `[f ≤ s]`
and `[S f ≤ s]` have the same one-dimensional Lebesgue measure. -/
theorem theorem_b10 {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    IsCoerciveConvex (steinerSymm1D f) ∧ Function.Even (steinerSymm1D f) ∧
      ∀ s : ℝ, volume {x : ℝ | f x ≤ (s : EReal)} =
        volume {x : ℝ | steinerSymm1D f x ≤ (s : EReal)} :=
  ⟨steinerSymm1D_isCoerciveConvex hf, steinerSymm1D_even f, steinerSymm1D_volume_sublevel hf⟩

end FullTheorem1

section Remarks

/-- Effective domain of one-dimensional Steiner symmetrization:
`dom(S f) = {(t₁ - t₂) / 2 | t₁, t₂ ∈ dom f}`. -/
theorem effectiveDomain_steinerSymm1D {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    effectiveDomain (steinerSymm1D f) =
      {x : ℝ | ∃ t₁ ∈ effectiveDomain f, ∃ t₂ ∈ effectiveDomain f, x = (t₁ - t₂) / 2} := by
  ext x; simp only [mem_effectiveDomain_iff, mem_ofPred_eq]
  constructor
  · intro hx
    set M : ℝ := (steinerSymm1D f x).toReal + 1
    have hlt : steinerSymm1D f x < (M : EReal) := by
      rw [← EReal.coe_toReal hx (steinerSymm1D_ne_bot hf x), EReal.coe_lt_coe_iff]
      dsimp only [M]; linarith
    obtain ⟨t, ht1, ht2⟩ := (steinerSymm1D_lt_iff hf x M).mp hlt
    exact ⟨t, ne_top_of_lt ht1, t - 2 * x, ne_top_of_lt ht2, by ring⟩
  · rintro ⟨t₁, ht1, t₂, ht2, hx_eq⟩
    set r₁ : ℝ := (f t₁).toReal
    set r₂ : ℝ := (f t₂).toReal
    have hr₁ : (r₁ : EReal) = f t₁ := EReal.coe_toReal ht1 (cc_ne_bot hf t₁)
    have hr₂ : (r₂ : EReal) = f t₂ := EReal.coe_toReal ht2 (cc_ne_bot hf t₂)
    set M : ℝ := max r₁ r₂ + 1
    have h1 : f t₁ < (M : EReal) := by
      rw [← hr₁, EReal.coe_lt_coe_iff]; dsimp only [M]; linarith [le_max_left r₁ r₂]
    have h2 : f (t₁ - 2 * x) < (M : EReal) := by
      rw [show t₁ - 2 * x = t₂ by linarith, ← hr₂, EReal.coe_lt_coe_iff]
      dsimp only [M]; linarith [le_max_right r₁ r₂]
    exact ne_top_of_lt ((steinerSymm1D_lt_iff hf x M).mpr ⟨t₁, h1, h2⟩)

/-- A one-dimensional line slice `s ↦ f (x' + s • u)` of a coercive convex function `f : E → EReal`
along a unit direction `u` is coercive convex whenever the slice meets `effectiveDomain f`. -/
theorem IsCoerciveConvex.slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f)
    {x' : E} (hdom : ∃ s₀ : ℝ, f (x' + s₀ • u) ≠ ⊤) :
    IsCoerciveConvex (fun s : ℝ ↦ f (x' + s • u)) := by
  rw [isCoerciveConvex_def]
  refine ⟨fun _ ↦ cc_ne_bot hf _, hdom, ?_, ?_⟩
  · rw [convex_epigraph_iff_jensen (fun _ ↦ cc_ne_bot hf _)]
    intro s₁ s₂ a b ha hb hab
    have hcomb : x' + (a • s₁ + b • s₂) • u = a • (x' + s₁ • u) + b • (x' + s₂ • u) := by
      simp only [smul_eq_mul, smul_add, smul_smul, add_smul]
      have hx' : a • x' + b • x' = x' := by rw [← add_smul, hab, one_smul]
      calc x' + ((a * s₁) • u + (b * s₂) • u)
          = (a • x' + b • x') + ((a * s₁) • u + (b * s₂) • u) := by rw [hx']
        _ = a • x' + (a * s₁) • u + (b • x' + (b * s₂) • u) := by abel
    rw [hcomb]
    exact hf.jensen ha hb hab
  · intro r
    obtain ⟨R, hR⟩ := (cc_coercive hf r).subset_closedBall (0 : E)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max R 0 + ‖x'‖)).subset fun s hs ↦ ?_
    simp only [mem_ofPred_eq] at hs
    have hmem : ‖x' + s • u‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hs
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hnorm : |s| = ‖s • u‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    have htri : ‖s • u‖ ≤ ‖x' + s • u‖ + ‖x'‖ := by
      calc ‖s • u‖ = ‖(x' + s • u) - x'‖ := by congr 1; abel
        _ ≤ ‖x' + s • u‖ + ‖x'‖ := norm_sub_le _ _
    linarith [le_max_left R 0]

/-- Effective domain of `steinerSymm u f` equals the chord-midpoint Steiner symmetrization of
`effectiveDomain f`, and is therefore convex. -/
theorem effectiveDomain_steinerSymm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f) :
    effectiveDomain (steinerSymm u f) = chordSteinerSymm u (effectiveDomain f) ∧
      Convex ℝ (effectiveDomain (steinerSymm u f)) := by
  have heq : effectiveDomain (steinerSymm u f) = chordSteinerSymm u (effectiveDomain f) := by
    ext x
    rw [mem_effectiveDomain_iff, steinerSymm_def, mem_chordSteinerSymm_iff]
    set fslice : ℝ → EReal := fun s ↦ f (orthProj u x + s • u)
    by_cases hdom : ∃ s₀ : ℝ, fslice s₀ ≠ ⊤
    · have h1d := effectiveDomain_steinerSymm1D (hf.slice hu hdom)
      have hmem : ⟪u, x⟫ ∈ effectiveDomain (steinerSymm1D fslice) ↔
          ∃ t₁ ∈ effectiveDomain fslice, ∃ t₂ ∈ effectiveDomain fslice,
            ⟪u, x⟫ = (t₁ - t₂) / 2 := by rw [h1d]; rfl
      simp only [mem_effectiveDomain_iff, fslice] at hmem ⊢
      exact ⟨fun h ↦ let ⟨t₁, ht₁, t₂, ht₂, htx⟩ := hmem.mp h; ⟨t₁, t₂, ht₁, ht₂, htx⟩,
        fun ⟨t₁, t₂, ht₁, ht₂, htx⟩ ↦ hmem.mpr ⟨t₁, ht₁, t₂, ht₂, htx⟩⟩
    · push Not at hdom
      refine ⟨fun hne ↦ absurd ?_ hne, fun ⟨t₁, _, ht₁, _, _⟩ ↦
        absurd (hdom t₁) ((mem_effectiveDomain_iff (f := f)).mp ht₁)⟩
      rw [steinerSymm1D_eq_iSup_iInf_shift]
      apply top_le_iff.mp
      refine le_trans ?_ (le_iSup _ (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
      refine le_iInf fun s ↦ ?_
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      simp only [h12, hdom s, hdom (s - 2 * ⟪u, x⟫), EReal.coe_mul_top_of_pos hpos]
      exact le_rfl
  exact ⟨heq, heq ▸ convex_chordSteinerSymm u hf.convex_effectiveDomain⟩

/-- Classification of values of one-dimensional Steiner symmetrization at any `x ≠ 0`: either
`S f(x) = ⊤`, or `S f(x) = f(x') = f(x' - 2 |x|)` for some `x'`, or `S f(x) = f(x₀ - 2 |x|)` for
some `x₀`, or `S f(x) = f(x₀ + 2 |x|)` for some `x₀`. -/
theorem steinerSymm1D_remark1_cases {f : ℝ → EReal} (hf : IsCoerciveConvex f)
    {x : ℝ} (hx : x ≠ 0) :
    steinerSymm1D f x = ⊤ ∨
      (∃ x' : ℝ, steinerSymm1D f x = f x' ∧ f x' = f (x' - 2 * |x|)) ∨
      (∃ x₀ : ℝ, steinerSymm1D f x = f (x₀ - 2 * |x|)) ∨
      (∃ x₀ : ℝ, steinerSymm1D f x = f (x₀ + 2 * |x|)) := by
  by_cases htop : steinerSymm1D f x = ⊤
  · exact Or.inl htop
  right
  set y : ℝ := |x|
  have hy_pos : 0 < y := abs_pos.mpr hx
  have hSy : steinerSymm1D f x = steinerSymm1D f y := by
    rcases le_total 0 x with h | h
    · dsimp only [y]; rw [abs_of_nonneg h]
    · dsimp only [y]; rw [abs_of_nonpos h, steinerSymm1D_neg]
  rw [hSy] at htop ⊢
  set m : ℝ := (steinerSymm1D f y).toReal
  have hm : (m : EReal) = steinerSymm1D f y := EReal.coe_toReal htop (steinerSymm1D_ne_bot hf y)
  have hmin_eq : (m : EReal) = ⨅ s : ℝ, max (f s) (f (s - 2 * y)) := by
    rw [hm, steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) hf.exists_lower_bound y]
  set D : Set ℝ := effectiveDomain f
  set A : Set ℝ := {s : ℝ | s ∈ D ∧ s - 2 * y ∈ D}
  have hA_ne : A.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := (steinerSymm1D_lt_iff hf y (m + 1)).mp
      (by rw [← hm, EReal.coe_lt_coe_iff]; linarith)
    exact ⟨s, (mem_effectiveDomain_iff).mpr (ne_top_of_lt hs1),
      (mem_effectiveDomain_iff).mpr (ne_top_of_lt hs2)⟩
  have hA_conv : Convex ℝ A := by
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    have harg : a • s₁ + b • s₂ - 2 * y = a • (s₁ - 2 * y) + b • (s₂ - 2 * y) := by
      simp only [smul_eq_mul]
      calc a * s₁ + b * s₂ - 2 * y = a * s₁ + b * s₂ - (a + b) * (2 * y) := by rw [hab, one_mul]
        _ = a * (s₁ - 2 * y) + b * (s₂ - 2 * y) := by ring
    exact ⟨hf.convex_effectiveDomain hs₁.1 hs₂.1 ha hb hab,
      harg ▸ hf.convex_effectiveDomain hs₁.2 hs₂.2 ha hb hab⟩
  obtain ⟨s₀, hs₀⟩ := hA_ne
  by_cases hsing : ∀ s ∈ A, s = s₀
  · have hm_eq : steinerSymm1D f y = max (f s₀) (f (s₀ - 2 * y)) := by
      rw [steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) hf.exists_lower_bound y]
      refine le_antisymm (iInf_le _ s₀) (le_iInf fun s ↦ ?_)
      by_cases hsA : s ∈ A
      · rw [hsing s hsA]
      · by_cases hs1 : s ∈ D
        · have hs2 : f (s - 2 * y) = ⊤ := by
            by_contra hne; exact hsA ⟨hs1, (mem_effectiveDomain_iff).mpr hne⟩
          rw [hs2, max_top_right]; exact le_top
        · have hs1' : f s = ⊤ := by by_contra hne; exact hs1 ((mem_effectiveDomain_iff).mpr hne)
          rw [hs1', max_top_left]; exact le_top
    rcases le_total (f s₀) (f (s₀ - 2 * y)) with hle | hle
    · rw [max_eq_right hle] at hm_eq; exact Or.inr (Or.inl ⟨s₀, hm_eq⟩)
    · rw [max_eq_left hle] at hm_eq
      exact Or.inr (Or.inr ⟨s₀ - 2 * y, by simpa only [sub_add_cancel] using hm_eq⟩)
  · push Not at hsing
    obtain ⟨s₁, hs₁, hs₁_ne⟩ := hsing
    set I : Set ℝ := interior A
    have hI_open : IsOpen I := isOpen_interior
    have hI_conv : Convex ℝ I := hA_conv.interior
    have hI_sub : I ⊆ A := interior_subset
    have hopen_between : ∀ {p q z : ℝ}, p ∈ A → q ∈ A → p < z → z < q → z ∈ I :=
      fun {p q _} hp hq hpz hzq ↦ mem_interior.mpr ⟨Ioo p q,
        fun t ht ↦ hA_conv.ordConnected.out hp hq ⟨ht.1.le, ht.2.le⟩, isOpen_Ioo, ⟨hpz, hzq⟩⟩
    have hI_ne : I.Nonempty := by
      rcases lt_or_gt_of_ne hs₁_ne with h | h
      · exact ⟨(s₁ + s₀) / 2, hopen_between hs₁ hs₀ (by linarith) (by linarith)⟩
      · exact ⟨(s₀ + s₁) / 2, hopen_between hs₀ hs₁ (by linarith) (by linarith)⟩
    have hI_sub_intD : I ⊆ interior D := interior_mono (fun _ hs ↦ hs.1)
    have hI_shift_intD : ∀ s ∈ I, s - 2 * y ∈ interior D := fun s hs ↦
      mem_interior.mpr ⟨(fun t : ℝ ↦ t + 2 * y) ⁻¹' I, fun t ht ↦ by simpa using (hI_sub ht).2,
        hI_open.preimage (continuous_id.add continuous_const), by simpa using hs⟩
    set g : ℝ → ℝ := fun t ↦ (f t).toReal
    have hg_conv : ConvexOn ℝ D g := hf.convexOn_toReal
    have hg_cont : ContinuousOn g (interior D) := hg_conv.continuousOn_interior
    have hfg : ∀ t ∈ D, (g t : EReal) = f t := fun t ht ↦
      EReal.coe_toReal ((mem_effectiveDomain_iff).mp ht) (cc_ne_bot hf t)
    set h : ℝ → ℝ := fun s ↦ max (g s) (g (s - 2 * y))
    have hh_cont : ContinuousOn h I :=
      (hg_cont.mono hI_sub_intD).sup
        (hg_cont.comp (continuous_id.sub continuous_const).continuousOn hI_shift_intD)
    have hm_le_h : ∀ s ∈ A, m ≤ h s := fun s hs ↦ by
      have hle : (m : EReal) ≤ max (f s) (f (s - 2 * y)) := hmin_eq ▸ iInf_le _ s
      rw [← hfg s hs.1, ← hfg (s - 2 * y) hs.2] at hle
      rcases le_total (g s) (g (s - 2 * y)) with h12 | h21
      · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h12), EReal.coe_le_coe_iff] at hle
        exact le_trans hle (le_max_right _ _)
      · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h21), EReal.coe_le_coe_iff] at hle
        exact le_trans hle (le_max_left _ _)
    have h_approaches : ∀ ε : ℝ, 0 < ε → ∃ s ∈ I, h s < m + ε := by
      intro ε hε
      obtain ⟨s, hs1, hs2⟩ := (steinerSymm1D_lt_iff hf y (m + ε / 2)).mp
        (by rw [← hm, EReal.coe_lt_coe_iff]; linarith)
      have hsA : s ∈ A :=
        ⟨(mem_effectiveDomain_iff).mpr (ne_top_of_lt hs1),
          (mem_effectiveDomain_iff).mpr (ne_top_of_lt hs2)⟩
      have hhs : h s < m + ε / 2 := by
        rw [← hfg s hsA.1, EReal.coe_lt_coe_iff] at hs1
        rw [← hfg (s - 2 * y) hsA.2, EReal.coe_lt_coe_iff] at hs2
        exact max_lt hs1 hs2
      obtain ⟨u, huI⟩ := hI_ne
      by_cases hsu : s = u
      · exact ⟨s, hsu ▸ huI, by linarith⟩
      · set θ : ℝ := min (1 / 2) (ε / (2 * (|h u - h s| + 1)))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hθ_lt : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        set s' : ℝ := (1 - θ) * s + θ * u
        have hs'I : s' ∈ I := by
          rcases lt_or_gt_of_ne hsu with hlt | hgt
          · exact hopen_between hsA (hI_sub huI) (by nlinarith) (by nlinarith)
          · exact hopen_between (hI_sub huI) hsA (by nlinarith) (by nlinarith)
        have h1 : g s' ≤ (1 - θ) * g s + θ * g u := by
          simpa only [smul_eq_mul] using
            hg_conv.2 hsA.1 (hI_sub huI).1 (by linarith) hθ_pos.le (by ring)
        have h2 : g (s' - 2 * y) ≤ (1 - θ) * g (s - 2 * y) + θ * g (u - 2 * y) := by
          rw [show s' - 2 * y = (1 - θ) * (s - 2 * y) + θ * (u - 2 * y) by dsimp only [s']; ring]
          simpa only [smul_eq_mul] using
            hg_conv.2 hsA.2 (hI_sub huI).2 (by linarith) hθ_pos.le (by ring)
        have hhs' : h s' ≤ (1 - θ) * h s + θ * h u := max_le
          (le_trans h1 (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ_pos.le)))
          (le_trans h2 (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ_pos.le)))
        have hpos1 : 0 < |h u - h s| + 1 := by positivity
        have hle2 : θ * (|h u - h s| + 1) ≤ ε / 2 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * (|h u - h s| + 1))))
            hpos1.le
          rw [show ε / (2 * (|h u - h s| + 1)) * (|h u - h s| + 1) = ε / 2 by
            field_simp [hpos1.ne']] at this
          exact this
        have hlt2 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (le_abs_self (h u - h s)) (lt_add_one _)) hθ_pos
        exact ⟨s', hs'I, by linarith⟩
    by_cases hatt : ∃ s' ∈ I, h s' = m
    · obtain ⟨s', hs'I, hs'm⟩ := hatt
      have hgeq : g s' = g (s' - 2 * y) := by
        rcases lt_trichotomy (g s') (g (s' - 2 * y)) with hlt | heq | hgt
        · exfalso
          have hgm : g (s' - 2 * y) = m := (max_eq_right hlt.le).symm.trans hs'm
          have hcont1 := hg_cont.continuousAt (isOpen_interior.mem_nhds (hI_sub_intD hs'I))
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
            (Filter.inter_mem (hI_open.mem_nhds hs'I)
              (hcont1.eventually (Iio_mem_nhds (hgm ▸ hlt))))
          set θ : ℝ := min (1 / 2) (δ / (4 * y))
          have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
          have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          set s'' : ℝ := s' + 2 * θ * y
          have hdist : dist s'' s' < δ := by
            rw [Real.dist_eq, show s'' - s' = 2 * θ * y by dsimp only [s'']; ring,
              abs_of_pos (by positivity)]
            have h4y : 0 < 4 * y := by linarith
            have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (4 * y))) h4y.le
            rw [div_mul_cancel₀ _ h4y.ne'] at this; linarith
          obtain ⟨hs''I, hgs''_lt⟩ := hδ hdist
          have hconv_lt : g (s'' - 2 * y) < m := by
            rw [show s'' - 2 * y = (1 - θ) * (s' - 2 * y) + θ * s' by dsimp only [s'']; ring]
            have h1 : g ((1 - θ) * (s' - 2 * y) + θ * s') ≤
                (1 - θ) * g (s' - 2 * y) + θ * g s' := by
              simpa only [smul_eq_mul] using
                hg_conv.2 (hI_sub hs'I).2 (hI_sub hs'I).1 (by linarith) hθ0.le (by ring)
            nlinarith
          exact not_lt_of_ge (hm_le_h s'' (hI_sub hs''I)) (max_lt hgs''_lt hconv_lt)
        · exact heq
        · exfalso
          have hgm : g s' = m := (max_eq_left hgt.le).symm.trans hs'm
          have hcont2 := hg_cont.continuousAt (isOpen_interior.mem_nhds (hI_shift_intD s' hs'I))
          have hc2 : ContinuousAt (fun t : ℝ ↦ g (t - 2 * y)) s' :=
            hcont2.comp (f := fun t : ℝ ↦ t - 2 * y)
              (continuous_id.sub continuous_const).continuousAt
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
            (Filter.inter_mem (hI_open.mem_nhds hs'I)
              (hc2.eventually (Iio_mem_nhds (hgm ▸ hgt))))
          set θ : ℝ := min (1 / 2) (δ / (4 * y))
          have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
          have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          set s'' : ℝ := s' - 2 * θ * y
          have hdist : dist s'' s' < δ := by
            rw [Real.dist_eq, show s'' - s' = -(2 * θ * y) by dsimp only [s'']; ring, abs_neg,
              abs_of_pos (by positivity)]
            have h4y : 0 < 4 * y := by linarith
            have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (4 * y))) h4y.le
            rw [div_mul_cancel₀ _ h4y.ne'] at this; linarith
          obtain ⟨hs''I, hgs''_lt⟩ := hδ hdist
          have hconv_lt : g s'' < m := by
            rw [show s'' = (1 - θ) * s' + θ * (s' - 2 * y) by dsimp only [s'']; ring]
            have h1 : g ((1 - θ) * s' + θ * (s' - 2 * y)) ≤
                (1 - θ) * g s' + θ * g (s' - 2 * y) := by
              simpa only [smul_eq_mul] using
                hg_conv.2 (hI_sub hs'I).1 (hI_sub hs'I).2 (by linarith) hθ0.le (by ring)
            nlinarith
          exact not_lt_of_ge (hm_le_h s'' (hI_sub hs''I)) (max_lt hconv_lt hgs''_lt)
      have hgm : g s' = m := by
        have h1 : h s' = g s' := by simp only [h, ← hgeq, max_self]
        exact h1.symm.trans hs'm
      exact Or.inl ⟨s', by rw [← hm, ← hfg s' (hI_sub hs'I).1, hgm],
        by rw [← hfg s' (hI_sub hs'I).1, ← hfg (s' - 2 * y) (hI_sub hs'I).2, hgeq]⟩
    · push Not at hatt
      have hstrict : ∀ s ∈ I, m < h s := fun s hs ↦
        lt_of_le_of_ne (hm_le_h s (hI_sub hs)) (Ne.symm (hatt s hs))
      choose seq hseqI hseq_lt using fun n : ℕ ↦ h_approaches (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨R, hR⟩ := (cc_coercive hf (m + 1)).subset_closedBall (0 : ℝ)
      have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : ℝ) R := fun n ↦ by
        refine hR (show f (seq n) ≤ ((m + 1 : ℝ) : EReal) from ?_)
        have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [← hfg (seq n) (hI_sub (hseqI n)).1, EReal.coe_le_coe_iff]
        linarith [le_max_left (g (seq n)) (g (seq n - 2 * y)), hseq_lt n]
      obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : ℝ) R).tendsto_subseq hseq_ball
      have hlim_h : Tendsto (fun n ↦ h (seq (φ n))) atTop (𝓝 m) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            hφ_mono.tendsto_atTop).const_add m)
          (fun n ↦ hm_le_h (seq (φ n)) (hI_sub (hseqI (φ n))))
          (fun n ↦ (hseq_lt (φ n)).le)
      have hL_notI : L ∉ I := fun hLI ↦ (hstrict L hLI).ne'
        (tendsto_nhds_unique ((hh_cont.continuousAt (hI_open.mem_nhds hLI)).tendsto.comp hφ_lim)
          hlim_h)
      have hL_side : (∀ s ∈ I, s < L) ∨ (∀ s ∈ I, L < s) := by
        by_contra hboth; push Not at hboth
        obtain ⟨⟨u₁, hu₁, hu₁L⟩, ⟨u₂, hu₂, hLu₂⟩⟩ := hboth
        exact hL_notI (hI_conv.ordConnected.out hu₂ hu₁ ⟨hLu₂, hu₁L⟩)
      rcases hL_side with hright | hleft
      · obtain ⟨u, huI⟩ := hI_ne
        have huL : u < L := hright u huI
        have hev_gt : ∀ᶠ n in atTop, L - 2 * y < seq (φ n) :=
          hφ_lim.eventually (Ioi_mem_nhds (by linarith))
        obtain ⟨n₀, hn₀⟩ := hev_gt.exists
        have hLy_intD : L - 2 * y ∈ interior D :=
          hf.convex_effectiveDomain.interior.ordConnected.out
            (hI_shift_intD u huI) (hI_sub_intD (hseqI (φ n₀))) ⟨by linarith, hn₀.le⟩
        have hlim_shift : Tendsto (fun n ↦ g (seq (φ n) - 2 * y)) atTop (𝓝 (g (L - 2 * y))) :=
          (hg_cont.continuousAt (isOpen_interior.mem_nhds hLy_intD)).tendsto.comp
            (by simpa using hφ_lim.sub tendsto_const_nhds)
        have hle_m : g (L - 2 * y) ≤ m := le_of_tendsto_of_tendsto hlim_shift hlim_h
          (Filter.Eventually.of_forall fun n ↦ le_max_right _ _)
        have hge_m : m ≤ g (L - 2 * y) := by
          by_contra hlt; push Not at hlt
          obtain ⟨n₁, hn₁_lt, hn₁_pos⟩ :=
            ((hlim_shift.eventually (Iio_mem_nhds hlt)).and hev_gt).exists
          have hm_lt_g1 : m < g (seq (φ n₁)) := by
            have h1 := hstrict _ (hseqI (φ n₁))
            rcases le_total (g (seq (φ n₁))) (g (seq (φ n₁) - 2 * y)) with hle | hle
            · exfalso
              rw [show h (seq (φ n₁)) = g (seq (φ n₁) - 2 * y) from max_eq_right hle] at h1
              linarith
            · rwa [show h (seq (φ n₁)) = g (seq (φ n₁)) from max_eq_left hle] at h1
          obtain ⟨n₂, hn₂_gt, hn₂_val⟩ :=
            ((hφ_lim.eventually (Ioi_mem_nhds (hright _ (hseqI (φ n₁))))).and
              (hlim_h.eventually (Iio_mem_nhds hm_lt_g1))).exists
          have hmid := convexOn_middle_lt_of_lt hg_conv (interior_subset hLy_intD)
            (hI_sub (hseqI (φ n₂))).1 hn₁_pos hn₂_gt (lt_trans hlt hm_lt_g1)
            (lt_of_le_of_lt (le_max_left _ _) hn₂_val)
          linarith
        exact Or.inr (Or.inl ⟨L, by
          rw [← hm, ← hfg (L - 2 * y) (interior_subset hLy_intD), le_antisymm hle_m hge_m]⟩)
      · obtain ⟨u, huI⟩ := hI_ne
        have hLu : L < u := hleft u huI
        have hev_lt : ∀ᶠ n in atTop, seq (φ n) - 2 * y < L :=
          (show Tendsto (fun n ↦ seq (φ n) - 2 * y) atTop (𝓝 (L - 2 * y)) by
            simpa using hφ_lim.sub tendsto_const_nhds).eventually (Iio_mem_nhds (by linarith))
        obtain ⟨n₀, hn₀⟩ := hev_lt.exists
        have hL_intD : L ∈ interior D :=
          hf.convex_effectiveDomain.interior.ordConnected.out
            (hI_shift_intD _ (hseqI (φ n₀))) (hI_sub_intD huI) ⟨hn₀.le, hLu.le⟩
        have hlim_L : Tendsto (fun n ↦ g (seq (φ n))) atTop (𝓝 (g L)) :=
          (hg_cont.continuousAt (isOpen_interior.mem_nhds hL_intD)).tendsto.comp hφ_lim
        have hle_m : g L ≤ m := le_of_tendsto_of_tendsto hlim_L hlim_h
          (Filter.Eventually.of_forall fun n ↦ le_max_left _ _)
        have hge_m : m ≤ g L := by
          by_contra hlt; push Not at hlt
          obtain ⟨n₁, hn₁_lt, hn₁_pos⟩ := ((hlim_L.eventually (Iio_mem_nhds hlt)).and hev_lt).exists
          have hm_lt_g1 : m < g (seq (φ n₁) - 2 * y) := by
            have h1 := hstrict _ (hseqI (φ n₁))
            rcases le_total (g (seq (φ n₁))) (g (seq (φ n₁) - 2 * y)) with hle | hle
            · rwa [show h (seq (φ n₁)) = g (seq (φ n₁) - 2 * y) from max_eq_right hle] at h1
            · exfalso; rw [show h (seq (φ n₁)) = g (seq (φ n₁)) from max_eq_left hle] at h1
              linarith
          obtain ⟨n₂, hn₂_lt, hn₂_val⟩ :=
            ((hφ_lim.eventually (Iio_mem_nhds (hleft _ (hseqI (φ n₁))))).and
              (hlim_h.eventually (Iio_mem_nhds hm_lt_g1))).exists
          dsimp only [Function.comp_apply] at hn₂_lt
          have hmid := convexOn_middle_lt_of_lt hg_conv (hI_sub (hseqI (φ n₂))).2
            (interior_subset hL_intD) (by linarith : seq (φ n₂) - 2 * y < seq (φ n₁) - 2 * y)
            hn₁_pos (lt_of_le_of_lt (le_max_right _ _) hn₂_val) (lt_trans hlt hm_lt_g1)
          linarith
        refine Or.inr (Or.inr ⟨L - 2 * y, ?_⟩)
        rw [show L - 2 * y + 2 * y = L by ring, ← hm, ← hfg L (interior_subset hL_intD),
          le_antisymm hle_m hge_m]

/-- Closure of the epigraph under one-dimensional Steiner symmetrization:
`cl(epi(S f)) = {((t₁ - t₂) / 2, y) | (t₁, y), (t₂, y) ∈ cl(epi f)}`. -/
theorem closure_epigraph_steinerSymm1D {f : ℝ → EReal} (hf : IsCoerciveConvex f) :
    closure (epigraph (steinerSymm1D f)) =
      {p : ℝ × ℝ | ∃ t₁ t₂ : ℝ,
        (t₁, p.2) ∈ closure (epigraph f) ∧ (t₂, p.2) ∈ closure (epigraph f) ∧
          p.1 = (t₁ - t₂) / 2} := by
  ext ⟨x, y⟩; simp only [mem_ofPred_eq]
  constructor
  · intro hmem
    obtain ⟨u, hu_epi, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    have hx_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x) :=
      (continuous_fst.continuousAt.tendsto).comp hu_lim
    have hy_lim : Tendsto (fun n ↦ (u n).2) atTop (𝓝 y) :=
      (continuous_snd.continuousAt.tendsto).comp hu_lim
    set z : ℕ → ℝ := fun n ↦ (u n).2 + 1 / ((n : ℝ) + 1)
    have hz_lim : Tendsto z atTop (𝓝 y) := by
      simpa only [z, add_zero] using hy_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlt : ∀ n : ℕ, ∃ s : ℝ, f s < (z n : EReal) ∧ f (s - 2 * (u n).1) < (z n : EReal) :=
      fun n ↦ (steinerSymm1D_lt_iff hf (u n).1 (z n)).mp
        (lt_of_le_of_lt ((mem_epigraph_iff).mp (hu_epi n))
          (EReal.coe_lt_coe_iff.mpr (by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            dsimp only [z]; linarith)))
    choose s hs1 hs2 using hlt
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, z n ≤ M := by
      obtain ⟨M, hM⟩ :=
        ((hz_lim.isCompact_insert_range).isBounded.subset (subset_insert _ _)).bddAbove
      exact ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩
    obtain ⟨R, hR⟩ := (cc_coercive hf M).subset_closedBall (0 : ℝ)
    obtain ⟨t₁, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : ℝ) R).tendsto_subseq
      (fun n ↦ hR (le_trans (hs1 n).le (EReal.coe_le_coe_iff.mpr (hM n))))
    refine ⟨t₁, t₁ - 2 * x, ?_, ?_, by ring⟩
    · exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (s (φ n), z (φ n)),
        fun n ↦ (mem_epigraph_iff).mpr (hs1 (φ n)).le,
        hφ_lim.prodMk_nhds (hz_lim.comp hφ_mono.tendsto_atTop)⟩
    · exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (s (φ n) - 2 * (u (φ n)).1, z (φ n)),
        fun n ↦ (mem_epigraph_iff).mpr (hs2 (φ n)).le,
        (hφ_lim.sub ((hx_lim.comp hφ_mono.tendsto_atTop).const_mul 2)).prodMk_nhds
          (hz_lim.comp hφ_mono.tendsto_atTop)⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂, hx_eq⟩
    obtain ⟨a, ha_epi, ha_lim⟩ := mem_closure_iff_seq_limit.mp ht₁
    obtain ⟨b, hb_epi, hb_lim⟩ := mem_closure_iff_seq_limit.mp ht₂
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ (((a n).1 - (b n).1) / 2, max (a n).2 (b n).2), fun n ↦ ?_, ?_⟩
    · rw [mem_epigraph_iff,
        steinerSymm1D_eq_iInf_max (cc_ne_bot hf) (cc_convex hf) hf.exists_lower_bound]
      refine le_trans (iInf_le _ (a n).1) ?_
      rw [show (a n).1 - 2 * (((a n).1 - (b n).1) / 2) = (b n).1 by ring]
      exact max_le
        (le_trans ((mem_epigraph_iff).mp (ha_epi n))
          (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
        (le_trans ((mem_epigraph_iff).mp (hb_epi n))
          (EReal.coe_le_coe_iff.mpr (le_max_right _ _)))
    · have ha1 := (continuous_fst.continuousAt.tendsto).comp ha_lim
      have hb1 := (continuous_fst.continuousAt.tendsto).comp hb_lim
      have ha2 := (continuous_snd.continuousAt.tendsto).comp ha_lim
      have hb2 := (continuous_snd.continuousAt.tendsto).comp hb_lim
      exact (hx_eq.symm ▸ (ha1.sub hb1).div_const 2).prodMk_nhds
        (by simpa only [Function.comp_apply, max_self] using ha2.max hb2)

end Remarks

end Papers.arxiv_1403_0319
