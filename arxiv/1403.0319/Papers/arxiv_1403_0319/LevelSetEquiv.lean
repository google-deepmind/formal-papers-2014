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

public import Papers.arxiv_1403_0319.Defs
public import Papers.arxiv_1403_0319.OneDimReal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Level-Set Equivalence for Functional Steiner Symmetrization

Equivalence between the functional Steiner symmetrization `steinerSymm` and the classical
level-set functional Steiner symmetrization `barSteinerSymm` for log-concave functions `e^{-f}`
with real-valued coercive convex `f`, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».IsCoerciveConvexReal.slice`: restriction of a real-valued coercive
  convex function to any line in a unit direction is real-valued coercive convex.
- `Papers.«arxiv-1403.0319».strictSublevel_steinerSymm1D_real_eq_eball`: strict sublevel sets of
  the one-dimensional Steiner symmetrization are centered open intervals of matching length.
- `Papers.«arxiv-1403.0319».strictSublevel_steinerSymm_real_eq_steinerSymmetrization`: strict
  sublevel sets of `steinerSymm u f` coincide with the geometric Steiner symmetrization of the
  strict sublevel sets of `f`.
- `Papers.«arxiv-1403.0319».superlevel_exp_neg_steinerSymm_eq`: strict superlevel sets of
  `expNegEReal (steinerSymm u f)` coincide with the geometric Steiner symmetrization of the
  strict superlevel sets of `e^{-f}`.
- `Papers.«arxiv-1403.0319».superlevel_barSteinerSymm_exp_neg`,
  `Papers.«arxiv-1403.0319».lemma_c74_euclidean`: strict superlevel sets of
  `barSteinerSymm u hu (e^{-f})` coincide with the geometric Steiner symmetrization of the
  strict superlevel sets of `e^{-f}`.
- `Papers.«arxiv-1403.0319».integral_indicator_Ioi_gt`: pointwise layer-cake representation.
- `Papers.«arxiv-1403.0319».expNegEReal_steinerSymm_eq_barSteinerSymm`,
  `Papers.«arxiv-1403.0319».theorem_c72_euclidean`: identity
  `expNegEReal (steinerSymm u f x) = barSteinerSymm u hu (e^{-f}) x`.

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`, Section 3.2):
  - Eq. (3.5): `strictSublevel_steinerSymm_real_eq_steinerSymmetrization`,
    `superlevel_exp_neg_steinerSymm_eq`
  - Lemma 3.1: `superlevel_barSteinerSymm_exp_neg`, `lemma_c74_euclidean`
  - Theorem 3.2 (eq. (3.6)): `integral_indicator_Ioi_gt`,
    `expNegEReal_steinerSymm_eq_barSteinerSymm`, `theorem_c72_euclidean`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1403_0319

section SliceAndSublevel

/-- Restriction of a real-valued coercive convex function to a line `t ↦ x' + t • u` along a unit
vector `u` is a one-dimensional real-valued coercive convex function. -/
theorem IsCoerciveConvexReal.slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (x' : E) :
    IsCoerciveConvexReal (fun t : ℝ ↦ f (x' + t • u)) := by
  have hdef := (isCoerciveConvexReal_def f).mp hf
  rw [isCoerciveConvexReal_def]
  refine ⟨⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · dsimp only
    have hcomb : x' + (a • t₁ + b • t₂) • u = a • (x' + t₁ • u) + b • (x' + t₂ • u) := by
      calc x' + (a • t₁ + b • t₂) • u
          = (a + b) • x' + (a • t₁ + b • t₂) • u := by rw [hab, one_smul]
        _ = a • (x' + t₁ • u) + b • (x' + t₂ • u) := by
            simp only [smul_eq_mul, smul_add, smul_smul, add_smul]
            abel
    rw [hcomb]
    exact hdef.1.2 (mem_univ _) (mem_univ _) ha hb hab
  · intro c
    have hbdd : Bornology.IsBounded {x : E | (f x : EReal) ≤ (c : EReal)} := hdef.2 c
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖x'‖)).subset ?_
    intro t ht
    have hmem : x' + t • u ∈ Metric.closedBall (0 : E) R := hR ht
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hnorm : |t| = ‖t • u‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    calc |t| = ‖t • u‖ := hnorm
      _ = ‖(x' + t • u) - x'‖ := by congr 1; abel
      _ ≤ ‖x' + t • u‖ + ‖x'‖ := norm_sub_le _ _
      _ ≤ R + ‖x'‖ := by linarith

/-- For a real-valued coercive convex function on an inner product space, `steinerSymm u f` never
takes `⊥`. -/
theorem steinerSymm_real_ne_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (x : E) :
    steinerSymm u (fun y ↦ (f y : EReal)) x ≠ ⊥ := by
  rw [steinerSymm_def]
  exact steinerSymm1D_real_ne_bot (hf.slice hu (orthProj u x)) ⟪u, x⟫

/-- For a real-valued coercive convex function on an inner product space, `steinerSymm u f` never
takes `⊤`. -/
theorem steinerSymm_real_ne_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (x : E) :
    steinerSymm u (fun y ↦ (f y : EReal)) x ≠ ⊤ := by
  rw [steinerSymm_def]
  exact steinerSymm1D_real_ne_top (hf.slice hu (orthProj u x)) ⟪u, x⟫

/-- Every strict sublevel set of the one-dimensional Steiner symmetrization of a real-valued
coercive convex function is the centered open ball whose diameter equals the Lebesgue measure of
the corresponding strict sublevel set of `g`. -/
theorem strictSublevel_steinerSymm1D_real_eq_eball {g : ℝ → ℝ} (hg : IsCoerciveConvexReal g)
    (s : ℝ) :
    {t : ℝ | steinerSymm1D (fun r ↦ (g r : EReal)) t < (s : EReal)} =
      Metric.eball (0 : ℝ) (volume {r : ℝ | g r < s} / 2) := by
  set h : ℝ → ℝ := steinerSymm1DReal g
  have hh_cc : IsCoerciveConvexReal h := steinerSymm1DReal_isCoerciveConvexReal hg
  have hh_even : Function.Even h := steinerSymm1DReal_even g
  have hh_cont : Continuous h := coerciveConvexReal_continuous hh_cc
  have hh_conv : ConvexOn ℝ univ h := ((isCoerciveConvexReal_def h).mp hh_cc).1
  set S : Set ℝ := {t : ℝ | h t < s}
  have hS_eq : {t : ℝ | steinerSymm1D (fun r ↦ (g r : EReal)) t < (s : EReal)} = S := by
    ext t
    simp only [mem_ofPred_eq, steinerSymm1D_coe_eq hg t, EReal.coe_lt_coe_iff, S, h]
  have hvol_eq : volume S = volume {r : ℝ | g r < s} := by
    have hvol := steinerSymm1D_real_volume_strictSublevel hg s
    rw [hS_eq] at hvol
    convert hvol using 2
    ext r
    simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
  rw [hS_eq, ← hvol_eq]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · rw [hS_empty, measure_empty, ENNReal.zero_div, Metric.eball_zero]
  · have hS_open : IsOpen S := isOpen_lt hh_cont continuous_const
    have hS_conv : Convex ℝ S := by
      simpa only [mem_univ, true_and] using hh_conv.convex_lt s
    have hS_bdd : Bornology.IsBounded S :=
      (coerciveConvexReal_isBounded_sublevel hh_cc s).subset fun _ (ht : h _ < s) ↦ le_of_lt ht
    have hS_symm : ∀ t : ℝ, t ∈ S ↔ -t ∈ S := fun t ↦ by
      simp only [S, mem_ofPred_eq, hh_even t]
    have hS_bddAbove : BddAbove S := hS_bdd.bddAbove
    set a : ℝ := sSup S
    have hS_Ioo : S = Ioo (-a) a := by
      ext t
      constructor
      · intro ht
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open t ht
        have ht_plus : t + ε / 2 ∈ S := by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
          linarith
        have hlt_a : t < a := lt_of_lt_of_le (by linarith) (le_csSup hS_bddAbove ht_plus)
        have hneg_t : -t ∈ S := (hS_symm t).mp ht
        obtain ⟨δ, hδ, hball'⟩ := Metric.isOpen_iff.mp hS_open (-t) hneg_t
        have hneg_plus : -t + δ / 2 ∈ S := by
          apply hball'
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        have hneg_lt_a : -t < a := lt_of_lt_of_le (by linarith) (le_csSup hS_bddAbove hneg_plus)
        exact ⟨by linarith, hlt_a⟩
      · intro ⟨h1, h2⟩
        have habs : |t| < a := abs_lt.mpr ⟨h1, h2⟩
        obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne habs
        have hnbS : -b ∈ S := (hS_symm b).mp hbS
        have htIcc : t ∈ Icc (-b) b := abs_le.mp htb.le
        exact hS_conv.ordConnected.out hnbS hbS htIcc
    have ha_pos : 0 < a := by
      obtain ⟨t₀, ht₀⟩ := hS_ne
      rw [hS_Ioo] at ht₀
      linarith [ht₀.1, ht₀.2]
    have hvol_S : volume S / 2 = ENNReal.ofReal a := by
      rw [hS_Ioo, Real.volume_Ioo, show a - -a = a * 2 by ring,
        ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_ofNat]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    rw [hvol_S, hS_Ioo]
    ext t
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_ofReal_iff ha_pos,
      abs_lt, mem_Ioo]

/-- Strict sublevel sets of the functional Steiner symmetrization `steinerSymm u f` coincide with
the geometric Steiner symmetrization `TauCeti.steinerSymmetrization` of the strict sublevel sets
of `f`. -/
theorem strictSublevel_steinerSymm_real_eq_steinerSymmetrization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    {x : E | steinerSymm u (fun y ↦ (f y : EReal)) x < (s : EReal)} =
      TauCeti.steinerSymmetrization u hu {x : E | f x < s} := by
  ext x
  rw [mem_ofPred_eq, steinerSymm_def, TauCeti.mem_steinerSymmetrization_iff]
  have h1d := strictSublevel_steinerSymm1D_real_eq_eball (hf.slice hu (orthProj u x)) s
  have hmem :
      steinerSymm1D (fun r ↦ (f (orthProj u x + r • u) : EReal)) ⟪u, x⟫ < (s : EReal) ↔
        ⟪u, x⟫ ∈ Metric.eball (0 : ℝ) (volume {r : ℝ | f (orthProj u x + r • u) < s} / 2) := by
    change ⟪u, x⟫ ∈ {t : ℝ |
      steinerSymm1D (fun r ↦ (f (orthProj u x + r • u) : EReal)) t < (s : EReal)} ↔ _
    rw [h1d]
  have hvol :
      volume {r : ℝ | f (orthProj u x + r • u) < s} =
        volume {r : ℝ | x + r • u ∈ {y : E | f y < s}} := by
    have hshift := TauCeti.volume_lineSection_add_smul u {y : E | f y < s} (orthProj u x) ⟪u, x⟫
    rw [orthProj_add_inner_smul] at hshift
    exact hshift.symm
  rw [hmem, hvol]

/-- For every `t > 0`, the strict superlevel set `{x | t < expNegEReal (steinerSymm u f x)}`
coincides with the geometric Steiner symmetrization of `{x | t < Real.exp (-f x)}`. -/
theorem superlevel_exp_neg_steinerSymm_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    {x : E | t < expNegEReal (steinerSymm u (fun y ↦ (f y : EReal)) x)} =
      TauCeti.steinerSymmetrization u hu {x : E | t < Real.exp (-f x)} := by
  have hlhs :
      {x : E | t < expNegEReal (steinerSymm u (fun y ↦ (f y : EReal)) x)} =
        {x : E | steinerSymm u (fun y ↦ (f y : EReal)) x < ((-Real.log t : ℝ) : EReal)} := by
    ext x
    simp only [mem_ofPred_eq, lt_expNegEReal_iff (steinerSymm_real_ne_bot hf hu x) ht]
  have hrhs : {x : E | t < Real.exp (-f x)} = {x : E | f x < -Real.log t} := by
    ext x
    have h := lt_expNegEReal_iff (EReal.coe_ne_bot (f x)) ht
    simp only [expNegEReal_coe, EReal.coe_lt_coe_iff] at h
    exact h
  rw [hlhs, hrhs]
  exact strictSublevel_steinerSymm_real_eq_steinerSymmetrization hf hu (-Real.log t)

end SliceAndSublevel

section LevelSetEquivalence

/-- The classical level-set functional Steiner symmetrization is pointwise nonnegative. -/
theorem barSteinerSymm_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) (F : E → ℝ) (x : E) :
    0 ≤ barSteinerSymm u hu F x := by
  rw [barSteinerSymm_def]
  exact integral_nonneg fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- Pointwise membership in the geometric Steiner symmetrization of `{y | s < exp (-f y)}` in
terms of the one-dimensional slice through `orthProj u x`. -/
private lemma mem_steinerSymm_exp_neg_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) {u : E} (hu : ‖u‖ = 1) (s : ℝ) (x : E) :
    x ∈ TauCeti.steinerSymmetrization u hu {y : E | s < Real.exp (-f y)} ↔
      ⟪u, x⟫ ∈ Metric.eball (0 : ℝ)
        (volume {r : ℝ | s < Real.exp (-f (orthProj u x + r • u))} / 2) := by
  rw [TauCeti.mem_steinerSymmetrization_iff]
  have hshift := TauCeti.volume_lineSection_add_smul u {y : E | s < Real.exp (-f y)}
    (orthProj u x) ⟪u, x⟫
  rw [orthProj_add_inner_smul] at hshift
  rw [hshift]
  rfl

/-- Integrability on `(0, ∞)` of the level-set indicator function appearing in `barSteinerSymm`
for `F = exp (-f)` with real-valued coercive convex `f`. -/
private lemma integrableOn_barSteinerSymm_indicator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (x : E) :
    IntegrableOn
      (fun s : ℝ ↦ (TauCeti.steinerSymmetrization u hu {y : E | s < Real.exp (-f y)}).indicator
        (1 : E → ℝ) x)
      (Ioi (0 : ℝ)) := by
  set g : ℝ → ℝ := fun r ↦ f (orthProj u x + r • u)
  have hg : IsCoerciveConvexReal g := hf.slice hu (orthProj u x)
  have hbdd : BddBelow (range g) := coerciveConvexReal_bddBelow hg
  set B : ℝ := Real.exp (-sInf (range g))
  set φ : ℝ → ℝ := fun s ↦
    (TauCeti.steinerSymmetrization u hu {y : E | s < Real.exp (-f y)}).indicator (1 : E → ℝ) x
  have hφ_anti : Antitone φ := by
    intro s₁ s₂ hs
    have hsub : {y : E | s₂ < Real.exp (-f y)} ⊆ {y : E | s₁ < Real.exp (-f y)} :=
      fun y hy ↦ lt_of_le_of_lt hs hy
    have hS : TauCeti.steinerSymmetrization u hu {y : E | s₂ < Real.exp (-f y)} ⊆
        TauCeti.steinerSymmetrization u hu {y : E | s₁ < Real.exp (-f y)} :=
      TauCeti.steinerSymmetrization_mono u hu hsub
    exact Set.indicator_le_indicator_of_subset hS (fun _ ↦ zero_le_one) x
  have hφ_zero : ∀ s : ℝ, B ≤ s → φ s = 0 := by
    intro s hs
    have hnotmem : x ∉ TauCeti.steinerSymmetrization u hu {y : E | s < Real.exp (-f y)} := by
      rw [mem_steinerSymm_exp_neg_iff f hu s x]
      have hempty : {r : ℝ | s < Real.exp (-g r)} = ∅ := by
        refine eq_empty_of_forall_notMem fun r hr ↦ ?_
        have hle : sInf (range g) ≤ g r := csInf_le hbdd ⟨r, rfl⟩
        have hexp : Real.exp (-g r) ≤ B := Real.exp_le_exp.mpr (neg_le_neg hle)
        exact not_lt_of_ge (le_trans hexp hs) hr
      change ⟪u, x⟫ ∉ Metric.eball (0 : ℝ) (volume {r : ℝ | s < Real.exp (-g r)} / 2)
      rw [hempty, measure_empty, ENNReal.zero_div, Metric.eball_zero]
      exact notMem_empty _
    exact Set.indicator_of_notMem hnotmem _
  have hdom_int : IntegrableOn ((Ioc (0 : ℝ) B).indicator (fun _ ↦ (1 : ℝ))) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) B) :=
      integrableOn_const (by simp)
    exact (h1.integrable_indicator measurableSet_Ioc).integrableOn
  refine hdom_int.mono' hφ_anti.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hφ_nonneg : 0 ≤ φ s := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  rw [Real.norm_of_nonneg hφ_nonneg]
  by_cases hsB : s ≤ B
  · have hmem : s ∈ Ioc (0 : ℝ) B := ⟨hs, hsB⟩
    rw [Set.indicator_of_mem hmem]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  · push Not at hsB
    have hnotmem : s ∉ Ioc (0 : ℝ) B := fun h ↦ not_le_of_gt hsB h.2
    rw [hφ_zero s hsB.le, Set.indicator_of_notMem hnotmem]

/-- Strict superlevel sets of `barSteinerSymm u hu (fun y ↦ Real.exp (-f y))` coincide with the
geometric Steiner symmetrization of the strict superlevel sets of `y ↦ Real.exp (-f y)` for every
real threshold `t`. -/
theorem superlevel_barSteinerSymm_exp_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    {x : E | t < barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x} =
      TauCeti.steinerSymmetrization u hu {x : E | t < Real.exp (-f x)} := by
  ext x
  simp only [mem_ofPred_eq]
  set g : ℝ → ℝ := fun r ↦ f (orthProj u x + r • u)
  have hg : IsCoerciveConvexReal g := hf.slice hu (orthProj u x)
  set S : ℝ → Set E := fun s ↦ TauCeti.steinerSymmetrization u hu {y : E | s < Real.exp (-f y)}
  set φ : ℝ → ℝ := fun s ↦ (S s).indicator (1 : E → ℝ) x
  have hφ_int : IntegrableOn φ (Ioi (0 : ℝ)) := integrableOn_barSteinerSymm_indicator hf hu x
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hS_anti : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → S s₂ ⊆ S s₁ := fun hs ↦
    TauCeti.steinerSymmetrization_mono u hu fun _ hy ↦ lt_of_le_of_lt hs hy
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have huniv : {y : E | t < Real.exp (-f y)} = univ :=
      eq_univ_of_forall fun y ↦ lt_trans ht_neg (Real.exp_pos _)
    rw [huniv, TauCeti.steinerSymmetrization_univ]
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ lt_of_lt_of_le ht_neg (barSteinerSymm_nonneg u hu _ x)⟩
  · have huniv : {y : E | (0 : ℝ) < Real.exp (-f y)} = univ :=
      eq_univ_of_forall fun y ↦ Real.exp_pos _
    rw [huniv, TauCeti.steinerSymmetrization_univ]
    refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
    set R : ℝ := |⟪u, x⟫| + 1
    have hR_pos : 0 < R := by positivity
    have hcomp : IsCompact (Icc (-R) R) := isCompact_Icc
    have hne : (Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨r₁, _, hr₁⟩ :=
      hcomp.exists_isMaxOn hne (coerciveConvexReal_continuous hg).continuousOn
    set ε : ℝ := Real.exp (-g r₁ - 1)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hmem_Ioc : ∀ s ∈ Ioc (0 : ℝ) ε, x ∈ S s := by
      intro s hs
      rw [mem_steinerSymm_exp_neg_iff f hu s x]
      have hsub : Icc (-R) R ⊆ {r : ℝ | s < Real.exp (-g r)} := by
        intro r hr
        have hgr : g r ≤ g r₁ := hr₁ hr
        have hlt : -g r₁ - 1 < -g r := by linarith
        exact lt_of_le_of_lt hs.2 (Real.exp_lt_exp.mpr hlt)
      have hvol_le : ENNReal.ofReal (R * 2) ≤ volume {r : ℝ | s < Real.exp (-g r)} := by
        calc ENNReal.ofReal (R * 2)
            = volume (Icc (-R) R) := by rw [Real.volume_Icc]; congr 1; ring
          _ ≤ volume {r : ℝ | s < Real.exp (-g r)} := measure_mono hsub
      have hhalf : ENNReal.ofReal R ≤ volume {r : ℝ | s < Real.exp (-g r)} / 2 := by
        have h2 : ENNReal.ofReal (R * 2) / 2 = ENNReal.ofReal R := by
          rw [ENNReal.ofReal_mul hR_pos.le, ENNReal.ofReal_ofNat]
          exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
        rw [← h2]
        exact ENNReal.div_le_div_right hvol_le 2
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le
        ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by dsimp only [R]; linarith)) hhalf
    rw [barSteinerSymm_def]
    have hle : ∫ s in Ioc (0 : ℝ) ε, φ s ≤ ∫ s in Ioi (0 : ℝ), φ s :=
      setIntegral_mono_set hφ_int (Eventually.of_forall hφ_nonneg)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hconst : ∫ s in Ioc (0 : ℝ) ε, φ s = ε := by
      have hcongr : ∫ s in Ioc (0 : ℝ) ε, φ s = ∫ _ in Ioc (0 : ℝ) ε, (1 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        exact Set.indicator_of_mem (hmem_Ioc s hs) _
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal hε_pos.le]
    rw [hconst] at hle
    exact lt_of_lt_of_le hε_pos hle
  · constructor
    · intro hlt
      by_contra hnotmem
      have hle_ind : ∀ s ∈ Ioi (0 : ℝ), φ s ≤ (Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) s := by
        intro s hs
        by_cases hst : s ≤ t
        · have hmem : s ∈ Ioc (0 : ℝ) t := ⟨hs, hst⟩
          rw [Set.indicator_of_mem hmem]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
        · push Not at hst
          have hx_not : x ∉ S s := fun hxs ↦ hnotmem (hS_anti hst.le hxs)
          have hnot : s ∉ Ioc (0 : ℝ) t := fun h ↦ not_le_of_gt hst h.2
          rw [Set.indicator_of_notMem hnot]
          exact le_of_eq (Set.indicator_of_notMem hx_not _)
      have hdom_int : IntegrableOn ((Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ))) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) t) :=
          integrableOn_const (by simp)
        exact (h1.integrable_indicator measurableSet_Ioc).integrableOn
      have hmono := setIntegral_mono_on hφ_int hdom_int measurableSet_Ioi hle_ind
      have hdom_val : ∫ s in Ioi (0 : ℝ), (Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) s = t := by
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le]
      rw [barSteinerSymm_def] at hlt
      exact not_lt_of_ge (hdom_val ▸ hmono) hlt
    · intro hmem
      have hmem' : ⟪u, x⟫ ∈ Metric.eball (0 : ℝ)
          (volume {r : ℝ | t < Real.exp (-g r)} / 2) :=
        (mem_steinerSymm_exp_neg_iff f hu t x).mp hmem
      set A : ℕ → Set ℝ := fun k ↦ {r : ℝ | t + 1 / ((k : ℝ) + 1) < Real.exp (-g r)}
      have hA_mono : Monotone A := by
        intro k₁ k₂ hk r hr
        simp only [A, mem_ofPred_eq] at hr ⊢
        have hpos₁ : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
        have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos₁ hle
        exact lt_of_le_of_lt (by linarith) hr
      have hA_union : {r : ℝ | t < Real.exp (-g r)} = ⋃ k : ℕ, A k := by
        ext r
        simp only [mem_ofPred_eq, mem_iUnion, A]
        constructor
        · intro hr
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hvol_sup : volume {r : ℝ | t < Real.exp (-g r)} = ⨆ k : ℕ, volume (A k) := by
        rw [hA_union]
        exact hA_mono.measure_iUnion
      rw [Metric.mem_eball, hvol_sup] at hmem'
      have hmul : edist ⟪u, x⟫ 0 * 2 < ⨆ k : ℕ, volume (A k) :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hmem'
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hmul
      have hk_div : edist ⟪u, x⟫ 0 < volume (A k) / 2 :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr hk
      set t' : ℝ := t + 1 / ((k : ℝ) + 1)
      have ht'_gt : t < t' := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [t']; linarith
      have ht'_pos : 0 < t' := lt_trans ht_pos ht'_gt
      have hx_t' : x ∈ S t' := (mem_steinerSymm_exp_neg_iff f hu t' x).mpr hk_div
      have hle : ∫ s in Ioc (0 : ℝ) t', φ s ≤ ∫ s in Ioi (0 : ℝ), φ s :=
        setIntegral_mono_set hφ_int (Eventually.of_forall hφ_nonneg)
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hconst : ∫ s in Ioc (0 : ℝ) t', φ s = t' := by
        have hcongr : ∫ s in Ioc (0 : ℝ) t', φ s = ∫ _ in Ioc (0 : ℝ) t', (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          exact Set.indicator_of_mem (hS_anti hs.2 hx_t') _
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal ht'_pos.le]
      rw [barSteinerSymm_def]
      exact lt_of_lt_of_le ht'_gt (hconst ▸ hle)

/-- Euclidean space specialization of `superlevel_barSteinerSymm_exp_neg`. -/
theorem lemma_c74_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsCoerciveConvexReal f) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (t : ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | t < barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x} =
      TauCeti.steinerSymmetrization u hu {x : EuclideanSpace ℝ (Fin n) | t < Real.exp (-f x)} :=
  superlevel_barSteinerSymm_exp_neg hf hu t

/-- Pointwise layer-cake representation: for any function `g` with `0 ≤ g x`,
`∫ t in Ioi 0, ({y | t < g y}).indicator 1 x = g x`. -/
theorem integral_indicator_Ioi_gt {α : Type*} (g : α → ℝ) {x : α} (hg : 0 ≤ g x) :
    ∫ t in Ioi (0 : ℝ), ({y : α | t < g y}).indicator (1 : α → ℝ) x = g x := by
  have hcongr :
      ∫ t in Ioi (0 : ℝ), ({y : α | t < g y}).indicator (1 : α → ℝ) x =
        ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (g x)).indicator (fun _ ↦ (1 : ℝ)) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    by_cases hlt : t < g x
    · have hmem : t ∈ Ioo (0 : ℝ) (g x) := ⟨ht, hlt⟩
      rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hmem]
      rfl
    · have hnot : t ∉ Ioo (0 : ℝ) (g x) := fun h ↦ hlt h.2
      rw [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hnot]
  rw [hcongr, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hg]

/-- Equivalence of the two definitions of functional Steiner symmetrization for log-concave
functions `e^{-f}` with real-valued coercive convex `f`:
`expNegEReal (steinerSymm u f x) = barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x`. -/
theorem expNegEReal_steinerSymm_eq_barSteinerSymm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) {u : E} (hu : ‖u‖ = 1) (x : E) :
    expNegEReal (steinerSymm u (fun y ↦ (f y : EReal)) x) =
      barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x := by
  calc expNegEReal (steinerSymm u (fun y ↦ (f y : EReal)) x)
      = ∫ t in Ioi (0 : ℝ),
          ({y : E | t < expNegEReal (steinerSymm u (fun z ↦ (f z : EReal)) y)}).indicator
            (1 : E → ℝ) x :=
        (integral_indicator_Ioi_gt
          (fun y ↦ expNegEReal (steinerSymm u (fun z ↦ (f z : EReal)) y))
          (expNegEReal_nonneg _)).symm
    _ = ∫ t in Ioi (0 : ℝ),
          ({y : E | t < barSteinerSymm u hu (fun z ↦ Real.exp (-f z)) y}).indicator
            (1 : E → ℝ) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [superlevel_exp_neg_steinerSymm_eq hf hu ht,
          ← superlevel_barSteinerSymm_exp_neg hf hu t]
    _ = barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x :=
        integral_indicator_Ioi_gt
          (barSteinerSymm u hu (fun y ↦ Real.exp (-f y)))
          (barSteinerSymm_nonneg u hu _ x)

/-- Euclidean space specialization of `expNegEReal_steinerSymm_eq_barSteinerSymm`. -/
theorem theorem_c72_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsCoerciveConvexReal f) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    expNegEReal (steinerSymm u (fun y ↦ (f y : EReal)) x) =
      barSteinerSymm u hu (fun y ↦ Real.exp (-f y)) x :=
  expNegEReal_steinerSymm_eq_barSteinerSymm hf hu x

end LevelSetEquivalence

end Papers.arxiv_1403_0319
