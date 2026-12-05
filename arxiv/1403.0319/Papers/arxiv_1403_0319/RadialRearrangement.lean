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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1403_0319.BlaschkeSantaloLemmas
public import Papers.arxiv_1403_0319.Defs
public import Papers.arxiv_1403_0319.HigherDimProps
public import Papers.arxiv_1403_0319.LevelSetEquiv
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Iterated Functional Steiner Symmetrization and Radial Rearrangement Convergence

Formalization of Property 7 of Table 1 and the radial approximation step in Section 4 of Youjiang
Lin, Gangsong Leng, and Lujun Guo, *A new approach to Steiner symmetrization of coercive convex
functions* (`arXiv:1403.0319v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».seqSteinerSymmReal`: sequence of real-valued functional Steiner
  symmetrizations along unit directions `u : ℕ → E`.
- `Papers.«arxiv-1403.0319».seqSteinerSymmReal_isCoerciveConvexReal`,
  `Papers.«arxiv-1403.0319».seqSteinerSymmReal_even`,
  `Papers.«arxiv-1403.0319».seqSteinerSymmReal_eval_zero`,
  `Papers.«arxiv-1403.0319».strictSublevel_seqSteinerSymmReal`,
  `Papers.«arxiv-1403.0319».integral_exp_neg_seqSteinerSymmReal`,
  `Papers.«arxiv-1403.0319».integral_legendre_le_seqSteinerSymmReal`: structural invariants and
  monotonicity along iterated functional Steiner symmetrization.
- `Papers.«arxiv-1403.0319».exists_steinerSymm_tendsto_radial`: existence of a sequence of unit
  directions `u : ℕ → E` and a nondecreasing convex radial profile `h : ℝ → ℝ` on `[0, ∞)` such
  that `seqSteinerSymmReal u f k` converges pointwise to `h ‖·‖`, `e^{-f_k}` converges in `L¹(E)`
  to `e^{-h ‖·‖}` with `∫ e^{-h ‖·‖} = ∫ e^{-f}`, and `f_k` is uniformly bounded above on the
  closed unit ball (Table 1, Property 7).

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Table 1, Property 7 (lines 212–218): `seqSteinerSymmReal`, `exists_steinerSymm_tendsto_radial`
  - Proof of Theorem 4.1 (lines 1452–1468, eqs. (4.11)–(4.12)):
    `integral_exp_neg_seqSteinerSymmReal`, `integral_legendre_le_seqSteinerSymmReal`,
    `exists_steinerSymm_tendsto_radial`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology symmDiff

namespace Papers.arxiv_1403_0319

section RadialRearrangement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Iterated real-valued functional Steiner symmetrization along a sequence of directions
`u : ℕ → E`: step `0` is `f`, and step `k + 1` applies `steinerSymm (u k)` and extracts `.toReal`.
-/
def seqSteinerSymmReal (u : ℕ → E) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | k + 1 => fun x ↦ (steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x).toReal

@[simp]
theorem seqSteinerSymmReal_zero_step (u : ℕ → E) (f : E → ℝ) :
    seqSteinerSymmReal u f 0 = f := by rfl

@[simp]
theorem seqSteinerSymmReal_succ_step (u : ℕ → E) (f : E → ℝ) (k : ℕ) (x : E) :
    seqSteinerSymmReal u f (k + 1) x =
      (steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x).toReal := by rfl

theorem seqSteinerSymmReal_isCoerciveConvexReal {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) :
    ∀ k : ℕ, IsCoerciveConvexReal (seqSteinerSymmReal u f k)
  | 0 => by rw [seqSteinerSymmReal_zero_step]; exact hf
  | k + 1 => by
      have ih := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
      change IsCoerciveConvexReal (fun x ↦
        (steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x).toReal)
      exact (steinerSymm_isCoerciveConvex (hu k) ih.toEReal).isCoerciveConvexReal_toReal
        (steinerSymm_real_ne_top ih (hu k))

private lemma seqSteinerSymmReal_coe_eq {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) (k : ℕ) (x : E) :
    (seqSteinerSymmReal u f (k + 1) x : EReal) =
      steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x := by
  have ih := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
  rw [seqSteinerSymmReal_succ_step]
  exact EReal.coe_toReal (steinerSymm_real_ne_top ih (hu k) x)
    (steinerSymm_real_ne_bot ih (hu k) x)

theorem seqSteinerSymmReal_even {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf_even : Function.Even f) :
    ∀ k : ℕ, Function.Even (seqSteinerSymmReal u f k)
  | 0 => by rw [seqSteinerSymmReal_zero_step]; exact hf_even
  | k + 1 => fun x ↦ by
      have ih := seqSteinerSymmReal_even hu hf_even k
      have hev : Function.Even (fun y : E ↦ (seqSteinerSymmReal u f k y : EReal)) :=
        fun y ↦ congrArg ((↑) : ℝ → EReal) (ih y)
      rw [seqSteinerSymmReal_succ_step, seqSteinerSymmReal_succ_step,
        steinerSymm_even_of_even (hu k) hev x]

private lemma even_convex_min_at_zero {g : E → ℝ} (heven : Function.Even g)
    (hconv : ConvexOn ℝ univ g) (x : E) : g 0 ≤ g x := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = (0 : E) := by module
  have hj := hconv.2 (mem_univ x) (mem_univ (-x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, heven x] at hj
  simp only [smul_eq_mul] at hj
  linarith

theorem seqSteinerSymmReal_eval_zero {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) (hf_even : Function.Even f) :
    ∀ k : ℕ, seqSteinerSymmReal u f k 0 = f 0
  | 0 => by rw [seqSteinerSymmReal_zero_step]
  | k + 1 => by
      have ih_val := seqSteinerSymmReal_eval_zero hu hf hf_even k
      have ih_cc := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
      have ih_even := seqSteinerSymmReal_even hu hf_even k
      have hmin : ∀ y : E, seqSteinerSymmReal u f k 0 ≤ seqSteinerSymmReal u f k y :=
        even_convex_min_at_zero ih_even ((isCoerciveConvexReal_def _).mp ih_cc).1
      have h0 : steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) 0 =
          (f 0 : EReal) := by
        have horth0 : ⟪u k, (0 : E)⟫ = 0 := inner_zero_right (u k)
        have hsum0 : (0 : E) + (0 : ℝ) • u k = 0 := by simp
        rw [← hsum0, steinerSymm_apply_add_smul (hu k) _ horth0 0, steinerSymm1D_zero]
        apply le_antisymm
        · refine le_trans
            (iInf_le (fun s : ℝ ↦ (seqSteinerSymmReal u f k ((0 : E) + s • u k) : EReal)) 0) ?_
          simp [ih_val]
        · refine le_iInf fun s ↦ EReal.coe_le_coe_iff.mpr ?_
          rw [hsum0, ← ih_val]
          exact hmin _
      rw [seqSteinerSymmReal_succ_step, h0, EReal.toReal_coe]

theorem strictSublevel_seqSteinerSymmReal {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) (s : ℝ) :
    ∀ k : ℕ, {x : E | seqSteinerSymmReal u f k x < s} =
      TauCeti.iterateSteinerSymmetrization u hu {x : E | f x < s} k
  | 0 => by rw [seqSteinerSymmReal_zero_step, TauCeti.iterateSteinerSymmetrization_zero]
  | k + 1 => by
      have ih := strictSublevel_seqSteinerSymmReal hu hf s k
      have ih_cc := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
      rw [TauCeti.iterateSteinerSymmetrization_succ, ← ih,
        ← strictSublevel_steinerSymm_real_eq_steinerSymmetrization ih_cc (hu k) s]
      ext x
      simp only [mem_ofPred_eq, ← seqSteinerSymmReal_coe_eq hu hf k x, EReal.coe_lt_coe_iff]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_exp_neg_seqSteinerSymmReal {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) :
    ∀ k : ℕ, ∫ x : E, Real.exp (-seqSteinerSymmReal u f k x) = ∫ x : E, Real.exp (-f x)
  | 0 => by rw [seqSteinerSymmReal_zero_step]
  | k + 1 => by
      have ih := integral_exp_neg_seqSteinerSymmReal hu hf k
      have ih_cc := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
      have heq1 : (fun x : E ↦ Real.exp (-seqSteinerSymmReal u f (k + 1) x)) =
          fun x : E ↦ expNegEReal
            (steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x) := by
        ext x
        rw [← expNegEReal_coe, seqSteinerSymmReal_coe_eq hu hf k x]
      have heq2 : (fun x : E ↦ Real.exp (-seqSteinerSymmReal u f k x)) =
          fun x : E ↦ expNegEReal (seqSteinerSymmReal u f k x : EReal) := by
        ext x; rw [expNegEReal_coe]
      rw [heq1, integral_expNegEReal_steinerSymm (hu k) ih_cc.toEReal, ← heq2, ih]

theorem integral_legendre_le_seqSteinerSymmReal {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    {f : E → ℝ} (hf : IsCoerciveConvexReal f) (hf_even : Function.Even f) :
    ∀ k : ℕ, ∫ x : E, expNegEReal (legendreTransform (fun y ↦ (f y : EReal)) x) ≤
      ∫ x : E, expNegEReal
        (legendreTransform (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) x)
  | 0 => by rw [seqSteinerSymmReal_zero_step]
  | k + 1 => by
      have ih := integral_legendre_le_seqSteinerSymmReal hu hf hf_even k
      have ih_cc := seqSteinerSymmReal_isCoerciveConvexReal hu hf k
      have ih_even := seqSteinerSymmReal_even hu hf_even k
      have hstep := integral_expNegEReal_legendreTransform_le_steinerSymm (hu k) ih_even
        ((isCoerciveConvexReal_def _).mp ih_cc).1
      have hfn : (fun y : E ↦ (seqSteinerSymmReal u f (k + 1) y : EReal)) =
          steinerSymm (u k) (fun y ↦ (seqSteinerSymmReal u f k y : EReal)) := by
        ext y; exact seqSteinerSymmReal_coe_eq hu hf k y
      rw [hfn]
      exact ih.trans hstep

section NontrivialRadialLimit

variable [Nontrivial E]

/-- Equimeasurable ball radius `r(s) ≥ 0` associated to the strict sublevel set `{x | f x < s}`. -/
private def levelRadius (f : E → ℝ) (s : ℝ) : ℝ :=
  (volume.real {x : E | f x < s} / volume.real (Metric.ball (0 : E) 1)) ^
    (1 / (Module.finrank ℝ E : ℝ))

omit [Nontrivial E] in
private lemma levelRadius_nonneg (f : E → ℝ) (s : ℝ) : 0 ≤ levelRadius f s := by
  rw [levelRadius]
  exact Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _

omit [Nontrivial E] in
private lemma volume_strictSublevel_lt_top {f : E → ℝ} (hf : IsCoerciveConvexReal f) (s : ℝ) :
    volume {x : E | f x < s} < ∞ := by
  have hbdd : Bornology.IsBounded {x : E | f x < s} :=
    (((isCoerciveConvexReal_def f).mp hf).2 s).subset
      fun x (hx : f x < s) ↦ EReal.coe_le_coe_iff.mpr hx.le
  exact hbdd.measure_lt_top

private lemma volume_ball_levelRadius {f : E → ℝ} (hf : IsCoerciveConvexReal f) (s : ℝ) :
    volume (Metric.ball (0 : E) (levelRadius f s)) = volume {x : E | f x < s} := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  set v1 : ℝ≥0∞ := volume (Metric.ball (0 : E) 1)
  have hv1_pos : 0 < v1 := Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hv1_lt : v1 < ∞ := measure_ball_lt_top
  have hv1_real_pos : 0 < v1.toReal := ENNReal.toReal_pos hv1_pos.ne' hv1_lt.ne
  have hvs_lt : volume {x : E | f x < s} < ∞ := volume_strictSublevel_lt_top hf s
  rw [Measure.addHaar_ball volume (0 : E) (levelRadius_nonneg f s)]
  change ENNReal.ofReal ((levelRadius f s) ^ d) * v1 = volume {x : E | f x < s}
  have hpow : (levelRadius f s) ^ d =
      volume.real {x : E | f x < s} / v1.toReal := by
    dsimp only [levelRadius, d, v1, Measure.real]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ENNReal.toReal_nonneg hv1_real_pos.le),
      one_div_mul_cancel hd_real_pos.ne', Real.rpow_one]
  calc ENNReal.ofReal ((levelRadius f s) ^ d) * v1
      = ENNReal.ofReal (volume.real {x : E | f x < s} / v1.toReal) *
          ENNReal.ofReal v1.toReal := by
        rw [hpow]; congr 1; exact (ENNReal.ofReal_toReal hv1_lt.ne).symm
    _ = ENNReal.ofReal (volume.real {x : E | f x < s} / v1.toReal * v1.toReal) :=
        (ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hv1_real_pos.le)).symm
    _ = ENNReal.ofReal (volume.real {x : E | f x < s}) := by
        rw [div_mul_cancel₀ _ hv1_real_pos.ne']
    _ = volume {x : E | f x < s} := ENNReal.ofReal_toReal hvs_lt.ne

private lemma ball_eq_of_volume_eq {r r' : ℝ} (hr : 0 ≤ r)
    (hvol : volume (Metric.ball (0 : E) r') = volume (Metric.ball (0 : E) r)) :
    Metric.ball (0 : E) r' = Metric.ball (0 : E) r := by
  rcases le_or_gt r' 0 with hr'0 | hr'pos
  · rw [Metric.ball_eq_empty.mpr hr'0, measure_empty] at hvol
    have hr0 : r = 0 := by
      by_contra hne
      have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
      exact (Metric.measure_ball_pos volume (0 : E) hpos).ne' hvol.symm
    rw [Metric.ball_eq_empty.mpr hr'0, hr0, Metric.ball_zero]
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · exfalso
      rw [Metric.ball_zero, measure_empty] at hvol
      exact (Metric.measure_ball_pos volume (0 : E) hr'pos).ne' hvol
    · congr 1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ((volume : Measure E).addHaar_ball_lt_addHaar_ball_iff (0 : E) hr'pos.le).mpr hlt
        exact this.ne hvol
      · have := ((volume : Measure E).addHaar_ball_lt_addHaar_ball_iff (0 : E) hrpos.le).mpr hgt
        exact this.ne hvol.symm

omit [Nontrivial E] in
private lemma levelRadius_mono {f : E → ℝ} (hf : IsCoerciveConvexReal f) :
    Monotone (levelRadius f) := by
  intro s₁ s₂ hs
  have hsub : {x : E | f x < s₁} ⊆ {x : E | f x < s₂} := fun _ hx ↦ lt_of_lt_of_le hx hs
  have hle : volume.real {x : E | f x < s₁} ≤ volume.real {x : E | f x < s₂} :=
    ENNReal.toReal_mono (volume_strictSublevel_lt_top hf s₂).ne (measure_mono hsub)
  have hv1_nn : 0 ≤ volume.real (Metric.ball (0 : E) 1) := ENNReal.toReal_nonneg
  have hd_pos : (0 : ℝ) ≤ 1 / (Module.finrank ℝ E : ℝ) := by positivity
  exact Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hv1_nn)
    (div_le_div_of_nonneg_right hle hv1_nn) hd_pos

private lemma levelRadius_eq_zero_of_le {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) {s : ℝ} (hs : s ≤ f 0) : levelRadius f s = 0 := by
  have hmin : ∀ x : E, f 0 ≤ f x :=
    even_convex_min_at_zero hf_even ((isCoerciveConvexReal_def f).mp hf).1
  have hemp : {x : E | f x < s} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ not_lt_of_ge (hs.trans (hmin x)) hx
  have hd_ne : (1 : ℝ) / (Module.finrank ℝ E : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne')
  rw [levelRadius, hemp, measureReal_empty, zero_div, Real.zero_rpow hd_ne]

private lemma levelRadius_pos_of_gt {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    {s : ℝ} (hs : f 0 < s) : 0 < levelRadius f s := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hcont : Continuous f := by
    rw [← continuousOn_univ]; simpa [interior_univ] using hconv.continuousOn_interior
  have hopen : IsOpen {x : E | f x < s} := isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hs
  have hv_pos : 0 < volume {x : E | f x < s} :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) hδ_pos) (measure_mono hball)
  have hvr_pos : 0 < volume.real {x : E | f x < s} :=
    ENNReal.toReal_pos hv_pos.ne' (volume_strictSublevel_lt_top hf s).ne
  have hv1_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hd_pos : (0 : ℝ) < 1 / (Module.finrank ℝ E : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E)))
  rw [levelRadius]
  exact Real.rpow_pos_of_pos (div_pos hvr_pos hv1_pos) _

private lemma levelRadius_strictMono_of_gt {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    {s₁ s₂ : ℝ} (hs₁ : f 0 < s₁) (hs₁₂ : s₁ < s₂) :
    levelRadius f s₁ < levelRadius f s₂ := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hcont : Continuous f := by
    rw [← continuousOn_univ]; simpa [interior_univ] using hconv.continuousOn_interior
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨R, hR⟩ := (((isCoerciveConvexReal_def f).mp hf).2 s₁).subset_closedBall (0 : E)
  set T : ℝ := max R 0 + 1
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hfT : s₁ < f (T • u₀) := by
    by_contra hle; push Not at hle
    have hmem : T • u₀ ∈ Metric.closedBall (0 : E) R := hR (EReal.coe_le_coe_iff.mpr hle)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hT_pos.le, hu₀,
      mul_one] at hmem
    dsimp only [T] at hmem
    linarith [le_max_left R 0]
  have hray_cont : Continuous (fun t : ℝ ↦ f (t • u₀)) :=
    hcont.comp (continuous_id.smul continuous_const)
  have hs₁_mem : s₁ ∈ Icc (f ((0 : ℝ) • u₀)) (f (T • u₀)) := by
    rw [zero_smul]; exact ⟨hs₁.le, hfT.le⟩
  obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc hT_pos.le hray_cont.continuousOn hs₁_mem
  set p : E := t₀ • u₀
  have hfp : f p = s₁ := ht₀_eq
  set S₁ : Set E := {x : E | f x < s₁}
  set S₂ : Set E := {x : E | f x < s₂}
  have hS₁_open : IsOpen S₁ := isOpen_lt hcont continuous_const
  have hS₂_open : IsOpen S₂ := isOpen_lt hcont continuous_const
  have hS₁_conv : Convex ℝ S₁ := by simpa only [mem_univ, true_and] using hconv.convex_lt s₁
  obtain ⟨δ, hδ_pos, hball_S₂⟩ := Metric.isOpen_iff.mp hS₂_open p (by change f p < s₂; linarith)
  have hp_not : p ∉ S₁ := by change ¬ f p < s₁; linarith
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hS₁_conv hS₁_open hp_not
  have h0_S₁ : (0 : E) ∈ S₁ := hs₁
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have := hL 0 h0_S₁; rw [h0] at this; exact lt_irrefl 0 this
  set w : E := (InnerProductSpace.toDual ℝ E).symm L
  have hw_apply : ∀ x : E, L x = ⟪w, x⟫ := fun x ↦ by
    rw [← InnerProductSpace.toDual_symm_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦
    hL_ne (by ext x; rw [hw_apply, hw0, inner_zero_left, zero_apply])
  set v : E := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  set B : Set E := Metric.ball (p - (δ / 2) • v) (δ / 2)
  have hB_sub_S₂ : B ⊆ S₂ := fun y hy ↦ hball_S₂ (by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - p‖ = ‖(y - (p - (δ / 2) • v)) - (δ / 2) • v‖ := by congr 1; abel
      _ ≤ ‖y - (p - (δ / 2) • v)‖ + ‖(δ / 2) • v‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]; linarith
      _ = δ := by ring)
  have hdisj : Disjoint S₁ B := by
    rw [Set.disjoint_right]
    intro y hyB hyS₁
    have hLy : L y < L p := by
      rw [hw_apply y, hw_apply p]
      have hy_dist : ‖y - (p - (δ / 2) • v)‖ < δ / 2 := by
        simpa only [B, Metric.mem_ball, dist_eq_norm] using hyB
      have hcs : ⟪w, y - (p - (δ / 2) • v)⟫ ≤ ‖w‖ * ‖y - (p - (δ / 2) • v)‖ :=
        real_inner_le_norm _ _
      have hwv : ⟪w, v⟫ = ‖w‖ := by
        dsimp only [v]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hw_pos.ne', one_mul]
      have hid : ⟪w, y⟫ - ⟪w, p⟫ = ⟪w, y - (p - (δ / 2) • v)⟫ - (δ / 2) * ⟪w, v⟫ := by
        have h1 : y - p = (y - (p - (δ / 2) • v)) - (δ / 2) • v := by abel
        rw [← inner_sub_right, h1, inner_sub_right, inner_smul_right]
      have hlt_prod : ‖w‖ * ‖y - (p - (δ / 2) • v)‖ < ‖w‖ * (δ / 2) :=
        mul_lt_mul_of_pos_left hy_dist hw_pos
      rw [hwv] at hid
      linarith
    exact not_lt_of_ge (hL y hyS₁).le hLy
  have hS₁_sub_S₂ : S₁ ⊆ S₂ := fun _ hx ↦ lt_trans hx hs₁₂
  have hunion_le : volume S₁ + volume B ≤ volume S₂ := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono (union_subset hS₁_sub_S₂ hB_sub_S₂)
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume _ (half_pos hδ_pos)
  have hS₂_lt : volume S₂ < ∞ := volume_strictSublevel_lt_top hf s₂
  have hS₁_lt : volume S₁ < ∞ := lt_of_le_of_lt (measure_mono hS₁_sub_S₂) hS₂_lt
  have hvol_strict : volume S₁ < volume S₂ := by
    refine lt_of_lt_of_le ?_ hunion_le
    exact ENNReal.lt_add_right hS₁_lt.ne hB_pos.ne'
  have hreal_strict : volume.real S₁ < volume.real S₂ :=
    (ENNReal.toReal_lt_toReal hS₁_lt.ne hS₂_lt.ne).mpr hvol_strict
  have hv1_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hd_pos : (0 : ℝ) < 1 / (Module.finrank ℝ E : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E)))
  rw [levelRadius, levelRadius]
  exact Real.rpow_lt_rpow (div_nonneg ENNReal.toReal_nonneg hv1_pos.le)
    (div_lt_div_of_pos_right hreal_strict hv1_pos) hd_pos

private lemma levelRadius_unbounded {f : E → ℝ} (hf : IsCoerciveConvexReal f) (R : ℝ) :
    ∃ s : ℝ, R < levelRadius f s := by
  have hconv : ConvexOn ℝ univ f := ((isCoerciveConvexReal_def f).mp hf).1
  have hcont : Continuous f := by
    rw [← continuousOn_univ]; simpa [interior_univ] using hconv.continuousOn_interior
  set R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R').bddAbove_image hcont.continuousOn
  refine ⟨M + 1, ?_⟩
  have hsub : Metric.ball (0 : E) R' ⊆ {x : E | f x < M + 1} := fun x hx ↦
    lt_of_le_of_lt (hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩) (by linarith)
  have hvol_le : volume (Metric.ball (0 : E) R') ≤
      volume (Metric.ball (0 : E) (levelRadius f (M + 1))) := by
    rw [volume_ball_levelRadius hf (M + 1)]
    exact measure_mono hsub
  have hle_R' : R' ≤ levelRadius f (M + 1) := by
    by_contra hlt; push Not at hlt
    have := ((volume : Measure E).addHaar_ball_lt_addHaar_ball_iff (0 : E)
      (levelRadius_nonneg f (M + 1))).mpr hlt
    exact not_lt_of_ge hvol_le this
  have hRR' : R < R' := by dsimp only [R']; linarith [le_max_left R 0]
  exact lt_of_lt_of_le hRR' hle_R'

omit [Nontrivial E] in
private lemma cap_lemma_inner {ρ R : ℝ} (hρ0 : 0 ≤ ρ) (hρR : ρ < R) {C : Set E}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hvol : volume (Metric.ball (0 : E) R \ C) < volume (Metric.ball (0 : E) ((R - ρ) / 2))) :
    Metric.closedBall (0 : E) ρ ⊆ C := by
  intro p hp
  by_contra hp_not
  rcases C.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hsub : Metric.ball (0 : E) ((R - ρ) / 2) ⊆ Metric.ball (0 : E) R \ ∅ := by
      rw [sdiff_empty]
      exact Metric.ball_subset_ball (by linarith)
    exact not_lt_of_ge (measure_mono hsub) hvol
  · obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hC_conv hC_open hp_not
    have hL_ne : L ≠ 0 := fun h0 ↦ by
      have := hL b₀ hb₀; rw [h0] at this; exact lt_irrefl _ this
    set w : E := -(InnerProductSpace.toDual ℝ E).symm L
    have hw_apply : ∀ x : E, ⟪w, x⟫ = -L x := fun x ↦ by
      dsimp only [w]
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦
      hL_ne (ContinuousLinearMap.ext fun x ↦ by
        have h1 := hw_apply x
        rw [hw0, inner_zero_left] at h1
        simp only [zero_apply]; linarith)
    set v : E := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    have hvp : ⟪v, p⟫ ≤ ρ := by
      have h1 : ⟪v, p⟫ ≤ ‖v‖ * ‖p‖ := real_inner_le_norm v p
      have hp_norm : ‖p‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      rw [hv_norm, one_mul] at h1
      exact h1.trans hp_norm
    have hvb : ∀ b ∈ C, ⟪v, b⟫ < ⟪v, p⟫ := fun b hb ↦ by
      dsimp only [v]
      rw [inner_smul_left, RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real,
        hw_apply b, hw_apply p]
      exact mul_lt_mul_of_pos_left (neg_lt_neg (hL b hb)) (inv_pos.mpr hw_pos)
    set B : Set E := Metric.ball (((ρ + R) / 2) • v) ((R - ρ) / 2)
    have hB_sub : B ⊆ Metric.ball (0 : E) R \ C := fun y hy ↦ by
      have hy_dist : ‖y - ((ρ + R) / 2) • v‖ < (R - ρ) / 2 := by
        simpa only [B, Metric.mem_ball, dist_eq_norm] using hy
      refine ⟨?_, fun hyC ↦ ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖y‖ = ‖(y - ((ρ + R) / 2) • v) + ((ρ + R) / 2) • v‖ := by congr 1; abel
          _ ≤ ‖y - ((ρ + R) / 2) • v‖ + ‖((ρ + R) / 2) • v‖ := norm_add_le _ _
          _ < (R - ρ) / 2 + (ρ + R) / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hv_norm, mul_one]; linarith
          _ = R := by ring
      · have hvy_gt : ρ < ⟪v, y⟫ := by
          have hcs : -‖y - ((ρ + R) / 2) • v‖ ≤ ⟪v, y - ((ρ + R) / 2) • v⟫ := by
            have := abs_real_inner_le_norm v (y - ((ρ + R) / 2) • v)
            rw [hv_norm, one_mul] at this
            exact neg_le_of_abs_le this
          have hid : ⟪v, y⟫ = (ρ + R) / 2 + ⟪v, y - ((ρ + R) / 2) • v⟫ := by
            have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
            calc ⟪v, y⟫ = ⟪v, ((ρ + R) / 2) • v + (y - ((ρ + R) / 2) • v)⟫ := by congr 1; abel
              _ = _ := by rw [inner_add_right, inner_smul_right, hvv, mul_one]
          linarith
        exact not_lt_of_ge (hvp.trans hvy_gt.le) (hvb y hyC)
    have hB_vol : volume B = volume (Metric.ball (0 : E) ((R - ρ) / 2)) :=
      Measure.addHaar_ball_center volume _ _
    exact not_lt_of_ge (hB_vol ▸ measure_mono hB_sub) hvol

omit [Nontrivial E] in
private lemma cap_lemma_outer {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) {C : Set E}
    (hC_conv : Convex ℝ C) (hC_ball : Metric.ball (0 : E) (r / 2) ⊆ C)
    (hvol : volume (C \ Metric.ball (0 : E) r) <
      volume (Metric.ball (0 : E) (min ((1 - (r + R) / (2 * R)) * (r / 2)) ((R - r) / 2)))) :
    C ⊆ Metric.ball (0 : E) R := by
  set θ : ℝ := (r + R) / (2 * R)
  set δ : ℝ := min ((1 - θ) * (r / 2)) ((R - r) / 2)
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hθ0 : 0 < θ := div_pos (by linarith) (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1θ_pos : 0 < 1 - θ := by linarith
  intro x hxC
  by_contra hx_not
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx_not
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR0 hx_not
  have h0C : (0 : E) ∈ C := hC_ball (Metric.mem_ball_self (half_pos hr0))
  set x' : E := (R / ‖x‖) • x
  have hx'C : x' ∈ C := by
    have hdiv_le : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr hx_not
    have hcomb : (1 - R / ‖x‖) • (0 : E) + (R / ‖x‖) • x = x' := by simp [x']
    rw [← hcomb]
    exact hC_conv h0C hxC (sub_nonneg.mpr hdiv_le) (div_nonneg hR0.le hx_pos.le) (by ring)
  have hx'_norm : ‖x'‖ = R := by
    dsimp only [x']
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR0.le hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
  set B : Set E := Metric.ball (θ • x') δ
  have hB_sub : B ⊆ C \ Metric.ball (0 : E) r := fun y hy ↦ by
    have hy_dist : ‖y - θ • x'‖ < δ := by simpa only [B, Metric.mem_ball, dist_eq_norm] using hy
    refine ⟨?_, ?_⟩
    · set z : E := (1 / (1 - θ)) • (y - θ • x')
      have hz_norm : ‖z‖ < r / 2 := by
        dsimp only [z]
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr h1θ_pos.le)]
        have hδ1 : δ ≤ (1 - θ) * (r / 2) := min_le_left _ _
        have hlt := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy_dist hδ1) (one_div_pos.mpr h1θ_pos)
        rwa [← mul_assoc, one_div_mul_cancel h1θ_pos.ne', one_mul] at hlt
      have hzC : z ∈ C := hC_ball (by simpa [Metric.mem_ball, dist_zero_right] using hz_norm)
      have hcomb : (1 - θ) • z + θ • x' = y := by
        dsimp only [z]
        rw [smul_smul, mul_one_div_cancel h1θ_pos.ne', one_smul, sub_add_cancel]
      rw [← hcomb]
      exact hC_conv hzC hx'C h1θ_pos.le hθ0.le (by ring)
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have htri : ‖θ • x'‖ ≤ ‖y‖ + ‖y - θ • x'‖ := by
        calc ‖θ • x'‖ = ‖y - (y - θ • x')‖ := by congr 1; abel
          _ ≤ ‖y‖ + ‖y - θ • x'‖ := norm_sub_le _ _
      have hθx' : ‖θ • x'‖ = (r + R) / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hθ0.le, hx'_norm]
        dsimp only [θ]; field_simp [hR0.ne']
      have hδ2 : δ ≤ (R - r) / 2 := min_le_right _ _
      linarith
  have hB_vol : volume B = volume (Metric.ball (0 : E) δ) :=
    Measure.addHaar_ball_center volume _ _
  exact not_lt_of_ge (hB_vol ▸ measure_mono hB_sub) hvol

private lemma exists_directions_finset_symmDiff_lt {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (enum : ℕ → ℚ) (e₀ : ℕ → E) (he₀ : ∀ k, ‖e₀ k‖ = 1) (N : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ m : ℕ, ∃ (e' : ℕ → E) (he' : ∀ k, ‖e' k‖ = 1) (M : ℕ),
      ∀ j < m,
        volume (TauCeti.iterateSteinerSymmetrization e' he'
          (TauCeti.iterateSteinerSymmetrization e₀ he₀ {x : E | f x < (enum j : ℝ)} N) M ∆
          Metric.ball (0 : E) (levelRadius f (enum j : ℝ))) < ε
  | 0 => by
      obtain ⟨u₁, hu₁⟩ := exists_norm_eq E zero_le_one
      exact ⟨fun _ ↦ u₁, fun _ ↦ hu₁, 0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | m + 1 => by
      obtain ⟨e₁, he₁, M₁, hM₁⟩ :=
        exists_directions_finset_symmDiff_lt hf enum e₀ he₀ N hε m
      have hconv_m : Convex ℝ {x : E | f x < (enum m : ℝ)} := by
        simpa only [mem_univ, true_and] using
          ((isCoerciveConvexReal_def f).mp hf).1.convex_lt (enum m : ℝ)
      have hnm₀ : NullMeasurableSet {x : E | f x < (enum m : ℝ)} volume :=
        hconv_m.nullMeasurableSet volume
      set A₀ : Set E := TauCeti.iterateSteinerSymmetrization e₀ he₀ {x : E | f x < (enum m : ℝ)} N
      set A₁ : Set E := TauCeti.iterateSteinerSymmetrization e₁ he₁ A₀ M₁
      have hA₁_nm : NullMeasurableSet A₁ volume :=
        TauCeti.nullMeasurableSet_iterateSteinerSymmetrization e₁ he₁
          (TauCeti.nullMeasurableSet_iterateSteinerSymmetrization e₀ he₀ hnm₀ N) M₁
      have hA₁_vol : volume A₁ = volume {x : E | f x < (enum m : ℝ)} :=
        (TauCeti.volume_iterateSteinerSymmetrization e₁ he₁
          (TauCeti.nullMeasurableSet_iterateSteinerSymmetrization e₀ he₀ hnm₀ N) M₁).trans
          (TauCeti.volume_iterateSteinerSymmetrization e₀ he₀ hnm₀ N)
      have hA₁_fin : volume A₁ ≠ ∞ := hA₁_vol ▸ (volume_strictSublevel_lt_top hf (enum m : ℝ)).ne
      obtain ⟨r', hr'_vol, e₂, he₂, htend⟩ :=
        hA₁_nm.exists_tendsto_volume_iterateSteinerSymmetrization_symmDiff_ball hA₁_fin
      have hball_eq : Metric.ball (0 : E) r' = Metric.ball (0 : E) (levelRadius f (enum m : ℝ)) :=
        ball_eq_of_volume_eq (levelRadius_nonneg f (enum m : ℝ))
          (hr'_vol.trans (hA₁_vol.trans (volume_ball_levelRadius hf (enum m : ℝ)).symm))
      rw [hball_eq] at htend
      obtain ⟨M₂, hM₂⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
      obtain ⟨e', he', _, hsplice⟩ :=
        TauCeti.exists_iterateSteinerSymmetrization_add_eq e₁ he₁ M₁ e₂ he₂
      refine ⟨e', he', M₁ + M₂, fun j hj ↦ ?_⟩
      rw [hsplice]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · set B_j : Set E := Metric.ball (0 : E) (levelRadius f (enum j : ℝ))
        have hconv_j : Convex ℝ {x : E | f x < (enum j : ℝ)} := by
          simpa only [mem_univ, true_and] using
            ((isCoerciveConvexReal_def f).mp hf).1.convex_lt (enum j : ℝ)
        have hAj_nm : NullMeasurableSet
            (TauCeti.iterateSteinerSymmetrization e₁ he₁
              (TauCeti.iterateSteinerSymmetrization e₀ he₀ {x : E | f x < (enum j : ℝ)} N) M₁)
            volume :=
          TauCeti.nullMeasurableSet_iterateSteinerSymmetrization e₁ he₁
            (TauCeti.nullMeasurableSet_iterateSteinerSymmetrization e₀ he₀
              (hconv_j.nullMeasurableSet volume) N) M₁
        have hcontract := TauCeti.volume_iterateSteinerSymmetrization_symmDiff_le e₂ he₂
          hAj_nm measurableSet_ball.nullMeasurableSet M₂ (u := B_j)
        rw [TauCeti.iterateSteinerSymmetrization_ball_zero] at hcontract
        exact lt_of_le_of_lt hcontract (hM₁ j hlt)
      · exact hM₂

private lemma exists_simultaneous_rat_steinerSymm {f : E → ℝ} (hf : IsCoerciveConvexReal f) :
    ∃ u : ℕ → E, (∀ k, ‖u k‖ = 1) ∧
      ∀ q : ℚ,
        Tendsto (fun k ↦ volume ({x : E | seqSteinerSymmReal u f k x < (q : ℝ)} ∆
          Metric.ball (0 : E) (levelRadius f (q : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat ℚ
  let D := {e : ℕ → E // ∀ k, ‖e k‖ = 1}
  have hstep_ex (p : D × ℕ) (m : ℕ) :
      ∃ (e' : D) (M : ℕ),
        ∀ j < m + 1,
          volume (TauCeti.iterateSteinerSymmetrization e'.1 e'.2
            (TauCeti.iterateSteinerSymmetrization p.1.1 p.1.2 {x : E | f x < (enum j : ℝ)} p.2) M ∆
            Metric.ball (0 : E) (levelRadius f (enum j : ℝ))) < ((m : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨e', he', M, hM⟩ := exists_directions_finset_symmDiff_lt hf enum p.1.1 p.1.2 p.2
      (show (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ from ENNReal.inv_pos.mpr (by simp)) (m + 1)
    exact ⟨⟨e', he'⟩, M, hM⟩
  choose f_dir M_len hf_dir using hstep_ex
  have hsplice_ex (e : D) (N : ℕ) (e' : D) :
      ∃ e'' : D, (∀ k < N, e''.1 k = e.1 k) ∧
        ∀ (s : Set E) (m : ℕ),
          TauCeti.iterateSteinerSymmetrization e''.1 e''.2 s (N + m) =
            TauCeti.iterateSteinerSymmetrization e'.1 e'.2
              (TauCeti.iterateSteinerSymmetrization e.1 e.2 s N) m := by
    obtain ⟨e'', he'', h₁, h₂⟩ :=
      TauCeti.exists_iterateSteinerSymmetrization_add_eq e.1 e.2 N e'.1 e'.2
    exact ⟨⟨e'', he''⟩, h₁, h₂⟩
  choose splice hsplice_lt hsplice_add using hsplice_ex
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
  let step : ℕ → D × ℕ → D × ℕ := fun m p ↦
    (splice p.1 p.2 (f_dir p m), p.2 + M_len p m + 1)
  let σ : ℕ → D × ℕ := fun m ↦
    Nat.rec (motive := fun _ ↦ D × ℕ) (⟨fun _ ↦ u₀, fun _ ↦ hu₀⟩, 0) (fun m p ↦ step m p) m
  have hσ (m : ℕ) : σ (m + 1) = step m (σ m) := rfl
  have hN_strict : StrictMono (fun m ↦ (σ m).2) := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hσ]; dsimp only [step]; omega
  let u : ℕ → E := fun k ↦ (σ (k + 1)).1.1 k
  have hu : ∀ k, ‖u k‖ = 1 := fun k ↦ (σ (k + 1)).1.2 k
  have hu_agree : ∀ (m k : ℕ), k < (σ m).2 → (σ m).1.1 k = u k := by
    have hpair : ∀ (a b : ℕ), a ≤ b → ∀ k < (σ a).2, (σ b).1.1 k = (σ a).1.1 k := by
      intro a b hab
      induction hab with
      | refl => intro _ _; rfl
      | @step c hac ih =>
        intro k hk
        have hkc : k < (σ c).2 := lt_of_lt_of_le hk (hN_strict.monotone hac)
        rw [hσ c, hsplice_lt (σ c).1 (σ c).2 (f_dir (σ c) c) k hkc, ih k hk]
    intro m k hk
    dsimp only [u]
    rcases le_total m (k + 1) with hle | hge
    · exact (hpair m (k + 1) hle k hk).symm
    · exact hpair (k + 1) m hge k (lt_of_lt_of_le (Nat.lt_succ_self k) (hN_strict.id_le _))
  refine ⟨u, hu, fun q ↦ ?_⟩
  obtain ⟨j₀, rfl⟩ := henum q
  simp_rw [strictSublevel_seqSteinerSymmReal hu hf (enum j₀ : ℝ)]
  have hconv_q : Convex ℝ {x : E | f x < (enum j₀ : ℝ)} := by
    simpa only [mem_univ, true_and] using
      ((isCoerciveConvexReal_def f).mp hf).1.convex_lt (enum j₀ : ℝ)
  have hnm_q : NullMeasurableSet {x : E | f x < (enum j₀ : ℝ)} volume :=
    hconv_q.nullMeasurableSet volume
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  obtain ⟨m₁, hm₁⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  set m : ℕ := max j₀ m₁
  refine ⟨(σ (m + 1)).2, fun k hk ↦ ?_⟩
  have hstage : volume (TauCeti.iterateSteinerSymmetrization u hu
      {x : E | f x < (enum j₀ : ℝ)} (σ (m + 1)).2 ∆
      Metric.ball (0 : E) (levelRadius f (enum j₀ : ℝ))) < ((m : ℝ≥0∞) + 1)⁻¹ := by
    have hcongr := TauCeti.iterateSteinerSymmetrization_congr u hu (σ (m + 1)).1.2
      {x : E | f x < (enum j₀ : ℝ)} (n := (σ (m + 1)).2) (fun i hi ↦ (hu_agree (m + 1) i hi).symm)
    rw [hcongr, hσ m]
    dsimp only [step]
    rw [add_assoc, hsplice_add]
    have hanti := TauCeti.antitone_volume_iterateSteinerSymmetrization_symmDiff_ball
      (f_dir (σ m) m).1 (f_dir (σ m) m).2
      (TauCeti.nullMeasurableSet_iterateSteinerSymmetrization (σ m).1.1 (σ m).1.2 hnm_q (σ m).2)
      (levelRadius f (enum j₀ : ℝ)) (Nat.le_succ (M_len (σ m) m))
    exact lt_of_le_of_lt hanti (hf_dir (σ m) m j₀ (Nat.lt_succ_of_le (le_max_left j₀ m₁)))
  calc volume (TauCeti.iterateSteinerSymmetrization u hu {x : E | f x < (enum j₀ : ℝ)} k ∆
          Metric.ball (0 : E) (levelRadius f (enum j₀ : ℝ)))
      ≤ volume (TauCeti.iterateSteinerSymmetrization u hu
          {x : E | f x < (enum j₀ : ℝ)} (σ (m + 1)).2 ∆
          Metric.ball (0 : E) (levelRadius f (enum j₀ : ℝ))) :=
        TauCeti.antitone_volume_iterateSteinerSymmetrization_symmDiff_ball u hu hnm_q _ hk
    _ ≤ ((m : ℝ≥0∞) + 1)⁻¹ := hstage.le
    _ ≤ (m₁ : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr
        (le_trans (Nat.cast_le.mpr (le_max_right j₀ m₁)) le_self_add)
    _ ≤ ε := hm₁.le

/-- Radial rearrangement profile `h(ρ) = inf {s ∈ ℝ | max(ρ, 0) < r(s)}`. -/
private def radialProfile (f : E → ℝ) (ρ : ℝ) : ℝ :=
  sInf {s : ℝ | max ρ 0 < levelRadius f s}

private lemma radialProfile_set_nonempty {f : E → ℝ} (hf : IsCoerciveConvexReal f) (ρ : ℝ) :
    {s : ℝ | max ρ 0 < levelRadius f s}.Nonempty :=
  levelRadius_unbounded hf (max ρ 0)

private lemma radialProfile_set_bddBelow {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) (ρ : ℝ) :
    BddBelow {s : ℝ | max ρ 0 < levelRadius f s} := by
  refine ⟨f 0, fun s hs ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have h0 := levelRadius_eq_zero_of_le hf hf_even hlt.le
  change max ρ 0 < levelRadius f s at hs
  rw [h0] at hs
  exact not_lt_of_ge (le_max_right ρ 0) hs

private lemma f_zero_le_radialProfile {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) (ρ : ℝ) : f 0 ≤ radialProfile f ρ :=
  le_csInf (radialProfile_set_nonempty hf ρ) fun s hs ↦ by
    by_contra hlt; push Not at hlt
    have h0 := levelRadius_eq_zero_of_le hf hf_even hlt.le
    change max ρ 0 < levelRadius f s at hs
    rw [h0] at hs
    exact not_lt_of_ge (le_max_right ρ 0) hs

private lemma radialProfile_monotoneOn (f : E → ℝ) (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) : MonotoneOn (radialProfile f) (Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hle
  rw [radialProfile, radialProfile, max_eq_left hρ₁, max_eq_left hρ₂]
  exact csInf_le_csInf (by simpa [max_eq_left hρ₁] using radialProfile_set_bddBelow hf hf_even ρ₁)
    (by simpa [max_eq_left hρ₂] using radialProfile_set_nonempty hf ρ₂)
    (fun s (hs : ρ₂ < levelRadius f s) ↦ lt_of_le_of_lt hle hs)

private lemma tendsto_seqSteinerSymmReal_radialProfile {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) {u : ℕ → E} (hu : ∀ k, ‖u k‖ = 1)
    (hrat : ∀ q : ℚ, Tendsto (fun k ↦ volume ({x : E | seqSteinerSymmReal u f k x < (q : ℝ)} ∆
      Metric.ball (0 : E) (levelRadius f (q : ℝ)))) atTop (𝓝 0))
    (x : E) :
    Tendsto (fun k ↦ seqSteinerSymmReal u f k x) atTop (𝓝 (radialProfile f ‖x‖)) := by
  set ρ : ℝ := ‖x‖
  have hρ_nn : 0 ≤ ρ := norm_nonneg x
  set hval : ℝ := radialProfile f ρ
  have hopen_fk : ∀ (k : ℕ) (s : ℝ), IsOpen {y : E | seqSteinerSymmReal u f k y < s} :=
    fun k s ↦ by
      have hconv_k := ((isCoerciveConvexReal_def _).mp
        (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1
      have hcont_k : Continuous (seqSteinerSymmReal u f k) := by
        rw [← continuousOn_univ]; simpa [interior_univ] using hconv_k.continuousOn_interior
      exact isOpen_lt hcont_k continuous_const
  have hconv_fk : ∀ (k : ℕ) (s : ℝ), Convex ℝ {y : E | seqSteinerSymmReal u f k y < s} :=
    fun k s ↦ by
      simpa only [mem_univ, true_and] using
        ((isCoerciveConvexReal_def _).mp
          (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1.convex_lt s
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hupper : ∀ᶠ k in atTop, seqSteinerSymmReal u f k x < hval + ε := by
    have hlt_inf : radialProfile f ρ < hval + ε / 2 := by dsimp only [hval]; linarith
    obtain ⟨s, hs_mem, hs_lt⟩ :=
      exists_lt_of_csInf_lt (radialProfile_set_nonempty hf ρ) hlt_inf
    change max ρ 0 < levelRadius f s at hs_mem
    rw [max_eq_left hρ_nn] at hs_mem
    obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (show s < hval + ε by linarith)
    have hρ_lt_q : ρ < levelRadius f (q : ℝ) :=
      lt_of_lt_of_le hs_mem (levelRadius_mono hf hsq.le)
    set v₀ : ℝ≥0∞ := volume (Metric.ball (0 : E) ((levelRadius f (q : ℝ) - ρ) / 2))
    have hv₀_pos : 0 < v₀ := Metric.measure_ball_pos volume (0 : E) (by linarith)
    filter_upwards [(hrat q).eventually (Iio_mem_nhds hv₀_pos)] with k hk
    have hdiff_lt : volume (Metric.ball (0 : E) (levelRadius f (q : ℝ)) \
        {y : E | seqSteinerSymmReal u f k y < (q : ℝ)}) < v₀ :=
      lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inr hz) hk
    have hsub := cap_lemma_inner hρ_nn hρ_lt_q (hopen_fk k (q : ℝ)) (hconv_fk k (q : ℝ)) hdiff_lt
    have hx_in : x ∈ {y : E | seqSteinerSymmReal u f k y < (q : ℝ)} :=
      hsub (by simp [Metric.mem_closedBall, dist_zero_right, ρ])
    exact lt_trans hx_in hq_lt
  have hlower : ∀ᶠ k in atTop, hval - ε < seqSteinerSymmReal u f k x := by
    by_cases hf0 : hval - ε < f 0
    · refine Eventually.of_forall fun k ↦ lt_of_lt_of_le hf0 ?_
      rw [← seqSteinerSymmReal_eval_zero hu hf hf_even k]
      exact even_convex_min_at_zero (seqSteinerSymmReal_even hu hf_even k)
        ((isCoerciveConvexReal_def _).mp (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1 x
    · push Not at hf0
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show hval - ε < hval - ε / 2 by linarith)
      set s' : ℝ := hval - ε / 4
      have hf0_lt_q : f 0 < (q : ℝ) := lt_of_le_of_lt hf0 hq1
      have hq_lt_s' : (q : ℝ) < s' := by dsimp only [s']; linarith
      have hs'_lt_h : s' < radialProfile f ρ := by dsimp only [s', hval]; linarith
      have hs'_le_ρ : levelRadius f s' ≤ ρ := by
        by_contra hgt; push Not at hgt
        have hmem : s' ∈ {s : ℝ | max ρ 0 < levelRadius f s} := by
          change max ρ 0 < levelRadius f s'; rwa [max_eq_left hρ_nn]
        exact not_lt_of_ge (csInf_le (radialProfile_set_bddBelow hf hf_even ρ) hmem) hs'_lt_h
      have hrq_pos : 0 < levelRadius f (q : ℝ) := levelRadius_pos_of_gt hf hf0_lt_q
      have hrq_lt_ρ : levelRadius f (q : ℝ) < ρ :=
        lt_of_lt_of_le (levelRadius_strictMono_of_gt hf hf0_lt_q hq_lt_s') hs'_le_ρ
      set R_mid : ℝ := (levelRadius f (q : ℝ) + ρ) / 2
      have hrq_lt_mid : levelRadius f (q : ℝ) < R_mid := by dsimp only [R_mid]; linarith
      have hmid_lt_ρ : R_mid < ρ := by dsimp only [R_mid]; linarith
      set rq : ℝ := levelRadius f (q : ℝ)
      set v_in : ℝ≥0∞ := volume (Metric.ball (0 : E) ((rq - rq / 2) / 2))
      have hv_in_pos : 0 < v_in := Metric.measure_ball_pos volume (0 : E) (by linarith)
      set θ : ℝ := (rq + R_mid) / (2 * R_mid)
      have hR_mid_pos : 0 < R_mid := lt_trans hrq_pos hrq_lt_mid
      have h1θ_pos : 0 < 1 - θ := by
        have : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      set δ_out : ℝ := min ((1 - θ) * (rq / 2)) ((R_mid - rq) / 2)
      have hδ_out_pos : 0 < δ_out := lt_min (by positivity) (by linarith)
      set v_out : ℝ≥0∞ := volume (Metric.ball (0 : E) δ_out)
      have hv_out_pos : 0 < v_out := Metric.measure_ball_pos volume (0 : E) hδ_out_pos
      filter_upwards [(hrat q).eventually (Iio_mem_nhds (lt_min hv_in_pos hv_out_pos))] with k hk
      have hk_in : volume (Metric.ball (0 : E) rq \
          {y : E | seqSteinerSymmReal u f k y < (q : ℝ)}) < v_in :=
        lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inr hz)
          (lt_of_lt_of_le hk (min_le_left _ _))
      have hk_out : volume ({y : E | seqSteinerSymmReal u f k y < (q : ℝ)} \
          Metric.ball (0 : E) rq) < v_out :=
        lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inl hz) (lt_of_lt_of_le hk (min_le_right _ _))
      have hball_in : Metric.ball (0 : E) (rq / 2) ⊆
          {y : E | seqSteinerSymmReal u f k y < (q : ℝ)} :=
        Metric.ball_subset_closedBall.trans
          (cap_lemma_inner (half_pos hrq_pos).le (by linarith) (hopen_fk k (q : ℝ))
            (hconv_fk k (q : ℝ)) hk_in)
      have hsub_out : {y : E | seqSteinerSymmReal u f k y < (q : ℝ)} ⊆
          Metric.ball (0 : E) R_mid :=
        cap_lemma_outer hrq_pos hrq_lt_mid (hconv_fk k (q : ℝ)) hball_in hk_out
      have hx_not : x ∉ {y : E | seqSteinerSymmReal u f k y < (q : ℝ)} := fun hx_mem ↦ by
        have hx_ball := hsub_out hx_mem
        rw [Metric.mem_ball, dist_zero_right] at hx_ball
        linarith
      have hge_q : (q : ℝ) ≤ seqSteinerSymmReal u f k x := not_lt.mp hx_not
      linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hupper.and hlower)
  refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hu_k, hl_k⟩ := hK k hk
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Property 7 of Table 1 (`new3.tex`, lines 212–218 and 1463–1468): for any real-valued even
coercive convex function `f : E → ℝ` on a nontrivial finite-dimensional real inner product space,
there exist unit directions `u : ℕ → E` and a nondecreasing convex function `h : ℝ → ℝ` on
`[0, ∞)` with `∫_0^∞ e^{-h(t)} dt < ∞`, plus uniform ball/linear bounds along the iterates
`f_k = seqSteinerSymmReal u f k`, such that `f_k x → h ‖x‖` everywhere, `e^{-f_k} → e^{-h ‖·‖}`
in `L¹(E)`, and `∫ e^{-h ‖·‖} = ∫ e^{-f}`. -/
theorem exists_steinerSymm_tendsto_radial {f : E → ℝ} (hf : IsCoerciveConvexReal f)
    (hf_even : Function.Even f) :
    ∃ u : ℕ → E, (∀ k, ‖u k‖ = 1) ∧ ∃ h : ℝ → ℝ,
      MonotoneOn h (Ici 0) ∧
      ConvexOn ℝ (Ici 0) h ∧
      IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0) ∧
      (∀ x : E, Tendsto (fun k ↦ seqSteinerSymmReal u f k x) atTop (𝓝 (h ‖x‖))) ∧
      Tendsto (fun k ↦ ∫ x : E, |Real.exp (-seqSteinerSymmReal u f k x) - Real.exp (-h ‖x‖)|)
        atTop (𝓝 0) ∧
      (∫ x : E, Real.exp (-h ‖x‖) = ∫ x : E, Real.exp (-f x)) ∧
      (∃ (N₁ : ℕ) (M₁ : ℝ), ∀ k ≥ N₁, ∀ x ∈ Metric.closedBall (0 : E) 1,
        seqSteinerSymmReal u f k x ≤ M₁) := by
  obtain ⟨u, hu, hrat⟩ := exists_simultaneous_rat_steinerSymm hf
  set h : ℝ → ℝ := radialProfile f
  have hpt : ∀ x : E, Tendsto (fun k ↦ seqSteinerSymmReal u f k x) atTop (𝓝 (h ‖x‖)) :=
    tendsto_seqSteinerSymmReal_radialProfile hf hf_even hu hrat
  have hh_mono : MonotoneOn h (Ici 0) := radialProfile_monotoneOn f hf hf_even
  have hrad_conv : ConvexOn ℝ univ (fun x : E ↦ h ‖x‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hfk_ineq : ∀ k : ℕ,
        seqSteinerSymmReal u f k (a • x + b • y) ≤
          a * seqSteinerSymmReal u f k x + b * seqSteinerSymmReal u f k y := fun k ↦ by
      simpa only [smul_eq_mul] using
        ((isCoerciveConvexReal_def _).mp
          (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1.2
          (mem_univ x) (mem_univ y) ha hb hab
    exact le_of_tendsto_of_tendsto (hpt (a • x + b • y))
      (((hpt x).const_mul a).add ((hpt y).const_mul b))
      (Eventually.of_forall hfk_ineq)
  have hh_conv : ConvexOn ℝ (Ici 0) h := by
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
    refine ⟨convex_Ici 0, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
    change 0 ≤ r₁ at hr₁
    change 0 ≤ r₂ at hr₂
    have h1 : ‖(a * r₁ + b * r₂) • u₀‖ = a * r₁ + b * r₂ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu₀, mul_one]
    have h2 : ‖r₁ • u₀‖ = r₁ := by rw [norm_smul, Real.norm_of_nonneg hr₁, hu₀, mul_one]
    have h3 : ‖r₂ • u₀‖ = r₂ := by rw [norm_smul, Real.norm_of_nonneg hr₂, hu₀, mul_one]
    have hcomb : (a * r₁ + b * r₂) • u₀ = a • (r₁ • u₀) + b • (r₂ • u₀) := by module
    have hj := hrad_conv.2 (mem_univ (r₁ • u₀)) (mem_univ (r₂ • u₀)) ha hb hab
    simp only [smul_eq_mul] at hj ⊢
    rw [← hcomb, h1, h2, h3] at hj
    exact hj
  obtain ⟨s₁, hs₁_gt⟩ := levelRadius_unbounded hf 1
  obtain ⟨q₁, hq₁_gt, _⟩ := exists_rat_btwn (show s₁ < s₁ + 1 by linarith)
  have hrq₁ : 1 < levelRadius f (q₁ : ℝ) := lt_of_lt_of_le hs₁_gt (levelRadius_mono hf hq₁_gt.le)
  have hopen_fk : ∀ (k : ℕ) (s : ℝ), IsOpen {y : E | seqSteinerSymmReal u f k y < s} :=
    fun k s ↦ by
      have hconv_k := ((isCoerciveConvexReal_def _).mp
        (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1
      have hcont_k : Continuous (seqSteinerSymmReal u f k) := by
        rw [← continuousOn_univ]; simpa [interior_univ] using hconv_k.continuousOn_interior
      exact isOpen_lt hcont_k continuous_const
  have hconv_fk : ∀ (k : ℕ) (s : ℝ), Convex ℝ {y : E | seqSteinerSymmReal u f k y < s} :=
    fun k s ↦ by
      simpa only [mem_univ, true_and] using
        ((isCoerciveConvexReal_def _).mp
          (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1.convex_lt s
  set v₁ : ℝ≥0∞ := volume (Metric.ball (0 : E) ((levelRadius f (q₁ : ℝ) - 1) / 2))
  have hv₁_pos : 0 < v₁ := Metric.measure_ball_pos volume (0 : E) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hrat q₁).eventually (Iio_mem_nhds hv₁_pos))
  have hball_N₁ : ∀ k ≥ N₁, Metric.closedBall (0 : E) 1 ⊆
      {y : E | seqSteinerSymmReal u f k y < (q₁ : ℝ)} := fun k hk ↦
    cap_lemma_inner zero_le_one hrq₁ (hopen_fk k (q₁ : ℝ)) (hconv_fk k (q₁ : ℝ))
      (lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inr hz) (hN₁ k hk))
  have hf0_lt_q₁ : f 0 < (q₁ : ℝ) := by
    have h0_in := hball_N₁ N₁ le_rfl (Metric.mem_closedBall_self zero_le_one)
    change seqSteinerSymmReal u f N₁ 0 < (q₁ : ℝ) at h0_in
    rwa [seqSteinerSymmReal_eval_zero hu hf hf_even N₁] at h0_in
  obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (show (q₁ : ℝ) + 1 < (q₁ : ℝ) + 2 by linarith)
  have hf0_lt_q₂ : f 0 < (q₂ : ℝ) := by linarith
  set rq₂ : ℝ := levelRadius f (q₂ : ℝ)
  have hrq₂_pos : 0 < rq₂ := levelRadius_pos_of_gt hf hf0_lt_q₂
  set R₂ : ℝ := rq₂ + 1
  have hrq₂_lt_R₂ : rq₂ < R₂ := by dsimp only [R₂]; linarith
  have hR₂_pos : 0 < R₂ := lt_trans hrq₂_pos hrq₂_lt_R₂
  set v₂_in : ℝ≥0∞ := volume (Metric.ball (0 : E) ((rq₂ - rq₂ / 2) / 2))
  have hv₂_in_pos : 0 < v₂_in := Metric.measure_ball_pos volume (0 : E) (by linarith)
  set θ₂ : ℝ := (rq₂ + R₂) / (2 * R₂)
  have h1θ₂_pos : 0 < 1 - θ₂ := by
    have : θ₂ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  set δ₂ : ℝ := min ((1 - θ₂) * (rq₂ / 2)) ((R₂ - rq₂) / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by linarith)
  set v₂_out : ℝ≥0∞ := volume (Metric.ball (0 : E) δ₂)
  have hv₂_out_pos : 0 < v₂_out := Metric.measure_ball_pos volume (0 : E) hδ₂_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hrat q₂).eventually (Iio_mem_nhds (lt_min hv₂_in_pos hv₂_out_pos)))
  have hout_N₂ : ∀ k ≥ N₂, ∀ y : E, R₂ ≤ ‖y‖ → (q₂ : ℝ) ≤ seqSteinerSymmReal u f k y := by
    intro k hk y hy
    have hk_all := hN₂ k hk
    have hk_in : volume (Metric.ball (0 : E) rq₂ \
        {z : E | seqSteinerSymmReal u f k z < (q₂ : ℝ)}) < v₂_in :=
      lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inr hz)
        (lt_of_lt_of_le hk_all (min_le_left _ _))
    have hk_out : volume ({z : E | seqSteinerSymmReal u f k z < (q₂ : ℝ)} \
        Metric.ball (0 : E) rq₂) < v₂_out :=
      lt_of_le_of_lt (measure_mono fun _ hz ↦ Or.inl hz)
        (lt_of_lt_of_le hk_all (min_le_right _ _))
    have hball_in : Metric.ball (0 : E) (rq₂ / 2) ⊆
        {z : E | seqSteinerSymmReal u f k z < (q₂ : ℝ)} :=
      Metric.ball_subset_closedBall.trans
        (cap_lemma_inner (half_pos hrq₂_pos).le (by linarith) (hopen_fk k (q₂ : ℝ))
          (hconv_fk k (q₂ : ℝ)) hk_in)
    have hsub_out : {z : E | seqSteinerSymmReal u f k z < (q₂ : ℝ)} ⊆ Metric.ball (0 : E) R₂ :=
      cap_lemma_outer hrq₂_pos hrq₂_lt_R₂ (hconv_fk k (q₂ : ℝ)) hball_in hk_out
    by_contra hlt; push Not at hlt
    have hy_ball := hsub_out hlt
    rw [Metric.mem_ball, dist_zero_right] at hy_ball
    linarith
  set α : ℝ := ((q₂ : ℝ) - f 0) / R₂
  have hα_pos : 0 < α := div_pos (by linarith) hR₂_pos
  set β : ℝ := f 0 - α * R₂
  have hunif_lin : ∀ k ≥ N₂, ∀ x : E, α * ‖x‖ + β ≤ seqSteinerSymmReal u f k x := by
    intro k hk x
    by_cases hxR : ‖x‖ ≤ R₂
    · have hmin : f 0 ≤ seqSteinerSymmReal u f k x := by
        rw [← seqSteinerSymmReal_eval_zero hu hf hf_even k]
        exact even_convex_min_at_zero (seqSteinerSymmReal_even hu hf_even k)
          ((isCoerciveConvexReal_def _).mp (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1 x
      have hmul : α * ‖x‖ ≤ α * R₂ := mul_le_mul_of_nonneg_left hxR hα_pos.le
      dsimp only [β]; linarith
    · push Not at hxR
      have hx_pos : 0 < ‖x‖ := lt_trans hR₂_pos hxR
      set τ : ℝ := R₂ / ‖x‖
      have hτ_pos : 0 < τ := div_pos hR₂_pos hx_pos
      have hτ_lt : τ < 1 := (div_lt_one hx_pos).mpr hxR
      set y : E := τ • x
      have hy_norm : ‖y‖ = R₂ := by
        dsimp only [y]
        rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, div_mul_cancel₀ R₂ hx_pos.ne']
      have hfy : (q₂ : ℝ) ≤ seqSteinerSymmReal u f k y := hout_N₂ k hk y hy_norm.ge
      have hconv_k := ((isCoerciveConvexReal_def _).mp
        (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1
      have hcomb : (1 - τ) • (0 : E) + τ • x = y := by simp [y]
      have hj := hconv_k.2 (mem_univ 0) (mem_univ x) (sub_nonneg.mpr hτ_lt.le) hτ_pos.le (by ring)
      rw [hcomb, seqSteinerSymmReal_eval_zero hu hf hf_even k] at hj
      simp only [smul_eq_mul] at hj
      have hq_le : (q₂ : ℝ) - f 0 ≤ τ * (seqSteinerSymmReal u f k x - f 0) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hq_le (hx_pos.le)
      have htau_x : τ * (seqSteinerSymmReal u f k x - f 0) * ‖x‖ =
          R₂ * (seqSteinerSymmReal u f k x - f 0) := by
        dsimp only [τ]
        calc R₂ / ‖x‖ * (seqSteinerSymmReal u f k x - f 0) * ‖x‖
            = (R₂ / ‖x‖ * ‖x‖) * (seqSteinerSymmReal u f k x - f 0) := by ring
          _ = R₂ * (seqSteinerSymmReal u f k x - f 0) := by rw [div_mul_cancel₀ R₂ hx_pos.ne']
      rw [htau_x] at hmul
      have hdiv : ((q₂ : ℝ) - f 0) * ‖x‖ / R₂ ≤ seqSteinerSymmReal u f k x - f 0 :=
        (div_le_iff₀ hR₂_pos).mpr (by linarith)
      have hαx : α * ‖x‖ = ((q₂ : ℝ) - f 0) * ‖x‖ / R₂ := by dsimp only [α]; ring
      have hαR : 0 ≤ α * R₂ := by positivity
      dsimp only [β]; linarith
  have hh_lin : ∀ t ≥ 0, α * t + β ≤ h t := by
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq E zero_le_one
    intro t ht
    have hnorm_t : ‖t • u₀‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht, hu₀, mul_one]
    have hlim_t : Tendsto (fun k ↦ seqSteinerSymmReal u f (k + N₂) (t • u₀)) atTop (𝓝 (h t)) := by
      have h1 : Tendsto (fun k ↦ seqSteinerSymmReal u f k (t • u₀)) atTop (𝓝 (h t)) := by
        simpa only [hnorm_t] using hpt (t • u₀)
      exact h1.comp (tendsto_add_atTop_nat N₂)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_t
      (Eventually.of_forall fun k ↦ by
        simpa only [hnorm_t] using hunif_lin (k + N₂) (Nat.le_add_left N₂ k) (t • u₀))
  have hh_int : IntegrableOn (fun t ↦ Real.exp (-h t)) (Ioi 0) := by
    have hs : (-1 : ℝ) < (0 : ℝ) := by norm_num
    have hdom_base : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Ioi 0) volume := by
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := α)
        hs zero_lt_one hα_pos).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [Real.rpow_zero, Real.rpow_one, one_mul]
    have hdom := hdom_base.const_mul (Real.exp (-β))
    have hmeas_h : Measurable (fun t : ℝ ↦ Real.exp (-h (max t 0))) :=
      Real.measurable_exp.comp
        ((Monotone.measurable fun r₁ r₂ hr ↦
          hh_mono (le_max_right r₁ 0) (le_max_right r₂ 0) (max_le_max_right 0 hr)).neg)
    have hmax_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-h (max t 0))) (Ioi 0) volume := by
      refine hdom.mono' hmeas_h.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [max_eq_left (le_of_lt ht), Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hh_lin t (le_of_lt ht)])
    exact hmax_int.congr_fun (fun t ht ↦ by dsimp only; rw [max_eq_left (le_of_lt ht)])
      measurableSet_Ioi
  have hexp_bound_int : Integrable (fun x : E ↦ Real.exp (-β) * Real.exp (-α * ‖x‖)) volume :=
    (integrable_exp_neg_mul_norm (E := E) hα_pos).const_mul (Real.exp (-β))
  have hexp_fk_meas : ∀ k : ℕ, Measurable (fun x : E ↦ Real.exp (-seqSteinerSymmReal u f k x)) :=
    fun k ↦ by
      have hconv_k := ((isCoerciveConvexReal_def _).mp
        (seqSteinerSymmReal_isCoerciveConvexReal hu hf k)).1
      have hcont_k : Continuous (seqSteinerSymmReal u f k) := by
        rw [← continuousOn_univ]; simpa [interior_univ] using hconv_k.continuousOn_interior
      exact (Real.continuous_exp.comp hcont_k.neg).measurable
  have hexp_h_meas : Measurable (fun x : E ↦ Real.exp (-h ‖x‖)) := by
    have hcont_h : Continuous (fun x : E ↦ h ‖x‖) := by
      rw [← continuousOn_univ]; simpa [interior_univ] using hrad_conv.continuousOn_interior
    exact (Real.continuous_exp.comp hcont_h.neg).measurable
  have h_l1_shift : Tendsto (fun k : ℕ ↦
      ∫ x : E, |Real.exp (-seqSteinerSymmReal u f (k + N₂) x) - Real.exp (-h ‖x‖)|)
      atTop (𝓝 0) := by
    have hzero : ∫ _ : E, (0 : ℝ) = 0 := integral_zero E ℝ
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence
      (fun x : E ↦ 2 * (Real.exp (-β) * Real.exp (-α * ‖x‖)))
      (fun k ↦ (continuous_abs.measurable.comp
        ((hexp_fk_meas (k + N₂)).sub hexp_h_meas)).aestronglyMeasurable)
      (hexp_bound_int.const_mul 2)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hb1 : Real.exp (-seqSteinerSymmReal u f (k + N₂) x) ≤
          Real.exp (-β) * Real.exp (-α * ‖x‖) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hunif_lin (k + N₂) (Nat.le_add_left N₂ k) x])
      have hb2 : Real.exp (-h ‖x‖) ≤ Real.exp (-β) * Real.exp (-α * ‖x‖) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hh_lin ‖x‖ (norm_nonneg x)])
      calc |Real.exp (-seqSteinerSymmReal u f (k + N₂) x) - Real.exp (-h ‖x‖)|
          ≤ |Real.exp (-seqSteinerSymmReal u f (k + N₂) x)| + |Real.exp (-h ‖x‖)| :=
            abs_sub _ _
        _ = Real.exp (-seqSteinerSymmReal u f (k + N₂) x) + Real.exp (-h ‖x‖) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * (Real.exp (-β) * Real.exp (-α * ‖x‖)) := by linarith
    · have ht1 : Tendsto (fun k : ℕ ↦ Real.exp (-seqSteinerSymmReal u f (k + N₂) x))
          atTop (𝓝 (Real.exp (-h ‖x‖))) :=
        (Real.continuous_exp.tendsto _).comp ((hpt x).neg.comp (tendsto_add_atTop_nat N₂))
      have ht2 := (ht1.sub (tendsto_const_nhds (x := Real.exp (-h ‖x‖)))).abs
      simpa only [sub_self, abs_zero] using ht2
  have h_l1 : Tendsto (fun k : ℕ ↦
      ∫ x : E, |Real.exp (-seqSteinerSymmReal u f k x) - Real.exp (-h ‖x‖)|) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N₂).mp h_l1_shift
  have hint_eq : ∫ x : E, Real.exp (-h ‖x‖) = ∫ x : E, Real.exp (-f x) := by
    have hdct : Tendsto (fun k : ℕ ↦ ∫ x : E, Real.exp (-seqSteinerSymmReal u f (k + N₂) x))
        atTop (𝓝 (∫ x : E, Real.exp (-h ‖x‖))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x : E ↦ Real.exp (-β) * Real.exp (-α * ‖x‖))
        (fun k ↦ (hexp_fk_meas (k + N₂)).aestronglyMeasurable)
        hexp_bound_int
        (fun k ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦
          (Real.continuous_exp.tendsto _).comp ((hpt x).neg.comp (tendsto_add_atTop_nat N₂)))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hunif_lin (k + N₂) (Nat.le_add_left N₂ k) x])
    have hconst : (fun k : ℕ ↦ ∫ x : E, Real.exp (-seqSteinerSymmReal u f (k + N₂) x)) =
        fun _ : ℕ ↦ ∫ x : E, Real.exp (-f x) := by
      ext k; exact integral_exp_neg_seqSteinerSymmReal hu hf (k + N₂)
    rw [hconst] at hdct
    exact tendsto_nhds_unique hdct tendsto_const_nhds
  exact ⟨u, hu, h, hh_mono, hh_conv, hh_int, hpt, h_l1, hint_eq,
    ⟨N₁, (q₁ : ℝ), fun k hk x hx ↦ (hball_N₁ k hk hx).le⟩⟩

end NontrivialRadialLimit

end RadialRearrangement

end Papers.arxiv_1403_0319
