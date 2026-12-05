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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1403_0319.Defs
public import Papers.arxiv_1403_0319.OneDimExtended
public import Papers.arxiv_1403_0319.SymmetryProps
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Papers.arxiv_1403_0319.BlaschkeSantaloLemmas
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Higher-Dimensional Coercive Convexity, Epigraph Closure, and Integral Invariance

Formalization of the higher-dimensional results in Section 2 of Youjiang Lin, Gangsong Leng, and
Lujun Guo, *A new approach to Steiner symmetrization of coercive convex functions*
(`arXiv:1403.0319v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1403.0319».steinerSymm_ne_bot`,
  `Papers.«arxiv-1403.0319».steinerSymm_exists_ne_top`,
  `Papers.«arxiv-1403.0319».claim_d48`, `Papers.«arxiv-1403.0319».claim_d48_euclidean`:
  properness of `steinerSymm u f` (Claim 3).
- `Papers.«arxiv-1403.0319».steinerSymm_lt_iff`,
  `Papers.«arxiv-1403.0319».steinerSymm_le_of_abs_le`,
  `Papers.«arxiv-1403.0319».steinerSymm_coercive`,
  `Papers.«arxiv-1403.0319».steinerSymm_convex_epigraph`,
  `Papers.«arxiv-1403.0319».steinerSymm_isCoerciveConvex`,
  `Papers.«arxiv-1403.0319».proposition_b16`,
  `Papers.«arxiv-1403.0319».proposition_b16_euclidean`: coercive convexity and hyperplane symmetry
  of `steinerSymm u f` (Proposition 2.1).
- `Papers.«arxiv-1403.0319».iterSteinerSymm_isCoerciveConvex`,
  `Papers.«arxiv-1403.0319».stdBasisSteinerSymm_isCoerciveConvex`,
  `Papers.«arxiv-1403.0319».proposition_40_euclidean`: `n` Steiner symmetrizations transform a
  coercive convex function into an unconditional coercive convex function (Proposition 2.3).
- `Papers.«arxiv-1403.0319».closure_epigraph_steinerSymm`,
  `Papers.«arxiv-1403.0319».closure_epigraph_steinerSymm_withLp`: closure of the epigraph under
  higher-dimensional Steiner symmetrization (Section 2 Remark, item 3, eq. (2.37)).
- `Papers.«arxiv-1403.0319».IsCoerciveConvex.exists_lower_bound_space`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.exists_linear_lower_bound`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.integrable_expNegEReal`: global lower bound, linear
  growth, and integrability of `e^{-f}` for extended-real coercive convex functions.
- `Papers.«arxiv-1403.0319».lintegral_ennrealExpNegEReal_steinerSymm`,
  `Papers.«arxiv-1403.0319».integral_expNegEReal_steinerSymm`,
  `Papers.«arxiv-1403.0319».proposition_36_euclidean`: invariance of `∫ e^{-f}` under functional
  Steiner symmetrization (Proposition 2.2).

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Remark, item 3 (eq. (2.37)): `closure_epigraph_steinerSymm`,
    `closure_epigraph_steinerSymm_withLp`
  - Claim 3: `claim_d48`, `claim_d48_euclidean`
  - Proposition 2.1: `steinerSymm_isCoerciveConvex`, `proposition_b16`, `proposition_b16_euclidean`
  - Proposition 2.2: `lintegral_ennrealExpNegEReal_steinerSymm`,
    `integral_expNegEReal_steinerSymm`, `proposition_36_euclidean`
  - Proposition 2.3: `iterSteinerSymm_isCoerciveConvex`, `stdBasisSteinerSymm_isCoerciveConvex`,
    `proposition_40_euclidean`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1403_0319

section ProperAndCoerciveConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cc_ne_bot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → EReal} (hf : IsCoerciveConvex f) (x : F) : f x ≠ ⊥ :=
  ((isCoerciveConvex_def f).mp hf).1 x

private lemma cc_convex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → EReal} (hf : IsCoerciveConvex f) : Convex ℝ (epigraph f) :=
  ((isCoerciveConvex_def f).mp hf).2.2.1

private lemma cc_coercive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → EReal} (hf : IsCoerciveConvex f) :
    ∀ t : ℝ, Bornology.IsBounded {x : F | f x ≤ (t : EReal)} :=
  ((isCoerciveConvex_def f).mp hf).2.2.2

private lemma ereal_coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hx_top
    · rw [EReal.coe_mul_top_of_pos hc_pos]; exact top_ne_bot
    · rw [← EReal.coe_toReal hx_top hx, ← EReal.coe_mul]; exact EReal.coe_ne_bot _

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

/-- If a line slice `s ↦ f (orthProj u x + s • u)` is identically `⊤`, then `steinerSymm u f x = ⊤`.
-/
theorem steinerSymm_eq_top_of_slice_top {u : E} {f : E → EReal} {x : E}
    (htop : ∀ s : ℝ, f (orthProj u x + s • u) = ⊤) :
    steinerSymm u f x = ⊤ := by
  rw [steinerSymm_def, steinerSymm1D_eq_iSup_iInf_shift]
  apply top_le_iff.mp
  refine le_trans ?_ (le_iSup _ (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))
  refine le_iInf fun s ↦ ?_
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [h12, htop s, htop (s - 2 * ⟪u, x⟫), EReal.coe_mul_top_of_pos hpos]
  exact le_rfl

/-- Claim 3 (`\label{d48}`, first part): `steinerSymm u f` never takes `⊥`. -/
theorem steinerSymm_ne_bot {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f)
    (x : E) : steinerSymm u f x ≠ ⊥ := by
  by_cases hdom : ∃ s₀ : ℝ, f (orthProj u x + s₀ • u) ≠ ⊤
  · rw [steinerSymm_def]
    exact steinerSymm1D_ne_bot (hf.slice hu hdom) ⟪u, x⟫
  · push Not at hdom
    rw [steinerSymm_eq_top_of_slice_top hdom]
    exact top_ne_bot

/-- Claim 3 (`\label{d48}`, second part): `steinerSymm u f` is not identically `⊤`. -/
theorem steinerSymm_exists_ne_top {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) : ∃ x : E, steinerSymm u f x ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
  set x' : E := orthProj u x₀
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x₀
  have hx'proj : orthProj u x' = x' := by simpa using orthProj_add_smul hu hx' 0
  have hmem : x' ∈ chordSteinerSymm u (effectiveDomain f) := by
    rw [mem_chordSteinerSymm_iff, hx'proj, hx']
    refine ⟨⟪u, x₀⟫, ⟪u, x₀⟫, ?_, ?_, by ring⟩
    · rwa [show x' + ⟪u, x₀⟫ • u = x₀ from orthProj_add_inner_smul u x₀]
    · rwa [show x' + ⟪u, x₀⟫ • u = x₀ from orthProj_add_inner_smul u x₀]
  rw [← (effectiveDomain_steinerSymm hu hf).1, mem_effectiveDomain_iff] at hmem
  exact ⟨x', hmem⟩

/-- Claim 3 (`\label{d48}`): for a coercive convex function `f : E → EReal` and unit vector `u`,
`steinerSymm u f` is proper (not identically `⊤` and never `⊥`). -/
theorem claim_d48 {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f) :
    (∃ x : E, steinerSymm u f x ≠ ⊤) ∧ (∀ x : E, steinerSymm u f x ≠ ⊥) :=
  ⟨steinerSymm_exists_ne_top hu hf, steinerSymm_ne_bot hu hf⟩

/-- Euclidean space specialization of Claim 3 (`\label{d48}`). -/
theorem claim_d48_euclidean {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsCoerciveConvex f) :
    (∃ x, steinerSymm u f x ≠ ⊤) ∧ (∀ x, steinerSymm u f x ≠ ⊥) :=
  claim_d48 hu hf

/-- Strict sublevel characterization of `steinerSymm u f` along orthogonal slices. -/
theorem steinerSymm_lt_iff {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f)
    (x : E) (s : ℝ) :
    steinerSymm u f x < (s : EReal) ↔
      ∃ t : ℝ, f (orthProj u x + t • u) < (s : EReal) ∧
        f (orthProj u x + (t - 2 * ⟪u, x⟫) • u) < (s : EReal) := by
  constructor
  · intro hlt
    have hdom : ∃ s₀ : ℝ, f (orthProj u x + s₀ • u) ≠ ⊤ := by
      by_contra hall
      push Not at hall
      rw [steinerSymm_eq_top_of_slice_top hall] at hlt
      exact not_top_lt hlt
    rw [steinerSymm_def] at hlt
    exact (steinerSymm1D_lt_iff (hf.slice hu hdom) ⟪u, x⟫ s).mp hlt
  · rintro ⟨t, ht1, ht2⟩
    have hdom : ∃ s₀ : ℝ, f (orthProj u x + s₀ • u) ≠ ⊤ := ⟨t, ne_top_of_lt ht1⟩
    rw [steinerSymm_def]
    exact (steinerSymm1D_lt_iff (hf.slice hu hdom) ⟪u, x⟫ s).mpr ⟨t, ht1, ht2⟩

/-- Radial monotonicity of `steinerSymm u f` along lines parallel to `u` (condition ii of Lemma 2).
-/
theorem steinerSymm_le_of_abs_le {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f)
    {x' : E} (hx' : ⟪u, x'⟫ = 0) {t₁ t₂ : ℝ} (h : |t₁| ≤ |t₂|) :
    steinerSymm u f (x' + t₁ • u) ≤ steinerSymm u f (x' + t₂ • u) := by
  rw [steinerSymm_apply_add_smul hu f hx' t₁, steinerSymm_apply_add_smul hu f hx' t₂]
  by_cases hdom : ∃ s₀ : ℝ, f (x' + s₀ • u) ≠ ⊤
  · exact steinerSymm1D_le_of_abs_le (hf.slice hu hdom) h
  · push Not at hdom
    have htop : steinerSymm1D (fun s ↦ f (x' + s • u)) t₂ = ⊤ := by
      have hproj : orthProj u (x' + t₂ • u) = x' := orthProj_add_smul hu hx' t₂
      have hinner : ⟪u, x' + t₂ • u⟫ = t₂ := inner_add_smul hu hx' t₂
      have := steinerSymm_eq_top_of_slice_top (u := u) (f := f) (x := x' + t₂ • u)
        (by rw [hproj]; exact hdom)
      rwa [steinerSymm_def, hproj, hinner] at this
    rw [htop]
    exact le_top

/-- Norm-coercivity of `steinerSymm u f` (Step 1 of Proposition 2.1). -/
theorem steinerSymm_coercive {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f) :
    ∀ t : ℝ, Bornology.IsBounded {x : E | steinerSymm u f x ≤ (t : EReal)} := by
  intro t
  obtain ⟨R, hR⟩ := (cc_coercive hf (t + 1)).subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max R 0)).subset fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx
  obtain ⟨s, hs1, hs2⟩ := (steinerSymm_lt_iff hu hf x (t + 1)).mp
    (lt_of_le_of_lt hx (EReal.coe_lt_coe_iff.mpr (by linarith)))
  set x' : E := orthProj u x
  set τ : ℝ := ⟪u, x⟫
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
  have hx'u : ⟪x', u⟫ = 0 := by rw [real_inner_comm]; exact hx'
  have hx_eq : x = x' + τ • u := (orthProj_add_inner_smul u x).symm
  have h1 : ‖x' + s • u‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hs1.le
  have h2 : ‖x' + (s - 2 * τ) • u‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hs2.le
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) h1
  have hpyth : ∀ r : ℝ, ‖x' + r • u‖ ^ 2 = ‖x'‖ ^ 2 + r ^ 2 := fun r ↦ by
    rw [norm_add_sq_real, inner_smul_right, hx'u, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs]
  have hsq1 : ‖x'‖ ^ 2 + s ^ 2 ≤ R ^ 2 := by
    rw [← hpyth s]
    nlinarith [norm_nonneg (x' + s • u)]
  have hsq2 : ‖x'‖ ^ 2 + (s - 2 * τ) ^ 2 ≤ R ^ 2 := by
    rw [← hpyth (s - 2 * τ)]
    nlinarith [norm_nonneg (x' + (s - 2 * τ) • u)]
  have htri : 2 * |τ| ≤ |s| + |s - 2 * τ| := by
    calc 2 * |τ| = |2 * τ| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = |s - (s - 2 * τ)| := by congr 1; ring
      _ ≤ |s| + |s - 2 * τ| := abs_sub s (s - 2 * τ)
  have hτ_sq : τ ^ 2 ≤ s ^ 2 ∨ τ ^ 2 ≤ (s - 2 * τ) ^ 2 := by
    rcases le_total |τ| |s| with hle | hge
    · left; rw [← sq_abs τ, ← sq_abs s]; nlinarith [abs_nonneg τ, abs_nonneg s]
    · right
      have hle2 : |τ| ≤ |s - 2 * τ| := by linarith
      rw [← sq_abs τ, ← sq_abs (s - 2 * τ)]
      nlinarith [abs_nonneg τ, abs_nonneg (s - 2 * τ)]
  have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [hx_eq, hpyth τ]
    rcases hτ_sq with hτ | hτ <;> linarith
  have hx_le_R : ‖x‖ ≤ R := by nlinarith [norm_nonneg x]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_trans hx_le_R (le_max_left R 0)

/-- Epigraph convexity of `steinerSymm u f` via Lemma 2 (`convex_epigraph_of_symm_mono_halfspace`)
(Step 2 of Proposition 2.1). -/
theorem steinerSymm_convex_epigraph {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) : Convex ℝ (epigraph (steinerSymm u f)) := by
  refine convex_epigraph_of_symm_mono_halfspace_jensen hu
    (steinerSymm_isSymmetricAboutHyperplane hu f)
    (fun _ hx' _ _ h ↦ steinerSymm_le_of_abs_le hu hf hx' h) ?_
  intro x y _ _ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_ne (steinerSymm u f x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_mul_top_of_pos ha_pos,
      EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot hb (steinerSymm_ne_bot hu hf y))]
    exact le_top
  rcases eq_or_ne (steinerSymm u f y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.coe_mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot ha (steinerSymm_ne_bot hu hf x))]
    exact le_top
  set ux : ℝ := (steinerSymm u f x).toReal
  set vy : ℝ := (steinerSymm u f y).toReal
  have hux : (ux : EReal) = steinerSymm u f x :=
    EReal.coe_toReal hx_top (steinerSymm_ne_bot hu hf x)
  have hvy : (vy : EReal) = steinerSymm u f y :=
    EReal.coe_toReal hy_top (steinerSymm_ne_bot hu hf y)
  rw [← hux, ← hvy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  apply ereal_le_of_forall_coe_lt
  intro r hr; by_contra hgt; push Not at hgt
  have hlt : a * ux + b * vy < r := EReal.coe_lt_coe_iff.mp hgt
  set ε : ℝ := r - (a * ux + b * vy)
  obtain ⟨t₁, ht₁, ht₁'⟩ := (steinerSymm_lt_iff hu hf x (ux + ε)).mp
    (by rw [← hux, EReal.coe_lt_coe_iff]; linarith)
  obtain ⟨t₂, ht₂, ht₂'⟩ := (steinerSymm_lt_iff hu hf y (vy + ε)).mp
    (by rw [← hvy, EReal.coe_lt_coe_iff]; linarith)
  have hft_lt : ∀ {z₁ z₂ : E}, f z₁ < ((ux + ε : ℝ) : EReal) → f z₂ < ((vy + ε : ℝ) : EReal) →
      f (a • z₁ + b • z₂) < (r : EReal) := by
    intro z₁ z₂ hz₁ hz₂
    set r₁ : ℝ := (f z₁).toReal
    set r₂ : ℝ := (f z₂).toReal
    have hr₁ : (r₁ : EReal) = f z₁ := EReal.coe_toReal (ne_top_of_lt hz₁) (cc_ne_bot hf z₁)
    have hr₂ : (r₂ : EReal) = f z₂ := EReal.coe_toReal (ne_top_of_lt hz₂) (cc_ne_bot hf z₂)
    have hz₁r : r₁ < ux + ε := by rw [← hr₁, EReal.coe_lt_coe_iff] at hz₁; exact hz₁
    have hz₂r : r₂ < vy + ε := by rw [← hr₂, EReal.coe_lt_coe_iff] at hz₂; exact hz₂
    have h1 := hf.jensen (x := z₁) (y := z₂) ha hb hab
    rw [← hr₁, ← hr₂, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h1
    have hm1 := mul_lt_mul_of_pos_left hz₁r ha_pos
    have hm2 := mul_lt_mul_of_pos_left hz₂r hb_pos
    have hsum : a * (ux + ε) + b * (vy + ε) = r := by
      calc a * (ux + ε) + b * (vy + ε) = a * ux + b * vy + (a + b) * ε := by ring
        _ = r := by rw [hab]; dsimp only [ε]; ring
    exact lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hproj : orthProj u (a • x + b • y) = a • orthProj u x + b • orthProj u y := by
    simp only [orthProj_def, inner_add_right, inner_smul_right, smul_sub, smul_smul, add_smul]
    module
  have hcomb1 : orthProj u (a • x + b • y) + (a * t₁ + b * t₂) • u =
      a • (orthProj u x + t₁ • u) + b • (orthProj u y + t₂ • u) := by
    rw [hproj]; module
  have hcomb2 : orthProj u (a • x + b • y) +
      ((a * t₁ + b * t₂) - 2 * ⟪u, a • x + b • y⟫) • u =
      a • (orthProj u x + (t₁ - 2 * ⟪u, x⟫) • u) +
        b • (orthProj u y + (t₂ - 2 * ⟪u, y⟫) • u) := by
    rw [hproj, inner_add_right, inner_smul_right, inner_smul_right]
    module
  exact not_lt_of_ge hr.le ((steinerSymm_lt_iff hu hf (a • x + b • y) r).mpr
    ⟨a * t₁ + b * t₂, hcomb1 ▸ hft_lt ht₁ ht₂, hcomb2 ▸ hft_lt ht₁' ht₂'⟩)

/-- `steinerSymm u f` is coercive convex whenever `f` is coercive convex and `‖u‖ = 1`. -/
theorem steinerSymm_isCoerciveConvex {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) : IsCoerciveConvex (steinerSymm u f) := by
  rw [isCoerciveConvex_def]
  exact ⟨steinerSymm_ne_bot hu hf, steinerSymm_exists_ne_top hu hf,
    steinerSymm_convex_epigraph hu hf, steinerSymm_coercive hu hf⟩

/-- Proposition 2.1 (`\label{b16}`): for any coercive convex `f : E → EReal` and unit vector `u`,
`steinerSymm u f` is coercive convex and symmetric about `u^\perp`. -/
theorem proposition_b16 {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : IsCoerciveConvex f) :
    IsCoerciveConvex (steinerSymm u f) ∧ IsSymmetricAboutHyperplane u (steinerSymm u f) :=
  ⟨steinerSymm_isCoerciveConvex hu hf, steinerSymm_isSymmetricAboutHyperplane hu f⟩

/-- Euclidean space specialization of Proposition 2.1 (`\label{b16}`). -/
theorem proposition_b16_euclidean {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsCoerciveConvex f) :
    IsCoerciveConvex (steinerSymm u f) ∧ IsSymmetricAboutHyperplane u (steinerSymm u f) :=
  proposition_b16 hu hf

/-- Iterated Steiner symmetrization along unit vectors preserves coercive convexity. -/
theorem iterSteinerSymm_isCoerciveConvex :
    ∀ {m : ℕ} (u : Fin m → E), (∀ i, ‖u i‖ = 1) →
      ∀ {f : E → EReal}, IsCoerciveConvex f → IsCoerciveConvex (iterSteinerSymm u f)
  | 0, u, _, _, hf => by rw [iterSteinerSymm_zero]; exact hf
  | m + 1, u, hu, _, hf => by
      rw [iterSteinerSymm_succ]
      exact steinerSymm_isCoerciveConvex (hu (Fin.last m))
        (iterSteinerSymm_isCoerciveConvex (Fin.init u) (fun k ↦ hu k.castSucc) hf)

/-- Standard-basis iterated Steiner symmetrization preserves coercive convexity. -/
theorem stdBasisSteinerSymm_isCoerciveConvex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsCoerciveConvex f) : IsCoerciveConvex (stdBasisSteinerSymm f) := by
  rw [stdBasisSteinerSymm_def]
  exact iterSteinerSymm_isCoerciveConvex _
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 hf

/-- Proposition 2.3 (`\label{40}`): any coercive convex `f : ℝ^n → ℝ ∪ {+∞}` is transformed by
`n` Steiner symmetrizations into an unconditional coercive convex function. -/
theorem proposition_40_euclidean {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsCoerciveConvex f) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ IsCoerciveConvex (iterSteinerSymm u f) ∧
        IsUnconditional (iterSteinerSymm u f) :=
  ⟨fun i ↦ EuclideanSpace.single i (1 : ℝ),
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1,
    stdBasisSteinerSymm_def f ▸ stdBasisSteinerSymm_isCoerciveConvex hf,
    stdBasisSteinerSymm_def f ▸ stdBasisSteinerSymm_isUnconditional f⟩

end ProperAndCoerciveConvex

section EpigraphClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Remark 3 (`\label{c28}`): closure of the epigraph of `steinerSymm u f` equals the horizontal
chord-midpoint Steiner symmetrization of `closure (epigraph f)` along `(u, 0)`. -/
theorem closure_epigraph_steinerSymm {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) :
    closure (epigraph (steinerSymm u f)) =
      {p : E × ℝ | ∃ t₁ t₂ : ℝ,
        (orthProj u p.1 + t₁ • u, p.2) ∈ closure (epigraph f) ∧
          (orthProj u p.1 + t₂ • u, p.2) ∈ closure (epigraph f) ∧
          ⟪u, p.1⟫ = (t₁ - t₂) / 2} := by
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq]
  have hcont_proj : Continuous (orthProj u) := by
    have heq : orthProj u = fun w : E ↦ w - ⟪u, w⟫ • u := by ext w; exact orthProj_def u w
    rw [heq]
    exact continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
  constructor
  · intro hmem
    obtain ⟨w, hw_epi, hw_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    have hx_lim : Tendsto (fun n ↦ (w n).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hw_lim
    have hy_lim : Tendsto (fun n ↦ (w n).2) atTop (𝓝 y) :=
      continuous_snd.continuousAt.tendsto.comp hw_lim
    have hproj_lim : Tendsto (fun n ↦ orthProj u (w n).1) atTop (𝓝 (orthProj u x)) :=
      hcont_proj.continuousAt.tendsto.comp hx_lim
    have hinner_lim : Tendsto (fun n ↦ ⟪u, (w n).1⟫) atTop (𝓝 ⟪u, x⟫) :=
      ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hx_lim
    set z : ℕ → ℝ := fun n ↦ (w n).2 + 1 / ((n : ℝ) + 1)
    have hz_lim : Tendsto z atTop (𝓝 y) := by
      simpa only [z, add_zero] using hy_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlt : ∀ n : ℕ, ∃ s : ℝ,
        f (orthProj u (w n).1 + s • u) < (z n : EReal) ∧
          f (orthProj u (w n).1 + (s - 2 * ⟪u, (w n).1⟫) • u) < (z n : EReal) :=
      fun n ↦ (steinerSymm_lt_iff hu hf (w n).1 (z n)).mp
        (lt_of_le_of_lt ((mem_epigraph_iff).mp (hw_epi n))
          (EReal.coe_lt_coe_iff.mpr (by
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            dsimp only [z]; linarith)))
    choose s hs1 hs2 using hlt
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, z n ≤ M := by
      obtain ⟨M, hM⟩ :=
        ((hz_lim.isCompact_insert_range).isBounded.subset (subset_insert _ _)).bddAbove
      exact ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩
    obtain ⟨R, hR⟩ := (cc_coercive hf M).subset_closedBall (0 : E)
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ n : ℕ, ‖orthProj u (w n).1‖ ≤ K := by
      obtain ⟨K, hK⟩ :=
        ((hproj_lim.norm.isCompact_insert_range).isBounded.subset (subset_insert _ _)).bddAbove
      exact ⟨K, fun n ↦ hK ⟨n, rfl⟩⟩
    have hs_ball : ∀ n : ℕ, s n ∈ Metric.closedBall (0 : ℝ) (max R 0 + max K 0) := fun n ↦ by
      have hmemR : ‖orthProj u (w n).1 + s n • u‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          hR (le_trans (hs1 n).le (EReal.coe_le_coe_iff.mpr (hM n)))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hnorm : |s n| = ‖s n • u‖ := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      have htri : ‖s n • u‖ ≤ ‖orthProj u (w n).1 + s n • u‖ + ‖orthProj u (w n).1‖ := by
        calc ‖s n • u‖ = ‖(orthProj u (w n).1 + s n • u) - orthProj u (w n).1‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith [hK n, le_max_left R 0, le_max_left K 0]
    obtain ⟨t₁, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ) (max R 0 + max K 0)).tendsto_subseq hs_ball
    refine ⟨t₁, t₁ - 2 * ⟪u, x⟫, ?_, ?_, by ring⟩
    · exact mem_closure_iff_seq_limit.mpr
        ⟨fun n ↦ (orthProj u (w (φ n)).1 + s (φ n) • u, z (φ n)),
          fun n ↦ (mem_epigraph_iff).mpr (hs1 (φ n)).le,
          ((hproj_lim.comp hφ_mono.tendsto_atTop).add
            (hφ_lim.smul_const u)).prodMk_nhds (hz_lim.comp hφ_mono.tendsto_atTop)⟩
    · exact mem_closure_iff_seq_limit.mpr
        ⟨fun n ↦ (orthProj u (w (φ n)).1 + (s (φ n) - 2 * ⟪u, (w (φ n)).1⟫) • u, z (φ n)),
          fun n ↦ (mem_epigraph_iff).mpr (hs2 (φ n)).le,
          ((hproj_lim.comp hφ_mono.tendsto_atTop).add
            ((hφ_lim.sub (((hinner_lim.comp hφ_mono.tendsto_atTop).const_mul 2))).smul_const
              u)).prodMk_nhds
            (hz_lim.comp hφ_mono.tendsto_atTop)⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂, htx⟩
    obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
    rw [mem_effectiveDomain_iff] at hx₀
    have hepi_ne : (epigraph f).Nonempty :=
      ⟨(x₀, (f x₀).toReal), by rw [mem_epigraph_iff, EReal.coe_toReal hx₀ (cc_ne_bot hf x₀)]⟩
    obtain ⟨z₀, hz₀⟩ := hepi_ne.intrinsicInterior (cc_convex hf)
    have hcl1 : (orthProj u x + t₁ • u, y) ∈ intrinsicClosure ℝ (epigraph f) := by
      rwa [intrinsicClosure_eq_closure]
    have hcl2 : (orthProj u x + t₂ • u, y) ∈ intrinsicClosure ℝ (epigraph f) := by
      rwa [intrinsicClosure_eq_closure]
    set x' : E := orthProj u x
    set x₀' : E := orthProj u z₀.1
    set t₀ : ℝ := ⟪u, z₀.1⟫
    have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
    have hx₀' : ⟪u, x₀'⟫ = 0 := inner_orthProj_eq_zero hu z₀.1
    have hz₀_eq : z₀.1 = x₀' + t₀ • u := (orthProj_add_inner_smul u z₀.1).symm
    set θ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hθ_lim : Tendsto θ atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) = θ := by
        ext n; dsimp only [θ]; push_cast; ring
      rw [← h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    set q : ℕ → E × ℝ := fun n ↦
      ((θ n • x₀' + (1 - θ n) • x') + ((1 - θ n) * ((t₁ - t₂) / 2)) • u,
        θ n * z₀.2 + (1 - θ n) * y)
    refine mem_closure_iff_seq_limit.mpr ⟨q, fun n ↦ ?_, ?_⟩
    · have hθ_pos : 0 < θ n := by dsimp only [θ]; positivity
      have h1θ_pos : 0 < 1 - θ n := by
        have hlt : θ n < 1 := by
          dsimp only [θ]; rw [div_lt_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hsum : θ n + (1 - θ n) = 1 := by ring
      have hseg1 : θ n • z₀ + (1 - θ n) • (x' + t₁ • u, y) ∈ epigraph f :=
        intrinsicInterior_subset
          ((cc_convex hf).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hz₀ hcl1 ⟨θ n, 1 - θ n, hθ_pos, h1θ_pos, hsum, rfl⟩)
      have hseg2 : θ n • z₀ + (1 - θ n) • (x' + t₂ • u, y) ∈ epigraph f :=
        intrinsicInterior_subset
          ((cc_convex hf).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hz₀ hcl2 ⟨θ n, 1 - θ n, hθ_pos, h1θ_pos, hsum, rfl⟩)
      rw [mem_epigraph_iff] at hseg1 hseg2 ⊢
      set w' : E := θ n • x₀' + (1 - θ n) • x'
      set s₁ : ℝ := θ n * t₀ + (1 - θ n) * t₁
      set s₂ : ℝ := θ n * t₀ + (1 - θ n) * t₂
      set zn : ℝ := θ n * z₀.2 + (1 - θ n) * y
      have hw' : ⟪u, w'⟫ = 0 := by
        dsimp only [w']
        rw [inner_add_right, inner_smul_right, inner_smul_right, hx₀', hx']
        ring
      have hp1 : (θ n • z₀ + (1 - θ n) • (x' + t₁ • u, y)).1 = w' + s₁ • u := by
        change θ n • z₀.1 + (1 - θ n) • (x' + t₁ • u) = w' + s₁ • u
        rw [hz₀_eq]; dsimp only [w', s₁]; module
      have hp2 : (θ n • z₀ + (1 - θ n) • (x' + t₂ • u, y)).1 = w' + s₂ • u := by
        change θ n • z₀.1 + (1 - θ n) • (x' + t₂ • u) = w' + s₂ • u
        rw [hz₀_eq]; dsimp only [w', s₂]; module
      rw [hp1] at hseg1
      rw [hp2] at hseg2
      change steinerSymm u f (w' + ((1 - θ n) * ((t₁ - t₂) / 2)) • u) ≤ (zn : EReal)
      rw [steinerSymm_apply_add_smul hu f hw', steinerSymm1D_eq_iSup_iInf_shift]
      refine iSup_le fun lam ↦ (iInf_le _ s₁).trans ?_
      have hdiff : s₁ - 2 * ((1 - θ n) * ((t₁ - t₂) / 2)) = s₂ := by
        dsimp only [s₁, s₂]; ring
      rw [hdiff]
      have hm1 : ((lam : ℝ) : EReal) * f (w' + s₁ • u) ≤ ((lam : ℝ) : EReal) * (zn : EReal) := by
        rcases eq_or_lt_of_le lam.2.1 with h0 | hpos
        · rw [← h0]; simp
        · exact (EReal.coe_mul_le_coe_mul_iff hpos _ _).mpr hseg1
      have hm2 : ((1 - (lam : ℝ) : ℝ) : EReal) * f (w' + s₂ • u) ≤
          ((1 - (lam : ℝ) : ℝ) : EReal) * (zn : EReal) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr lam.2.2) with h0 | hpos
        · rw [← h0]; simp
        · exact (EReal.coe_mul_le_coe_mul_iff hpos _ _).mpr hseg2
      refine (add_le_add hm1 hm2).trans ?_
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by ring_nf; exact le_rfl)
    · have hq1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝 x) := by
        have hx_eq :
            ((0 : ℝ) • x₀' + (1 - (0 : ℝ)) • x') + ((1 - (0 : ℝ)) * ((t₁ - t₂) / 2)) • u = x := by
          simp only [zero_smul, sub_zero, one_smul, one_mul, zero_add, ← htx]
          exact orthProj_add_inner_smul u x
        rw [← hx_eq]
        exact ((hθ_lim.smul_const x₀').add
          ((tendsto_const_nhds.sub hθ_lim).smul_const x')).add
          (((tendsto_const_nhds.sub hθ_lim).mul_const ((t₁ - t₂) / 2)).smul_const u)
      have hq2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 y) := by
        have hy_eq : (0 : ℝ) * z₀.2 + (1 - (0 : ℝ)) * y = y := by ring
        rw [← hy_eq]
        exact (hθ_lim.mul_const z₀.2).add ((tendsto_const_nhds.sub hθ_lim).mul_const y)
      exact hq1.prodMk_nhds hq2

/-- `L^2`-product formulation of Remark 3 (`\label{c28}`): in `WithLp 2 (E × ℝ)` with lifted unit
direction `ũ = (u, 0)`, `cl(epi(S_u f)) = S_{ũ^\perp}(cl(epi f))`. -/
theorem closure_epigraph_steinerSymm_withLp {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) :
    (WithLp.toLp 2) '' closure (epigraph (steinerSymm u f)) =
      chordSteinerSymm (WithLp.toLp 2 (u, (0 : ℝ)))
        ((WithLp.toLp 2) '' closure (epigraph f)) := by
  set uL : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (0 : ℝ))
  have hinner : ∀ p : E × ℝ, ⟪uL, WithLp.toLp 2 p⟫ = ⟪u, p.1⟫ := fun p ↦ by
    simp [uL, WithLp.prod_inner_apply]
  have hproj : ∀ p : E × ℝ,
      orthProj uL (WithLp.toLp 2 p) = WithLp.toLp 2 (orthProj u p.1, p.2) := fun p ↦ by
    apply WithLp.ofLp_injective 2
    ext : 1
    · simp [orthProj_def, hinner p, uL]
    · simp [orthProj_def, uL]
  ext q
  obtain ⟨p, rfl⟩ : ∃ p : E × ℝ, WithLp.toLp 2 p = q := ⟨WithLp.ofLp q, rfl⟩
  rw [(WithLp.toLp_injective 2).mem_set_image, closure_epigraph_steinerSymm hu hf,
    mem_chordSteinerSymm_iff, hproj p, hinner p]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨t₁, t₂, ht₁, ht₂, htx⟩
    refine ⟨t₁, t₂, ⟨(orthProj u p.1 + t₁ • u, p.2), ht₁, ?_⟩,
      ⟨(orthProj u p.1 + t₂ • u, p.2), ht₂, ?_⟩, htx⟩ <;>
      (apply WithLp.ofLp_injective 2; ext : 1 <;> simp [uL])
  · rintro ⟨t₁, t₂, ⟨q₁, hq₁, heq₁⟩, ⟨q₂, hq₂, heq₂⟩, htx⟩
    have hq₁' : q₁ = (orthProj u p.1 + t₁ • u, p.2) :=
      WithLp.toLp_injective 2 (heq₁.trans (by apply WithLp.ofLp_injective 2; ext : 1 <;> simp [uL]))
    have hq₂' : q₂ = (orthProj u p.1 + t₂ • u, p.2) :=
      WithLp.toLp_injective 2 (heq₂.trans (by apply WithLp.ofLp_injective 2; ext : 1 <;> simp [uL]))
    exact ⟨t₁, t₂, hq₁' ▸ hq₁, hq₂' ▸ hq₂, htx⟩

end EpigraphClosure

section IntegralInvariance

private def iterOrthProj : ∀ {m : ℕ}, {F : Type*} → [NormedAddCommGroup F] →
    [InnerProductSpace ℝ F] → (Fin m → F) → F → F
  | 0, _, _, _, _, x => x
  | _ + 1, _, _, _, v, x => orthProj (v (Fin.last _)) (iterOrthProj (Fin.init v) x)

private lemma steinerSymm_orthProj_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : F} (hv : ‖v‖ = 1) (h : F → EReal) (y : F) :
    steinerSymm v h (orthProj v y) ≤ h y := by
  have hy' : ⟪v, orthProj v y⟫ = 0 := inner_orthProj_eq_zero hv y
  have h0 : orthProj v y + (0 : ℝ) • v = orthProj v y := by simp
  rw [← h0, steinerSymm_apply_add_smul hv h hy' 0, steinerSymm1D_zero]
  exact (iInf_le (fun s : ℝ ↦ h (orthProj v y + s • v)) ⟪v, y⟫).trans
    (le_of_eq (congrArg h (orthProj_add_inner_smul v y)))

private lemma iterSteinerSymm_iterOrthProj_le :
    ∀ {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (v : Fin m → F), (∀ i, ‖v i‖ = 1) → ∀ (f : F → EReal) (x : F),
      iterSteinerSymm v f (iterOrthProj v x) ≤ f x
  | 0, _, _, _, v, _, f, x => by
      rw [iterSteinerSymm_zero]
      exact le_rfl
  | m + 1, _, _, _, v, hv, f, x => by
      rw [iterSteinerSymm_succ]
      exact (steinerSymm_orthProj_le (hv (Fin.last m)) _ _).trans
        (iterSteinerSymm_iterOrthProj_le (Fin.init v) (fun k ↦ hv k.castSucc) f x)

private lemma inner_iterOrthProj_eq_zero :
    ∀ {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (v : Fin m → F), (∀ i, ‖v i‖ = 1) → Pairwise (fun i j ↦ ⟪v i, v j⟫ = 0) →
      ∀ (x : F) (i : Fin m), ⟪v i, iterOrthProj v x⟫ = 0
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | m + 1, _, _, _, v, hv, horth, x, i => by
      change ⟪v i, orthProj (v (Fin.last m)) (iterOrthProj (Fin.init v) x)⟫ = 0
      refine Fin.lastCases ?_ ?_ i
      · exact inner_orthProj_eq_zero (hv (Fin.last m)) _
      · intro j
        have hih := inner_iterOrthProj_eq_zero (Fin.init v) (fun k ↦ hv k.castSucc)
          (fun k l hkl ↦ horth (Fin.castSucc_injective m |>.ne hkl)) x j
        rw [orthProj_def, inner_sub_right, inner_smul_right,
          horth (Fin.castSucc_ne_last j)]
        change ⟪Fin.init v j, iterOrthProj (Fin.init v) x⟫ - _ * 0 = 0
        rw [hih]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every extended-real coercive convex function on a finite-dimensional real inner product space
is bounded below by a finite real constant. -/
theorem IsCoerciveConvex.exists_lower_bound_space {f : E → EReal} (hf : IsCoerciveConvex f) :
    ∃ B : ℝ, ∀ x : E, (B : EReal) ≤ f x := by
  let b := stdOrthonormalBasis ℝ E
  let v : Fin (Module.finrank ℝ E) → E := fun i ↦ b i
  have hv_norm : ∀ i, ‖v i‖ = 1 := b.orthonormal.1
  have hv_orth : Pairwise (fun i j ↦ ⟪v i, v j⟫ = 0) := fun i j hij ↦ b.orthonormal.2 hij
  have hproj_zero : ∀ x : E, iterOrthProj v x = 0 := fun x ↦ by
    have hsum := b.sum_repr' (iterOrthProj v x)
    rw [← hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ⟪b i, iterOrthProj v x⟫ = 0 := inner_iterOrthProj_eq_zero v hv_norm hv_orth x i
    simp [hi]
  set g : E → EReal := iterSteinerSymm v f
  have hg_cc : IsCoerciveConvex g := iterSteinerSymm_isCoerciveConvex v hv_norm hf
  have hg0_le : ∀ x : E, g 0 ≤ f x := fun x ↦ by
    simpa only [g, hproj_zero x] using iterSteinerSymm_iterOrthProj_le v hv_norm f x
  obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain_iff] at hx₀
  have hg0_top : g 0 ≠ ⊤ := ne_top_of_le_ne_top hx₀ (hg0_le x₀)
  have hg0_bot : g 0 ≠ ⊥ := cc_ne_bot hg_cc 0
  refine ⟨(g 0).toReal, fun x ↦ ?_⟩
  rw [EReal.coe_toReal hg0_top hg0_bot]
  exact hg0_le x

/-- Every extended-real coercive convex function on a finite-dimensional real inner product space
grows at least linearly at infinity: `∃ a > 0, ∃ b, ∀ x, a * ‖x‖ + b ≤ f x`. -/
theorem IsCoerciveConvex.exists_linear_lower_bound {f : E → EReal} (hf : IsCoerciveConvex f) :
    ∃ a > 0, ∃ b : ℝ, ∀ x : E, ((a * ‖x‖ + b : ℝ) : EReal) ≤ f x := by
  obtain ⟨B, hB⟩ := hf.exists_lower_bound_space
  obtain ⟨x₀, hx₀⟩ := hf.nonempty_effectiveDomain
  rw [mem_effectiveDomain_iff] at hx₀
  set m₀ : ℝ := (f x₀).toReal
  have hm₀ : (m₀ : EReal) = f x₀ := EReal.coe_toReal hx₀ (cc_ne_bot hf x₀)
  obtain ⟨R, hR⟩ := (cc_coercive hf (m₀ + 1)).subset_closedBall (0 : E)
  set R₁ : ℝ := max R 0 + ‖x₀‖ + 1
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  set a : ℝ := 1 / R₁
  have ha_pos : 0 < a := one_div_pos.mpr hR₁_pos
  set b : ℝ := min (B - a * (‖x₀‖ + R₁)) (m₀ - a * ‖x₀‖)
  refine ⟨a, ha_pos, b, fun x ↦ ?_⟩
  by_cases hdist : ‖x - x₀‖ ≤ R₁
  · have hx_norm : ‖x‖ ≤ ‖x₀‖ + R₁ := by
      calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + R₁ := by linarith
    have hle : a * ‖x‖ + b ≤ B := by
      have h1 : b ≤ B - a * (‖x₀‖ + R₁) := min_le_left _ _
      have h2 : a * ‖x‖ ≤ a * (‖x₀‖ + R₁) := mul_le_mul_of_nonneg_left hx_norm ha_pos.le
      linarith
    exact le_trans (EReal.coe_le_coe_iff.mpr hle) (hB x)
  · push Not at hdist
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · rw [hx_top]; exact le_top
    set fx : ℝ := (f x).toReal
    have hfx : (fx : EReal) = f x := EReal.coe_toReal hx_top (cc_ne_bot hf x)
    set θ : ℝ := R₁ / ‖x - x₀‖
    have hnx_pos : 0 < ‖x - x₀‖ := lt_trans hR₁_pos hdist
    have hθ_pos : 0 < θ := div_pos hR₁_pos hnx_pos
    have hθ_lt : θ < 1 := (div_lt_one hnx_pos).mpr hdist
    set y : E := (1 - θ) • x₀ + θ • x
    have hy_sub : y - x₀ = θ • (x - x₀) := by dsimp only [y]; module
    have hy_norm_sub : ‖y - x₀‖ = R₁ := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      exact div_mul_cancel₀ R₁ hnx_pos.ne'
    have hy_gt_R : R < ‖y‖ := by
      have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := by
        calc ‖y - x₀‖ = ‖y + (-x₀)‖ := by congr 1; abel
          _ ≤ ‖y‖ + ‖-x₀‖ := norm_add_le _ _
          _ = ‖y‖ + ‖x₀‖ := by rw [norm_neg]
      rw [hy_norm_sub] at htri
      dsimp only [R₁] at htri
      linarith [le_max_left R 0]
    have hy_gt_m₀ : ((m₀ + 1 : ℝ) : EReal) < f y := by
      by_contra hle; push Not at hle
      have hball : ‖y‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR hle
      linarith
    have hj := hf.jensen (x := x₀) (y := x) (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (by ring)
    change f y ≤ _ at hj
    rw [← hm₀, ← hfx, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hj
    have hcomb_gt : m₀ + 1 < (1 - θ) * m₀ + θ * fx :=
      EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hy_gt_m₀ hj)
    have h1_lt : 1 < θ * (fx - m₀) := by linarith
    have hdiv_lt : 1 / θ < fx - m₀ := (div_lt_iff₀ hθ_pos).mpr (by linarith)
    have h1_div_θ : 1 / θ = a * ‖x - x₀‖ := by
      dsimp only [θ, a]
      field_simp [hR₁_pos.ne', hnx_pos.ne']
    have htri2 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
    have hle_fx : a * ‖x‖ + b ≤ fx := by
      have hb2 : b ≤ m₀ - a * ‖x₀‖ := min_le_right _ _
      have ha_mul : a * (‖x‖ - ‖x₀‖) ≤ a * ‖x - x₀‖ := mul_le_mul_of_nonneg_left htri2 ha_pos.le
      linarith
    rw [← hfx]
    exact EReal.coe_le_coe_iff.mpr hle_fx

private lemma convex_strictSublevel_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → EReal} (hf : IsCoerciveConvex f) (s : ℝ) :
    Convex ℝ {x : F | f x < (s : EReal)} := by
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
      have h3 : a * s + b * s = s := by
        calc a * s + b * s = (a + b) * s := by ring
          _ = s := by rw [hab, one_mul]
      linarith
  exact lt_of_le_of_lt hj (EReal.coe_lt_coe_iff.mpr hcomb)

variable [MeasurableSpace E] [BorelSpace E]

/-- For any coercive convex `f : E → EReal` on a finite-dimensional real inner product space,
`x ↦ expNegEReal (f x)` is `NullMeasurable` with respect to Lebesgue measure. -/
theorem IsCoerciveConvex.nullMeasurable_expNegEReal {f : E → EReal} (hf : IsCoerciveConvex f) :
    NullMeasurable (fun x : E ↦ expNegEReal (f x)) volume := by
  have hgen : @NullMeasurable E ℝ _ (MeasurableSpace.generateFrom (range (Ioi : ℝ → Set ℝ)))
      (fun x : E ↦ expNegEReal (f x)) volume := by
    refine nullMeasurable_generateFrom ?_
    rintro _ ⟨t, rfl⟩
    change NullMeasurableSet {x : E | t < expNegEReal (f x)} volume
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have huniv : {x : E | t < expNegEReal (f x)} = univ :=
        eq_univ_of_forall fun x ↦ lt_of_lt_of_le ht_neg (expNegEReal_nonneg _)
      rw [huniv]
      exact nullMeasurableSet_univ
    · have hdom : {x : E | 0 < expNegEReal (f x)} = effectiveDomain f := by
        ext x
        simp only [mem_ofPred_eq, mem_effectiveDomain_iff]
        exact ⟨fun h htop ↦ by rw [htop, expNegEReal_top] at h; exact lt_irrefl 0 h,
          fun htop ↦ expNegEReal_pos htop (cc_ne_bot hf x)⟩
      rw [hdom]
      exact hf.convex_effectiveDomain.nullMeasurableSet volume
    · have hsub : {x : E | t < expNegEReal (f x)} =
          {x : E | f x < ((-Real.log t : ℝ) : EReal)} := by
        ext x
        exact lt_expNegEReal_iff (cc_ne_bot hf x) ht_pos
      rw [hsub]
      exact (convex_strictSublevel_space hf (-Real.log t)).nullMeasurableSet volume
  have hb : Real.measurableSpace =
      MeasurableSpace.generateFrom (range (Ioi : ℝ → Set ℝ)) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi (α := ℝ))
  change @NullMeasurable E ℝ _ Real.measurableSpace (fun x : E ↦ expNegEReal (f x)) volume
  rw [hb]
  exact hgen

/-- `x ↦ expNegEReal (f x)` is `AEMeasurable` with respect to Lebesgue measure. -/
theorem IsCoerciveConvex.aemeasurable_expNegEReal {f : E → EReal} (hf : IsCoerciveConvex f) :
    AEMeasurable (fun x : E ↦ expNegEReal (f x)) volume :=
  hf.nullMeasurable_expNegEReal.aemeasurable

/-- `x ↦ ennrealExpNegEReal (f x)` is `AEMeasurable` with respect to Lebesgue measure. -/
theorem IsCoerciveConvex.aemeasurable_ennrealExpNegEReal {f : E → EReal}
    (hf : IsCoerciveConvex f) :
    AEMeasurable (fun x : E ↦ ennrealExpNegEReal (f x)) volume := by
  have heq : (fun x : E ↦ ennrealExpNegEReal (f x)) =
      fun x : E ↦ ENNReal.ofReal (expNegEReal (f x)) := by
    ext x
    exact ennrealExpNegEReal_eq_ofReal (cc_ne_bot hf x)
  rw [heq]
  exact ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable_expNegEReal

/-- For any extended-real coercive convex `f : E → EReal` on a finite-dimensional real inner
product space, `x ↦ expNegEReal (f x)` is Bochner integrable. -/
theorem IsCoerciveConvex.integrable_expNegEReal {f : E → EReal} (hf : IsCoerciveConvex f) :
    Integrable (fun x : E ↦ expNegEReal (f x)) volume := by
  obtain ⟨a, ha, b, hlin⟩ := hf.exists_linear_lower_bound
  have hdom : Integrable (fun x : E ↦ Real.exp (-b) * Real.exp (-a * ‖x‖)) volume :=
    (integrable_exp_neg_mul_norm (E := E) ha).const_mul (Real.exp (-b))
  refine hdom.mono' hf.aemeasurable_expNegEReal.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (expNegEReal_nonneg _)]
  calc expNegEReal (f x)
      ≤ expNegEReal ((a * ‖x‖ + b : ℝ) : EReal) :=
        expNegEReal_le_expNegEReal (EReal.coe_ne_bot _) (hlin x)
    _ = Real.exp (-(a * ‖x‖ + b)) := expNegEReal_coe _
    _ = Real.exp (-b) * Real.exp (-a * ‖x‖) := by rw [← Real.exp_add]; congr 1; ring

private lemma lintegral_ennrealExpNegEReal_steinerSymm1D {g : ℝ → EReal}
    (hg : IsCoerciveConvex g) :
    ∫⁻ t : ℝ, ennrealExpNegEReal (steinerSymm1D g t) =
      ∫⁻ t : ℝ, ennrealExpNegEReal (g t) := by
  have hSg : IsCoerciveConvex (steinerSymm1D g) := steinerSymm1D_isCoerciveConvex hg
  have heq1 : (fun t : ℝ ↦ ennrealExpNegEReal (steinerSymm1D g t)) =
      fun t : ℝ ↦ ENNReal.ofReal (expNegEReal (steinerSymm1D g t)) := by
    ext t; exact ennrealExpNegEReal_eq_ofReal (cc_ne_bot hSg t)
  have heq2 : (fun t : ℝ ↦ ennrealExpNegEReal (g t)) =
      fun t : ℝ ↦ ENNReal.ofReal (expNegEReal (g t)) := by
    ext t; exact ennrealExpNegEReal_eq_ofReal (cc_ne_bot hg t)
  rw [heq1, heq2,
    lintegral_eq_lintegral_meas_lt volume
      (Eventually.of_forall fun t ↦ expNegEReal_nonneg _) hSg.aemeasurable_expNegEReal,
    lintegral_eq_lintegral_meas_lt volume
      (Eventually.of_forall fun t ↦ expNegEReal_nonneg _) hg.aemeasurable_expNegEReal]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hs1 : {t : ℝ | r < expNegEReal (steinerSymm1D g t)} =
      {t : ℝ | steinerSymm1D g t < ((-Real.log r : ℝ) : EReal)} := by
    ext t; exact lt_expNegEReal_iff (cc_ne_bot hSg t) hr
  have hs2 : {t : ℝ | r < expNegEReal (g t)} =
      {t : ℝ | g t < ((-Real.log r : ℝ) : EReal)} := by
    ext t; exact lt_expNegEReal_iff (cc_ne_bot hg t) hr
  rw [hs1, hs2]
  exact steinerSymm1D_volume_strictSublevel hg (-Real.log r)

/-- Proposition 2.2 (`\label{36}`, `ℝ≥0∞` version): `∫⁻ e^{-S_u f} = ∫⁻ e^{-f}` for any coercive
convex `f : E → EReal` and unit vector `u`. -/
theorem lintegral_ennrealExpNegEReal_steinerSymm {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) :
    ∫⁻ x : E, ennrealExpNegEReal (steinerSymm u f x) =
      ∫⁻ x : E, ennrealExpNegEReal (f x) := by
  have hSf : IsCoerciveConvex (steinerSymm u f) := steinerSymm_isCoerciveConvex hu hf
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line u hu hSf.aemeasurable_ennrealExpNegEReal,
    TauCeti.lintegral_eq_lintegral_lintegral_line u hu hf.aemeasurable_ennrealExpNegEReal]
  refine lintegral_congr fun y ↦ ?_
  have hy' : ⟪u, (y : E)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u) y.2
  have hslice : ∀ t : ℝ,
      steinerSymm u f ((y : E) + t • u) = steinerSymm1D (fun s ↦ f ((y : E) + s • u)) t :=
    steinerSymm_apply_add_smul hu f hy'
  simp_rw [hslice]
  by_cases hdom : ∃ s₀ : ℝ, f ((y : E) + s₀ • u) ≠ ⊤
  · exact lintegral_ennrealExpNegEReal_steinerSymm1D (hf.slice hu hdom)
  · push Not at hdom
    have htop1 : ∀ t : ℝ, steinerSymm1D (fun s ↦ f ((y : E) + s • u)) t = ⊤ := fun t ↦ by
      rw [← hslice t]
      apply steinerSymm_eq_top_of_slice_top
      rw [orthProj_add_smul hu hy' t]
      exact hdom
    simp_rw [htop1, hdom]

/-- Proposition 2.2 (`\label{36}`): invariance of the integral `∫ e^{-S_u f} = ∫ e^{-f}` for any
coercive convex `f : E → EReal` and unit vector `u` on a finite-dimensional real inner product
space. -/
theorem integral_expNegEReal_steinerSymm {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hf : IsCoerciveConvex f) :
    ∫ x : E, expNegEReal (steinerSymm u f x) = ∫ x : E, expNegEReal (f x) := by
  have hSf : IsCoerciveConvex (steinerSymm u f) := steinerSymm_isCoerciveConvex hu hf
  have hnn1 : 0 ≤ ∫ x : E, expNegEReal (steinerSymm u f x) :=
    integral_nonneg fun _ ↦ expNegEReal_nonneg _
  have hnn2 : 0 ≤ ∫ x : E, expNegEReal (f x) :=
    integral_nonneg fun _ ↦ expNegEReal_nonneg _
  have hlin := lintegral_ennrealExpNegEReal_steinerSymm hu hf
  have heq1 : (∫⁻ x : E, ennrealExpNegEReal (steinerSymm u f x)) =
      ENNReal.ofReal (∫ x : E, expNegEReal (steinerSymm u f x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSf.integrable_expNegEReal
      (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
    exact lintegral_congr fun x ↦ ennrealExpNegEReal_eq_ofReal (cc_ne_bot hSf x)
  have heq2 : (∫⁻ x : E, ennrealExpNegEReal (f x)) =
      ENNReal.ofReal (∫ x : E, expNegEReal (f x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_expNegEReal
      (Eventually.of_forall fun _ ↦ expNegEReal_nonneg _)]
    exact lintegral_congr fun x ↦ ennrealExpNegEReal_eq_ofReal (cc_ne_bot hf x)
  rw [heq1, heq2] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hlin

/-- Euclidean space specialization of Proposition 2.2 (`\label{36}`). -/
theorem proposition_36_euclidean {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsCoerciveConvex f) :
    ∫ x : EuclideanSpace ℝ (Fin n), expNegEReal (steinerSymm u f x) =
      ∫ x : EuclideanSpace ℝ (Fin n), expNegEReal (f x) :=
  integral_expNegEReal_steinerSymm hu hf

end IntegralInvariance

end Papers.arxiv_1403_0319
