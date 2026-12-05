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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Definitions for Steiner Symmetrization of Coercive Convex Functions

Core definitions and basic API for the functional Steiner symmetrizations, coercive convex
extended-real functions, symmetry predicates, Legendre transform, and polar function studied in
Youjiang Lin, Gangsong Leng, and Lujun Guo, *A new approach to Steiner symmetrization of coercive
convex functions* (`arXiv:1403.0319v1`).

## Main declarations

- `Papers.«arxiv-1403.0319».IsCoerciveConvex`: coercive proper convex extended-real function
  `f : E → EReal` (never `⊥`, not identically `⊤`, convex epigraph, bounded real sublevel sets,
  equivalently `lim_{‖x‖ → ∞} f(x) = +∞`).
- `Papers.«arxiv-1403.0319».IsCoerciveConvexReal`: real-valued coercive convex function `E → ℝ`.
- `Papers.«arxiv-1403.0319».isBounded_sublevel_iff_tendsto_cobounded`,
  `Papers.«arxiv-1403.0319».IsCoerciveConvex.tendsto_cobounded_top`: equivalence between bounded
  real sublevel sets and `f(x) → +∞` along `Bornology.cobounded E`.
- `Papers.«arxiv-1403.0319».effectiveDomain`, `Papers.«arxiv-1403.0319».epigraph`,
  `Papers.«arxiv-1403.0319».expNegEReal`, `Papers.«arxiv-1403.0319».ennrealExpNegEReal`:
  effective domain, epigraph, and extended exponential `e^{-f}` (taking `0` at `⊤`).
- `Papers.«arxiv-1403.0319».barSteinerSymm`: classical level-set functional Steiner symmetrization
  `\bar{S}_u f` (Definition 1).
- `Papers.«arxiv-1403.0319».tildeSteinerSymm`, `Papers.«arxiv-1403.0319».tildeSteinerSymm1D`:
  Artstein–Klartag–Milman functional Steiner transformation `\widetilde{S}_u f` (Definition 2).
- `Papers.«arxiv-1403.0319».steinerSymm`, `Papers.«arxiv-1403.0319».steinerSymm1D`:
  functional Steiner symmetrization `S_u f` and its one-dimensional specialization `S f`
  (Definition 3).
- `Papers.«arxiv-1403.0319».chordSteinerSymm`: chord-midpoint Steiner symmetrization `S_H K` of a
  subset `K ⊆ E` about `H = u^\perp`.
- `Papers.«arxiv-1403.0319».IsSymmetricAboutHyperplane`, `Papers.«arxiv-1403.0319».IsUnconditional`,
  `Papers.«arxiv-1403.0319».IsEvenAbout`, `Papers.«arxiv-1403.0319».legendreTransform`,
  `Papers.«arxiv-1403.0319».legendreTransformAbout`, `Papers.«arxiv-1403.0319».polarFuncAbout`.

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Definition 1 (eq. (1.1)): `barSteinerSymm`
  - Definition 2 (eq. (1.2)): `tildeSteinerSymm`, `tildeSteinerSymm1D`
  - Definition 3 (eqs. (1.3), (2.1)): `steinerSymm`, `steinerSymm1D`
  - Remark, items 2–3 (eqs. (2.36)–(2.37)): `chordSteinerSymm`, `epigraph`
  - Section 2 symmetry predicates: `IsSymmetricAboutHyperplane`, `IsUnconditional`, `IsEvenAbout`
  - Section 4 (eq. (4.1)): `legendreTransform`, `legendreTransformAbout`, `polarFuncAbout`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1403_0319

section DomainEpigraph

variable {E : Type*}

/-- Effective domain `{x ∈ E | f x ≠ ⊤}` of an extended-real function `f : E → EReal`. -/
def effectiveDomain (f : E → EReal) : Set E :=
  {x : E | f x ≠ ⊤}

theorem effectiveDomain_def (f : E → EReal) :
    effectiveDomain f = {x : E | f x ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effectiveDomain_iff {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x ≠ ⊤ := by rfl

/-- Epigraph `{(x, y) ∈ E × ℝ | f x ≤ y}` of an extended-real function `f : E → EReal`. -/
def epigraph (f : E → EReal) : Set (E × ℝ) :=
  {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem epigraph_def (f : E → EReal) :
    epigraph f = {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by rfl

@[simp, grind =]
theorem mem_epigraph_iff {f : E → EReal} {p : E × ℝ} :
    p ∈ epigraph f ↔ f p.1 ≤ (p.2 : EReal) := by rfl

end DomainEpigraph

section CoerciveConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → EReal` is coercive convex (corresponding to coercive convex functions
`E → ℝ ∪ {+∞}`) if it never takes `⊥`, is not identically `⊤`, has a convex epigraph, and has
bounded real sublevel sets (equivalently `lim_{‖x‖ → ∞} f(x) = +∞`). -/
def IsCoerciveConvex (f : E → EReal) : Prop :=
  (∀ x : E, f x ≠ ⊥) ∧ (∃ x : E, f x ≠ ⊤) ∧
    Convex ℝ (epigraph f) ∧ ∀ t : ℝ, Bornology.IsBounded {x : E | f x ≤ (t : EReal)}

theorem isCoerciveConvex_def (f : E → EReal) :
    IsCoerciveConvex f ↔
      (∀ x : E, f x ≠ ⊥) ∧ (∃ x : E, f x ≠ ⊤) ∧
        Convex ℝ (epigraph f) ∧ ∀ t : ℝ, Bornology.IsBounded {x : E | f x ≤ (t : EReal)} := by
  rfl

/-- Real-valued coercive convex function `f : E → ℝ`: convex on `univ` and coercive as an
`EReal`-valued function. -/
def IsCoerciveConvexReal (f : E → ℝ) : Prop :=
  ConvexOn ℝ univ f ∧ ∀ t : ℝ, Bornology.IsBounded {x : E | (f x : EReal) ≤ (t : EReal)}

theorem isCoerciveConvexReal_def (f : E → ℝ) :
    IsCoerciveConvexReal f ↔
      ConvexOn ℝ univ f ∧ ∀ t : ℝ, Bornology.IsBounded {x : E | (f x : EReal) ≤ (t : EReal)} := by
  rfl

omit [NormedSpace ℝ E] in
/-- Boundedness of all real sublevel sets `{x | f x ≤ t}` is equivalent to `f(x) → +∞` along the
cobounded filter `Bornology.cobounded E`. -/
theorem isBounded_sublevel_iff_tendsto_cobounded {f : E → EReal} :
    (∀ t : ℝ, Bornology.IsBounded {x : E | f x ≤ (t : EReal)}) ↔
      Tendsto f (Bornology.cobounded E) (𝓝 (⊤ : EReal)) := by
  rw [tendsto_def]
  refine ⟨fun hφ s hs ↦ ?_, fun hlim t ↦ Bornology.isBounded_def.mpr ?_⟩
  · obtain ⟨t, hat⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [Bornology.isBounded_def.mp (hφ t)] with x hx using hat (by simpa using hx)
  · filter_upwards [hlim _ (Ioi_mem_nhds (EReal.coe_lt_top t))] with x hx
    simpa using not_le_of_gt (show (t : EReal) < f x from hx)

/-- Every coercive convex function satisfies `f(x) → +∞` along `Bornology.cobounded E`. -/
theorem IsCoerciveConvex.tendsto_cobounded_top {f : E → EReal} (hf : IsCoerciveConvex f) :
    Tendsto f (Bornology.cobounded E) (𝓝 (⊤ : EReal)) :=
  isBounded_sublevel_iff_tendsto_cobounded.mp hf.2.2.2

/-- Coercion of a real-valued coercive convex function is coercive convex as an `EReal`-valued
function. -/
theorem IsCoerciveConvexReal.toEReal {f : E → ℝ} (hf : IsCoerciveConvexReal f) :
    IsCoerciveConvex (fun x ↦ (f x : EReal)) := by
  refine ⟨fun x ↦ EReal.coe_ne_bot (f x), ⟨0, EReal.coe_ne_top (f 0)⟩, ?_, hf.2⟩
  have hconv := hf.1.convex_epigraph
  have heq : {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ f p.1 ≤ p.2} =
      epigraph (fun x ↦ (f x : EReal)) := by
    ext ⟨x, y⟩
    simp [epigraph_def]
  rwa [heq] at hconv

private lemma ereal_coe_mul_ne_bot {c : ℝ} (hc : 0 ≤ c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hx_top
    · rw [EReal.coe_mul_top_of_pos hc_pos]
      exact top_ne_bot
    · rw [← EReal.coe_toReal hx_top hx, ← EReal.coe_mul]
      exact EReal.coe_ne_bot _

private lemma ereal_coe_mul_le_mul {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · exact (EReal.coe_mul_le_coe_mul_iff hc_pos x y).mpr hxy

/-- Characterization of epigraph convexity by the Jensen inequality in `EReal` for functions never
taking `⊥`. -/
theorem convex_epigraph_iff_jensen {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    Convex ℝ (epigraph f) ↔
      ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
  constructor
  · intro hconv x y a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    rcases eq_or_ne (f x) ⊤ with hx | hx
    · rw [hx, EReal.coe_mul_top_of_pos ha_pos,
        EReal.top_add_of_ne_bot (ereal_coe_mul_ne_bot hb (hbot y))]
      exact le_top
    rcases eq_or_ne (f y) ⊤ with hy | hy
    · rw [hy, EReal.coe_mul_top_of_pos hb_pos,
        EReal.add_top_of_ne_bot (ereal_coe_mul_ne_bot ha (hbot x))]
      exact le_top
    have hle := TauCeti.le_coe_of_convex_epigraph hconv hx hy ha hb hab
    have hfx : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx (hbot x)
    have hfy : ((f y).toReal : EReal) = f y := EReal.coe_toReal hy (hbot y)
    simpa only [EReal.coe_add, EReal.coe_mul, hfx, hfy] using hle
  · intro hj ⟨x, r⟩ hr ⟨y, s⟩ hs a b ha hb hab
    simp only [epigraph_def, mem_ofPred_eq] at hr hs ⊢
    calc f (a • x + b • y)
        ≤ (a : EReal) * f x + (b : EReal) * f y := hj x y a b ha hb hab
      _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (s : EReal) :=
          add_le_add (ereal_coe_mul_le_mul ha hr) (ereal_coe_mul_le_mul hb hs)
      _ = ((a * r + b * s : ℝ) : EReal) := by
          simp only [EReal.coe_add, EReal.coe_mul]

/-- The Jensen inequality for a coercive convex function `f : E → EReal`. -/
theorem IsCoerciveConvex.jensen {f : E → EReal} (hf : IsCoerciveConvex f)
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
  (convex_epigraph_iff_jensen hf.1).mp hf.2.2.1 x y a b ha hb hab

/-- The effective domain of a coercive convex function is convex. -/
theorem IsCoerciveConvex.convex_effectiveDomain {f : E → EReal} (hf : IsCoerciveConvex f) :
    Convex ℝ (effectiveDomain f) :=
  TauCeti.convex_setOf_ne_top hf.2.2.1

/-- The effective domain of a coercive convex function is nonempty. -/
theorem IsCoerciveConvex.nonempty_effectiveDomain {f : E → EReal} (hf : IsCoerciveConvex f) :
    (effectiveDomain f).Nonempty :=
  hf.2.1

/-- On its effective domain, `toReal ∘ f` is real-convex. -/
theorem IsCoerciveConvex.convexOn_toReal {f : E → EReal} (hf : IsCoerciveConvex f) :
    ConvexOn ℝ (effectiveDomain f) (fun x ↦ (f x).toReal) :=
  TauCeti.convexOn_toReal hf.2.2.1 hf.1

/-- An extended-real coercive convex function with full effective domain yields a real-valued
coercive convex function `x ↦ (f x).toReal`. -/
theorem IsCoerciveConvex.isCoerciveConvexReal_toReal {f : E → EReal}
    (hf : IsCoerciveConvex f) (hdom : ∀ x, f x ≠ ⊤) :
    IsCoerciveConvexReal (fun x ↦ (f x).toReal) := by
  have hdom_eq : effectiveDomain f = univ := eq_univ_of_forall hdom
  refine ⟨hdom_eq ▸ hf.convexOn_toReal, fun t ↦ ?_⟩
  have heq : {x : E | ((f x).toReal : EReal) ≤ (t : EReal)} = {x : E | f x ≤ (t : EReal)} := by
    ext x
    simp only [mem_ofPred_eq, EReal.coe_toReal (hdom x) (hf.1 x)]
  simpa only [heq] using hf.2.2.2 t

/-- Real-valued coercive convex functions are equivalently coercive convex `EReal`-valued
functions with full effective domain. -/
theorem isCoerciveConvexReal_iff_toEReal {f : E → ℝ} :
    IsCoerciveConvexReal f ↔ IsCoerciveConvex (fun x ↦ (f x : EReal)) := by
  refine ⟨IsCoerciveConvexReal.toEReal, fun hf ↦ ?_⟩
  simpa only [EReal.toReal_coe] using
    hf.isCoerciveConvexReal_toReal (fun x ↦ EReal.coe_ne_top (f x))

end CoerciveConvex

section ExpNeg

/-- Extended exponential `e^{-x}` for `x : EReal`, returning `0` when `x = ⊤` (or `⊥`) and
`Real.exp (-r)` for real `x = r`. -/
def expNegEReal (x : EReal) : ℝ :=
  if x = ⊤ ∨ x = ⊥ then 0 else Real.exp (-x.toReal)

theorem expNegEReal_def (x : EReal) :
    expNegEReal x = if x = ⊤ ∨ x = ⊥ then 0 else Real.exp (-x.toReal) := by rfl

@[simp, grind =]
theorem expNegEReal_top : expNegEReal ⊤ = 0 := by
  simp [expNegEReal_def]

@[simp, grind =]
theorem expNegEReal_coe (r : ℝ) : expNegEReal (r : EReal) = Real.exp (-r) := by
  simp [expNegEReal_def]

theorem expNegEReal_nonneg (x : EReal) : 0 ≤ expNegEReal x := by
  rw [expNegEReal_def]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Monotonicity (antitonicity) of `expNegEReal` away from `⊥`. -/
theorem expNegEReal_le_expNegEReal {x y : EReal} (hx : x ≠ ⊥) (hxy : x ≤ y) :
    expNegEReal y ≤ expNegEReal x := by
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · rw [expNegEReal_top]
    exact expNegEReal_nonneg x
  have hy_bot : y ≠ ⊥ := fun h ↦ hx (le_antisymm (hxy.trans h.le) bot_le)
  have hx_top : x ≠ ⊤ := fun h ↦ hy_top (top_le_iff.mp (h ▸ hxy))
  rw [← EReal.coe_toReal hx_top hx, ← EReal.coe_toReal hy_top hy_bot]
  rw [expNegEReal_coe, expNegEReal_coe]
  exact Real.exp_le_exp.mpr (neg_le_neg (EReal.toReal_le_toReal hxy hx hy_top))

/-- Strict positivity of `expNegEReal x` when `x ≠ ⊤` and `x ≠ ⊥`. -/
theorem expNegEReal_pos {x : EReal} (htop : x ≠ ⊤) (hbot : x ≠ ⊥) :
    0 < expNegEReal x := by
  rw [← EReal.coe_toReal htop hbot, expNegEReal_coe]
  exact Real.exp_pos _

/-- `ℝ≥0∞`-valued extended exponential `e^{-x}`, taking `0` at `⊤` and `∞` at `⊥`. -/
def ennrealExpNegEReal (x : EReal) : ℝ≥0∞ :=
  if x = ⊥ then ∞ else ENNReal.ofReal (expNegEReal x)

theorem ennrealExpNegEReal_def (x : EReal) :
    ennrealExpNegEReal x = if x = ⊥ then ∞ else ENNReal.ofReal (expNegEReal x) := by rfl

@[simp, grind =]
theorem ennrealExpNegEReal_top : ennrealExpNegEReal ⊤ = 0 := by
  simp [ennrealExpNegEReal_def]

@[simp, grind =]
theorem ennrealExpNegEReal_bot : ennrealExpNegEReal ⊥ = ∞ := by
  simp [ennrealExpNegEReal_def]

@[simp, grind =]
theorem ennrealExpNegEReal_coe (r : ℝ) :
    ennrealExpNegEReal (r : EReal) = ENNReal.ofReal (Real.exp (-r)) := by
  simp [ennrealExpNegEReal_def]

theorem ennrealExpNegEReal_eq_ofReal {x : EReal} (hx : x ≠ ⊥) :
    ennrealExpNegEReal x = ENNReal.ofReal (expNegEReal x) := by
  simp [ennrealExpNegEReal_def, hx]

theorem ennrealExpNegEReal_antitone : Antitone ennrealExpNegEReal := by
  intro x y hxy
  rcases eq_or_ne x ⊥ with rfl | hx
  · rw [ennrealExpNegEReal_bot]
    exact le_top
  have hy : y ≠ ⊥ := fun h ↦ hx (le_antisymm (hxy.trans h.le) bot_le)
  rw [ennrealExpNegEReal_eq_ofReal hx, ennrealExpNegEReal_eq_ofReal hy]
  exact ENNReal.ofReal_le_ofReal (expNegEReal_le_expNegEReal hx hxy)

/-- Superlevel sets of `expNegEReal ∘ f` match strict sublevel sets of `f`. -/
theorem lt_expNegEReal_iff {x : EReal} (hx : x ≠ ⊥) {t : ℝ} (ht : 0 < t) :
    t < expNegEReal x ↔ x < ((-Real.log t : ℝ) : EReal) := by
  rcases eq_or_ne x ⊤ with rfl | htop
  · simp [ht.le]
  rw [← EReal.coe_toReal htop hx, expNegEReal_coe, EReal.coe_lt_coe_iff]
  have hlog : Real.exp (Real.log t) = t := Real.exp_log ht
  constructor
  · intro h
    have h1 : Real.exp (Real.log t) < Real.exp (-x.toReal) := by rwa [hlog]
    have h2 := Real.exp_lt_exp.mp h1
    linarith
  · intro h
    rw [← hlog]
    exact Real.exp_lt_exp.mpr (by linarith)

/-- Measurability of `expNegEReal`. -/
theorem measurable_expNegEReal : Measurable expNegEReal := by
  have h1 : MeasurableSet ({⊤, ⊥} : Set EReal) :=
    (measurableSet_singleton ⊤).union (measurableSet_singleton ⊥)
  have heq : expNegEReal =
      Set.piecewise ({⊤, ⊥} : Set EReal) (fun _ ↦ 0) (fun x ↦ Real.exp (-x.toReal)) := by
    ext x
    simp [expNegEReal_def, Set.piecewise, mem_insert_iff, mem_singleton_iff]
  rw [heq]
  exact Measurable.piecewise h1 measurable_const
    (Real.measurable_exp.comp measurable_ereal_toReal.neg)

/-- Measurability of `ennrealExpNegEReal`. -/
theorem measurable_ennrealExpNegEReal : Measurable ennrealExpNegEReal := by
  have heq : ennrealExpNegEReal =
      Set.piecewise ({⊥} : Set EReal) (fun _ ↦ ∞) (fun x ↦ ENNReal.ofReal (expNegEReal x)) := by
    ext x
    simp [ennrealExpNegEReal_def, Set.piecewise]
  rw [heq]
  exact Measurable.piecewise (measurableSet_singleton ⊥) measurable_const
    (ENNReal.measurable_ofReal.comp measurable_expNegEReal)

end ExpNeg

section OneDimSymmDefs

/-- One-dimensional Artstein–Klartag–Milman functional Steiner transformation `\widetilde{S} f`:
`\widetilde{S} f(x) = inf_{x₁ + x₂ = x} [(1/2) f(2 x₁) + (1/2) f(-2 x₂)]`. -/
def tildeSteinerSymm1D (f : ℝ → EReal) (x : ℝ) : EReal :=
  ⨅ t₁ : ℝ, ((1 / 2 : ℝ) : EReal) * f (2 * t₁) + ((1 / 2 : ℝ) : EReal) * f (2 * t₁ - 2 * x)

theorem tildeSteinerSymm1D_def (f : ℝ → EReal) (x : ℝ) :
    tildeSteinerSymm1D f x =
      ⨅ t₁ : ℝ,
        ((1 / 2 : ℝ) : EReal) * f (2 * t₁) + ((1 / 2 : ℝ) : EReal) * f (2 * t₁ - 2 * x) := by rfl

/-- Equivalent `t₁ + t₂ = x` indexing for `tildeSteinerSymm1D`. -/
theorem tildeSteinerSymm1D_eq_iInf_pair (f : ℝ → EReal) (x : ℝ) :
    tildeSteinerSymm1D f x =
      ⨅ (t₁ : ℝ) (t₂ : ℝ) (_ : t₁ + t₂ = x),
        ((1 / 2 : ℝ) : EReal) * f (2 * t₁) + ((1 / 2 : ℝ) : EReal) * f (-2 * t₂) := by
  rw [tildeSteinerSymm1D_def]
  apply le_antisymm
  · refine le_iInf fun t₁ ↦ le_iInf fun t₂ ↦ le_iInf fun h ↦ ?_
    have h2 : -2 * t₂ = 2 * t₁ - 2 * x := by linarith
    rw [h2]
    exact iInf_le _ t₁
  · refine le_iInf fun t₁ ↦ ?_
    have h2 : 2 * t₁ - 2 * x = -2 * (x - t₁) := by ring
    rw [h2]
    exact iInf_le_of_le t₁ (iInf_le_of_le (x - t₁) (iInf_le_of_le (by ring) le_rfl))

/-- One-dimensional functional Steiner symmetrization `S f` (Definition 3, `n = 1`):
`S f(x) = sup_{λ ∈ [0,1]} inf_{x₁ + x₂ = x} [λ f(2 x₁) + (1 - λ) f(-2 x₂)]`. -/
def steinerSymm1D (f : ℝ → EReal) (x : ℝ) : EReal :=
  ⨆ (lam : Set.Icc (0 : ℝ) 1),
    ⨅ (t₁ : ℝ),
      ((lam : ℝ) : EReal) * f (2 * t₁) + ((1 - (lam : ℝ) : ℝ) : EReal) * f (2 * t₁ - 2 * x)

theorem steinerSymm1D_def (f : ℝ → EReal) (x : ℝ) :
    steinerSymm1D f x =
      ⨆ (lam : Set.Icc (0 : ℝ) 1),
        ⨅ (t₁ : ℝ),
          ((lam : ℝ) : EReal) * f (2 * t₁) +
            ((1 - (lam : ℝ) : ℝ) : EReal) * f (2 * t₁ - 2 * x) := by rfl

/-- Equivalent `t₁ + t₂ = x` indexing for `steinerSymm1D`. -/
theorem steinerSymm1D_eq_iSup_iInf_pair (f : ℝ → EReal) (x : ℝ) :
    steinerSymm1D f x =
      ⨆ (lam : Set.Icc (0 : ℝ) 1),
        ⨅ (t₁ : ℝ) (t₂ : ℝ) (_ : t₁ + t₂ = x),
          ((lam : ℝ) : EReal) * f (2 * t₁) +
            ((1 - (lam : ℝ) : ℝ) : EReal) * f (-2 * t₂) := by
  rw [steinerSymm1D_def]
  congr 1
  ext lam
  apply le_antisymm
  · refine le_iInf fun t₁ ↦ le_iInf fun t₂ ↦ le_iInf fun h ↦ ?_
    have h2 : -2 * t₂ = 2 * t₁ - 2 * x := by linarith
    rw [h2]
    exact iInf_le _ t₁
  · refine le_iInf fun t₁ ↦ ?_
    have h2 : 2 * t₁ - 2 * x = -2 * (x - t₁) := by ring
    rw [h2]
    exact iInf_le_of_le t₁ (iInf_le_of_le (x - t₁) (iInf_le_of_le (by ring) le_rfl))

/-- Equivalent `s ∈ ℝ` substitution (`s = 2 t₁`) for `steinerSymm1D`. -/
theorem steinerSymm1D_eq_iSup_iInf_shift (f : ℝ → EReal) (x : ℝ) :
    steinerSymm1D f x =
      ⨆ (lam : Set.Icc (0 : ℝ) 1),
        ⨅ (s : ℝ),
          ((lam : ℝ) : EReal) * f s + ((1 - (lam : ℝ) : ℝ) : EReal) * f (s - 2 * x) := by
  rw [steinerSymm1D_def]
  congr 1
  ext lam
  apply le_antisymm
  · refine le_iInf fun s ↦ ?_
    have h : 2 * (s / 2) = s := by ring
    simpa only [h] using iInf_le (fun t₁ : ℝ ↦
      ((lam : ℝ) : EReal) * f (2 * t₁) + ((1 - (lam : ℝ) : ℝ) : EReal) * f (2 * t₁ - 2 * x))
      (s / 2)
  · refine le_iInf fun t₁ ↦ iInf_le _ (2 * t₁)

/-- One-dimensional Steiner symmetrization is even: `S f(-x) = S f(x)`. -/
theorem steinerSymm1D_neg (f : ℝ → EReal) (x : ℝ) :
    steinerSymm1D f (-x) = steinerSymm1D f x := by
  rw [steinerSymm1D_eq_iSup_iInf_shift, steinerSymm1D_eq_iSup_iInf_shift]
  apply le_antisymm
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 := ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    have h2 : s - 2 * x - 2 * (-x) = s := by ring
    refine (iInf_le _ (s - 2 * x)).trans ?_
    rw [h2, h1, add_comm]
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 := ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    have h2 : s + 2 * x - 2 * x = s := by ring
    have h3 : s - 2 * (-x) = s + 2 * x := by ring
    refine (iInf_le _ (s + 2 * x)).trans ?_
    rw [h2, h3, h1, add_comm]

/-- Value of `steinerSymm1D` at `0`: `S f(0) = ⨅ s, f s`. -/
theorem steinerSymm1D_zero (f : ℝ → EReal) :
    steinerSymm1D f 0 = ⨅ s : ℝ, f s := by
  rw [steinerSymm1D_eq_iSup_iInf_shift]
  have hterm : ∀ (lam : Set.Icc (0 : ℝ) 1) (s : ℝ),
      ((lam : ℝ) : EReal) * f s + ((1 - (lam : ℝ) : ℝ) : EReal) * f (s - 2 * 0) = f s := by
    intro lam s
    simp only [mul_zero, sub_zero]
    rcases eq_or_ne (f s) ⊤ with htop | htop
    · rw [htop]
      rcases eq_or_lt_of_le lam.2.1 with h0 | hpos
      · rw [← h0]; simp
      · rw [EReal.coe_mul_top_of_pos hpos]
        rcases eq_or_lt_of_le (sub_nonneg.mpr lam.2.2) with h1 | h1pos
        · rw [← h1]; simp
        · rw [EReal.coe_mul_top_of_pos h1pos]; rfl
    · rcases eq_or_ne (f s) ⊥ with hbot | hbot
      · rw [hbot]
        rcases eq_or_lt_of_le lam.2.1 with h0 | hpos
        · rw [← h0]; simp
        · rw [EReal.coe_mul_bot_of_pos hpos]
          rcases eq_or_lt_of_le (sub_nonneg.mpr lam.2.2) with h1 | h1pos
          · rw [← h1]; simp
          · rw [EReal.coe_mul_bot_of_pos h1pos]; rfl
      · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1
        ring
  simp_rw [hterm]
  exact iSup_const

/-- Pointwise inequality `\widetilde{S} f ≤ S f` in one dimension. -/
theorem tildeSteinerSymm1D_le_steinerSymm1D (f : ℝ → EReal) (x : ℝ) :
    tildeSteinerSymm1D f x ≤ steinerSymm1D f x := by
  rw [tildeSteinerSymm1D_def, steinerSymm1D_def]
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [h12] using le_iSup
    (fun lam : Set.Icc (0 : ℝ) 1 ↦ ⨅ t₁ : ℝ,
      ((lam : ℝ) : EReal) * f (2 * t₁) + ((1 - (lam : ℝ) : ℝ) : EReal) * f (2 * t₁ - 2 * x))
    ⟨1 / 2, hmem⟩

end OneDimSymmDefs

section SymmetrizationDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical level-set functional Steiner symmetrization `\bar{S}_u F` (Definition 1) of a
nonnegative function `F : E → ℝ` along unit direction `u`:
`\bar{S}_u F(x) = ∫_{0}^{∞} 1_{S_u {y | F(y) > t}}(x) dt`, using `TauCeti.steinerSymmetrization`. -/
def barSteinerSymm (u : E) (hu : ‖u‖ = 1) (F : E → ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (TauCeti.steinerSymmetrization u hu {y : E | t < F y}).indicator 1 x

theorem barSteinerSymm_def (u : E) (hu : ‖u‖ = 1) (F : E → ℝ) (x : E) :
    barSteinerSymm u hu F x =
      ∫ t in Ioi (0 : ℝ),
        (TauCeti.steinerSymmetrization u hu {y : E | t < F y}).indicator 1 x := by rfl

/-- Orthogonal decomposition projection of `x` onto `u^\perp` for a unit vector `u` (`‖u‖ = 1`),
namely `x - ⟪u, x⟫ u`. -/
def orthProj (u : E) (x : E) : E :=
  x - ⟪u, x⟫ • u

theorem orthProj_def (u x : E) :
    orthProj u x = x - ⟪u, x⟫ • u := by rfl

theorem inner_orthProj_eq_zero {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪u, orthProj u x⟫ = 0 := by
  rw [orthProj_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem orthProj_add_inner_smul (u x : E) :
    orthProj u x + ⟪u, x⟫ • u = x := by
  rw [orthProj_def, sub_add_cancel]

theorem orthProj_add_smul {u : E} (hu : ‖u‖ = 1) {x' : E} (hx' : ⟪u, x'⟫ = 0) (t : ℝ) :
    orthProj u (x' + t • u) = x' := by
  rw [orthProj_def, inner_add_right, hx', zero_add, inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  simp

theorem inner_add_smul {u : E} (hu : ‖u‖ = 1) {x' : E} (hx' : ⟪u, x'⟫ = 0) (t : ℝ) :
    ⟪u, x' + t • u⟫ = t := by
  rw [inner_add_right, hx', zero_add, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- Artstein–Klartag–Milman functional Steiner transformation `\widetilde{S}_u f` (Definition 2)
of `f : E → EReal` about `u^\perp` (for `‖u‖ = 1`):
`(\widetilde{S}_u f)(x' + t u) = inf_{t₁ + t₂ = t} [(1/2) f(x' + 2 t₁ u) + (1/2) f(x' - 2 t₂ u)]`.
-/
def tildeSteinerSymm (u : E) (f : E → EReal) (x : E) : EReal :=
  tildeSteinerSymm1D (fun s ↦ f (orthProj u x + s • u)) ⟪u, x⟫

theorem tildeSteinerSymm_def (u : E) (f : E → EReal) (x : E) :
    tildeSteinerSymm u f x =
      tildeSteinerSymm1D (fun s ↦ f (orthProj u x + s • u)) ⟪u, x⟫ := by rfl

/-- Evaluation of `tildeSteinerSymm` in orthogonal coordinates `x = x' + t • u`. -/
theorem tildeSteinerSymm_apply {u : E} (hu : ‖u‖ = 1) (f : E → EReal)
    {x' : E} (hx' : ⟪u, x'⟫ = 0) (t : ℝ) :
    tildeSteinerSymm u f (x' + t • u) =
      ⨅ (t₁ : ℝ) (t₂ : ℝ) (_ : t₁ + t₂ = t),
        ((1 / 2 : ℝ) : EReal) * f (x' + (2 * t₁) • u) +
          ((1 / 2 : ℝ) : EReal) * f (x' - (2 * t₂) • u) := by
  rw [tildeSteinerSymm_def, orthProj_add_smul hu hx' t, inner_add_smul hu hx' t,
    tildeSteinerSymm1D_eq_iInf_pair]
  simp only [neg_mul, neg_smul, sub_eq_add_neg]

/-- Functional Steiner symmetrization `S_u f` (Definition 3) of `f : E → EReal` about `u^\perp`
(for `‖u‖ = 1`):
`(S_u f)(x' + t u) = sup_{λ ∈ [0,1]} inf_{t₁ + t₂ = t} [λ f(x' + 2 t₁ u) + (1 - λ) f(x' - 2 t₂ u)]`.
-/
def steinerSymm (u : E) (f : E → EReal) (x : E) : EReal :=
  steinerSymm1D (fun s ↦ f (orthProj u x + s • u)) ⟪u, x⟫

theorem steinerSymm_def (u : E) (f : E → EReal) (x : E) :
    steinerSymm u f x =
      steinerSymm1D (fun s ↦ f (orthProj u x + s • u)) ⟪u, x⟫ := by rfl

/-- Slicing identity: along any line `x' + ℝ u` with `x' ∈ u^\perp`, `S_u f` equals the 1D
Steiner symmetrization of the slice `s ↦ f (x' + s • u)`. -/
theorem steinerSymm_apply_add_smul {u : E} (hu : ‖u‖ = 1) (f : E → EReal)
    {x' : E} (hx' : ⟪u, x'⟫ = 0) (t : ℝ) :
    steinerSymm u f (x' + t • u) = steinerSymm1D (fun s ↦ f (x' + s • u)) t := by
  rw [steinerSymm_def, orthProj_add_smul hu hx' t, inner_add_smul hu hx' t]

/-- Evaluation of `steinerSymm` in orthogonal coordinates `x = x' + t • u` with the explicit
`t₁ + t₂ = t` infimum. -/
theorem steinerSymm_apply {u : E} (hu : ‖u‖ = 1) (f : E → EReal)
    {x' : E} (hx' : ⟪u, x'⟫ = 0) (t : ℝ) :
    steinerSymm u f (x' + t • u) =
      ⨆ (lam : Set.Icc (0 : ℝ) 1),
        ⨅ (t₁ : ℝ) (t₂ : ℝ) (_ : t₁ + t₂ = t),
          ((lam : ℝ) : EReal) * f (x' + (2 * t₁) • u) +
            ((1 - (lam : ℝ) : ℝ) : EReal) * f (x' - (2 * t₂) • u) := by
  rw [steinerSymm_apply_add_smul hu f hx' t, steinerSymm1D_eq_iSup_iInf_pair]
  simp only [neg_mul, neg_smul, sub_eq_add_neg]

/-- Pointwise inequality `\widetilde{S}_u f ≤ S_u f`. -/
theorem tildeSteinerSymm_le_steinerSymm (u : E) (f : E → EReal) (x : E) :
    tildeSteinerSymm u f x ≤ steinerSymm u f x :=
  tildeSteinerSymm1D_le_steinerSymm1D _ _

/-- Chord-midpoint Steiner symmetrization `S_H K` of a subset `K ⊆ E` about `H = u^\perp`
(Remark 2):
`S_H K = {x' + ((t₁ - t₂)/2) u | x' ∈ u^\perp, x' + t₁ u ∈ K, x' + t₂ u ∈ K}`. -/
def chordSteinerSymm (u : E) (K : Set E) : Set E :=
  {x : E | ∃ t₁ t₂ : ℝ,
    orthProj u x + t₁ • u ∈ K ∧ orthProj u x + t₂ • u ∈ K ∧
      ⟪u, x⟫ = (t₁ - t₂) / 2}

theorem chordSteinerSymm_def (u : E) (K : Set E) :
    chordSteinerSymm u K =
      {x : E | ∃ t₁ t₂ : ℝ,
        orthProj u x + t₁ • u ∈ K ∧ orthProj u x + t₂ • u ∈ K ∧
          ⟪u, x⟫ = (t₁ - t₂) / 2} := by rfl

@[simp, grind =]
theorem mem_chordSteinerSymm_iff {u : E} {K : Set E} {x : E} :
    x ∈ chordSteinerSymm u K ↔
      ∃ t₁ t₂ : ℝ,
        orthProj u x + t₁ • u ∈ K ∧ orthProj u x + t₂ • u ∈ K ∧
          ⟪u, x⟫ = (t₁ - t₂) / 2 := by rfl

/-- Chord-midpoint Steiner symmetrization preserves convexity. -/
theorem convex_chordSteinerSymm (u : E) {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (chordSteinerSymm u K) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨t₁, t₂, ht₁, ht₂, htx⟩
  rcases hy with ⟨s₁, s₂, hs₁, hs₂, hsy⟩
  have hproj : orthProj u (a • x + b • y) = a • orthProj u x + b • orthProj u y := by
    simp only [orthProj_def, inner_add_right, inner_smul_right, smul_sub, smul_smul, add_smul]
    module
  refine ⟨a * t₁ + b * s₁, a * t₂ + b * s₂, ?_, ?_, ?_⟩
  · rw [hproj]
    have hcomb :
        a • orthProj u x + b • orthProj u y + (a * t₁ + b * s₁) • u =
          a • (orthProj u x + t₁ • u) + b • (orthProj u y + s₁ • u) := by
      module
    rw [hcomb]
    exact hK ht₁ hs₁ ha hb hab
  · rw [hproj]
    have hcomb :
        a • orthProj u x + b • orthProj u y + (a * t₂ + b * s₂) • u =
          a • (orthProj u x + t₂ • u) + b • (orthProj u y + s₂ • u) := by
      module
    rw [hcomb]
    exact hK ht₂ hs₂ ha hb hab
  · rw [inner_add_right, inner_smul_right, inner_smul_right, htx, hsy]
    ring

end SymmetrizationDefs

section RealLineEquiv

/-- `S_1 f = steinerSymm1D f` on `ℝ`. -/
theorem steinerSymm_one_eq_steinerSymm1D (f : ℝ → EReal) (x : ℝ) :
    steinerSymm (1 : ℝ) f x = steinerSymm1D f x := by
  rw [steinerSymm_def]
  have hproj : orthProj (1 : ℝ) x = 0 := by
    rw [orthProj_def]
    simp
  simp [hproj]

/-- `S_{-1} f = steinerSymm1D f` on `ℝ`. -/
theorem steinerSymm_neg_one_eq_steinerSymm1D (f : ℝ → EReal) (x : ℝ) :
    steinerSymm (-1 : ℝ) f x = steinerSymm1D f x := by
  have hproj : orthProj (-1 : ℝ) x = 0 := by
    rw [orthProj_def]
    simp
  have h : steinerSymm (-1 : ℝ) f x = steinerSymm1D (fun s ↦ f (-s)) (-x) := by
    rw [steinerSymm_def, hproj]
    simp
  rw [h, steinerSymm1D_neg, steinerSymm1D_eq_iSup_iInf_shift, steinerSymm1D_eq_iSup_iInf_shift]
  apply le_antisymm
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 := ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    refine (iInf_le _ (-(s - 2 * x))).trans ?_
    have h2 : -(-(s - 2 * x) - 2 * x) = s := by ring
    have h3 : -(-(s - 2 * x)) = s - 2 * x := by ring
    rw [h1, h2, h3, add_comm]
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 := ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    refine (iInf_le _ (-s + 2 * x)).trans ?_
    have h2 : -s + 2 * x - 2 * x = -s := by ring
    have h3 : -(s - 2 * x) = -s + 2 * x := by ring
    rw [h1, h2, h3, add_comm]

end RealLineEquiv

section EvenAbout

variable {E : Type*} [AddGroup E]

/-- A function `f : E → α` is even about `z ∈ E` if `f (z + x) = f (z - x)` for all `x ∈ E`. -/
def IsEvenAbout {α : Type*} (z : E) (f : E → α) : Prop :=
  ∀ x : E, f (z + x) = f (z - x)

theorem isEvenAbout_def {α : Type*} (z : E) (f : E → α) :
    IsEvenAbout z f ↔ ∀ x : E, f (z + x) = f (z - x) := by rfl

/-- Evenness about `0` coincides with `Function.Even`. -/
theorem isEvenAbout_zero_iff {α : Type*} (f : E → α) :
    IsEvenAbout (0 : E) f ↔ Function.Even f := by
  simp only [isEvenAbout_def, zero_add, zero_sub, Function.Even]
  constructor
  · intro h x
    exact (h x).symm
  · intro h x
    exact (h x).symm

end EvenAbout

section SymmetryPredicates

/-- A function `f : EuclideanSpace ℝ (Fin n) → α` is unconditional if
`f (x₁, …, xₙ) = f (|x₁|, …, |xₙ|)` for every `x`. -/
def IsUnconditional {n : ℕ} {α : Type*} (f : EuclideanSpace ℝ (Fin n) → α) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n),
    f x = f (WithLp.toLp 2 (fun i ↦ |x i|))

theorem isUnconditional_def {n : ℕ} {α : Type*} (f : EuclideanSpace ℝ (Fin n) → α) :
    IsUnconditional f ↔
      ∀ x : EuclideanSpace ℝ (Fin n), f x = f (WithLp.toLp 2 (fun i ↦ |x i|)) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → α` is symmetric about the hyperplane `u^\perp` if
`f(x' + t u) = f(x' - t u)` for all `x' ∈ u^\perp` and `t ∈ ℝ`. -/
def IsSymmetricAboutHyperplane {α : Type*} (u : E) (f : E → α) : Prop :=
  ∀ x' : E, ⟪u, x'⟫ = 0 → ∀ t : ℝ, f (x' + t • u) = f (x' - t • u)

theorem isSymmetricAboutHyperplane_def {α : Type*} (u : E) (f : E → α) :
    IsSymmetricAboutHyperplane u f ↔
      ∀ x' : E, ⟪u, x'⟫ = 0 → ∀ t : ℝ, f (x' + t • u) = f (x' - t • u) := by rfl

/-- Coordinate reflection characterization of hyperplane symmetry for `‖u‖ = 1`. -/
theorem isSymmetricAboutHyperplane_iff_reflect {α : Type*} {u : E} (hu : ‖u‖ = 1) (f : E → α) :
    IsSymmetricAboutHyperplane u f ↔ ∀ x : E, f (x - (2 * ⟪u, x⟫) • u) = f x := by
  constructor
  · intro h x
    have hx' : ⟪u, orthProj u x⟫ = 0 := inner_orthProj_eq_zero hu x
    have h1 : x = orthProj u x + ⟪u, x⟫ • u := (orthProj_add_inner_smul u x).symm
    have h2 : x - (2 * ⟪u, x⟫) • u = orthProj u x - ⟪u, x⟫ • u := by
      rw [orthProj_def]
      module
    rw [h2, ← h (orthProj u x) hx' ⟪u, x⟫, ← h1]
  · intro h x' hx' t
    have hinner : ⟪u, x' + t • u⟫ = t := inner_add_smul hu hx' t
    have hsub : (x' + t • u) - (2 * ⟪u, x' + t • u⟫) • u = x' - t • u := by
      rw [hinner]
      module
    rw [← hsub, h (x' + t • u)]

/-- Legendre transform `\mathcal{L} f` of `f : E → EReal` with respect to the inner product,
defined directly via `TauCeti.fenchelConjugate`. -/
def legendreTransform (f : E → EReal) (x : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) f x

theorem legendreTransform_def (f : E → EReal) (x : E) :
    legendreTransform f x = TauCeti.fenchelConjugate (innerₗ E) f x := by rfl

@[simp, grind =]
theorem legendreTransform_apply (f : E → EReal) (x : E) :
    legendreTransform f x = ⨆ y : E, ((⟪y, x⟫ : EReal) - f y) := by
  rw [legendreTransform_def, TauCeti.fenchelConjugate_apply]
  simp [innerₗ_apply_apply]

/-- Legendre transform `\mathcal{L}^z f` about a center `z ∈ E`:
`\mathcal{L}^z f(x) = sup_{y ∈ E} [⟪x - z, y - z⟫ - f(y)]`. -/
def legendreTransformAbout (z : E) (f : E → EReal) (x : E) : EReal :=
  ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - f y)

theorem legendreTransformAbout_def (z : E) (f : E → EReal) (x : E) :
    legendreTransformAbout z f x = ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - f y) := by rfl

/-- At `z = 0`, `legendreTransformAbout 0` agrees with `legendreTransform`. -/
theorem legendreTransformAbout_zero (f : E → EReal) (x : E) :
    legendreTransformAbout 0 f x = legendreTransform f x := by
  rw [legendreTransformAbout_def, legendreTransform_apply]
  congr 1
  ext y
  simp [real_inner_comm]

/-- Polar function `F^z` about `z ∈ E` of a nonnegative function `F : E → ℝ` (eq. `\label{52}`):
`F^z(x) = inf_{y ∈ E} (e^{-⟪x - z, y - z⟫} / F(y))` in `ℝ≥0∞`. -/
def polarFuncAbout (z : E) (F : E → ℝ) (x : E) : ℝ≥0∞ :=
  ⨅ y : E, ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / ENNReal.ofReal (F y)

theorem polarFuncAbout_def (z : E) (F : E → ℝ) (x : E) :
    polarFuncAbout z F x =
      ⨅ y : E, ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / ENNReal.ofReal (F y) := by rfl

/-- Polarity–Legendre relation: if `F(y) = e^{-φ(y)}` for real-valued `φ`, then
`F^z(x) = e^{-\mathcal{L}^z φ(x)}` in `ℝ≥0∞`. -/
theorem polarFuncAbout_exp_neg (z : E) (φ : E → ℝ) (x : E) :
    polarFuncAbout z (fun y ↦ Real.exp (-φ y)) x =
      ennrealExpNegEReal (legendreTransformAbout z (fun y ↦ (φ y : EReal)) x) := by
  rw [polarFuncAbout_def, legendreTransformAbout_def]
  have hterm : ∀ y : E,
      ENNReal.ofReal (Real.exp (-⟪x - z, y - z⟫)) / ENNReal.ofReal (Real.exp (-φ y)) =
        ENNReal.ofReal (Real.exp (-(⟪x - z, y - z⟫ - φ y))) := by
    intro y
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2
    ring
  simp_rw [hterm]
  have hne_bot : (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal))) ≠ ⊥ := by
    intro h
    have h0 := le_iSup (fun y : E ↦ ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal))) (0 : E)
    rw [h, ← EReal.coe_sub] at h0
    exact EReal.coe_ne_bot _ (le_antisymm h0 bot_le)
  rw [ennrealExpNegEReal_eq_ofReal hne_bot]
  rcases eq_or_ne (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal))) ⊤ with htop | htop
  · rw [htop, expNegEReal_top, ENNReal.ofReal_zero]
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hM : ((-Real.log (ε : ℝ) : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
    rw [← htop] at hM
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp hM
    refine (iInf_le _ y).trans ?_
    rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith :
      -(⟪x - z, y - z⟫ - φ y) ≤ Real.log (ε : ℝ)))).trans ?_
    rw [Real.exp_log (NNReal.coe_pos.mpr hε)]
    simp
  · set L : ℝ := (⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal))).toReal
    have hL : (L : EReal) = ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal)) :=
      EReal.coe_toReal htop hne_bot
    rw [← hL, expNegEReal_coe]
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hpos : 0 < Real.exp (-L) + (ε : ℝ) := add_pos (Real.exp_pos _) (NNReal.coe_pos.mpr hε)
      have hlt : -Real.log (Real.exp (-L) + (ε : ℝ)) < L := by
        have h1 : Real.exp (-L) < Real.exp (-L) + (ε : ℝ) :=
          lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
        have h2 := Real.log_lt_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        linarith
      have hlt' : ((-Real.log (Real.exp (-L) + (ε : ℝ)) : ℝ) : EReal) <
          ⨆ y : E, ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal)) := by
        rw [← hL]
        exact EReal.coe_lt_coe_iff.mpr hlt
      obtain ⟨y, hy⟩ := lt_iSup_iff.mp hlt'
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
      refine (iInf_le _ y).trans ?_
      have hexp : Real.exp (-(⟪x - z, y - z⟫ - φ y)) ≤ Real.exp (-L) + (ε : ℝ) := by
        calc Real.exp (-(⟪x - z, y - z⟫ - φ y))
            ≤ Real.exp (Real.log (Real.exp (-L) + (ε : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-L) + (ε : ℝ) := Real.exp_log hpos
      exact (ENNReal.ofReal_le_ofReal hexp).trans (by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal])
    · refine le_iInf fun y ↦ ?_
      have hy : ((⟪x - z, y - z⟫ - φ y : ℝ) : EReal) ≤ (L : EReal) := by
        rw [hL, EReal.coe_sub]
        exact le_iSup (fun y : E ↦ ((⟪x - z, y - z⟫ : EReal) - (φ y : EReal))) y
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (neg_le_neg (EReal.coe_le_coe_iff.mp hy)))

end SymmetryPredicates

end Papers.arxiv_1403_0319
