module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaskar Tungatarov, S. A. Abdymanapov, D.
   K. Akhmed-Zaki, "The boundary value problem for second order ordinary linear differential
   equations with variable coefficients", arXiv:1407.0537 (v1), https://arxiv.org/abs/1407.0537.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Definitions, Function Spaces, and Integral Operators for `arXiv:1407.0537v1`

This module defines the canonical function spaces, norms, smallness condition, solution predicates
for the second-order linear differential equation and two-point boundary value Problem D, and the
iterated double-integral operators `B`, `B^n`, `g`, `a_k`, and `b_k` on `[0, x₁]`.

## Main declarations

* `Papers.arxiv_1407_0537.InLInfOn`: the class `S[0, x₁]` of measurable essentially bounded
  functions on `[0, x₁]`.
* `Papers.arxiv_1407_0537.essSupNormOn`: the essential supremum norm `|f|₀` on `[0, x₁]`.
* `Papers.arxiv_1407_0537.supNormOn`: the supremum norm `|f|₁ = sup_{x ∈ [0, x₁]} |f(x)|`.
* `Papers.arxiv_1407_0537.SmallnessCond`: the interval smallness condition `|a|₀ · x₁² < 2`.
* `Papers.arxiv_1407_0537.InWInf2C1`: the class `W_∞²[0, x₁] ∩ C¹[0, x₁]`.
* `Papers.arxiv_1407_0537.IsEq1Sol`: solution predicate for `u'' + a(x) u = f(x)` in class `(2)`.
* `Papers.arxiv_1407_0537.IsProblemDSol`: solution predicate for Problem D (`u(0) = α`,
  `u'(x₁) = β`).
* `Papers.arxiv_1407_0537.intOpB`, `Papers.arxiv_1407_0537.iterIntOpB`,
  `Papers.arxiv_1407_0537.inhomTermG`, `Papers.arxiv_1407_0537.seqA`,
  `Papers.arxiv_1407_0537.seqB`: the double-integral operators and coefficient sequences.

## Source correspondence

Formalizes Section 1 (equations `(1)`–`(4)`, `main.tex:53–97`) and the operator definitions of
Section 2 (equations `(5)`–`(9)`, `main.tex:106–153`) of `arXiv:1407.0537v1`.

## Formalization notes

* Equation `(3)` (`main.tex:88–89`) writes `x₁ < \sqrt{2 / |a|₀}` with the convention
  `\sqrt{2 / 0} = +\infty`. To avoid totalized real division by zero (`2 / 0 = 0`), `SmallnessCond`
  is stated equivalently as `|a|₀ · x₁² < 2`, with `smallnessCond_iff_lt_sqrt` establishing
  equivalence when `0 < x₁` and `0 < |a|₀`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

namespace Papers.arxiv_1407_0537

/-- The class `S[0, x₁]` of measurable, essentially bounded real-valued functions on `[0, x₁]`. -/
def InLInfOn (x₁ : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f ⊤ (volume.restrict (Icc 0 x₁))

/-- Unfolding lemma for `InLInfOn`. -/
theorem inLInfOn_def (x₁ : ℝ) (f : ℝ → ℝ) :
    InLInfOn x₁ f ↔ MemLp f ⊤ (volume.restrict (Icc 0 x₁)) :=
  Iff.rfl

/-- The essential supremum norm `|f|₀ = ess sup_{x ∈ [0, x₁]} |f(x)|` on `[0, x₁]`. -/
@[expose] noncomputable def essSupNormOn (x₁ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNormEssSup f (volume.restrict (Icc 0 x₁))).toReal

/-- Unfolding lemma for `essSupNormOn`. -/
theorem essSupNormOn_def (x₁ : ℝ) (f : ℝ → ℝ) :
    essSupNormOn x₁ f = (eLpNormEssSup f (volume.restrict (Icc 0 x₁))).toReal :=
  rfl

/-- The uniform supremum norm `|f|₁ = sup_{x ∈ [0, x₁]} |f(x)|` on `[0, x₁]`. -/
@[expose] noncomputable def supNormOn (x₁ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |f x|) '' Icc 0 x₁)

/-- Unfolding lemma for `supNormOn`. -/
theorem supNormOn_def (x₁ : ℝ) (f : ℝ → ℝ) :
    supNormOn x₁ f = sSup ((fun x ↦ |f x|) '' Icc 0 x₁) :=
  rfl

/-- The smallness condition `|a|₀ · x₁² < 2` corresponding to `x₁ < \sqrt{2 / |a|₀}` in `(3)`. -/
def SmallnessCond (a : ℝ → ℝ) (x₁ : ℝ) : Prop :=
  essSupNormOn x₁ a * x₁ ^ 2 < 2

/-- Unfolding lemma for `SmallnessCond`. -/
theorem smallnessCond_def (a : ℝ → ℝ) (x₁ : ℝ) :
    SmallnessCond a x₁ ↔ essSupNormOn x₁ a * x₁ ^ 2 < 2 :=
  Iff.rfl

/-- The function class `W_∞²[0, x₁] ∩ C¹[0, x₁]` of continuously differentiable functions on
`[0, x₁]` whose first derivative is the integral of an `S[0, x₁]` second derivative. -/
def InWInf2C1 (x₁ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u' v : ℝ → ℝ,
    ContinuousOn u' (Icc 0 x₁) ∧
    (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
    InLInfOn x₁ v ∧
    (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, v t) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (v x) x)

/-- Unfolding lemma for `InWInf2C1`. -/
theorem inWInf2C1_iff (x₁ : ℝ) (u : ℝ → ℝ) :
    InWInf2C1 x₁ u ↔
      ∃ u' v : ℝ → ℝ,
        ContinuousOn u' (Icc 0 x₁) ∧
        (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
        InLInfOn x₁ v ∧
        (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, v t) ∧
        (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (v x) x) :=
  Iff.rfl

/-- Solution predicate for `d²u/dx² + a(x) u = f(x)` on `[0, x₁]` in `W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
def IsEq1Sol (a f : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u' : ℝ → ℝ,
    ContinuousOn u' (Icc 0 x₁) ∧
    (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
    InLInfOn x₁ (fun t ↦ f t - a t * u t) ∧
    (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t)) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (f x - a x * u x) x)

/-- Unfolding lemma for `IsEq1Sol`. -/
theorem isEq1Sol_iff (a f : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) :
    IsEq1Sol a f x₁ u ↔
      ∃ u' : ℝ → ℝ,
        ContinuousOn u' (Icc 0 x₁) ∧
        (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
        InLInfOn x₁ (fun t ↦ f t - a t * u t) ∧
        (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t)) ∧
        (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (f x - a x * u x) x) :=
  Iff.rfl

/-- Solution predicate for Problem D: a solution of `(1)` in `W_∞²[0, x₁] ∩ C¹[0, x₁]`
satisfying `u(0) = α` and `u'(x₁) = β`. -/
def IsProblemDSol (a f : ℝ → ℝ) (x₁ α β : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ u' : ℝ → ℝ,
    ContinuousOn u' (Icc 0 x₁) ∧
    (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
    InLInfOn x₁ (fun t ↦ f t - a t * u t) ∧
    (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t)) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (f x - a x * u x) x) ∧
    u 0 = α ∧
    u' x₁ = β

/-- Unfolding lemma for `IsProblemDSol`. -/
theorem isProblemDSol_iff (a f : ℝ → ℝ) (x₁ α β : ℝ) (u : ℝ → ℝ) :
    IsProblemDSol a f x₁ α β u ↔
      ∃ u' : ℝ → ℝ,
        ContinuousOn u' (Icc 0 x₁) ∧
        (∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x) ∧
        InLInfOn x₁ (fun t ↦ f t - a t * u t) ∧
        (∀ y ∈ Icc 0 x₁, u' x₁ - u' y = ∫ t in y..x₁, (f t - a t * u t)) ∧
        (∀ᵐ x ∂volume.restrict (Icc 0 x₁), HasDerivAt u' (f x - a x * u x) x) ∧
        u 0 = α ∧
        u' x₁ = β :=
  Iff.rfl

/-- The integral operator `(Bu)(x) = ∫_0^x ∫_y^{x₁} a(t) u(t) dt dy`. -/
@[expose] noncomputable def intOpB (a : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t * u t

/-- Unfolding lemma for `intOpB`. -/
theorem intOpB_def (a : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    intOpB a x₁ u x = ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t * u t :=
  rfl

/-- The `n`-fold iterate `B^n u` with `B^0 u = u` and `B^{n+1} u = B(B^n u)`. -/
@[expose] noncomputable def iterIntOpB (a : ℝ → ℝ) (x₁ : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, u => u
  | n + 1, u => intOpB a x₁ (iterIntOpB a x₁ n u)

@[simp]
theorem iterIntOpB_zero (a : ℝ → ℝ) (x₁ : ℝ) (u : ℝ → ℝ) :
    iterIntOpB a x₁ 0 u = u :=
  rfl

@[simp]
theorem iterIntOpB_succ (a : ℝ → ℝ) (x₁ : ℝ) (n : ℕ) (u : ℝ → ℝ) :
    iterIntOpB a x₁ (n + 1) u = intOpB a x₁ (iterIntOpB a x₁ n u) :=
  rfl

/-- The double-integral source term `g(x) = ∫_0^x ∫_y^{x₁} f(t) dt dy`. -/
@[expose] noncomputable def inhomTermG (f : ℝ → ℝ) (x₁ : ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, f t

/-- Unfolding lemma for `inhomTermG`. -/
theorem inhomTermG_def (f : ℝ → ℝ) (x₁ : ℝ) (x : ℝ) :
    inhomTermG f x₁ x = ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, f t :=
  rfl

/-- The sequence `a_k(x)` (`k ≥ 1`): `a_1(x) = ∫_0^x ∫_y^{x₁} t a(t) dt dy` and
`a_{k+1}(x) = (B a_k)(x)`. -/
@[expose] noncomputable def seqA (a : ℝ → ℝ) (x₁ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, t * a t
  | k + 2 => intOpB a x₁ (seqA a x₁ (k + 1))

@[simp]
theorem seqA_zero (a : ℝ → ℝ) (x₁ : ℝ) : seqA a x₁ 0 = fun _ ↦ 0 :=
  rfl

theorem seqA_one (a : ℝ → ℝ) (x₁ : ℝ) (x : ℝ) :
    seqA a x₁ 1 x = ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, t * a t :=
  rfl

theorem seqA_succ_succ (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    seqA a x₁ (k + 2) = intOpB a x₁ (seqA a x₁ (k + 1)) :=
  rfl

/-- The sequence `b_k(x)` (`k ≥ 1`): `b_1(x) = ∫_0^x ∫_y^{x₁} a(t) dt dy` and
`b_{k+1}(x) = (B b_k)(x)`. -/
@[expose] noncomputable def seqB (a : ℝ → ℝ) (x₁ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun x ↦ ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t
  | k + 2 => intOpB a x₁ (seqB a x₁ (k + 1))

@[simp]
theorem seqB_zero (a : ℝ → ℝ) (x₁ : ℝ) : seqB a x₁ 0 = fun _ ↦ 0 :=
  rfl

theorem seqB_one (a : ℝ → ℝ) (x₁ : ℝ) (x : ℝ) :
    seqB a x₁ 1 x = ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, a t :=
  rfl

theorem seqB_succ_succ (a : ℝ → ℝ) (x₁ : ℝ) (k : ℕ) :
    seqB a x₁ (k + 2) = intOpB a x₁ (seqB a x₁ (k + 1)) :=
  rfl

/-! ### Basic Norm and Solution-Class Properties -/

/-- Every solution of `(1)` belongs to `W_∞²[0, x₁] ∩ C¹[0, x₁]`. -/
theorem IsEq1Sol.inWInf2C1 {a f : ℝ → ℝ} {x₁ : ℝ} {u : ℝ → ℝ} (hu : IsEq1Sol a f x₁ u) :
    InWInf2C1 x₁ u := by
  rcases hu with ⟨u', hu', hderiv, hLinf, hFTC, hae⟩
  exact ⟨u', fun t ↦ f t - a t * u t, hu', hderiv, hLinf, hFTC, hae⟩

/-- Every solution of Problem D solves `(1)` and satisfies the boundary conditions `u(0) = α` and
`u'(x₁) = β`. -/
theorem IsProblemDSol.isEq1Sol {a f : ℝ → ℝ} {x₁ α β : ℝ} {u : ℝ → ℝ}
    (hu : IsProblemDSol a f x₁ α β u) : IsEq1Sol a f x₁ u := by
  rcases hu with ⟨u', hu', hderiv, hLinf, hFTC, hae, _, _⟩
  exact ⟨u', hu', hderiv, hLinf, hFTC, hae⟩

/-- `essSupNormOn` is non-negative. -/
theorem essSupNormOn_nonneg (x₁ : ℝ) (f : ℝ → ℝ) : 0 ≤ essSupNormOn x₁ f :=
  ENNReal.toReal_nonneg

/-- For `0 < x₁` and `0 < |a|₀`, `SmallnessCond a x₁` is equivalent to `x₁ < √(2 / |a|₀)`. -/
theorem smallnessCond_iff_lt_sqrt {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 < x₁)
    (ha : 0 < essSupNormOn x₁ a) :
    SmallnessCond a x₁ ↔ x₁ < Real.sqrt (2 / essSupNormOn x₁ a) := by
  rw [smallnessCond_def, Real.lt_sqrt (le_of_lt hx₁), lt_div_iff₀' ha]

/-- Pointwise a.e. bound by `essSupNormOn` for `f ∈ S[0, x₁]`. -/
theorem ae_abs_le_essSupNormOn {x₁ : ℝ} {f : ℝ → ℝ} (hf : InLInfOn x₁ f) :
    ∀ᵐ t ∂volume.restrict (Icc 0 x₁), |f t| ≤ essSupNormOn x₁ f := by
  have hlt : eLpNormEssSup f (volume.restrict (Icc 0 x₁)) < ⊤ := by
    simpa [InLInfOn, MemLp, eLpNorm_exponent_top hf.aestronglyMeasurable] using hf
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Icc 0 x₁))] with t ht
  have ht' : ENNReal.ofReal |f t| ≤ eLpNormEssSup f (volume.restrict (Icc 0 x₁)) := by
    simpa [Real.eNorm_eq_ofReal_abs] using ht
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ht'

/-- A function in `S[0, x₁]` is interval-integrable on `[0, x₁]`. -/
theorem InLInfOn.intervalIntegrable {x₁ : ℝ} {f : ℝ → ℝ} (hx₁ : 0 ≤ x₁) (hf : InLInfOn x₁ f) :
    IntervalIntegrable f volume 0 x₁ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₁]
  refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
  have hfin : volume (Icc (0 : ℝ) x₁) < ⊤ := by simp [Real.volume_Icc]
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) x₁)) := ⟨by simp⟩
  exact hf.integrable le_top

/-- Continuous functions on `[0, x₁]` belong to `S[0, x₁]`. -/
theorem continuousOn_inLInfOn {x₁ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 x₁)) :
    InLInfOn x₁ f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x₁)).exists_bound_of_continuousOn hf
  refine memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

/-- Product of an `S[0, x₁]` function with a continuous function on `[0, x₁]` lies in `S[0, x₁]`. -/
theorem InLInfOn.mul_continuousOn {x₁ : ℝ} {a u : ℝ → ℝ} (ha : InLInfOn x₁ a)
    (hu : ContinuousOn u (Icc 0 x₁)) : InLInfOn x₁ (fun t ↦ a t * u t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x₁)).exists_bound_of_continuousOn hu
  have ha_ae := ae_abs_le_essSupNormOn ha
  refine memLp_top_of_bound
    (ha.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc))
    (essSupNormOn x₁ a * max M 0) ?_
  filter_upwards [ha_ae, ae_restrict_mem measurableSet_Icc] with t hta htx
  rw [Real.norm_eq_abs, abs_mul]
  have hMt : |u t| ≤ max M 0 :=
    (by simpa [Real.norm_eq_abs] using hM t htx : |u t| ≤ M).trans (le_max_left M 0)
  exact mul_le_mul hta hMt (abs_nonneg _) (essSupNormOn_nonneg x₁ a)

/-- `supNormOn` is non-negative. -/
theorem supNormOn_nonneg (x₁ : ℝ) (f : ℝ → ℝ) : 0 ≤ supNormOn x₁ f :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

/-- For `u` continuous on `[0, x₁]` and `x ∈ [0, x₁]`, `|u x| ≤ supNormOn x₁ u`. -/
theorem abs_le_supNormOn {x₁ : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 x₁))
    {x : ℝ} (hx : x ∈ Icc 0 x₁) : |u x| ≤ supNormOn x₁ u := by
  have hcomp : IsCompact ((fun t ↦ |u t|) '' Icc 0 x₁) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := x₁)).image_of_continuousOn hu.abs
  exact le_csSup hcomp.bddAbove (mem_image_of_mem _ hx)

/-- If `|u x| ≤ C` for all `x ∈ [0, x₁]`, then `supNormOn x₁ u ≤ C`. -/
theorem supNormOn_le {x₁ C : ℝ} {u : ℝ → ℝ} (hx₁ : 0 ≤ x₁)
    (hu : ∀ x ∈ Icc 0 x₁, |u x| ≤ C) : supNormOn x₁ u ≤ C := by
  refine csSup_le ⟨|u 0|, mem_image_of_mem _ ⟨le_rfl, hx₁⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hu x hx

/-- For `h` interval-integrable on `[0, x₁]`, `y ↦ ∫ t in y..x₁, h t` is continuous on `[0, x₁]`. -/
theorem continuousOn_right_intervalIntegral {x₁ : ℝ} {h : ℝ → ℝ} (hx₁ : 0 ≤ x₁)
    (hh : IntervalIntegrable h volume 0 x₁) :
    ContinuousOn (fun y ↦ ∫ t in y..x₁, h t) (Icc 0 x₁) := by
  have h1 : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, h t) (Icc 0 x₁) :=
    (intervalIntegral.continuousOn_primitive_interval' hh left_mem_uIcc).mono
      (by rw [uIcc_of_le hx₁])
  have h2 : ContinuousOn (fun y ↦ (∫ t in (0 : ℝ)..x₁, h t) - ∫ t in (0 : ℝ)..y, h t)
      (Icc 0 x₁) := continuousOn_const.sub h1
  refine h2.congr fun y hy ↦ ?_
  dsimp only
  have hhy1 : IntervalIntegrable h volume 0 y := hh.mono_set (by
    rw [uIcc_of_le hx₁, uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)
  have hhy2 : IntervalIntegrable h volume y x₁ := hh.mono_set (by
    rw [uIcc_of_le hx₁, uIcc_of_le hy.2]; exact Icc_subset_Icc_left hy.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hhy1 hhy2, add_sub_cancel_left]

/-- For `h` interval-integrable on `[0, x₁]`, `x ↦ ∫_0^x ∫_y^{x₁} h(t) dt dy` is continuous on
`[0, x₁]`. -/
theorem continuousOn_double_intervalIntegral {x₁ : ℝ} {h : ℝ → ℝ} (hx₁ : 0 ≤ x₁)
    (hh : IntervalIntegrable h volume 0 x₁) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ t in y..x₁, h t) (Icc 0 x₁) := by
  have hinner := continuousOn_right_intervalIntegral hx₁ hh
  have hint : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, h t) volume 0 x₁ :=
    hinner.intervalIntegrable_of_Icc hx₁
  exact (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc).mono
    (by rw [uIcc_of_le hx₁])

/-- `(Bu)` is continuous on `[0, x₁]` whenever `a ∈ S[0, x₁]` and `u` is continuous on `[0, x₁]`. -/
theorem continuousOn_intOpB {a u : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hu : ContinuousOn u (Icc 0 x₁)) :
    ContinuousOn (intOpB a x₁ u) (Icc 0 x₁) :=
  continuousOn_double_intervalIntegral hx₁ ((ha.mul_continuousOn hu).intervalIntegrable hx₁)

/-- `B^n u` is continuous on `[0, x₁]` for all `n`. -/
theorem continuousOn_iterIntOpB {a u : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hu : ContinuousOn u (Icc 0 x₁)) (n : ℕ) :
    ContinuousOn (iterIntOpB a x₁ n u) (Icc 0 x₁) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact continuousOn_intOpB hx₁ ha ih

/-- `g(x)` is continuous on `[0, x₁]` whenever `f ∈ S[0, x₁]`. -/
theorem continuousOn_inhomTermG {f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (hf : InLInfOn x₁ f) :
    ContinuousOn (inhomTermG f x₁) (Icc 0 x₁) :=
  continuousOn_double_intervalIntegral hx₁ (hf.intervalIntegrable hx₁)

/-- `a_k(x)` is continuous on `[0, x₁]` for all `k`. -/
theorem continuousOn_seqA {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a) (k : ℕ) :
    ContinuousOn (seqA a x₁ k) (Icc 0 x₁) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    cases k with
    | zero =>
      have hta : InLInfOn x₁ (fun t ↦ t * a t) := by
        simpa [mul_comm] using ha.mul_continuousOn continuousOn_id
      exact continuousOn_double_intervalIntegral hx₁ (hta.intervalIntegrable hx₁)
    | succ k => exact continuousOn_intOpB hx₁ ha ih

/-- `b_k(x)` is continuous on `[0, x₁]` for all `k`. -/
theorem continuousOn_seqB {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a) (k : ℕ) :
    ContinuousOn (seqB a x₁ k) (Icc 0 x₁) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    cases k with
    | zero => exact continuousOn_double_intervalIntegral hx₁ (ha.intervalIntegrable hx₁)
    | succ k => exact continuousOn_intOpB hx₁ ha ih

end Papers.arxiv_1407_0537
