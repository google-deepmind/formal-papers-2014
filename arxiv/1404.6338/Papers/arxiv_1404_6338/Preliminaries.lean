module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Pleshakov, "One Counterexample of
   Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials",
   arXiv:1404.6338 (v1), https://arxiv.org/abs/1404.6338. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Jackson.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Spaces, Trigonometric Polynomials, Moduli of Smoothness, and Comonotone Classes

This module establishes the foundational function-space, approximation-theoretic, and
shape-preserving definitions and lemmas for the formalization of Pleshakov (`arXiv:1404.6338`):

* Uniform norm `supNormPeriodic` on $2\pi$-periodic functions and its identification with the
  supremum norm on `AddCircle (2 * Real.pi)`.
* Real trigonometric polynomials `IsTrigPoly n τ` of order `≤ n`, algebraic closure, degree
  monotonicity, closure under differentiation and zero-mean antiderivatives, bridge to
  `AddCircle.trigPolySubspace (2 * Real.pi) n`, and Bernstein's inequality
  `abs_iteratedDeriv_two_le_of_isTrigPoly` (`‖τ''‖ ≤ n ^ 2 * ‖τ‖`).
* Forward differences `iterForwardDiff` and $k$-th order moduli of smoothness
  `modulusOfSmoothness k f t`, bridge to `AddCircle.smoothModulusReal`, triangle subadditivity,
  the $2^k \|f\|$ bound, and the $t^k \|f^{(k)}\|$ bound for $2\pi$-periodic $C^k$ functions.
* Alternation grids `IsAlternationGrid s y` ($\mathbb{Y}_{2s}$), normalized grids
  `IsNormalizedGrid s i₀ y`, comonotone classes `IsComonotone y f` ($\triangle^{(1)}(Y)$),
  best uniform comonotone approximation error `bestComonotoneError n f y` ($E_n^{(1)}(f; Y)$),
  translation/negation invariance, and second-derivative sign at alternation nodes.

## Main declarations

* `Papers.«arxiv-1404.6338».supNormPeriodic`, `Papers.«arxiv-1404.6338».IsTrigPoly`,
  `Papers.«arxiv-1404.6338».abs_iteratedDeriv_two_le_of_isTrigPoly`.
* `Papers.«arxiv-1404.6338».iterForwardDiff`, `Papers.«arxiv-1404.6338».modulusOfSmoothness`,
  `Papers.«arxiv-1404.6338».modulusOfSmoothness_le_two_pow_mul_supNorm`,
  `Papers.«arxiv-1404.6338».modulusOfSmoothness_le_pow_mul_supNorm_iteratedDeriv`.
* `Papers.«arxiv-1404.6338».IsAlternationGrid`, `Papers.«arxiv-1404.6338».IsNormalizedGrid`,
  `Papers.«arxiv-1404.6338».IsComonotone`, `Papers.«arxiv-1404.6338».bestComonotoneError`,
  `Papers.«arxiv-1404.6338».iteratedDeriv_two_zero_nonneg_of_isComonotone`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Real Topology

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

/-! ### 1. Uniform Norm on $2\pi$-Periodic Functions -/

section UniformNorm

/-- Uniform supremum norm `‖f‖ = sup_{x ∈ ℝ} |f x|` on $2\pi$-periodic real functions. -/
def supNormPeriodic (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |f x|)

/-- Definitional formula for `supNormPeriodic`. -/
theorem supNormPeriodic_def (f : ℝ → ℝ) :
    supNormPeriodic f = sSup (Set.range fun x : ℝ ↦ |f x|) := rfl

/-- Nonnegativity of `supNormPeriodic f`. -/
theorem supNormPeriodic_nonneg (f : ℝ → ℝ) : 0 ≤ supNormPeriodic f :=
  Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact abs_nonneg _

/-- Any continuous $2\pi$-periodic function has bounded range. -/
theorem bddAbove_abs_range_of_periodic {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    BddAbove (Set.range fun x : ℝ ↦ |f x|) := by
  have hp : Function.Periodic (fun x ↦ (f x : ℂ)) (2 * Real.pi) := fun x ↦ by simp [hper x]
  set g := AddCircle.liftPeriodic (T := 2 * Real.pi)
    (fun x ↦ (f x : ℂ)) hp (Complex.continuous_ofReal.comp hcont)
  refine ⟨‖g‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle := g.norm_coe_le_norm (x : AddCircle (2 * Real.pi))
  dsimp only [g] at hle
  rw [AddCircle.liftPeriodic_coe, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle

/-- Pointwise bound `|f x| ≤ supNormPeriodic f` for continuous $2\pi$-periodic `f`. -/
theorem abs_le_supNormPeriodic {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (x : ℝ) :
    |f x| ≤ supNormPeriodic f :=
  le_csSup (bddAbove_abs_range_of_periodic hper hcont) ⟨x, rfl⟩

/-- Upper bound criterion for `supNormPeriodic f`. -/
theorem supNormPeriodic_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x : ℝ, |f x| ≤ M) : supNormPeriodic f ≤ M :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hf x)

/-- Strict upper bound criterion on `[-π, π]` for continuous $2\pi$-periodic `f`. -/
theorem supNormPeriodic_lt_of_Icc {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    {M : ℝ} (hf : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, |f x| < M) :
    supNormPeriodic f < M := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)) hcont.abs.continuousOn
  have hle : supNormPeriodic f ≤ |f x₀| := by
    refine supNormPeriodic_le fun x ↦ ?_
    obtain ⟨y, hy_mem, hy_eq⟩ := hper.exists_mem_Ico two_pi_pos x (-Real.pi)
    rw [hy_eq]
    exact hmax ⟨hy_mem.1, le_of_lt (by linarith [hy_mem.2])⟩
  exact hle.trans_lt (hf x₀ hx₀)

/-- `supNormPeriodic` respects negation. -/
@[simp] theorem supNormPeriodic_neg (f : ℝ → ℝ) :
    supNormPeriodic (fun x ↦ -f x) = supNormPeriodic f := by
  simp only [supNormPeriodic_def, abs_neg]

/-- `supNormPeriodic` is invariant under horizontal translation. -/
theorem supNormPeriodic_translate (f : ℝ → ℝ) (c : ℝ) :
    supNormPeriodic (fun x ↦ f (x + c)) = supNormPeriodic f := by
  simp only [supNormPeriodic_def]
  congr 1; ext y; constructor
  · rintro ⟨x, rfl⟩; exact ⟨x + c, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x - c, by simp⟩

/-- Triangle inequality for `supNormPeriodic`. -/
theorem supNormPeriodic_add_le {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_cont : Continuous f)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_cont : Continuous g) :
    supNormPeriodic (fun x ↦ f x + g x) ≤ supNormPeriodic f + supNormPeriodic g :=
  supNormPeriodic_le fun x ↦
    (abs_add_le _ _).trans (add_le_add (abs_le_supNormPeriodic hf_per hf_cont x)
      (abs_le_supNormPeriodic hg_per hg_cont x))

/-- Triangle inequality for differences in `supNormPeriodic`. -/
theorem supNormPeriodic_sub_le {f g h : ℝ → ℝ}
    (h1_per : Function.Periodic (fun x ↦ f x - g x) (2 * Real.pi))
    (h1_cont : Continuous (fun x ↦ f x - g x))
    (h2_per : Function.Periodic (fun x ↦ g x - h x) (2 * Real.pi))
    (h2_cont : Continuous (fun x ↦ g x - h x)) :
    supNormPeriodic (fun x ↦ f x - h x) ≤
      supNormPeriodic (fun x ↦ f x - g x) + supNormPeriodic (fun x ↦ g x - h x) := by
  have heq : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := by ext x; ring
  rw [heq]
  exact supNormPeriodic_add_le h1_per h1_cont h2_per h2_cont

end UniformNorm

/-! ### 2. Real Trigonometric Polynomials and Bernstein's Inequality -/

section TrigPolynomials

/-- Real trigonometric polynomial of order `≤ n`:
`τ(x) = a₀ + ∑_{k=1}^n (a_k cos(kx) + b_k sin(kx))`. -/
def IsTrigPoly (n : ℕ) (τ : ℝ → ℝ) : Prop :=
  ∃ (a₀ : ℝ) (a b : ℕ → ℝ),
    ∀ x : ℝ, τ x = a₀ + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x))

/-- Definitional characterization of `IsTrigPoly`. -/
theorem isTrigPoly_iff (n : ℕ) (τ : ℝ → ℝ) :
    IsTrigPoly n τ ↔
      ∃ (a₀ : ℝ) (a b : ℕ → ℝ),
        ∀ x : ℝ, τ x = a₀ + ∑ k ∈ Finset.Icc 1 n,
          (a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x)) :=
  Iff.rfl

/-- Every `τ` in `IsTrigPoly n` is $2\pi$-periodic. -/
theorem IsTrigPoly.periodic {n : ℕ} {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) :
    Function.Periodic τ (2 * Real.pi) := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  intro x
  rw [hrep (x + 2 * Real.pi), hrep x]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every `τ` in `IsTrigPoly n` is $C^\infty$ on `ℝ`. -/
theorem IsTrigPoly.contDiff {n : ℕ} {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) (m : ℕ∞) :
    ContDiff ℝ m τ := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  have heq : τ = fun x : ℝ ↦ a₀ + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x)) := funext hrep
  rw [heq]
  fun_prop

/-- Constant functions belong to `IsTrigPoly n` for every `n : ℕ`. -/
theorem isTrigPoly_const (n : ℕ) (c : ℝ) : IsTrigPoly n (fun _ ↦ c) :=
  ⟨c, 0, 0, fun x ↦ by simp⟩

/-- Degree monotonicity for `IsTrigPoly`: `m ≤ n → IsTrigPoly m τ → IsTrigPoly n τ`. -/
theorem IsTrigPoly.mono {m n : ℕ} (hmn : m ≤ n) {τ : ℝ → ℝ} (hτ : IsTrigPoly m τ) :
    IsTrigPoly n τ := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  refine ⟨a₀, fun k ↦ if k ≤ m then a k else 0, fun k ↦ if k ≤ m then b k else 0, fun x ↦ ?_⟩
  rw [hrep x]
  congr 1
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    simp [hkm]
  · intro k _ hkm
    have hnot : ¬ k ≤ m := fun h ↦ hkm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ‹_›).1, h⟩)
    simp [hnot]

/-- Negation preserves `IsTrigPoly n`. -/
theorem IsTrigPoly.neg {n : ℕ} {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) :
    IsTrigPoly n (fun x ↦ -τ x) := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  refine ⟨-a₀, fun k ↦ -a k, fun k ↦ -b k, fun x ↦ ?_⟩
  dsimp only
  rw [hrep x, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Addition preserves `IsTrigPoly n`. -/
theorem IsTrigPoly.add {n : ℕ} {τ₁ τ₂ : ℝ → ℝ}
    (h₁ : IsTrigPoly n τ₁) (h₂ : IsTrigPoly n τ₂) :
    IsTrigPoly n (fun x ↦ τ₁ x + τ₂ x) := by
  obtain ⟨a₀, a₁, b₁, hr₁⟩ := h₁
  obtain ⟨c₀, a₂, b₂, hr₂⟩ := h₂
  refine ⟨a₀ + c₀, fun k ↦ a₁ k + a₂ k, fun k ↦ b₁ k + b₂ k, fun x ↦ ?_⟩
  dsimp only
  rw [hr₁ x, hr₂ x, add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Subtraction preserves `IsTrigPoly n`. -/
theorem IsTrigPoly.sub {n : ℕ} {τ₁ τ₂ : ℝ → ℝ}
    (h₁ : IsTrigPoly n τ₁) (h₂ : IsTrigPoly n τ₂) :
    IsTrigPoly n (fun x ↦ τ₁ x - τ₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiplication preserves `IsTrigPoly n`. -/
theorem IsTrigPoly.smul {n : ℕ} (c : ℝ) {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) :
    IsTrigPoly n (fun x ↦ c * τ x) := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  refine ⟨c * a₀, fun k ↦ c * a k, fun k ↦ c * b k, fun x ↦ ?_⟩
  dsimp only
  rw [hrep x, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Horizontal translation preserves `IsTrigPoly n`. -/
theorem IsTrigPoly.translate {n : ℕ} {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) (c : ℝ) :
    IsTrigPoly n (fun x ↦ τ (x + c)) := by
  obtain ⟨a₀, a, b, hrep⟩ := hτ
  refine ⟨a₀,
    fun k ↦ a k * Real.cos ((k : ℝ) * c) + b k * Real.sin ((k : ℝ) * c),
    fun k ↦ b k * Real.cos ((k : ℝ) * c) - a k * Real.sin ((k : ℝ) * c),
    fun x ↦ ?_⟩
  dsimp only
  rw [hrep (x + c)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, Real.cos_add, Real.sin_add]
  ring

private lemma isTrigPoly_one_cos_shift (c : ℝ) :
    IsTrigPoly 1 (fun x ↦ Real.cos (x - c)) :=
  ⟨0, fun k ↦ if k = 1 then Real.cos c else 0, fun k ↦ if k = 1 then Real.sin c else 0,
    fun x ↦ by simp [Real.cos_sub]; ring⟩

private lemma isTrigPoly_one_sin_shift (c : ℝ) :
    IsTrigPoly 1 (fun x ↦ Real.sin (x - c)) :=
  ⟨0, fun k ↦ if k = 1 then -Real.sin c else 0, fun k ↦ if k = 1 then Real.cos c else 0,
    fun x ↦ by simp [Real.sin_sub]; ring⟩

private lemma isTrigPoly_cos_nat (k : ℕ) :
    IsTrigPoly k (fun x ↦ Real.cos ((k : ℝ) * x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isTrigPoly_const 0 1
  · refine ⟨0, fun j ↦ if j = k then 1 else 0, 0, fun x ↦ ?_⟩
    simp [Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hk, le_rfl⟩]

private lemma isTrigPoly_sin_nat (k : ℕ) :
    IsTrigPoly k (fun x ↦ Real.sin ((k : ℝ) * x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using isTrigPoly_const 0 0
  · refine ⟨0, 0, fun j ↦ if j = k then 1 else 0, fun x ↦ ?_⟩
    simp [Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hk, le_rfl⟩]

/-- Product of `IsTrigPoly m` and `IsTrigPoly n` lies in `IsTrigPoly (m + n)`. -/
theorem IsTrigPoly.mul {m n : ℕ} {τ₁ τ₂ : ℝ → ℝ}
    (h₁ : IsTrigPoly m τ₁) (h₂ : IsTrigPoly n τ₂) :
    IsTrigPoly (m + n) (fun x ↦ τ₁ x * τ₂ x) := by
  obtain ⟨a₀, a₁, b₁, hr₁⟩ := h₁
  obtain ⟨c₀, a₂, b₂, hr₂⟩ := h₂
  have hcos_mul (j k : ℕ) (hjk_le : j + k ≤ m + n) :
      IsTrigPoly (m + n) (fun x ↦ Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) := by
    rcases le_or_gt k j with hkj | hjk
    · have heq : (fun x ↦ Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * x) +
            (1 / 2 : ℝ) * Real.cos (((j - k : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hkj, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_cos_nat (j + k)).mono hjk_le).smul (1 / 2)).add
        (((isTrigPoly_cos_nat (j - k)).mono (by omega)).smul (1 / 2))
    · have heq : (fun x ↦ Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * x) +
            (1 / 2 : ℝ) * Real.cos (((k - j : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hjk.le, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_cos_nat (j + k)).mono hjk_le).smul (1 / 2)).add
        (((isTrigPoly_cos_nat (k - j)).mono (by omega)).smul (1 / 2))
  have hsin_mul (j k : ℕ) (hjk_le : j + k ≤ m + n) :
      IsTrigPoly (m + n) (fun x ↦ Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x)) := by
    rcases le_or_gt k j with hkj | hjk
    · have heq : (fun x ↦ Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.cos (((j - k : ℕ) : ℝ) * x) -
            (1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hkj, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_cos_nat (j - k)).mono (by omega)).smul (1 / 2)).sub
        (((isTrigPoly_cos_nat (j + k)).mono hjk_le).smul (1 / 2))
    · have heq : (fun x ↦ Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.cos (((k - j : ℕ) : ℝ) * x) -
            (1 / 2 : ℝ) * Real.cos (((j + k : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hjk.le, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_cos_nat (k - j)).mono (by omega)).smul (1 / 2)).sub
        (((isTrigPoly_cos_nat (j + k)).mono hjk_le).smul (1 / 2))
  have hsin_cos (j k : ℕ) (hjk_le : j + k ≤ m + n) :
      IsTrigPoly (m + n) (fun x ↦ Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) := by
    rcases le_or_gt k j with hkj | hjk
    · have heq : (fun x ↦ Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℕ) : ℝ) * x) +
            (1 / 2 : ℝ) * Real.sin (((j - k : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hkj, add_mul, sub_mul, Real.sin_add, Real.sin_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_sin_nat (j + k)).mono hjk_le).smul (1 / 2)).add
        (((isTrigPoly_sin_nat (j - k)).mono (by omega)).smul (1 / 2))
    · have heq : (fun x ↦ Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
          fun x ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℕ) : ℝ) * x) -
            (1 / 2 : ℝ) * Real.sin (((k - j : ℕ) : ℝ) * x) := by
        ext x; rw [Nat.cast_add, Nat.cast_sub hjk.le, add_mul, sub_mul, Real.sin_add, Real.sin_sub]
        ring
      rw [heq]
      exact (((isTrigPoly_sin_nat (j + k)).mono hjk_le).smul (1 / 2)).sub
        (((isTrigPoly_sin_nat (k - j)).mono (by omega)).smul (1 / 2))
  have hsum_rule : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ k ∈ S, IsTrigPoly (m + n) (f k)) →
      IsTrigPoly (m + n) (fun x ↦ ∑ k ∈ S, f k x) := by
    intro S f hf
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact isTrigPoly_const (m + n) 0
    | insert k S hkS ih =>
      simp_rw [Finset.sum_insert hkS]
      exact (hf k (Finset.mem_insert_self k S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hexp : (fun x ↦ τ₁ x * τ₂ x) = fun x ↦
      (a₀ * c₀) +
      (∑ j ∈ Finset.Icc 1 m, (c₀ * a₁ j * Real.cos ((j : ℝ) * x) +
        c₀ * b₁ j * Real.sin ((j : ℝ) * x))) +
      (∑ k ∈ Finset.Icc 1 n, (a₀ * a₂ k * Real.cos ((k : ℝ) * x) +
        a₀ * b₂ k * Real.sin ((k : ℝ) * x))) +
      ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 n,
        (a₁ j * a₂ k * (Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) +
         a₁ j * b₂ k * (Real.sin ((k : ℝ) * x) * Real.cos ((j : ℝ) * x)) +
         b₁ j * a₂ k * (Real.sin ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) +
         b₁ j * b₂ k * (Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x))) := by
    ext x; rw [hr₁ x, hr₂ x]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [Finset.sum_comm (s := Finset.Icc 1 n) (t := Finset.Icc 1 m)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring
  rw [hexp]
  refine (((isTrigPoly_const (m + n) (a₀ * c₀)).add ?_).add ?_).add ?_
  · refine hsum_rule _ _ fun j hj ↦ ?_
    have hjm := (Finset.mem_Icc.mp hj).2
    exact ((isTrigPoly_cos_nat j).mono (by omega)).smul (c₀ * a₁ j) |>.add
      (((isTrigPoly_sin_nat j).mono (by omega)).smul (c₀ * b₁ j))
  · refine hsum_rule _ _ fun k hk ↦ ?_
    have hkn := (Finset.mem_Icc.mp hk).2
    exact ((isTrigPoly_cos_nat k).mono (by omega)).smul (a₀ * a₂ k) |>.add
      (((isTrigPoly_sin_nat k).mono (by omega)).smul (a₀ * b₂ k))
  · refine hsum_rule _ _ fun j hj ↦ hsum_rule _ _ fun k hk ↦ ?_
    have hjm := (Finset.mem_Icc.mp hj).2
    have hkn := (Finset.mem_Icc.mp hk).2
    exact ((((hcos_mul j k (by omega)).smul (a₁ j * a₂ k)).add
      ((hsin_cos k j (by omega)).smul (a₁ j * b₂ k))).add
      ((hsin_cos j k (by omega)).smul (b₁ j * a₂ k))).add
      ((hsin_mul j k (by omega)).smul (b₁ j * b₂ k))

/-- Product of `2 * s` half-angle sines `∏_{i=1}^{2s} sin ((x - y i) / 2)` lies in
`IsTrigPoly s`. -/
theorem isTrigPoly_prod_sin_half (s : ℕ) (y : ℤ → ℝ) :
    IsTrigPoly s (fun x ↦ ∏ i ∈ Finset.Icc (1 : ℤ) (2 * (s : ℤ)),
      Real.sin ((x - y i) / 2)) := by
  induction s with
  | zero =>
    simpa using isTrigPoly_const 0 1
  | succ r ih =>
    have hsplit : Finset.Icc (1 : ℤ) (2 * ((r + 1 : ℕ) : ℤ)) =
        insert (2 * (r : ℤ) + 2) (insert (2 * (r : ℤ) + 1)
          (Finset.Icc (1 : ℤ) (2 * (r : ℤ)))) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (2 * (r : ℤ) + 2) ∉ insert (2 * (r : ℤ) + 1)
        (Finset.Icc (1 : ℤ) (2 * (r : ℤ))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (2 * (r : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (2 * (r : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    have hpair : IsTrigPoly 1 (fun x ↦
        Real.sin ((x - y (2 * (r : ℤ) + 2)) / 2) *
          Real.sin ((x - y (2 * (r : ℤ) + 1)) / 2)) := by
      have heq : (fun x ↦ Real.sin ((x - y (2 * (r : ℤ) + 2)) / 2) *
          Real.sin ((x - y (2 * (r : ℤ) + 1)) / 2)) =
          fun x ↦ (1 / 2 : ℝ) * Real.cos ((y (2 * (r : ℤ) + 1) - y (2 * (r : ℤ) + 2)) / 2) -
            (1 / 2 : ℝ) * Real.cos (x - (y (2 * (r : ℤ) + 2) + y (2 * (r : ℤ) + 1)) / 2) := by
        ext x
        set u : ℝ := (x - y (2 * (r : ℤ) + 2)) / 2
        set v : ℝ := (x - y (2 * (r : ℤ) + 1)) / 2
        have huv1 : u - v = (y (2 * (r : ℤ) + 1) - y (2 * (r : ℤ) + 2)) / 2 := by
          dsimp only [u, v]; ring
        have huv2 : u + v = x - (y (2 * (r : ℤ) + 2) + y (2 * (r : ℤ) + 1)) / 2 := by
          dsimp only [u, v]; ring
        rw [← huv1, ← huv2, Real.cos_sub, Real.cos_add]
        ring
      rw [heq]
      exact (isTrigPoly_const 1 _).sub ((isTrigPoly_one_cos_shift _).smul (1 / 2))
    have hprod_eq : (fun x ↦ ∏ i ∈ Finset.Icc (1 : ℤ) (2 * ((r + 1 : ℕ) : ℤ)),
        Real.sin ((x - y i) / 2)) =
        fun x ↦ (∏ i ∈ Finset.Icc (1 : ℤ) (2 * (r : ℤ)), Real.sin ((x - y i) / 2)) *
          (Real.sin ((x - y (2 * (r : ℤ) + 2)) / 2) *
            Real.sin ((x - y (2 * (r : ℤ) + 1)) / 2)) := by
      ext x
      rw [hsplit, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
      ring
    rw [hprod_eq]
    exact ih.mul hpair

/-- Antiderivative `x ↦ ∫ t in 0..x, τ t` of a trigonometric polynomial `τ` with `∫ 0..2π, τ = 0`
is again a trigonometric polynomial of the same degree. -/
theorem isTrigPoly_integral_of_integral_two_pi_eq_zero {n : ℕ} {τ : ℝ → ℝ}
    (hτ : IsTrigPoly n τ) (hzero : ∫ t in (0 : ℝ)..(2 * Real.pi), τ t = 0) :
    IsTrigPoly n (fun x ↦ ∫ t in (0 : ℝ)..x, τ t) := by
  have ⟨a₀, a, b, hrep⟩ := hτ
  have hint_fn (x : ℝ) :
      ∫ t in (0 : ℝ)..x, τ t = a₀ * x + ∑ k ∈ Finset.Icc 1 n,
        ((a k / (k : ℝ)) * Real.sin ((k : ℝ) * x) -
          (b k / (k : ℝ)) * (Real.cos ((k : ℝ) * x) - 1)) := by
    have hF : ∀ t ∈ Set.uIcc 0 x, HasDerivAt
        (fun u : ℝ ↦ a₀ * u + ∑ k ∈ Finset.Icc 1 n,
          ((a k / (k : ℝ)) * Real.sin ((k : ℝ) * u) -
            (b k / (k : ℝ)) * (Real.cos ((k : ℝ) * u) - 1)))
        (τ t) t := by
      intro t _
      rw [hrep t]
      have hterm : ∀ k ∈ Finset.Icc 1 n, HasDerivAt
          (fun u : ℝ ↦ (a k / (k : ℝ)) * Real.sin ((k : ℝ) * u) -
            (b k / (k : ℝ)) * (Real.cos ((k : ℝ) * u) - 1))
          (a k * Real.cos ((k : ℝ) * t) + b k * Real.sin ((k : ℝ) * t)) t := by
        intro k hk
        have hk_ne : (k : ℝ) ≠ 0 := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)
        have h1 : HasDerivAt (fun u : ℝ ↦ (a k / (k : ℝ)) * Real.sin ((k : ℝ) * u))
            (a k * Real.cos ((k : ℝ) * t)) t :=
          (((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t
            ((hasDerivAt_id t).const_mul (k : ℝ))).const_mul (a k / (k : ℝ))).congr_deriv
            (by field_simp [hk_ne])
        have h2 : HasDerivAt (fun u : ℝ ↦ (b k / (k : ℝ)) * (Real.cos ((k : ℝ) * u) - 1))
            (-(b k * Real.sin ((k : ℝ) * t))) t :=
          ((((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t
            ((hasDerivAt_id t).const_mul (k : ℝ))).sub_const 1).const_mul
              (b k / (k : ℝ))).congr_deriv (by field_simp [hk_ne])
        simpa [sub_neg_eq_add] using h1.fun_sub h2
      have hsum := HasDerivAt.fun_sum hterm
      have hlin := (hasDerivAt_id t).const_mul a₀
      simpa using hlin.fun_add hsum
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hτ.contDiff 0).continuous.intervalIntegrable 0 x)
    simpa using hftc
  have ha₀ : a₀ = 0 := by
    have h2pi := hint_fn (2 * Real.pi)
    rw [hzero] at h2pi
    have hsum0 : ∑ k ∈ Finset.Icc 1 n,
        ((a k / (k : ℝ)) * Real.sin ((k : ℝ) * (2 * Real.pi)) -
          (b k / (k : ℝ)) * (Real.cos ((k : ℝ) * (2 * Real.pi)) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_mul]
      norm_num
    rw [hsum0, add_zero] at h2pi
    exact (mul_eq_zero.mp h2pi.symm).resolve_right two_pi_pos.ne'
  refine ⟨∑ k ∈ Finset.Icc 1 n, b k / (k : ℝ),
    fun k ↦ -(b k / (k : ℝ)), fun k ↦ a k / (k : ℝ), fun x ↦ ?_⟩
  dsimp only
  rw [hint_fn x, ha₀, zero_mul, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma liftPeriodic_isTrigPoly_mem_subspace {n : ℕ} {τ : ℝ → ℝ} (hτ : IsTrigPoly n τ) :
    AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun x ↦ (τ x : ℂ)) (fun x ↦ by simp [hτ.periodic x])
      (Complex.continuous_ofReal.comp (hτ.contDiff 0).continuous) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) n := by
  have ⟨a₀, a, b, hrep⟩ := hτ
  have hcos_per (k : ℕ) :
      Function.Periodic (fun x ↦ (Real.cos ((k : ℝ) * x) : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [mul_add, Real.cos_add_nat_mul_two_pi]
  have hsin_per (k : ℕ) :
      Function.Periodic (fun x ↦ (Real.sin ((k : ℝ) * x) : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [mul_add, Real.sin_add_nat_mul_two_pi]
  have hτ_per : Function.Periodic (fun x ↦ (τ x : ℂ)) (2 * Real.pi) :=
    fun x ↦ by simp [hτ.periodic x]
  have hcos_mem (k : ℕ) (hk : k ≤ n) :
      AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (Real.cos ((k : ℝ) * x) : ℂ))
        (hcos_per k) (Complex.continuous_ofReal.comp (by fun_prop)) ∈
        AddCircle.trigPolySubspace (2 * Real.pi) n := by
    have heq : AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (Real.cos ((k : ℝ) * x) : ℂ))
        (hcos_per k) (Complex.continuous_ofReal.comp (by fun_prop)) =
        ((1 / 2 : ℝ) : ℂ) • (fourier (T := 2 * Real.pi) k +
          fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
      ext u
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
      rw [AddCircle.liftPeriodic_coe]
      have hc := AddCircle.trigCosine_coe (T := 2 * Real.pi) k x
      rw [show 2 * Real.pi * (k : ℝ) * x / (2 * Real.pi) = (k : ℝ) * x by
        field_simp [Real.pi_ne_zero]] at hc
      rw [← hc, AddCircle.trigCosine_def]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (AddCircle.fourier_mem_trigPolySubspace (by simp [hk]))
      (AddCircle.fourier_mem_trigPolySubspace (by simp [hk])))
  have hsin_mem (k : ℕ) (hk : k ≤ n) :
      AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (Real.sin ((k : ℝ) * x) : ℂ))
        (hsin_per k) (Complex.continuous_ofReal.comp (by fun_prop)) ∈
        AddCircle.trigPolySubspace (2 * Real.pi) n := by
    have heq : AddCircle.liftPeriodic (T := 2 * Real.pi) (fun x ↦ (Real.sin ((k : ℝ) * x) : ℂ))
        (hsin_per k) (Complex.continuous_ofReal.comp (by fun_prop)) =
        ((1 / (2 * Complex.I)) : ℂ) • (fourier (T := 2 * Real.pi) k -
          fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
      ext u
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
      rw [AddCircle.liftPeriodic_coe, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        fourier_coe_apply, fourier_coe_apply, smul_eq_mul]
      set θ : ℂ := (((k : ℝ) * x : ℝ) : ℂ)
      have harg1 : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℤ) * x /
          ((2 * Real.pi : ℝ) : ℂ) = θ * Complex.I := by
        dsimp only [θ]; push_cast; field_simp [Real.pi_ne_zero]
      have harg2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * x /
          ((2 * Real.pi : ℝ) : ℂ) = -(θ * Complex.I) := by
        dsimp only [θ]; push_cast; field_simp [Real.pi_ne_zero]
      rw [harg1, harg2, Complex.ofReal_sin,
        show (((k : ℝ) * x : ℝ) : ℂ) = θ from rfl, Complex.sin, neg_mul]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (AddCircle.fourier_mem_trigPolySubspace (by simp [hk]))
      (AddCircle.fourier_mem_trigPolySubspace (by simp [hk])))
  have hF_eq : AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun x ↦ (τ x : ℂ)) hτ_per
      (Complex.continuous_ofReal.comp (hτ.contDiff 0).continuous) =
      (a₀ : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) +
      ∑ k ∈ Finset.Icc 1 n,
        ((a k : ℂ) • AddCircle.liftPeriodic (T := 2 * Real.pi)
            (fun x ↦ (Real.cos ((k : ℝ) * x) : ℂ))
            (hcos_per k) (Complex.continuous_ofReal.comp (by fun_prop)) +
         (b k : ℂ) • AddCircle.liftPeriodic (T := 2 * Real.pi)
            (fun x ↦ (Real.sin ((k : ℝ) * x) : ℂ))
            (hsin_per k) (Complex.continuous_ofReal.comp (by fun_prop))) := by
    ext u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      ContinuousMap.coe_one, Pi.one_apply, Finset.sum_apply, smul_eq_mul, mul_one]
    simp_rw [AddCircle.liftPeriodic_coe]
    rw [hrep x]
    push_cast
    rfl
  convert_to AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun x ↦ (τ x : ℂ)) hτ_per
      (Complex.continuous_ofReal.comp (hτ.contDiff 0).continuous) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) n
  rw [hF_eq]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubspace (2 * Real.pi) n))
    (Submodule.sum_mem _ fun k hk ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (hcos_mem k (Finset.mem_Icc.mp hk).2))
      (Submodule.smul_mem _ _ (hsin_mem k (Finset.mem_Icc.mp hk).2)))

/-- **Bernstein's Second-Derivative Inequality** for real trigonometric polynomials of order
`≤ n`: `|τ''(x)| ≤ n ^ 2 * ‖τ‖` for all `x ∈ ℝ`. -/
theorem abs_iteratedDeriv_two_le_of_isTrigPoly {n : ℕ} {τ : ℝ → ℝ}
    (hτ : IsTrigPoly n τ) (x : ℝ) :
    |iteratedDeriv 2 τ x| ≤ (n : ℝ) ^ 2 * supNormPeriodic τ := by
  have hτ_per : Function.Periodic (fun t ↦ (τ t : ℂ)) (2 * Real.pi) :=
    fun t ↦ by simp [hτ.periodic t]
  set F : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.liftPeriodic (T := 2 * Real.pi)
    (fun t ↦ (τ t : ℂ)) hτ_per
    (Complex.continuous_ofReal.comp (hτ.contDiff 0).continuous)
  have hF_mem : F ∈ AddCircle.trigPolySubspace (2 * Real.pi) n :=
    liftPeriodic_isTrigPoly_mem_subspace hτ
  let P : AddCircle.trigPolySubspace (2 * Real.pi) n := ⟨F, hF_mem⟩
  have hbern := AddCircle.norm_iterate_trigPolyDeriv_le (T := 2 * Real.pi) n 2 P
  rw [show 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = (n : ℝ) by
    field_simp [Real.pi_ne_zero]] at hbern
  have hderiv1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (τ u : ℂ))
      ((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n P : C(AddCircle (2 * Real.pi), ℂ))
        (t : AddCircle (2 * Real.pi))) t := fun t ↦ by
    refine (AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi) P t).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)
    exact (AddCircle.liftPeriodic_coe (T := 2 * Real.pi) (fun t ↦ (τ t : ℂ)) hτ_per
      (Complex.continuous_ofReal.comp (hτ.contDiff 0).continuous) u).symm
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ ((deriv τ t : ℝ) : ℂ))
      (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n)^[2] P :
        C(AddCircle (2 * Real.pi), ℂ)) (x : AddCircle (2 * Real.pi))) x := by
    have heq : (fun t : ℝ ↦ ((deriv τ t : ℝ) : ℂ)) = fun t : ℝ ↦
        (AddCircle.trigPolyDeriv (T := 2 * Real.pi) n P : C(AddCircle (2 * Real.pi), ℂ))
          (t : AddCircle (2 * Real.pi)) := by
      ext t
      have hc : HasDerivAt (fun u : ℝ ↦ (τ u : ℂ)) ((deriv τ t : ℝ) : ℂ) t :=
        ((hτ.contDiff 1).differentiable (by decide) t).hasDerivAt.ofReal_comp
      exact hc.unique (hderiv1 t)
    rw [heq]
    simpa [Function.iterate_succ_apply'] using
      AddCircle.hasDerivAt_coe_trigPoly (T := 2 * Real.pi)
        (AddCircle.trigPolyDeriv (T := 2 * Real.pi) n P) x
  have h2_eq : ((iteratedDeriv 2 τ x : ℝ) : ℂ) =
      (((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n)^[2] P :
        C(AddCircle (2 * Real.pi), ℂ)) (x : AddCircle (2 * Real.pi))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcd2 : ContDiff ℝ 1 (deriv τ) := (contDiff_succ_iff_deriv.mp (hτ.contDiff 2)).2.2
    have hc : HasDerivAt (fun t : ℝ ↦ ((deriv τ t : ℝ) : ℂ))
        ((deriv (deriv τ) x : ℝ) : ℂ) x :=
      (hcd2.differentiable (by decide) x).hasDerivAt.ofReal_comp
    exact hc.unique hderiv2
  have hnorm_F : ‖F‖ ≤ supNormPeriodic τ := by
    rw [ContinuousMap.norm_le _ (supNormPeriodic_nonneg τ)]
    intro u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
    change ‖F (t : AddCircle (2 * Real.pi))‖ ≤ supNormPeriodic τ
    dsimp only [F]
    rw [AddCircle.liftPeriodic_coe, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le_supNormPeriodic hτ.periodic (hτ.contDiff 0).continuous t
  calc
    |iteratedDeriv 2 τ x|
        = ‖((iteratedDeriv 2 τ x : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n)^[2] P :
          C(AddCircle (2 * Real.pi), ℂ)) (x : AddCircle (2 * Real.pi)))‖ := by rw [h2_eq]
    _ ≤ ‖(((AddCircle.trigPolyDeriv (T := 2 * Real.pi) n)^[2] P :
          C(AddCircle (2 * Real.pi), ℂ)))‖ :=
          ContinuousMap.norm_coe_le_norm _ _
    _ ≤ (n : ℝ) ^ 2 * ‖F‖ := hbern
    _ ≤ (n : ℝ) ^ 2 * supNormPeriodic τ :=
          mul_le_mul_of_nonneg_left hnorm_F (sq_nonneg _)

end TrigPolynomials

/-! ### 3. Iterated Forward Differences and Modulus of Smoothness $\omega_k(f; t)$ -/

section ModulusOfSmoothness

/-- The `k`-th order forward difference `Δ_h^k f(x) = ∑_{j=0}^k (-1)^j C(k, j) f(x + j h)`. -/
def iterForwardDiff (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (x + (j : ℝ) * h)

/-- Definitional formula for `iterForwardDiff`. -/
theorem iterForwardDiff_def (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iterForwardDiff k h f x =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (x + (j : ℝ) * h) := rfl

@[simp] theorem iterForwardDiff_zero (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iterForwardDiff 0 h f x = f x := by simp [iterForwardDiff]

private lemma iterForwardDiff_succ (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iterForwardDiff (k + 1) h f x =
      iterForwardDiff k h f x - iterForwardDiff k h f (x + h) := by
  have hsh (j : ℕ) : x + h + (j : ℝ) * h = x + ((j + 1 : ℕ) : ℝ) * h := by
    push_cast; ring
  rw [iterForwardDiff_def, iterForwardDiff_def, iterForwardDiff_def,
    Finset.sum_range_succ', Finset.sum_range_succ'
      (f := fun j ↦ (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (x + (j : ℝ) * h))]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul,
    add_zero, one_mul, hsh]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (x + ((j + 1 : ℕ) : ℝ) * h)),
    Finset.sum_congr rfl (g := fun j ↦
      (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) * f (x + ((j + 1 : ℕ) : ℝ) * h) -
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (x + ((j + 1 : ℕ) : ℝ) * h))
      (fun j _ ↦ by rw [Nat.choose_succ_succ]; push_cast; ring),
    Finset.sum_sub_distrib, Nat.choose_self, Nat.choose_self]
  push_cast; ring

private lemma iterForwardDiff_add (k : ℕ) (h : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    iterForwardDiff k h (fun y ↦ f y + g y) x =
      iterForwardDiff k h f x + iterForwardDiff k h g x := by
  simp only [iterForwardDiff_def, mul_add, Finset.sum_add_distrib]

private lemma abs_iterForwardDiff_le_of_abs_le (k : ℕ) (h : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : ℝ) : |iterForwardDiff k h f x| ≤ (2 : ℝ) ^ k * M := by
  rw [iterForwardDiff_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun j ↦ (k.choose j : ℝ) * M) fun j _ ↦ ?_).trans_eq ?_)
  · rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hf _) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k

private lemma hasDerivAt_iterForwardDiff (k : ℕ) (h : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (fun u ↦ iterForwardDiff k h f u) (iterForwardDiff k h (deriv f) x) x := by
  simp_rw [iterForwardDiff_def]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hd : HasDerivAt (fun u ↦ f (u + (j : ℝ) * h)) (deriv f (x + (j : ℝ) * h)) x :=
    (hf.differentiable (by decide) (x + (j : ℝ) * h)).hasDerivAt.comp_add_const x ((j : ℝ) * h)
  exact hd.const_mul _

private lemma abs_iterForwardDiff_le_pow_mul_supNorm_iteratedDeriv :
    ∀ (k : ℕ) (h : ℝ) {f : ℝ → ℝ},
      Function.Periodic f (2 * Real.pi) → ContDiff ℝ k f →
      ∀ x : ℝ, |iterForwardDiff k h f x| ≤ |h| ^ k * supNormPeriodic (iteratedDeriv k f)
  | 0, h, f, hper, hf, x => by
    simp only [iterForwardDiff_zero, pow_zero, one_mul, iteratedDeriv_zero]
    exact abs_le_supNormPeriodic hper hf.continuous x
  | r + 1, h, f, hper, hf, x => by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega))
    have hf_deriv : ContDiff ℝ r (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hper_deriv : Function.Periodic (deriv f) (2 * Real.pi) := hper.deriv
    have ih := abs_iterForwardDiff_le_pow_mul_supNorm_iteratedDeriv r h hper_deriv hf_deriv
    set g : ℝ → ℝ := fun u ↦ iterForwardDiff r h f u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (iterForwardDiff r h (deriv f) u) u :=
      fun u ↦ hasDerivAt_iterForwardDiff r h hf1 u
    have hg_bound : ∀ u : ℝ, ‖deriv g u‖ ≤ |h| ^ r * supNormPeriodic (iteratedDeriv (r + 1) f) := by
      intro u
      rw [(hg_deriv u).deriv, Real.norm_eq_abs, iteratedDeriv_succ']
      exact ih u
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hg_deriv u).differentiableAt) (fun u _ ↦ hg_bound u)
      convex_univ (Set.mem_univ (x + h)) (Set.mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x - (x + h) = -h by ring, abs_neg] at hmvt
    rw [iterForwardDiff_succ]
    change |g x - g (x + h)| ≤ _
    refine hmvt.trans_eq ?_
    rw [pow_succ]
    ring

/-- The `k`-th order uniform modulus of smoothness `ω_k(f; t)` on `ℝ`. -/
def modulusOfSmoothness (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (h x : ℝ), |h| ≤ max 0 t ∧ v = |iterForwardDiff k h f x|}

/-- Definitional formula for `modulusOfSmoothness`. -/
theorem modulusOfSmoothness_def (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    modulusOfSmoothness k f t =
      sSup {v : ℝ | ∃ (h x : ℝ), |h| ≤ max 0 t ∧ v = |iterForwardDiff k h f x|} := rfl

private lemma bddAbove_modulusOfSmoothness_set (k : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (t : ℝ) :
    BddAbove {v : ℝ | ∃ (h x : ℝ), |h| ≤ max 0 t ∧ v = |iterForwardDiff k h f x|} :=
  ⟨(2 : ℝ) ^ k * supNormPeriodic f, by
    rintro v ⟨h, x, -, rfl⟩
    exact abs_iterForwardDiff_le_of_abs_le k h (abs_le_supNormPeriodic hper hcont) x⟩

/-- Nonnegativity of `modulusOfSmoothness k f t`. -/
theorem modulusOfSmoothness_nonneg (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ modulusOfSmoothness k f t := by
  by_cases hne : BddAbove {v : ℝ | ∃ (h x : ℝ), |h| ≤ max 0 t ∧ v = |iterForwardDiff k h f x|}
  · exact (abs_nonneg _).trans (le_csSup hne ⟨0, 0, by simp, rfl⟩)
  · rw [modulusOfSmoothness_def, Real.sSup_of_not_bddAbove hne]

/-- Upper bound criterion for `modulusOfSmoothness`. -/
theorem modulusOfSmoothness_le (k : ℕ) (f : ℝ → ℝ) (t : ℝ) {M : ℝ}
    (hM : ∀ h x : ℝ, |h| ≤ max 0 t → |iterForwardDiff k h f x| ≤ M) :
    modulusOfSmoothness k f t ≤ M :=
  csSup_le ⟨|iterForwardDiff k 0 f 0|, 0, 0, by simp, rfl⟩
    (by rintro v ⟨h, x, hh, rfl⟩; exact hM h x hh)

/-- Pointwise forward-difference bound by `modulusOfSmoothness`. -/
theorem abs_iterForwardDiff_le_modulusOfSmoothness (k : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    {t h : ℝ} (hh : |h| ≤ max 0 t) (x : ℝ) :
    |iterForwardDiff k h f x| ≤ modulusOfSmoothness k f t :=
  le_csSup (bddAbove_modulusOfSmoothness_set k hper hcont t) ⟨h, x, hh, rfl⟩

/-- Monotonicity of `modulusOfSmoothness k f` in the step parameter `t`. -/
theorem modulusOfSmoothness_mono (k : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    modulusOfSmoothness k f t₁ ≤ modulusOfSmoothness k f t₂ :=
  modulusOfSmoothness_le k f t₁ fun h x hh ↦
    abs_iterForwardDiff_le_modulusOfSmoothness k hper hcont
      (h := h) (hh.trans (max_le_max_left 0 ht)) x

/-- Subadditivity of `modulusOfSmoothness k` in the function argument. -/
theorem modulusOfSmoothness_add_le (k : ℕ) {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_cont : Continuous f)
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg_cont : Continuous g) (t : ℝ) :
    modulusOfSmoothness k (fun x ↦ f x + g x) t ≤
      modulusOfSmoothness k f t + modulusOfSmoothness k g t :=
  modulusOfSmoothness_le k (fun x ↦ f x + g x) t fun h x hh ↦ by
    rw [iterForwardDiff_add]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_iterForwardDiff_le_modulusOfSmoothness k hf_per hf_cont hh x)
      (abs_iterForwardDiff_le_modulusOfSmoothness k hg_per hg_cont hh x))

/-- Uniform bound `ω_k(f; t) ≤ 2^k * ‖f‖` for continuous $2\pi$-periodic functions. -/
theorem modulusOfSmoothness_le_two_pow_mul_supNorm (k : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (t : ℝ) :
    modulusOfSmoothness k f t ≤ (2 : ℝ) ^ k * supNormPeriodic f :=
  modulusOfSmoothness_le k f t fun h x _hh ↦
    abs_iterForwardDiff_le_of_abs_le k h (abs_le_supNormPeriodic hper hcont) x

/-- Smoothness bound `ω_k(f; t) ≤ t^k * ‖f^(k)‖` for $2\pi$-periodic $C^k$ functions
when `0 ≤ t`. -/
theorem modulusOfSmoothness_le_pow_mul_supNorm_iteratedDeriv (k : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ k f)
    {t : ℝ} (ht : 0 ≤ t) :
    modulusOfSmoothness k f t ≤ t ^ k * supNormPeriodic (iteratedDeriv k f) :=
  modulusOfSmoothness_le k f t fun h x hh ↦ by
    rw [max_eq_right ht] at hh
    exact (abs_iterForwardDiff_le_pow_mul_supNorm_iteratedDeriv k h hper hf x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh k)
        (supNormPeriodic_nonneg _))

/-- Translation invariance of `modulusOfSmoothness`. -/
theorem modulusOfSmoothness_translate (k : ℕ) (f : ℝ → ℝ) (c t : ℝ) :
    modulusOfSmoothness k (fun x ↦ f (x + c)) t = modulusOfSmoothness k f t := by
  simp only [modulusOfSmoothness_def]
  congr 1; ext v
  have hdiff (h x : ℝ) :
      iterForwardDiff k h (fun u ↦ f (u + c)) x = iterForwardDiff k h f (x + c) := by
    simp only [iterForwardDiff_def]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
  simp_rw [hdiff]
  constructor
  · rintro ⟨h, x, hh, rfl⟩; exact ⟨h, x + c, hh, rfl⟩
  · rintro ⟨h, x, hh, rfl⟩; exact ⟨h, x - c, hh, by simp⟩

end ModulusOfSmoothness

/-! ### 4. Alternation Grids $\mathbb{Y}_{2s}$ and Comonotone Class $\triangle^{(1)}(Y)$ -/

section ComonotoneApproximation

/-- Alternation grid `Y = {y_i}_{i ∈ ℤ} ∈ 𝕐_{2s}` generated by `2s` points
`-π ≤ y_{2s} < y_{2s-1} < ... < y_1 < π` and extended by `y_i = y_{i+2s} + 2π`. -/
def IsAlternationGrid (s : ℕ) (y : ℤ → ℝ) : Prop :=
  0 < s ∧ -Real.pi ≤ y (2 * (s : ℤ)) ∧
    (∀ i : ℤ, 1 ≤ i → i < 2 * (s : ℤ) → y (i + 1) < y i) ∧
    y 1 < Real.pi ∧
    (∀ i : ℤ, y i = y (i + 2 * (s : ℤ)) + 2 * Real.pi)

/-- Shifted/normalized alternation grid centered at `y i₀ = 0` with odd index `1 ≤ i₀ ≤ 2s`
and span `y 1 - y (2s) < 2π`. -/
def IsNormalizedGrid (s : ℕ) (i₀ : ℤ) (y : ℤ → ℝ) : Prop :=
  0 < s ∧ 1 ≤ i₀ ∧ i₀ ≤ 2 * (s : ℤ) ∧ Odd i₀ ∧ y i₀ = 0 ∧
    -2 * Real.pi < y (2 * (s : ℤ)) ∧ y 1 < 2 * Real.pi ∧
    y 1 - y (2 * (s : ℤ)) < 2 * Real.pi ∧
    (∀ i : ℤ, 1 ≤ i → i < 2 * (s : ℤ) → y (i + 1) < y i) ∧
    (∀ i : ℤ, y i = y (i + 2 * (s : ℤ)) + 2 * Real.pi)

/-- Shifting `y` by `-y 1` converts any `IsAlternationGrid s y` into a normalized grid with
`i₀ = 1`. -/
theorem isNormalizedGrid_shift_one {s : ℕ} {y : ℤ → ℝ} (hy : IsAlternationGrid s y) :
    IsNormalizedGrid s 1 (fun i ↦ y i - y 1) := by
  rcases hy with ⟨hs, hy2s, hdec, hy1, hper⟩
  refine ⟨hs, le_rfl, by omega, ⟨0, by ring⟩, sub_self _,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    fun i hi1 hi2 ↦ sub_lt_sub_right (hdec i hi1 hi2) _,
    fun i ↦ by dsimp only; rw [hper i]; ring⟩

private lemma normalizedGrid_strictAnti_step {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) (i : ℤ) : y (i + 1) < y i := by
  rcases hy with ⟨hs, _, _, _, _, _, _, hspan, hdec, hper⟩
  set m : ℤ := 2 * (s : ℤ)
  have hm_pos : 0 < m := by omega
  have hshift : ∀ q k : ℤ, y (k + q * m) = y k - (q : ℝ) * (2 * Real.pi) := by
    intro q
    induction q using Int.induction_on with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have h1 : k + ((n : ℤ) + 1) * m = (k + (n : ℤ) * m) + m := by ring
      rw [h1]
      have hp := hper (k + (n : ℤ) * m)
      rw [ih k] at hp
      push_cast
      linear_combination -hp
    | pred n ih =>
      intro k
      have h1 : k + (-(n : ℤ)) * m = (k + (-(n : ℤ) - 1) * m) + m := by ring
      have hp := hper (k + (-(n : ℤ) - 1) * m)
      rw [← h1, ih k] at hp
      exact hp.trans (by push_cast; ring)
  obtain ⟨q, r, hqr, hr0, hrm⟩ :
      ∃ q r : ℤ, i = q * m + r ∧ 1 ≤ r ∧ r ≤ m := by
    refine ⟨(i - 1) / m, (i - 1) % m + 1, ?_, ?_, ?_⟩
    · have hdiv := Int.mul_ediv_add_emod (i - 1) m
      rw [mul_comm ((i - 1) / m) m]
      linarith
    · have hmod := Int.emod_nonneg (i - 1) hm_pos.ne'
      omega
    · have hmod := Int.emod_lt_of_pos (i - 1) hm_pos
      omega
  have hi_eq : y i = y r - (q : ℝ) * (2 * Real.pi) := by
    rw [hqr, add_comm, hshift q r]
  rcases lt_or_eq_of_le hrm with hr_lt | rfl
  · have hi1_eq : y (i + 1) = y (r + 1) - (q : ℝ) * (2 * Real.pi) := by
      rw [show i + 1 = (r + 1) + q * m by rw [hqr]; ring, hshift q (r + 1)]
    rw [hi_eq, hi1_eq]
    exact sub_lt_sub_right (hdec r hr0 hr_lt) _
  · have hi1_eq : y (i + 1) = y 1 - ((q + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [show i + 1 = 1 + (q + 1) * m by rw [hqr]; ring, hshift (q + 1) 1]
    rw [hi_eq, hi1_eq]
    push_cast
    linarith

/-- Strict antitonicity of `y : ℤ → ℝ` for any normalized grid. -/
theorem IsNormalizedGrid.strictAnti {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) : StrictAnti y :=
  strictAnti_int_of_succ_lt (normalizedGrid_strictAnti_step hy)

/-- Class `△^{(1)}(Y)` of continuous $2\pi$-periodic functions that are nondecreasing on
`[y_i, y_{i-1}]` for odd `i` and nonincreasing on `[y_i, y_{i-1}]` for even `i`. -/
def IsComonotone (y : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  Function.Periodic f (2 * Real.pi) ∧ Continuous f ∧
    ∀ i : ℤ,
      (Odd i → MonotoneOn f (Set.Icc (y i) (y (i - 1)))) ∧
      (Even i → AntitoneOn f (Set.Icc (y i) (y (i - 1))))

/-- Definitional characterization of `IsComonotone`. -/
theorem isComonotone_iff (y : ℤ → ℝ) (f : ℝ → ℝ) :
    IsComonotone y f ↔
      Function.Periodic f (2 * Real.pi) ∧ Continuous f ∧
        ∀ i : ℤ,
          (Odd i → MonotoneOn f (Set.Icc (y i) (y (i - 1)))) ∧
          (Even i → AntitoneOn f (Set.Icc (y i) (y (i - 1)))) :=
  Iff.rfl

/-- Constant functions belong to `IsComonotone y`. -/
theorem isComonotone_const (y : ℤ → ℝ) (c : ℝ) : IsComonotone y (fun _ ↦ c) :=
  ⟨fun _ ↦ rfl, continuous_const, fun _ ↦ ⟨fun _ ↦ monotoneOn_const, fun _ ↦ antitoneOn_const⟩⟩

/-- Translation equivalence between `IsComonotone (fun i ↦ y i - c)` and `IsComonotone y`. -/
theorem isComonotone_shift_iff (y : ℤ → ℝ) (c : ℝ) (g : ℝ → ℝ) :
    IsComonotone y (fun x ↦ g (x - c)) ↔ IsComonotone (fun i ↦ y i - c) g := by
  have hper : Function.Periodic (fun x ↦ g (x - c)) (2 * Real.pi) ↔
      Function.Periodic g (2 * Real.pi) := by
    constructor
    · intro hg x
      have h1 := hg (x + c)
      dsimp only at h1
      rw [show x + c + 2 * Real.pi = (x + 2 * Real.pi) + c by ring,
        add_sub_cancel_right, add_sub_cancel_right] at h1
      exact h1
    · intro hg x; dsimp only; rw [add_sub_right_comm, hg (x - c)]
  have hcont : Continuous (fun x ↦ g (x - c)) ↔ Continuous g := by
    constructor
    · intro hg
      have heq : g = fun x ↦ (fun u ↦ g (u - c)) (x + c) := by ext x; simp
      rw [heq]; exact hg.comp (continuous_id.add continuous_const)
    · intro hg; exact hg.comp (continuous_id.sub continuous_const)
  have hmono (i : ℤ) :
      MonotoneOn (fun x ↦ g (x - c)) (Set.Icc (y i) (y (i - 1))) ↔
        MonotoneOn g (Set.Icc (y i - c) (y (i - 1) - c)) := by
    constructor
    · intro hm u hu v hv huv
      have hu' : u + c ∈ Set.Icc (y i) (y (i - 1)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hv' : v + c ∈ Set.Icc (y i) (y (i - 1)) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have h1 := hm hu' hv' (by linarith : u + c ≤ v + c)
      simpa only [add_sub_cancel_right] using h1
    · intro hm u hu v hv huv
      exact hm ⟨sub_le_sub_right hu.1 c, sub_le_sub_right hu.2 c⟩
        ⟨sub_le_sub_right hv.1 c, sub_le_sub_right hv.2 c⟩ (sub_le_sub_right huv c)
  have hanti (i : ℤ) :
      AntitoneOn (fun x ↦ g (x - c)) (Set.Icc (y i) (y (i - 1))) ↔
        AntitoneOn g (Set.Icc (y i - c) (y (i - 1) - c)) := by
    constructor
    · intro ha u hu v hv huv
      have hu' : u + c ∈ Set.Icc (y i) (y (i - 1)) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hv' : v + c ∈ Set.Icc (y i) (y (i - 1)) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have h1 := ha hu' hv' (by linarith : u + c ≤ v + c)
      simpa only [add_sub_cancel_right] using h1
    · intro ha u hu v hv huv
      exact ha ⟨sub_le_sub_right hu.1 c, sub_le_sub_right hu.2 c⟩
        ⟨sub_le_sub_right hv.1 c, sub_le_sub_right hv.2 c⟩ (sub_le_sub_right huv c)
  simp only [isComonotone_iff, hper, hcont, hmono, hanti]

/-- At an odd-indexed zero node `y i₀ = 0`, any `C^2` function in `△^{(1)}(Y)` satisfies
`τ''(0) ≥ 0`. -/
theorem iteratedDeriv_two_zero_nonneg_of_isComonotone {s : ℕ} {i₀ : ℤ} {y : ℤ → ℝ}
    (hy : IsNormalizedGrid s i₀ y) {τ : ℝ → ℝ} (hτ_cd : ContDiff ℝ 2 τ)
    (hτ_com : IsComonotone y τ) :
    0 ≤ iteratedDeriv 2 τ 0 := by
  have hanti : StrictAnti y := hy.strictAnti
  rcases hy with ⟨_, _, _, hi₀_odd, hy0, _⟩
  have hb_pos : 0 < y (i₀ - 1) := by
    rw [← hy0]; exact hanti (by omega : i₀ - 1 < i₀)
  have ha_neg : y (i₀ + 1) < 0 := by
    rw [← hy0]; exact hanti (by omega : i₀ < i₀ + 1)
  have hmon : MonotoneOn τ (Set.Icc 0 (y (i₀ - 1))) := by
    have h := (hτ_com.2.2 i₀).1 hi₀_odd
    rwa [hy0] at h
  have hant : AntitoneOn τ (Set.Icc (y (i₀ + 1)) 0) := by
    have h := (hτ_com.2.2 (i₀ + 1)).2 (Odd.add_one hi₀_odd)
    simpa [hy0] using h
  have hderiv_nonneg : ∀ x ∈ Set.Ioo 0 (y (i₀ - 1)), 0 ≤ deriv τ x := by
    intro x hx
    have hhas : HasDerivAt τ (deriv τ x) x :=
      ((hτ_cd.of_le one_le_two).differentiable (by decide) x).hasDerivAt
    have hslope : ∀ᶠ z in 𝓝[>] x, 0 ≤ (z - x)⁻¹ * (τ z - τ x) := by
      filter_upwards [Ioo_mem_nhdsGT hx.2] with z hz
      have hz_mem : z ∈ Set.Icc 0 (y (i₀ - 1)) := ⟨hx.1.le.trans hz.1.le, hz.2.le⟩
      have hx_mem : x ∈ Set.Icc 0 (y (i₀ - 1)) := ⟨hx.1.le, hx.2.le⟩
      exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hz.1).le)
        (sub_nonneg.mpr (hmon hx_mem hz_mem hz.1.le))
    have htend := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
      (nhdsWithin_mono x fun _ (h : _ ∈ Set.Ioi x) ↦ ne_of_gt h)
    rw [slope_fun_def] at htend
    exact ge_of_tendsto htend hslope
  have hd0 : deriv τ 0 = 0 := by
    have hhas : HasDerivAt τ (deriv τ 0) 0 :=
      ((hτ_cd.of_le one_le_two).differentiable (by decide) 0).hasDerivAt
    have hge : 0 ≤ deriv τ 0 := by
      have hslope : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ (z - 0)⁻¹ * (τ z - τ 0) := by
        filter_upwards [Ioo_mem_nhdsGT hb_pos] with z hz
        exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hz.1).le)
          (sub_nonneg.mpr (hmon ⟨le_rfl, hb_pos.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1.le))
      have htend := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
      rw [slope_fun_def] at htend
      exact ge_of_tendsto htend hslope
    have hle : deriv τ 0 ≤ 0 := by
      have hslope : ∀ᶠ z in 𝓝[<] (0 : ℝ), (z - 0)⁻¹ * (τ z - τ 0) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT ha_neg] with z hz
        have hτ_le : 0 ≤ τ z - τ 0 :=
          sub_nonneg.mpr (hant ⟨hz.1.le, hz.2.le⟩ ⟨ha_neg.le, le_rfl⟩ hz.2.le)
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_neg.mpr hz.2).le) hτ_le
      have htend := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Set.Iio (0 : ℝ)) ↦ ne_of_lt h)
      rw [slope_fun_def] at htend
      exact le_of_tendsto htend hslope
    exact le_antisymm hle hge
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hhas2 : HasDerivAt (deriv τ) (deriv (deriv τ) 0) 0 :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hτ_cd).2.2.differentiable (by decide) 0 |>.hasDerivAt
  have hslope2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ (z - 0)⁻¹ * (deriv τ z - deriv τ 0) := by
    filter_upwards [Ioo_mem_nhdsGT hb_pos] with z hz
    rw [hd0, sub_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hz.1.le) (hderiv_nonneg z hz)
  have htend2 := (hasDerivAt_iff_tendsto_slope.mp hhas2).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (h : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt h)
  rw [slope_fun_def] at htend2
  exact ge_of_tendsto htend2 hslope2

/-- Best uniform comonotone approximation error
`E_n^{(1)}(f; Y) = inf { ‖f - τ‖ | τ ∈ T_n ∩ △^{(1)}(Y) }`. -/
def bestComonotoneError (n : ℕ) (f : ℝ → ℝ) (y : ℤ → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ τ : ℝ → ℝ, IsTrigPoly n τ ∧ IsComonotone y τ ∧
    d = supNormPeriodic (fun x ↦ f x - τ x)}

/-- Definitional formula for `bestComonotoneError`. -/
theorem bestComonotoneError_def (n : ℕ) (f : ℝ → ℝ) (y : ℤ → ℝ) :
    bestComonotoneError n f y =
      sInf {d : ℝ | ∃ τ : ℝ → ℝ, IsTrigPoly n τ ∧ IsComonotone y τ ∧
        d = supNormPeriodic (fun x ↦ f x - τ x)} := rfl

private lemma bestComonotoneError_set_nonempty (n : ℕ) (f : ℝ → ℝ) (y : ℤ → ℝ) :
    {d : ℝ | ∃ τ : ℝ → ℝ, IsTrigPoly n τ ∧ IsComonotone y τ ∧
      d = supNormPeriodic (fun x ↦ f x - τ x)}.Nonempty :=
  ⟨supNormPeriodic (fun x ↦ f x - 0), 0, isTrigPoly_const n 0, isComonotone_const y 0, rfl⟩

private lemma bestComonotoneError_set_bddBelow (n : ℕ) (f : ℝ → ℝ) (y : ℤ → ℝ) :
    BddBelow {d : ℝ | ∃ τ : ℝ → ℝ, IsTrigPoly n τ ∧ IsComonotone y τ ∧
      d = supNormPeriodic (fun x ↦ f x - τ x)} := by
  refine ⟨0, ?_⟩
  rintro d ⟨_, _, _, rfl⟩
  exact supNormPeriodic_nonneg _

/-- Lower bound criterion for `bestComonotoneError`. -/
theorem le_bestComonotoneError {n : ℕ} {f : ℝ → ℝ} {y : ℤ → ℝ} {c : ℝ}
    (hc : ∀ τ : ℝ → ℝ, IsTrigPoly n τ → IsComonotone y τ →
      c ≤ supNormPeriodic (fun x ↦ f x - τ x)) :
    c ≤ bestComonotoneError n f y := by
  refine le_csInf (bestComonotoneError_set_nonempty n f y) ?_
  rintro d ⟨τ, h1, h2, rfl⟩
  exact hc τ h1 h2

/-- Antitonicity of `bestComonotoneError` in the polynomial degree `n`:
`n ≤ m → E_m^{(1)}(f; Y) ≤ E_n^{(1)}(f; Y)`. -/
theorem bestComonotoneError_anti {m n : ℕ} (hnm : n ≤ m) (f : ℝ → ℝ) (y : ℤ → ℝ) :
    bestComonotoneError m f y ≤ bestComonotoneError n f y := by
  refine csInf_le_csInf (bestComonotoneError_set_bddBelow m f y)
    (bestComonotoneError_set_nonempty n f y) ?_
  rintro d ⟨τ, h1, h2, rfl⟩
  exact ⟨τ, h1.mono hnm, h2, rfl⟩

/-- Translation invariance of `bestComonotoneError`. -/
theorem bestComonotoneError_translate (n : ℕ) (g : ℝ → ℝ) (y : ℤ → ℝ) (c : ℝ) :
    bestComonotoneError n (fun x ↦ g (x - c)) y =
      bestComonotoneError n g (fun i ↦ y i - c) := by
  simp only [bestComonotoneError_def]
  congr 1; ext d; constructor
  · rintro ⟨τ, hpoly, hcom, rfl⟩
    refine ⟨fun x ↦ τ (x + c), hpoly.translate c, ?_, ?_⟩
    · have heq : τ = fun x ↦ (fun u ↦ τ (u + c)) (x - c) := by ext x; simp
      rw [heq] at hcom
      exact (isComonotone_shift_iff y c _).mp hcom
    · rw [← supNormPeriodic_translate (fun x ↦ g (x - c) - τ x) c]
      congr 1; ext x; simp
  · rintro ⟨σ, hpoly, hcom, rfl⟩
    refine ⟨fun x ↦ σ (x - c), ?_, (isComonotone_shift_iff y c σ).mpr hcom, ?_⟩
    · simpa only [sub_eq_add_neg] using hpoly.translate (-c)
    · rw [← supNormPeriodic_translate (fun x ↦ g (x - c) - σ (x - c)) c]
      congr 1; ext x; simp

end ComonotoneApproximation

end Papers.arxiv_1404_6338

