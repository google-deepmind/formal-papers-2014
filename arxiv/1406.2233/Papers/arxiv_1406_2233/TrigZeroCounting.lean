module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Trigonometric Polynomials, Zero Counting, and Comparison Lemmas

This module formalizes the space $\mathcal{T}_k$ of real trigonometric polynomials of degree at
most $k$, zero counting with multiplicities on a period $[a, a + 2\pi)$, the comparison lemmas
(Lemmas 3.3 and 3.4), and the squared-modulus trigonometric polynomial bridge
$t \mapsto |P(e^{it})|^2 \in \mathcal{T}_k$ from Section 3 of Tamás Erdélyi, *The Mahler measure of
the Rudin-Shapiro polynomials* (`main.tex`, `arXiv:1406.2233v1`,
lines 218–255 and 274–290).

## Main declarations

- `realTrigPolys`, `realTrigPolys_def`: the set $\mathcal{T}_k$ of real trigonometric polynomials
  of degree at most $k$, defined as the $\mathbb{R}$-linear span of
  $\{t \mapsto \cos(jt) : 0 \le j \le k\} \cup \{t \mapsto \sin(jt) : 0 \le j \le k\}$.
- `zero_mem_realTrigPolys`, `add_mem_realTrigPolys`, `sub_mem_realTrigPolys`,
  `smul_mem_realTrigPolys`, `const_mem_realTrigPolys`, `cos_mul_mem_realTrigPolys`,
  `sin_mul_mem_realTrigPolys`, `cos_shift_mul_mem_realTrigPolys`, `realTrigPolys_mono`:
  algebraic closure, generator membership, phase-shifted cosine membership, and degree
  monotonicity of $\mathcal{T}_k$.
- `continuous_of_mem_realTrigPolys`, `differentiable_of_mem_realTrigPolys`,
  `periodic_of_mem_realTrigPolys`: continuity, differentiability, and $2\pi$-periodicity of
  elements of $\mathcal{T}_k$.
- `exists_poly_lift_of_mem_realTrigPolys`, `trigZeroMult`, `eq_zero_of_card_roots_with_mult_gt`:
  lifting $D \in \mathcal{T}_k$ to a complex polynomial $Q \in \mathbb{C}[X]$ of degree at most
  $2k$ satisfying $e^{ikt} D(t) = Q(e^{it})$ and deducing $D = 0$ whenever $D$ has more than $2k$
  zeros in $[a, a + 2\pi)$ counted with multiplicity up to $2$.
- `not_forall_strict_gt_of_mem_realTrigPolys`: counterexample ($k = 1$, $M = 1$, $t_0 = 0$,
  $a = \pi / 2$, $y = 0$, $S = T$) showing that Lemma 3.3's strict inequality $S(t) > T(t)$ fails
  without $S \ne T$.
- `strict_gt_of_mem_realTrigPolys_left`, `strict_gt_of_mem_realTrigPolys_right`,
  `le_of_mem_realTrigPolys_left`, `le_of_mem_realTrigPolys_right`: repaired strict comparison
  (Lemma 3.3 for $S \ne T$) and unconditional non-strict comparison ($T(t) \le S(t)$).
- `ge_sin_sq_pi_div_eight_of_mem_realTrigPolys`: Lemma 3.4 showing that if $0 \le S(t) \le M$ and
  $S(a) \ge (1 - \sin^2(\pi/8)) M$, then $S(t) \ge \sin^2(\pi/8) M$ on
  $[a - \pi/(2k), a + \pi/(2k)]$.
- `norm_sq_eval_exp_mem_realTrigPolys`: for every $P \in \mathbb{C}[X]$ of degree at most $k$,
  $t \mapsto \|P(e^{it})\|^2$ lies in $\mathcal{T}_k$.

## Source correspondence

* `main.tex` (`arXiv:1406.2233v1`), Section 3:
  * Lines 218–220 (definition of $\mathcal{T}_k$ and zero counting): `realTrigPolys`,
    `exists_poly_lift_of_mem_realTrigPolys`, `eq_zero_of_card_roots_with_mult_gt`.
  * Lines 221–236 (Lemma 3.3): `not_forall_strict_gt_of_mem_realTrigPolys`,
    `strict_gt_of_mem_realTrigPolys_left`, `strict_gt_of_mem_realTrigPolys_right`,
    `le_of_mem_realTrigPolys_left`, `le_of_mem_realTrigPolys_right`.
  * Lines 238–255 (Lemma 3.4): `ge_sin_sq_pi_div_eight_of_mem_realTrigPolys`.
  * Lines 274–290 ($t \mapsto |Q_{n-2}(e^{it})|^2 \in \mathcal{T}_k$):
    `norm_sq_eval_exp_mem_realTrigPolys`.

## Formalization notes

* Section 3 (`arXiv:1406.2233v1`, lines 221–231, Lemma 3.3) states the strict conclusions
  $S(t) > T(t)$ without requiring $S \ne T$; when $S = T$, every hypothesis of Lemma 3.3 holds
  while $S(t) > T(t)$ fails identically (`not_forall_strict_gt_of_mem_realTrigPolys`). Adding
  $S \ne T$ restores the strict inequalities (`strict_gt_of_mem_realTrigPolys_left`,
  `strict_gt_of_mem_realTrigPolys_right`), and the non-strict inequalities $T(t) \le S(t)$ hold
  unconditionally (`le_of_mem_realTrigPolys_left`, `le_of_mem_realTrigPolys_right`); see
  `Papers/arxiv-1406.2233/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex Real

/-! ### 1. Real Trigonometric Polynomials $\mathcal{T}_k$ -/

/-- The set $\mathcal{T}_k$ of real trigonometric polynomials of degree at most $k$, defined as the
$\mathbb{R}$-linear span of $\{t \mapsto \cos(jt) : 0 \le j \le k\}$ and
$\{t \mapsto \sin(jt) : 0 \le j \le k\}$. -/
noncomputable def realTrigPolys (k : ℕ) : Set (ℝ → ℝ) :=
  (Submodule.span ℝ
      ((Set.range fun j : Fin (k + 1) ↦ fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) ∪
        (Set.range fun j : Fin (k + 1) ↦ fun t : ℝ ↦ Real.sin ((j : ℝ) * t))) :
    Set (ℝ → ℝ))

/-- Unfolding characterization of `realTrigPolys`. -/
theorem realTrigPolys_def (k : ℕ) :
    realTrigPolys k =
      (Submodule.span ℝ
          ((Set.range fun j : Fin (k + 1) ↦ fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) ∪
            (Set.range fun j : Fin (k + 1) ↦ fun t : ℝ ↦ Real.sin ((j : ℝ) * t))) :
        Set (ℝ → ℝ)) := by
  rfl

/-- The zero function belongs to `realTrigPolys k`. -/
theorem zero_mem_realTrigPolys (k : ℕ) : (0 : ℝ → ℝ) ∈ realTrigPolys k :=
  Submodule.zero_mem _

/-- `realTrigPolys k` is closed under addition. -/
theorem add_mem_realTrigPolys {k : ℕ} {f g : ℝ → ℝ} (hf : f ∈ realTrigPolys k)
    (hg : g ∈ realTrigPolys k) : (f + g) ∈ realTrigPolys k :=
  Submodule.add_mem _ hf hg

/-- `realTrigPolys k` is closed under subtraction. -/
theorem sub_mem_realTrigPolys {k : ℕ} {f g : ℝ → ℝ} (hf : f ∈ realTrigPolys k)
    (hg : g ∈ realTrigPolys k) : (f - g) ∈ realTrigPolys k :=
  Submodule.sub_mem _ hf hg

/-- `realTrigPolys k` is closed under real scalar multiplication. -/
theorem smul_mem_realTrigPolys {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ realTrigPolys k) :
    (c • f) ∈ realTrigPolys k :=
  Submodule.smul_mem _ c hf

/-- Every cosine frequency $t \mapsto \cos(jt)$ with $j \le k$ lies in `realTrigPolys k`. -/
theorem cos_mul_mem_realTrigPolys {k j : ℕ} (hj : j ≤ k) :
    (fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) ∈ realTrigPolys k :=
  Submodule.subset_span (Or.inl ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩)

/-- Every sine frequency $t \mapsto \sin(jt)$ with $j \le k$ lies in `realTrigPolys k`. -/
theorem sin_mul_mem_realTrigPolys {k j : ℕ} (hj : j ≤ k) :
    (fun t : ℝ ↦ Real.sin ((j : ℝ) * t)) ∈ realTrigPolys k :=
  Submodule.subset_span (Or.inr ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩)

/-- Every constant function lies in `realTrigPolys k`. -/
theorem const_mem_realTrigPolys (k : ℕ) (c : ℝ) : (fun _ : ℝ ↦ c) ∈ realTrigPolys k := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ realTrigPolys k := by
    have h0 := cos_mul_mem_realTrigPolys (k := k) (j := 0) (Nat.zero_le k)
    have heq : (fun t : ℝ ↦ Real.cos (((0 : ℕ) : ℝ) * t)) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext t; simp
    rwa [heq] at h0
  have hsmul := smul_mem_realTrigPolys c h1
  have heq : c • (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ c := by
    ext t; simp
  rwa [heq] at hsmul

/-- Every phase-shifted cosine $t \mapsto \cos(j(t - t_0))$ with $j \le k$ lies in
`realTrigPolys k`. -/
theorem cos_shift_mul_mem_realTrigPolys {k j : ℕ} (hj : j ≤ k) (t₀ : ℝ) :
    (fun t : ℝ ↦ Real.cos ((j : ℝ) * (t - t₀))) ∈ realTrigPolys k := by
  have hcomb :
      (fun t : ℝ ↦ Real.cos ((j : ℝ) * (t - t₀))) =
        Real.cos ((j : ℝ) * t₀) • (fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) +
          Real.sin ((j : ℝ) * t₀) • (fun t : ℝ ↦ Real.sin ((j : ℝ) * t)) := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Real.cos_sub]
    ring
  rw [hcomb]
  exact add_mem_realTrigPolys (smul_mem_realTrigPolys _ (cos_mul_mem_realTrigPolys hj))
    (smul_mem_realTrigPolys _ (sin_mul_mem_realTrigPolys hj))

/-- `realTrigPolys k` is monotone in the degree bound `k`. -/
theorem realTrigPolys_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : realTrigPolys k₁ ⊆ realTrigPolys k₂ := by
  apply Submodule.span_mono
  rintro f (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact Or.inl ⟨⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.isLt) h)⟩, rfl⟩
  · exact Or.inr ⟨⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.isLt) h)⟩, rfl⟩

/-- Every element of `realTrigPolys k` is continuous on `ℝ`. -/
theorem continuous_of_mem_realTrigPolys {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ realTrigPolys k) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  | zero => exact continuous_zero
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact continuous_const.mul hu

/-- Every element of `realTrigPolys k` is differentiable everywhere on `ℝ`. -/
theorem differentiable_of_mem_realTrigPolys {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ realTrigPolys k) :
    Differentiable ℝ f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Real.differentiable_cos.comp (differentiable_id.const_mul _)
    · exact Real.differentiable_sin.comp (differentiable_id.const_mul _)
  | zero => exact differentiable_const 0
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact hu.const_mul c

private theorem cos_add_nat_mul_two_pi (x : ℝ) (n : ℕ) :
    Real.cos (x + (n : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : x + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.cos_add_two_pi, ih]

private theorem sin_add_nat_mul_two_pi (x : ℝ) (n : ℕ) :
    Real.sin (x + (n : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : x + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (x + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, Real.sin_add_two_pi, ih]

private theorem cos_nat_mul_add_two_pi (j : ℕ) (t : ℝ) :
    Real.cos ((j : ℝ) * (t + 2 * Real.pi)) = Real.cos ((j : ℝ) * t) := by
  have heq : (j : ℝ) * (t + 2 * Real.pi) = (j : ℝ) * t + (j : ℝ) * (2 * Real.pi) := by ring
  rw [heq, cos_add_nat_mul_two_pi]

private theorem sin_nat_mul_add_two_pi (j : ℕ) (t : ℝ) :
    Real.sin ((j : ℝ) * (t + 2 * Real.pi)) = Real.sin ((j : ℝ) * t) := by
  have heq : (j : ℝ) * (t + 2 * Real.pi) = (j : ℝ) * t + (j : ℝ) * (2 * Real.pi) := by ring
  rw [heq, sin_add_nat_mul_two_pi]

/-- Every element of `realTrigPolys k` is `2 * π`-periodic. -/
theorem periodic_of_mem_realTrigPolys {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ realTrigPolys k) (t : ℝ) :
    f (t + 2 * Real.pi) = f t := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact cos_nat_mul_add_two_pi j t
    · exact sin_nat_mul_add_two_pi j t
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul c u _ hu => simp [hu]

/-! ### 2. Complex Polynomial Lift and Zero Counting with Multiplicities -/

private theorem exp_I_mul_cos_ofReal {k j : ℕ} (hjk : j ≤ k) (t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * t) * (Real.cos ((j : ℝ) * t) : ℂ) =
      (C (1 / 2 : ℂ) * X ^ (k + j) + C (1 / 2 : ℂ) * X ^ (k - j)).eval
        (Complex.exp (Complex.I * t)) := by
  have hcos : (Real.cos ((j : ℝ) * t) : ℂ) =
      (Complex.exp ((j : ℂ) * t * Complex.I) + Complex.exp (-((j : ℂ) * t * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [hcos, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp ((j : ℂ) * t * Complex.I) =
      Complex.exp ((k + j : ℕ) * (Complex.I * t)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp (-((j : ℂ) * t * Complex.I)) =
      Complex.exp ((k - j : ℕ) * (Complex.I * t)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hjk]
    ring
  calc
    Complex.exp (Complex.I * (k : ℂ) * t) *
        ((Complex.exp ((j : ℂ) * t * Complex.I) + Complex.exp (-((j : ℂ) * t * Complex.I))) / 2)
      = (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp ((j : ℂ) * t * Complex.I)) +
          (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp (-((j : ℂ) * t * Complex.I))) := by
        ring
    _ = 1 / 2 * Complex.exp ((k + j : ℕ) * (Complex.I * t)) +
          1 / 2 * Complex.exp ((k - j : ℕ) * (Complex.I * t)) := by
        rw [h1, h2]

private theorem exp_I_mul_sin_ofReal {k j : ℕ} (hjk : j ≤ k) (t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * t) * (Real.sin ((j : ℝ) * t) : ℂ) =
      (C (1 / (2 * Complex.I)) * X ^ (k + j) - C (1 / (2 * Complex.I)) * X ^ (k - j)).eval
        (Complex.exp (Complex.I * t)) := by
  have hsin : (Real.sin ((j : ℝ) * t) : ℂ) =
      (Complex.exp ((j : ℂ) * t * Complex.I) - Complex.exp (-((j : ℂ) * t * Complex.I))) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi]
    rw [Complex.I_sq]
    ring
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [hsin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp ((j : ℂ) * t * Complex.I) =
      Complex.exp ((k + j : ℕ) * (Complex.I * t)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp (-((j : ℂ) * t * Complex.I)) =
      Complex.exp ((k - j : ℕ) * (Complex.I * t)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hjk]
    ring
  calc
    Complex.exp (Complex.I * (k : ℂ) * t) *
        ((Complex.exp ((j : ℂ) * t * Complex.I) - Complex.exp (-((j : ℂ) * t * Complex.I))) /
          (2 * Complex.I))
      = 1 / (2 * Complex.I) *
            (Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp ((j : ℂ) * t * Complex.I)) -
          1 / (2 * Complex.I) *
            (Complex.exp (Complex.I * (k : ℂ) * t) * Complex.exp (-((j : ℂ) * t * Complex.I))) := by
        ring
    _ = 1 / (2 * Complex.I) * Complex.exp ((k + j : ℕ) * (Complex.I * t)) -
          1 / (2 * Complex.I) * Complex.exp ((k - j : ℕ) * (Complex.I * t)) := by
        rw [h1, h2]

private theorem natDegree_C_mul_X_pow_le' (c : ℂ) (n : ℕ) :
    (C c * X ^ n).natDegree ≤ n :=
  le_trans (natDegree_C_mul_le c (X ^ n)) (by simp)

/-- Every real trigonometric polynomial `D ∈ realTrigPolys k` lifts to a complex polynomial
`Q : ℂ[X]` of degree at most `2 * k` satisfying
`Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ) = Q.eval (Complex.exp (Complex.I * t))`
for all `t : ℝ`. -/
theorem exists_poly_lift_of_mem_realTrigPolys {k : ℕ} {D : ℝ → ℝ} (hD : D ∈ realTrigPolys k) :
    ∃ Q : ℂ[X], Q.natDegree ≤ 2 * k ∧
      ∀ t : ℝ, Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ) =
        Q.eval (Complex.exp (Complex.I * t)) := by
  induction hD using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
      refine ⟨C (1 / 2 : ℂ) * X ^ (k + j.val) + C (1 / 2 : ℂ) * X ^ (k - j.val), ?_,
        exp_I_mul_cos_ofReal hjk⟩
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_X_pow_le' _ _) (by omega)
      · exact le_trans (natDegree_C_mul_X_pow_le' _ _) (by omega)
    · have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
      refine ⟨C (1 / (2 * Complex.I)) * X ^ (k + j.val) -
          C (1 / (2 * Complex.I)) * X ^ (k - j.val), ?_,
        exp_I_mul_sin_ofReal hjk⟩
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_X_pow_le' _ _) (by omega)
      · exact le_trans (natDegree_C_mul_X_pow_le' _ _) (by omega)
  | zero =>
    exact ⟨0, by simp, fun t ↦ by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨Qu, hQu_deg, hQu_eval⟩
    rcases hv with ⟨Qv, hQv_deg, hQv_eval⟩
    refine ⟨Qu + Qv, le_trans (natDegree_add_le Qu Qv) (max_le hQu_deg hQv_deg), fun t ↦ ?_⟩
    simp [mul_add, hQu_eval t, hQv_eval t]
  | smul c u _ hu =>
    rcases hu with ⟨Qu, hQu_deg, hQu_eval⟩
    refine ⟨C (c : ℂ) * Qu, le_trans (natDegree_C_mul_le _ Qu) hQu_deg, fun t ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, eval_mul, eval_C]
    rw [← hQu_eval t]
    ring

/-- Multiplicity (capped at `2`) of a point `x : ℝ` as a zero of `D : ℝ → ℝ`: `2` if
`D x = 0 ∧ deriv D x = 0`, `1` if `D x = 0 ∧ deriv D x ≠ 0`, and `0` if `D x ≠ 0`. -/
noncomputable def trigZeroMult (D : ℝ → ℝ) (x : ℝ) : ℕ :=
  if D x = 0 then if deriv D x = 0 then 2 else 1 else 0

/-- Unfolding characterization of `trigZeroMult`. -/
theorem trigZeroMult_def (D : ℝ → ℝ) (x : ℝ) :
    trigZeroMult D x = if D x = 0 then if deriv D x = 0 then 2 else 1 else 0 := by
  rfl

/-- `trigZeroMult D x = 2` when both `D x = 0` and `deriv D x = 0`. -/
theorem trigZeroMult_eq_two {D : ℝ → ℝ} {x : ℝ} (hx : D x = 0) (hx' : deriv D x = 0) :
    trigZeroMult D x = 2 := by
  simp [trigZeroMult_def, hx, hx']

/-- `trigZeroMult D x = 1` when `D x = 0` and `deriv D x ≠ 0`. -/
theorem trigZeroMult_eq_one {D : ℝ → ℝ} {x : ℝ} (hx : D x = 0) (hx' : deriv D x ≠ 0) :
    trigZeroMult D x = 1 := by
  simp [trigZeroMult_def, hx, hx']

/-- `trigZeroMult D x = 0` when `D x ≠ 0`. -/
theorem trigZeroMult_eq_zero {D : ℝ → ℝ} {x : ℝ} (hx : D x ≠ 0) :
    trigZeroMult D x = 0 := by
  simp [trigZeroMult_def, hx]

private theorem deriv_lift_relation {k : ℕ} {D : ℝ → ℝ} (hD_diff : Differentiable ℝ D)
    {Q : ℂ[X]}
    (hQ : ∀ t : ℝ, Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ) =
      Q.eval (Complex.exp (Complex.I * t))) (x : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * x) *
        (Complex.I * (k : ℂ) * (D x : ℂ) + Complex.ofReal (deriv D x)) =
      Q.derivative.eval (Complex.exp (Complex.I * x)) *
        (Complex.exp (Complex.I * x) * Complex.I) := by
  have h_idC : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h_lin1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
      (Complex.I * (k : ℂ)) x := by
    simpa using h_idC.const_mul (Complex.I * (k : ℂ))
  have h_exp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp (Complex.I * (k : ℂ) * (x : ℂ))).scomp x h_lin1
  have h_ofRealD : HasDerivAt (fun t : ℝ ↦ (D t : ℂ)) (Complex.ofReal (deriv D x)) x :=
    (hD_diff x).hasDerivAt.ofReal_comp
  have h_lhs : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ))
      (Complex.exp (Complex.I * (k : ℂ) * x) * (Complex.I * (k : ℂ)) * (D x : ℂ) +
        Complex.exp (Complex.I * (k : ℂ) * x) * Complex.ofReal (deriv D x)) x :=
    h_exp1.mul h_ofRealD
  have h_lin2 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
    simpa using h_idC.const_mul Complex.I
  have h_exp2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (x : ℂ)) * Complex.I) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_exp (Complex.I * (x : ℂ))).scomp x h_lin2
  have h_rhs : HasDerivAt (fun t : ℝ ↦ Q.eval (Complex.exp (Complex.I * t)))
      (Q.derivative.eval (Complex.exp (Complex.I * x)) *
        (Complex.exp (Complex.I * x) * Complex.I)) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Polynomial.hasDerivAt Q (Complex.exp (Complex.I * x))).scomp x h_exp2
  have h_fun_eq : (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ)) =
      (fun t : ℝ ↦ Q.eval (Complex.exp (Complex.I * t))) := funext hQ
  rw [h_fun_eq] at h_lhs
  have h_uniq := h_lhs.unique h_rhs
  calc
    Complex.exp (Complex.I * (k : ℂ) * x) *
        (Complex.I * (k : ℂ) * (D x : ℂ) + Complex.ofReal (deriv D x))
      = Complex.exp (Complex.I * (k : ℂ) * x) * (Complex.I * (k : ℂ)) * (D x : ℂ) +
          Complex.exp (Complex.I * (k : ℂ) * x) * Complex.ofReal (deriv D x) := by ring
    _ = Q.derivative.eval (Complex.exp (Complex.I * x)) *
          (Complex.exp (Complex.I * x) * Complex.I) := h_uniq

private theorem X_sub_C_pow_dvd_of_trigZeroMult {k : ℕ} {D : ℝ → ℝ}
    (hD_diff : Differentiable ℝ D) {Q : ℂ[X]}
    (hQ : ∀ t : ℝ, Complex.exp (Complex.I * (k : ℂ) * t) * (D t : ℂ) =
      Q.eval (Complex.exp (Complex.I * t))) (x : ℝ) :
    (X - C (Complex.exp (Complex.I * x))) ^ trigZeroMult D x ∣ Q := by
  by_cases hx : D x = 0
  · have hQ_root : Q.IsRoot (Complex.exp (Complex.I * x)) := by
      rw [Polynomial.IsRoot.def, ← hQ x, hx]
      simp
    by_cases hx' : deriv D x = 0
    · rw [trigZeroMult_eq_two hx hx']
      rcases Polynomial.dvd_iff_isRoot.mpr hQ_root with ⟨R, hQR⟩
      have hd_rel := deriv_lift_relation hD_diff hQ x
      rw [hx, hx'] at hd_rel
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at hd_rel
      have hQd_root : Q.derivative.eval (Complex.exp (Complex.I * x)) = 0 := by
        have hne : Complex.exp (Complex.I * x) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
        exact (mul_eq_zero.mp hd_rel.symm).resolve_right hne
      have hR_root : R.IsRoot (Complex.exp (Complex.I * x)) := by
        have hderiv : Q.derivative = (X - C (Complex.exp (Complex.I * x))) * R.derivative + R := by
          rw [hQR]
          simp [derivative_mul, add_comm]
        have heval := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.exp (Complex.I * x))) hderiv
        simp only [hQd_root, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
          zero_add] at heval
        exact heval.symm
      rcases Polynomial.dvd_iff_isRoot.mpr hR_root with ⟨S, hRS⟩
      refine ⟨S, ?_⟩
      rw [hQR, hRS]
      ring
    · rw [trigZeroMult_eq_one hx hx', pow_one]
      exact Polynomial.dvd_iff_isRoot.mpr hQ_root
  · rw [trigZeroMult_eq_zero hx, pow_zero]
    exact one_dvd Q

private theorem exp_I_injOn_Ico (a : ℝ) :
    Set.InjOn (fun x : ℝ ↦ Complex.exp (Complex.I * x)) (Set.Ico a (a + 2 * Real.pi)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨n, hn⟩
  have hn' : (x₁ : ℂ) = (x₂ : ℂ) + (n : ℂ) * (2 * Real.pi) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * (x₁ : ℂ) = Complex.I * (x₂ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = Complex.I * ((x₂ : ℂ) + (n : ℂ) * (2 * Real.pi)) := by ring
  have hreal : x₁ = x₂ + (n : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hn'
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hn_lt : (n : ℝ) < 1 := by
    have h1 : x₁ - x₂ < 2 * Real.pi := by linarith [hx₁.2, hx₂.1]
    rw [hreal] at h1
    nlinarith
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by
    have h2 : -(2 * Real.pi) < x₁ - x₂ := by linarith [hx₁.1, hx₂.2]
    rw [hreal] at h2
    nlinarith
  have hn_int_lt : n < 1 := by exact_mod_cast hn_lt
  have hn_int_gt : (-1 : ℤ) < n := by exact_mod_cast hn_gt
  have hn_zero : n = 0 := by omega
  simp [hreal, hn_zero]

private theorem natDegree_prod_X_sub_C_pow (s : Finset ℝ) (z : ℝ → ℂ) (m : ℝ → ℕ) :
    (∏ x ∈ s, (X - C (z x)) ^ m x).natDegree = ∑ x ∈ s, m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a' s' ha' ih =>
    rw [Finset.prod_insert ha', Finset.sum_insert ha']
    have hm1 : ((X - C (z a')) ^ m a').Monic := (monic_X_sub_C (z a')).pow _
    have hm2 : (∏ x ∈ s', (X - C (z x)) ^ m x).Monic :=
      monic_prod_of_monic _ _ fun x _ ↦ (monic_X_sub_C (z x)).pow _
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, ih]
    simp

/-- **Zero-counting principle for $\mathcal{T}_k$**: if $D \in \mathcal{T}_k$ has zeros in a
half-open period $[a, a + 2\pi)$ whose multiplicities (counting $1$ at simple zeros and $2$ at
zeros where $D'(x) = 0$) sum to strictly more than $2k$, then $D = 0$. -/
theorem eq_zero_of_card_roots_with_mult_gt {k : ℕ} {D : ℝ → ℝ} (hD : D ∈ realTrigPolys k)
    (a : ℝ) (s : Finset ℝ) (hs : ↑s ⊆ Set.Ico a (a + 2 * Real.pi))
    (hcard : 2 * k < ∑ x ∈ s, trigZeroMult D x) : D = 0 := by
  rcases exists_poly_lift_of_mem_realTrigPolys hD with ⟨Q, hQ_deg, hQ_eval⟩
  have hD_diff : Differentiable ℝ D := differentiable_of_mem_realTrigPolys hD
  let z : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x)
  let P : ℂ[X] := ∏ x ∈ s, (X - C (z x)) ^ trigZeroMult D x
  have hP_deg : P.natDegree = ∑ x ∈ s, trigZeroMult D x :=
    natDegree_prod_X_sub_C_pow s z (trigZeroMult D)
  have hP_dvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_
      (fun x _ ↦ X_sub_C_pow_dvd_of_trigZeroMult hD_diff hQ_eval x)
    intro x hx y hy hxy
    apply IsCoprime.pow
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    refine Ne.isUnit (sub_ne_zero.mpr ?_)
    intro hzyx
    exact hxy (exp_I_injOn_Ico a (hs hx) (hs hy) hzyx)
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hle := Polynomial.natDegree_le_of_dvd hP_dvd hQ_ne
    omega
  ext t
  have heval := hQ_eval t
  rw [hQ_zero, eval_zero, mul_eq_zero] at heval
  rcases heval with hexp | hDt
  · exact False.elim (Complex.exp_ne_zero _ hexp)
  · exact Complex.ofReal_eq_zero.mp hDt

/-! ### 3. Comparison Lemma (Lemma 3.3): Counterexample, Repaired Strict & Non-Strict Forms -/

/-- Counterexample showing that Lemma 3.3's strict conclusion $S(t) > T(t)$ fails without the
hypothesis $S \ne T$: for $k = 1$, $M = 1$, $t_0 = 0$, $y = 0$, $a = \pi / 2$, and $S = T$, every
hypothesis of Lemma 3.3 holds while $S(t) = T(t)$ for all $t \in (0, \pi / 2)$. -/
theorem not_forall_strict_gt_of_mem_realTrigPolys :
    ¬ ∀ (k : ℕ) (M t₀ y a : ℝ) (S : ℝ → ℝ),
      let T : ℝ → ℝ := fun t ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀)))
      1 ≤ k → 0 < M → y < a → S ∈ realTrigPolys k → S a = T a → 0 < T a →
      (∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M) →
      (∀ t ∈ Set.Ioo y a, 0 < Real.sin ((k : ℝ) * (t - t₀))) →
      ∀ t ∈ Set.Ioo y a, T t < S t := by
  intro hall
  let T₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - Real.cos ((1 : ℕ) * (t - 0)))
  have hT₀_mem : T₀ ∈ realTrigPolys 1 := by
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ realTrigPolys 1 := const_mem_realTrigPolys 1 1
    have h2 : (fun t : ℝ ↦ Real.cos ((1 : ℕ) * (t - 0))) ∈ realTrigPolys 1 :=
      cos_shift_mul_mem_realTrigPolys (le_refl 1) 0
    have hcomb : T₀ = (1 / 2 : ℝ) • ((fun _ : ℝ ↦ (1 : ℝ)) -
        (fun t : ℝ ↦ Real.cos ((1 : ℕ) * (t - 0)))) := by
      ext t
      simp [T₀]
    rw [hcomb]
    exact smul_mem_realTrigPolys _ (sub_mem_realTrigPolys h1 h2)
  have hlt := hall 1 1 0 0 (Real.pi / 2) T₀ (le_refl 1) zero_lt_one Real.pi_div_two_pos
    hT₀_mem rfl
    (by
      dsimp [T₀]
      simp only [Nat.cast_one, one_mul, sub_zero, Real.cos_pi_div_two, sub_zero, mul_one]
      norm_num)
    (fun t ↦ by
      dsimp [T₀]
      have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
      have hc2 : Real.cos t ≤ 1 := Real.cos_le_one t
      simp only [Nat.cast_one, one_mul, sub_zero]
      constructor <;> linarith)
    (fun t ht ↦ by
      simp only [Nat.cast_one, one_mul, sub_zero]
      exact Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
    (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact lt_irrefl _ hlt

private theorem model_trig_mem_realTrigPolys (k : ℕ) (M t₀ : ℝ) :
    (fun t : ℝ ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀)))) ∈ realTrigPolys k := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ realTrigPolys k := const_mem_realTrigPolys k 1
  have h2 : (fun t : ℝ ↦ Real.cos ((k : ℝ) * (t - t₀))) ∈ realTrigPolys k :=
    cos_shift_mul_mem_realTrigPolys (le_refl k) t₀
  have hcomb : (fun t : ℝ ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀)))) =
      (M / 2) • ((fun _ : ℝ ↦ (1 : ℝ)) - (fun t : ℝ ↦ Real.cos ((k : ℝ) * (t - t₀)))) := by
    ext t
    simp
  rw [hcomb]
  exact smul_mem_realTrigPolys _ (sub_mem_realTrigPolys h1 h2)

private theorem deriv_model_trig (k : ℕ) (M t₀ x : ℝ) :
    deriv (fun t : ℝ ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀)))) x =
      (M / 2) * (k : ℝ) * Real.sin ((k : ℝ) * (x - t₀)) := by
  have h_sub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 x := (hasDerivAt_id x).sub_const t₀
  have h_mul : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * (t - t₀)) (k : ℝ) x := by
    simpa using h_sub.const_mul (k : ℝ)
  have h_cos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * (t - t₀)))
      (-Real.sin ((k : ℝ) * (x - t₀)) * (k : ℝ)) x :=
    (Real.hasDerivAt_cos _).comp x h_mul
  have h_all : HasDerivAt (fun t : ℝ ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))))
      ((M / 2) * (0 - (-Real.sin ((k : ℝ) * (x - t₀)) * (k : ℝ)))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub h_cos).const_mul (M / 2)
  rw [h_all.deriv]
  ring

private theorem sin_add_int_mul_two_pi (z : ℤ) (x : ℝ) :
    Real.sin (x + (z : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction z using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast
      ring
    rw [h1, Real.sin_add_two_pi]
    exact ih x
  | pred n ih =>
    have h1 : (x - 2 * Real.pi) + ((-n : ℤ) : ℝ) * (2 * Real.pi) =
        x + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    have ih' := ih (x - 2 * Real.pi)
    rw [h1] at ih'
    have h3 := Real.sin_add_two_pi (x - 2 * Real.pi)
    rw [sub_add_cancel] at h3
    rw [ih', ← h3]

private theorem sin_pos_interval_period {u₁ u₂ : ℝ} (hu : u₁ < u₂)
    (hsin : ∀ u ∈ Set.Ioo u₁ u₂, 0 < Real.sin u) :
    let m : ℤ := ⌊u₁ / (2 * Real.pi)⌋
    2 * Real.pi * (m : ℝ) ≤ u₁ ∧ u₂ ≤ 2 * Real.pi * (m : ℝ) + Real.pi := by
  intro m
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hm_le : 2 * Real.pi * (m : ℝ) ≤ u₁ := by
    have h := Int.floor_le (u₁ / (2 * Real.pi))
    have h' := (le_div_iff₀ h2pi).mp h
    linarith
  have hm_lt : u₁ < 2 * Real.pi * ((m : ℝ) + 1) := by
    have h := Int.lt_floor_add_one (u₁ / (2 * Real.pi))
    have h' := (div_lt_iff₀ h2pi).mp h
    linarith
  have hu1_lt_mid : u₁ < 2 * Real.pi * (m : ℝ) + Real.pi := by
    by_contra hnot
    push Not at hnot
    let w := min u₂ (2 * Real.pi * ((m : ℝ) + 1))
    have hu1_lt_w : u₁ < w := lt_min hu hm_lt
    let v := (u₁ + w) / 2
    have hw_u2 : w ≤ u₂ := min_le_left _ _
    have hw_m : w ≤ 2 * Real.pi * ((m : ℝ) + 1) := min_le_right _ _
    have hv_mem : v ∈ Set.Ioo u₁ u₂ := by
      dsimp only [v]
      exact ⟨by linarith, by linarith⟩
    have hv_gt : 2 * Real.pi * (m : ℝ) + Real.pi < v := by
      dsimp only [v]
      linarith
    have hv_lt : v < 2 * Real.pi * ((m : ℝ) + 1) := by
      dsimp only [v]
      linarith
    have hsin_v := hsin v hv_mem
    have hshift : Real.sin v = Real.sin (v - 2 * Real.pi * ((m : ℝ) + 1)) := by
      have harg : v = (v - 2 * Real.pi * ((m : ℝ) + 1)) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      conv_lhs => rw [harg]
      exact sin_add_int_mul_two_pi (m + 1) _
    have hneg : Real.sin (v - 2 * Real.pi * ((m : ℝ) + 1)) < 0 := by
      have hpos : 0 < Real.sin (-(v - 2 * Real.pi * ((m : ℝ) + 1))) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
    linarith
  have hu2_le_mid : u₂ ≤ 2 * Real.pi * (m : ℝ) + Real.pi := by
    by_contra hnot
    push Not at hnot
    have hmem : 2 * Real.pi * (m : ℝ) + Real.pi ∈ Set.Ioo u₁ u₂ := ⟨hu1_lt_mid, hnot⟩
    have hsin_mid := hsin _ hmem
    have hzero : Real.sin (2 * Real.pi * (m : ℝ) + Real.pi) = 0 := by
      have harg : 2 * Real.pi * (m : ℝ) + Real.pi =
          Real.pi + (m : ℝ) * (2 * Real.pi) := by ring
      rw [harg, sin_add_int_mul_two_pi m Real.pi, Real.sin_pi]
    linarith
  exact ⟨hm_le, hu2_le_mid⟩

private theorem cos_int_mul_pi (z : ℤ) :
    Real.cos ((z : ℝ) * Real.pi) = if Even z then 1 else -1 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : ((n + 1 : ℤ) : ℝ) * Real.pi = ((n : ℤ) : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, ih]
    by_cases hn : Even (n : ℤ)
    · have hn1 : ¬ Even ((n : ℤ) + 1) := by
        rw [Int.even_add_one]
        exact not_not.mpr hn
      simp [hn, hn1]
    · have hn1 : Even ((n : ℤ) + 1) := by
        rw [Int.even_add_one]
        exact hn
      simp [hn, hn1]
  | pred n ih =>
    have harg : ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = ((-(n : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have hstep := congrArg Real.cos harg
    rw [Real.cos_add_pi, ih] at hstep
    have hneg : Real.cos (((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi) =
        -(if Even (-(n : ℤ)) then 1 else -1) := by
      linarith
    rw [hneg]
    by_cases hn : Even (-(n : ℤ))
    · have hn1 : ¬ Even (-(n : ℤ) - 1) := by
        intro h1
        have := h1.add_one
        simp only [sub_add_cancel] at this
        exact Int.not_even_iff_odd.mpr this hn
      simp [hn, hn1]
    · have hn1 : Even (-(n : ℤ) - 1) := by
        by_contra h1
        have h2 : Even (-(n : ℤ) - 1 + 1) := Int.even_add_one.mpr h1
        simp only [sub_add_cancel] at h2
        exact hn h2
      simp [hn, hn1]

private theorem sin_int_mul_pi (z : ℤ) : Real.sin ((z : ℝ) * Real.pi) = 0 := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : ((n + 1 : ℤ) : ℝ) * Real.pi = ((n : ℤ) : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi, ih, neg_zero]
  | pred n ih =>
    have harg : ((-n - 1 : ℤ) : ℝ) * Real.pi + Real.pi = ((-n : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have hstep := congrArg Real.sin harg
    rw [Real.sin_add_pi, ih] at hstep
    linarith

private theorem filter_or_card_le {α : Type*} (s : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (s.filter fun x ↦ P x ∨ Q x).card ≤ (s.filter P).card + (s.filter Q).card := by
  classical
  have hunion : (s.filter fun x ↦ P x ∨ Q x) = s.filter P ∪ s.filter Q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hunion]
  exact Finset.card_union_le _ _

private theorem one_le_trigZeroMult_of_eq_zero {D : ℝ → ℝ} {x : ℝ} (hx : D x = 0) :
    1 ≤ trigZeroMult D x := by
  by_cases hx' : deriv D x = 0
  · simp [trigZeroMult_eq_two hx hx']
  · simp [trigZeroMult_eq_one hx hx']

/-- **Lemma 3.3 (i) (repaired strict left comparison)**: if $k \ge 1$, $M > 0$,
$T(t) = \frac{M}{2}(1 - \cos(k(t - t_0)))$, $S \in \mathcal{T}_k$ satisfies $S \ne T$,
$S(a) = T(a) > 0$, $0 \le S(t) \le M$ for all $t \in \mathbb{R}$, and $\sin(k(t - t_0)) > 0$ on
$(y, a)$ (so $T$ is strictly increasing on $(y, a)$), then $T(t) < S(t)$ for all
$t \in (y, a)$. -/
theorem strict_gt_of_mem_realTrigPolys_left {k : ℕ} (hk : 1 ≤ k) {M t₀ y a : ℝ} (hM : 0 < M)
    (hya : y < a) {S : ℝ → ℝ}
    (hS : S ∈ realTrigPolys k)
    (hne : S ≠ fun t ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))))
    (hSa : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M)
    (hsin : ∀ t ∈ Set.Ioo y a, 0 < Real.sin ((k : ℝ) * (t - t₀))) :
    ∀ t ∈ Set.Ioo y a, (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) < S t := by
  classical
  let T : ℝ → ℝ := fun t ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀)))
  let D : ℝ → ℝ := S - T
  have hT_mem : T ∈ realTrigPolys k := model_trig_mem_realTrigPolys k M t₀
  have hD_mem : D ∈ realTrigPolys k := sub_mem_realTrigPolys hS hT_mem
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_cont : Continuous D := continuous_of_mem_realTrigPolys hD_mem
  have hS_diff : Differentiable ℝ S := differentiable_of_mem_realTrigPolys hS
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_nonneg : 0 ≤ M := le_of_lt hM
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_lt : (k : ℝ) * (y - t₀) < (k : ℝ) * (a - t₀) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hya t₀) hk_pos
  have hsin_u : ∀ u ∈ Set.Ioo ((k : ℝ) * (y - t₀)) ((k : ℝ) * (a - t₀)), 0 < Real.sin u := by
    intro u hu
    have ht_mem : t₀ + u / (k : ℝ) ∈ Set.Ioo y a := by
      constructor
      · have h1 : y - t₀ < u / (k : ℝ) := (lt_div_iff₀' hk_pos).mpr hu.1
        linarith
      · have h2 : u / (k : ℝ) < a - t₀ := (div_lt_iff₀' hk_pos).mpr hu.2
        linarith
    have harg : (k : ℝ) * ((t₀ + u / (k : ℝ)) - t₀) = u := by
      field_simp [ne_of_gt hk_pos]
      ring
    have hval := hsin (t₀ + u / (k : ℝ)) ht_mem
    rwa [harg] at hval
  rcases sin_pos_interval_period hu_lt hsin_u with ⟨hm_le, hm_ge⟩
  let m : ℤ := ⌊(k : ℝ) * (y - t₀) / (2 * Real.pi)⌋
  let p : ℕ → ℝ := fun i ↦ t₀ + Real.pi * (2 * (m : ℝ) + (i : ℝ)) / (k : ℝ)
  have hp_strictMono : StrictMono p := by
    intro i j hij
    dsimp [p]
    gcongr
  have hp_arg : ∀ i : ℕ, (k : ℝ) * (p i - t₀) = ((2 * m + (i : ℤ) : ℤ) : ℝ) * Real.pi := by
    intro i
    dsimp [p]
    field_simp [ne_of_gt hk_pos]
    push_cast
    ring
  have hp_T : ∀ i : ℕ, T (p i) = if Even i then 0 else M := by
    intro i
    dsimp [T]
    rw [hp_arg i, cos_int_mul_pi]
    have hev : Even (2 * m + (i : ℤ)) ↔ Even i := by
      simp [Int.even_add]
    by_cases hi : Even i
    · have hi' : Even (2 * m + (i : ℤ)) := hev.mpr hi
      simp only [hi, hi', ↓reduceIte]
      ring
    · have hi' : ¬ Even (2 * m + (i : ℤ)) := fun h ↦ hi (hev.mp h)
      simp only [hi, hi', ↓reduceIte]
      ring
  have hp_even_nonneg : ∀ i : ℕ, Even i → 0 ≤ D (p i) := by
    intro i hi
    change S (p i) - T (p i) ≥ 0
    rw [hp_T i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
    linarith [(hS_bounds (p i)).1]
  have hp_odd_nonpos : ∀ i : ℕ, Odd i → D (p i) ≤ 0 := by
    intro i hi
    have hnot : ¬ Even i := Nat.not_even_iff_odd.mpr hi
    change S (p i) - T (p i) ≤ 0
    rw [hp_T i, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    linarith [(hS_bounds (p i)).2]
  have hp_mult_two : ∀ i : ℕ, D (p i) = 0 → trigZeroMult D (p i) = 2 := by
    intro i hDi
    refine trigZeroMult_eq_two hDi ?_
    have hSa_eq : S (p i) = T (p i) := sub_eq_zero.mp hDi
    have hderiv_T : deriv T (p i) = 0 := by
      dsimp [T]
      rw [deriv_model_trig, hp_arg i, sin_int_mul_pi, mul_zero]
    have hderiv_S : deriv S (p i) = 0 := by
      by_cases hi : Even i
      · rw [hp_T i, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))] at hSa_eq
        have hmin : IsLocalMin S (p i) :=
          Filter.Eventually.of_forall fun t ↦ by rw [hSa_eq]; exact (hS_bounds t).1
        exact hmin.deriv_eq_zero
      · rw [hp_T i, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))] at hSa_eq
        have hmax : IsLocalMax S (p i) :=
          Filter.Eventually.of_forall fun t ↦ by rw [hSa_eq]; exact (hS_bounds t).2
        exact hmax.deriv_eq_zero
    have hderiv_D : deriv D (p i) = deriv S (p i) - deriv T (p i) :=
      deriv_sub (hS_diff (p i)) (differentiable_of_mem_realTrigPolys hT_mem (p i))
    rw [hderiv_D, hderiv_S, hderiv_T, sub_zero]
  have hp_period : p (2 * k) = p 0 + 2 * Real.pi := by
    dsimp [p]
    field_simp [ne_of_gt hk_pos]
    push_cast
    ring
  have hp_mem_Ico : ∀ i : ℕ, i < 2 * k → p i ∈ Set.Ico (p 0) (p 0 + 2 * Real.pi) := by
    intro i hi
    refine ⟨hp_strictMono.monotone (Nat.zero_le i), ?_⟩
    rw [← hp_period]
    exact hp_strictMono hi
  have hD_p_period : D (p (2 * k)) = D (p 0) := by
    rw [hp_period]
    exact periodic_of_mem_realTrigPolys hD_mem (p 0)
  have hp0_le_y : p 0 ≤ y := by
    dsimp [p]
    have h1 : Real.pi * (2 * (m : ℝ) + (0 : ℕ)) ≤ (k : ℝ) * (y - t₀) := by
      have hm' : 2 * Real.pi * (m : ℝ) ≤ (k : ℝ) * (y - t₀) := hm_le
      push_cast
      linarith
    have h2 : Real.pi * (2 * (m : ℝ) + (0 : ℕ)) / (k : ℝ) ≤ y - t₀ :=
      (div_le_iff₀' hk_pos).mpr h1
    linarith
  have ha_le_p1 : a ≤ p 1 := by
    dsimp [p]
    have h1 : (k : ℝ) * (a - t₀) ≤ Real.pi * (2 * (m : ℝ) + (1 : ℕ)) := by
      have hm' : (k : ℝ) * (a - t₀) ≤ 2 * Real.pi * (m : ℝ) + Real.pi := hm_ge
      push_cast
      linarith
    have h2 : a - t₀ ≤ Real.pi * (2 * (m : ℝ) + (1 : ℕ)) / (k : ℝ) :=
      (le_div_iff₀' hk_pos).mpr h1
    linarith
  have hDa : D a = 0 := sub_eq_zero.mpr hSa
  intro t₁ ht₁
  by_contra hnot_lt
  push Not at hnot_lt
  have hDt₁ : D t₁ ≤ 0 := sub_nonpos.mpr hnot_lt
  -- Construct interior zeros on intervals `(p i, p (i + 1))` for `1 ≤ i < 2 * k`
  let midPred : ℕ → Prop := fun i ↦ D (p i) ≠ 0 ∧ D (p (i + 1)) ≠ 0
  have hex_mid : ∀ i : ℕ, midPred i → ∃ z ∈ Set.Ioo (p i) (p (i + 1)), D z = 0 := by
    intro i ⟨hi0, hi1⟩
    rcases Nat.even_or_odd i with hev | hodd
    · have hpos : 0 < D (p i) := lt_of_le_of_ne (hp_even_nonneg i hev) (Ne.symm hi0)
      have hneg : D (p (i + 1)) < 0 :=
        lt_of_le_of_ne (hp_odd_nonpos (i + 1) (hev.add_one)) hi1
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (D (p (i + 1))) (D (p i)) := ⟨hneg, hpos⟩
      rcases intermediate_value_Ioo' (le_of_lt (hp_strictMono (Nat.lt_succ_self i)))
        hD_cont.continuousOn h0_mem with ⟨z, hz_mem, hz_val⟩
      exact ⟨z, hz_mem, hz_val⟩
    · have hneg : D (p i) < 0 := lt_of_le_of_ne (hp_odd_nonpos i hodd) hi0
      have hpos : 0 < D (p (i + 1)) :=
        lt_of_le_of_ne (hp_even_nonneg (i + 1) (hodd.add_one)) (Ne.symm hi1)
      have h0_mem : (0 : ℝ) ∈ Set.Ioo (D (p i)) (D (p (i + 1))) := ⟨hneg, hpos⟩
      rcases intermediate_value_Ioo (le_of_lt (hp_strictMono (Nat.lt_succ_self i)))
        hD_cont.continuousOn h0_mem with ⟨z, hz_mem, hz_val⟩
      exact ⟨z, hz_mem, hz_val⟩
  let zMid : ℕ → ℝ := fun i ↦ if h : midPred i then (hex_mid i h).choose else p i
  have hzMid_mem : ∀ i : ℕ, midPred i → zMid i ∈ Set.Ioo (p i) (p (i + 1)) := by
    intro i hi
    dsimp only [zMid]
    split_ifs
    exact (hex_mid i hi).choose_spec.1
  have hzMid_zero : ∀ i : ℕ, midPred i → D (zMid i) = 0 := by
    intro i hi
    dsimp only [zMid]
    split_ifs
    exact (hex_mid i hi).choose_spec.2
  have hzMid_inj : Set.InjOn zMid ((Finset.Ico 1 (2 * k)).filter midPred) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hi hj
    by_contra hne_ij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := (hzMid_mem i hi.2).2
      have h2 := (hzMid_mem j hj.2).1
      have h3 : p (i + 1) ≤ p j := hp_strictMono.monotone (Nat.succ_le_of_lt hlt)
      linarith
    · exact hne_ij rfl
    · have h1 := (hzMid_mem j hj.2).2
      have h2 := (hzMid_mem i hi.2).1
      have h3 : p (j + 1) ≤ p i := hp_strictMono.monotone (Nat.succ_le_of_lt hgt)
      linarith
  let s_ext : Finset ℝ := ((Finset.range (2 * k)).filter fun i ↦ D (p i) = 0).image p
  let s_mid : Finset ℝ := ((Finset.Ico 1 (2 * k)).filter midPred).image zMid
  -- Construct up to 2 interior zeros `s_0 ⊆ Set.Ioo (p 0) (p 1)` accounting for the anomaly
  let b₀ : ℕ := if D (p 0) = 0 then 1 else 0
  let b₁ : ℕ := if D (p 1) = 0 then 1 else 0
  have hex_s0 : ∃ s₀ : Finset ℝ, ↑s₀ ⊆ Set.Ioo (p 0) (p 1) ∧
      2 ≤ b₀ + b₁ + ∑ x ∈ s₀, trigZeroMult D x := by
    by_cases h0 : D (p 0) = 0
    · by_cases h1 : D (p 1) = 0
      · refine ⟨∅, by simp, ?_⟩
        simp [b₀, b₁, h0, h1]
      · have ha_lt_p1 : a < p 1 := lt_of_le_of_ne ha_le_p1 (fun (h : a = p 1) ↦ h1 (h ▸ hDa))
        have hp0_lt_a : p 0 < a := lt_of_le_of_lt hp0_le_y (lt_trans ht₁.1 ht₁.2)
        have ha_mem : a ∈ Set.Ioo (p 0) (p 1) := ⟨hp0_lt_a, ha_lt_p1⟩
        refine ⟨{a}, ?_, ?_⟩
        · rw [Finset.coe_singleton]
          exact Set.singleton_subset_iff.mpr ha_mem
        · have hmult_a := one_le_trigZeroMult_of_eq_zero hDa
          simp only [b₀, b₁, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)), Finset.sum_singleton]
          omega
    · have hp0_pos : 0 < D (p 0) := lt_of_le_of_ne (hp_even_nonneg 0 Even.zero) (Ne.symm h0)
      have hp0_lt_t1 : p 0 < t₁ := lt_of_le_of_lt hp0_le_y ht₁.1
      by_cases h1 : D (p 1) = 0
      · have ht1_lt_p1 : t₁ < p 1 := lt_of_lt_of_le ht₁.2 ha_le_p1
        by_cases hDt1_eq : D t₁ = 0
        · have ht1_mem : t₁ ∈ Set.Ioo (p 0) (p 1) := ⟨hp0_lt_t1, ht1_lt_p1⟩
          refine ⟨{t₁}, ?_, ?_⟩
          · rw [Finset.coe_singleton]
            exact Set.singleton_subset_iff.mpr ht1_mem
          · have hmult_t1 := one_le_trigZeroMult_of_eq_zero hDt1_eq
            simp only [b₀, b₁, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)), Finset.sum_singleton]
            omega
        · have hDt1_neg : D t₁ < 0 := lt_of_le_of_ne hDt₁ hDt1_eq
          rcases intermediate_value_Ioo' (le_of_lt hp0_lt_t1) hD_cont.continuousOn
            ⟨hDt1_neg, hp0_pos⟩ with ⟨zL, hzL_mem, hzL_val⟩
          have hzL_in : zL ∈ Set.Ioo (p 0) (p 1) := ⟨hzL_mem.1, lt_trans hzL_mem.2 ht1_lt_p1⟩
          refine ⟨{zL}, ?_, ?_⟩
          · rw [Finset.coe_singleton]
            exact Set.singleton_subset_iff.mpr hzL_in
          · have hmult_zL := one_le_trigZeroMult_of_eq_zero hzL_val
            simp only [b₀, b₁, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)), Finset.sum_singleton]
            omega
      · have ha_lt_p1 : a < p 1 := lt_of_le_of_ne ha_le_p1 (fun (h : a = p 1) ↦ h1 (h ▸ hDa))
        by_cases hDt1_eq : D t₁ = 0
        · refine ⟨{t₁, a}, ?_, ?_⟩
          · intro x hx
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact ⟨hp0_lt_t1, lt_trans ht₁.2 ha_lt_p1⟩
            · exact ⟨lt_trans hp0_lt_t1 ht₁.2, ha_lt_p1⟩
          · rw [Finset.sum_pair (ne_of_lt ht₁.2)]
            have hmult_t1 := one_le_trigZeroMult_of_eq_zero hDt1_eq
            have hmult_a := one_le_trigZeroMult_of_eq_zero hDa
            simp only [b₀, b₁, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
            omega
        · have hDt1_neg : D t₁ < 0 := lt_of_le_of_ne hDt₁ hDt1_eq
          rcases intermediate_value_Ioo' (le_of_lt hp0_lt_t1) hD_cont.continuousOn
            ⟨hDt1_neg, hp0_pos⟩ with ⟨zL, hzL_mem, hzL_val⟩
          refine ⟨{zL, a}, ?_, ?_⟩
          · intro x hx
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact ⟨hzL_mem.1, lt_trans hzL_mem.2 (lt_trans ht₁.2 ha_lt_p1)⟩
            · exact ⟨lt_trans hp0_lt_t1 ht₁.2, ha_lt_p1⟩
          · rw [Finset.sum_pair (ne_of_lt (lt_trans hzL_mem.2 ht₁.2))]
            have hmult_zL := one_le_trigZeroMult_of_eq_zero hzL_val
            have hmult_a := one_le_trigZeroMult_of_eq_zero hDa
            simp only [b₀, b₁, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
            omega
  rcases hex_s0 with ⟨s₀, hs₀_sub, hs₀_sum⟩
  have hdisj_ext_mid : Disjoint s_ext s_mid := by
    rw [Finset.disjoint_left]
    intro x hx_ext hx_mid
    rcases Finset.mem_image.mp hx_ext with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hx_mid with ⟨j, hj, hzj⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have hz_mem := hzMid_mem j hj.2
    rw [hzj] at hz_mem
    rcases le_or_gt i j with hij | hij
    · exact not_lt_of_ge (hp_strictMono.monotone hij) hz_mem.1
    · exact not_lt_of_ge (hp_strictMono.monotone (Nat.succ_le_of_lt hij)) hz_mem.2
  have hdisj_ext_s0 : Disjoint s_ext s₀ := by
    rw [Finset.disjoint_left]
    intro x hx_ext hx_s0
    rcases Finset.mem_image.mp hx_ext with ⟨i, hi, rfl⟩
    have hx_Ioo := hs₀_sub hx_s0
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact lt_irrefl _ hx_Ioo.1
    · exact not_lt_of_ge (hp_strictMono.monotone hipos) hx_Ioo.2
  have hdisj_mid_s0 : Disjoint s_mid s₀ := by
    rw [Finset.disjoint_left]
    intro x hx_mid hx_s0
    rcases Finset.mem_image.mp hx_mid with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have hz_mem := hzMid_mem j hj.2
    have hx_Ioo := hs₀_sub hx_s0
    have hp1_le : p 1 ≤ p j := hp_strictMono.monotone hj.1.1
    linarith [hz_mem.1, hx_Ioo.2]
  let s : Finset ℝ := s_ext ∪ s_mid ∪ s₀
  have hs_sub : ↑s ⊆ Set.Ico (p 0) (p 0 + 2 * Real.pi) := by
    intro x hx
    simp only [s, Finset.coe_union, Set.mem_union] at hx
    rcases hx with (hx_ext | hx_mid) | hx_s0
    · rcases Finset.mem_image.mp hx_ext with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact hp_mem_Ico i hi.1
    · rcases Finset.mem_image.mp hx_mid with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      have hz_mem := hzMid_mem j hj.2
      refine ⟨le_of_lt (lt_of_le_of_lt (hp_strictMono.monotone (Nat.zero_le j)) hz_mem.1), ?_⟩
      rw [← hp_period]
      exact lt_of_lt_of_le hz_mem.2 (hp_strictMono.monotone hj.1.2)
    · have hx_Ioo := hs₀_sub hx_s0
      refine ⟨le_of_lt hx_Ioo.1, ?_⟩
      rw [← hp_period]
      exact lt_of_lt_of_le hx_Ioo.2 (hp_strictMono.monotone (by omega))
  have hsum_ext : ∑ x ∈ s_ext, trigZeroMult D x = 2 * s_ext.card := by
    have hall2 : ∀ x ∈ s_ext, trigZeroMult D x = 2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter] at hi
      exact hp_mult_two i hi.2
    rw [Finset.sum_congr rfl hall2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_mid : s_mid.card ≤ ∑ x ∈ s_mid, trigZeroMult D x := by
    have hge1 : ∀ x ∈ s_mid, 1 ≤ trigZeroMult D x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter] at hj
      exact one_le_trigZeroMult_of_eq_zero (hzMid_zero j hj.2)
    simpa using Finset.sum_le_sum hge1
  let P : ℕ → Prop := fun i ↦ D (p i) = 0
  have hcard_ext : s_ext.card = ((Finset.range (2 * k)).filter P).card :=
    Finset.card_image_of_injective _ hp_strictMono.injective
  have hcard_mid : s_mid.card = ((Finset.Ico 1 (2 * k)).filter midPred).card :=
    Finset.card_image_of_injOn hzMid_inj
  have hbad_le : ((Finset.Ico 1 (2 * k)).filter fun i ↦ ¬ midPred i).card ≤
      ((Finset.Ico 1 (2 * k)).filter P).card +
        ((Finset.Ico 1 (2 * k)).filter fun i ↦ P (i + 1)).card := by
    have heq_filter : ((Finset.Ico 1 (2 * k)).filter fun i ↦ ¬ midPred i) =
        ((Finset.Ico 1 (2 * k)).filter fun i ↦ P i ∨ P (i + 1)) := by
      ext i
      simp only [Finset.mem_filter, midPred, P, not_and_or, not_not]
    rw [heq_filter]
    exact filter_or_card_le _ P (fun i ↦ P (i + 1))
  have hfilter_P_ico : ((Finset.Ico 1 (2 * k)).filter P).card + b₀ =
      ((Finset.range (2 * k)).filter P).card := by
    have hrange_split : Finset.range (2 * k) = insert 0 (Finset.Ico 1 (2 * k)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange_split, Finset.filter_insert]
    by_cases hP0 : P 0
    · simp [b₀, P, hP0, Finset.card_insert_of_notMem, add_comm]
    · simp [b₀, P, hP0]
  have hfilter_Psucc_ico : ((Finset.Ico 1 (2 * k)).filter fun i ↦ P (i + 1)).card + b₁ =
      ((Finset.range (2 * k)).filter P).card := by
    have hbij : ((Finset.Ico 1 (2 * k)).filter fun i ↦ P (i + 1)).image (· + 1) =
        ((Finset.Ico 2 (2 * k + 1)).filter P) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨i, ⟨⟨hi1, hi2⟩, hPi⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, hPi⟩
      · rintro ⟨⟨hj1, hj2⟩, hPj⟩
        refine ⟨j - 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : j - 1 + 1 = j := by omega
        rwa [this]
    have hcard_shift : ((Finset.Ico 1 (2 * k)).filter fun i ↦ P (i + 1)).card =
        ((Finset.Ico 2 (2 * k + 1)).filter P).card := by
      rw [← hbij, Finset.card_image_of_injective _ (add_left_injective 1)]
    rw [hcard_shift]
    have hico_split : Finset.Ico 1 (2 * k + 1) = insert 1 (Finset.Ico 2 (2 * k + 1)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hico_end : Finset.Ico 1 (2 * k + 1) = insert (2 * k) (Finset.Ico 1 (2 * k)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h1 : ((Finset.Ico 1 (2 * k + 1)).filter P).card =
        ((Finset.Ico 2 (2 * k + 1)).filter P).card + b₁ := by
      rw [hico_split, Finset.filter_insert]
      by_cases hP1 : P 1
      · simp [b₁, P, hP1, Finset.card_insert_of_notMem, add_comm]
      · simp [b₁, P, hP1]
    have h2 : ((Finset.Ico 1 (2 * k + 1)).filter P).card =
        ((Finset.Ico 1 (2 * k)).filter P).card + b₀ := by
      rw [hico_end, Finset.filter_insert]
      have hP2k : P (2 * k) ↔ P 0 := by simp [P, hD_p_period]
      by_cases hP0 : P 0
      · have hP2k' : P (2 * k) := hP2k.mpr hP0
        simp [b₀, P, hP0, hP2k', Finset.card_insert_of_notMem, add_comm]
      · have hP2k' : ¬ P (2 * k) := fun h ↦ hP0 (hP2k.mp h)
        simp [b₀, P, hP0, hP2k']
    omega
  have hmid_complement : ((Finset.Ico 1 (2 * k)).filter midPred).card +
      ((Finset.Ico 1 (2 * k)).filter fun i ↦ ¬ midPred i).card = 2 * k - 1 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hsum_total : 2 * k < ∑ x ∈ s, trigZeroMult D x := by
    have hunion1 : ∑ x ∈ s, trigZeroMult D x =
        (∑ x ∈ s_ext, trigZeroMult D x) + (∑ x ∈ s_mid, trigZeroMult D x) +
          (∑ x ∈ s₀, trigZeroMult D x) := by
      dsimp [s]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ext_s0, hdisj_mid_s0⟩),
        Finset.sum_union hdisj_ext_mid]
    omega
  exact hD_ne (eq_zero_of_card_roots_with_mult_gt hD_mem (p 0) s hs_sub hsum_total)

private theorem reflect_mem_realTrigPolys {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ realTrigPolys k) :
    (fun t : ℝ ↦ f (-t)) ∈ realTrigPolys k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hcos_eq : (fun t : ℝ ↦ Real.cos ((j : ℝ) * (-t))) =
          (fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) := by
        ext t; simp [mul_neg, Real.cos_neg]
      rw [hcos_eq]
      exact cos_mul_mem_realTrigPolys (Nat.le_of_lt_succ j.isLt)
    · have hsin_eq : (fun t : ℝ ↦ Real.sin ((j : ℝ) * (-t))) =
          (-1 : ℝ) • (fun t : ℝ ↦ Real.sin ((j : ℝ) * t)) := by
        ext t; simp [mul_neg, Real.sin_neg]
      rw [hsin_eq]
      exact smul_mem_realTrigPolys _ (sin_mul_mem_realTrigPolys (Nat.le_of_lt_succ j.isLt))
  | zero => exact zero_mem_realTrigPolys k
  | add u v _ _ hu hv => exact add_mem_realTrigPolys hu hv
  | smul c u _ hu => exact smul_mem_realTrigPolys c hu

/-- **Lemma 3.3 (ii) (repaired strict right comparison)**: if $k \ge 1$, $M > 0$,
$T(t) = \frac{M}{2}(1 - \cos(k(t - t_0)))$, $S \in \mathcal{T}_k$ satisfies $S \ne T$,
$S(a) = T(a) > 0$, $0 \le S(t) \le M$ for all $t \in \mathbb{R}$, and $\sin(k(t - t_0)) < 0$ on
$(a, y)$ (so $T$ is strictly decreasing on $(a, y)$), then $T(t) < S(t)$ for all
$t \in (a, y)$. -/
theorem strict_gt_of_mem_realTrigPolys_right {k : ℕ} (hk : 1 ≤ k) {M t₀ a y : ℝ} (hM : 0 < M)
    (hay : a < y) {S : ℝ → ℝ}
    (hS : S ∈ realTrigPolys k)
    (hne : S ≠ fun t ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))))
    (hSa : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M)
    (hsin : ∀ t ∈ Set.Ioo a y, Real.sin ((k : ℝ) * (t - t₀)) < 0) :
    ∀ t ∈ Set.Ioo a y, (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) < S t := by
  let S_refl : ℝ → ℝ := fun t ↦ S (-t)
  have hS_refl_mem : S_refl ∈ realTrigPolys k := reflect_mem_realTrigPolys hS
  have hne_refl : S_refl ≠ fun t ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - (-t₀)))) := by
    intro heq
    apply hne
    ext t
    have h := congrFun heq (-t)
    dsimp [S_refl] at h
    simp only [neg_neg] at h
    rw [h]
    congr 2
    have harg : (k : ℝ) * (-t - -t₀) = -((k : ℝ) * (t - t₀)) := by ring
    rw [harg, Real.cos_neg]
  have hSa_refl : S_refl (-a) = (M / 2) * (1 - Real.cos ((k : ℝ) * (-a - (-t₀)))) := by
    dsimp [S_refl]
    rw [neg_neg, hSa]
    congr 2
    have harg : (k : ℝ) * (-a - -t₀) = -((k : ℝ) * (a - t₀)) := by ring
    rw [harg, Real.cos_neg]
  have hTa_pos_refl : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (-a - (-t₀)))) := by
    have harg : (k : ℝ) * (-a - -t₀) = -((k : ℝ) * (a - t₀)) := by ring
    rw [harg, Real.cos_neg]
    exact hTa_pos
  have hsin_refl : ∀ t ∈ Set.Ioo (-y) (-a), 0 < Real.sin ((k : ℝ) * (t - (-t₀))) := by
    intro t ht
    have hneg_mem : -t ∈ Set.Ioo a y := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have harg : (k : ℝ) * (t - -t₀) = -((k : ℝ) * (-t - t₀)) := by ring
    rw [harg, Real.sin_neg]
    linarith [hsin (-t) hneg_mem]
  have hleft := strict_gt_of_mem_realTrigPolys_left hk hM (neg_lt_neg hay) hS_refl_mem hne_refl
    hSa_refl hTa_pos_refl (fun t ↦ hS_bounds (-t)) hsin_refl
  intro t ht
  have h := hleft (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp [S_refl] at h
  rw [neg_neg] at h
  have harg : (k : ℝ) * (-t - -t₀) = -((k : ℝ) * (t - t₀)) := by ring
  rw [harg, Real.cos_neg] at h
  exact h

/-- **Unconditional non-strict left comparison**: for all $S \in \mathcal{T}_k$ (including $S = T$)
satisfying $S(a) = T(a) > 0$, $0 \le S(t) \le M$, and $\sin(k(t - t_0)) > 0$ on $(y, a)$, we have
$T(t) \le S(t)$ for all $t \in (y, a]$. -/
theorem le_of_mem_realTrigPolys_left {k : ℕ} (hk : 1 ≤ k) {M t₀ y a : ℝ} (hM : 0 < M)
    (hya : y < a) {S : ℝ → ℝ}
    (hS : S ∈ realTrigPolys k)
    (hSa : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M)
    (hsin : ∀ t ∈ Set.Ioo y a, 0 < Real.sin ((k : ℝ) * (t - t₀))) :
    ∀ t ∈ Set.Ioc y a, (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) ≤ S t := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hta
  · exact ge_of_eq hSa
  · by_cases hEq : S = fun s ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (s - t₀)))
    · rw [hEq]
    · exact le_of_lt (strict_gt_of_mem_realTrigPolys_left hk hM hya hS hEq hSa hTa_pos
        hS_bounds hsin t ⟨ht.1, hta⟩)

/-- **Unconditional non-strict right comparison**: for all $S \in \mathcal{T}_k$ (including
$S = T$) satisfying $S(a) = T(a) > 0$, $0 \le S(t) \le M$, and $\sin(k(t - t_0)) < 0$ on
$(a, y)$, we have $T(t) \le S(t)$ for all $t \in [a, y)$. -/
theorem le_of_mem_realTrigPolys_right {k : ℕ} (hk : 1 ≤ k) {M t₀ a y : ℝ} (hM : 0 < M)
    (hay : a < y) {S : ℝ → ℝ}
    (hS : S ∈ realTrigPolys k)
    (hSa : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))))
    (hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M)
    (hsin : ∀ t ∈ Set.Ioo a y, Real.sin ((k : ℝ) * (t - t₀)) < 0) :
    ∀ t ∈ Set.Ico a y, (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) ≤ S t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact ge_of_eq hSa
  · by_cases hEq : S = fun s ↦ (M / 2) * (1 - Real.cos ((k : ℝ) * (s - t₀)))
    · rw [hEq]
    · exact le_of_lt (strict_gt_of_mem_realTrigPolys_right hk hM hay hS hEq hSa hTa_pos
        hS_bounds hsin t ⟨hat, ht.2⟩)

/-! ### 4. Lower Bound on $[a - \pi/(2k), a + \pi/(2k)]$ (Lemma 3.4) -/

private theorem sin_sq_pi_div_eight_eq :
    Real.sin (Real.pi / 8) ^ 2 = (1 - Real.cos (Real.pi / 4)) / 2 := by
  rw [Real.sin_sq_eq_half_sub]; ring_nf

private theorem cos_three_pi_div_four :
    Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
  have harg : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_sub]

/-- **Lemma 3.4**: if $k \ge 1$, $M > 0$, $S \in \mathcal{T}_k$ satisfies $0 \le S(t) \le M$ for all
$t \in \mathbb{R}$, and $S(a) \ge (1 - \sin^2(\pi / 8)) M$, then
$S(t) \ge \sin^2(\pi / 8) M$ for all $t \in [a - \pi / (2k), a + \pi / (2k)]$. -/
theorem ge_sin_sq_pi_div_eight_of_mem_realTrigPolys {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 < M)
    {S : ℝ → ℝ} (hS : S ∈ realTrigPolys k) (hS_bounds : ∀ t : ℝ, 0 ≤ S t ∧ S t ≤ M)
    {a : ℝ} (ha : (1 - Real.sin (Real.pi / 8) ^ 2) * M ≤ S a) :
    ∀ t ∈ Set.Icc (a - Real.pi / (2 * k)) (a + Real.pi / (2 * k)),
      Real.sin (Real.pi / 8) ^ 2 * M ≤ S t := by
  let γ : ℝ := Real.sin (Real.pi / 8) ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγ_eq : γ = (1 - Real.cos (Real.pi / 4)) / 2 := sin_sq_pi_div_eight_eq
  have hcos_pi4_pos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_pi4_lt_one : Real.cos (Real.pi / 4) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt_half : γ < 1 / 2 := by linarith
  let s : ℝ := S a / M
  have hs_lo : 1 - γ ≤ s := (le_div_iff₀ hM).mpr ha
  have hs_hi : s ≤ 1 := (div_le_iff₀ hM).mpr (by linarith [(hS_bounds a).2])
  have hs_pos : 0 < s := by linarith
  let c : ℝ := 1 - 2 * s
  have hc_ge : -1 ≤ c := by dsimp [c]; linarith
  have hc_le_cos : c ≤ Real.cos (3 * Real.pi / 4) := by
    rw [cos_three_pi_div_four]; dsimp [c]; linarith
  have hc_le : c ≤ 1 := by dsimp [c]; linarith
  let θ : ℝ := Real.arccos c
  have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_ge hc_le
  have hθ_ge : 3 * Real.pi / 4 ≤ θ := by
    have h1 := Real.arccos_le_arccos hc_le_cos
    rw [Real.arccos_cos (by linarith) (by linarith)] at h1
    exact h1
  have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi c
  let δ : ℝ := Real.pi / (2 * (k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hθ_div_gt : δ < θ / (k : ℝ) := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) hk_pos]; nlinarith
  intro t ht
  rcases le_or_gt t a with hta | hat
  · let t₀ : ℝ := a - θ / (k : ℝ)
    have hk_sub_a : (k : ℝ) * (a - t₀) = θ := by
      dsimp [t₀]; field_simp [ne_of_gt hk_pos]; ring
    have hSa_eq : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))) := by
      rw [hk_sub_a, hcos_θ]; dsimp [c, s]; field_simp [ne_of_gt hM]; ring
    have hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))) := by
      rw [← hSa_eq]; exact mul_pos hs_pos hM |>.trans_eq (div_mul_cancel₀ _ (ne_of_gt hM))
    have ht₀_lt_a : t₀ < a := by dsimp [t₀]; linarith
    have hsin_left : ∀ u ∈ Set.Ioo t₀ a, 0 < Real.sin ((k : ℝ) * (u - t₀)) := by
      intro u hu
      have harg_pos : 0 < (k : ℝ) * (u - t₀) := mul_pos hk_pos (sub_pos.mpr hu.1)
      have harg_lt : (k : ℝ) * (u - t₀) < Real.pi := by
        have h1 := mul_lt_mul_of_pos_left (sub_lt_sub_right hu.2 t₀) hk_pos
        linarith
      exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
    have ht_mem_Ioc : t ∈ Set.Ioc t₀ a := ⟨by dsimp [t₀]; linarith [ht.1], hta⟩
    have hle_S := le_of_mem_realTrigPolys_left hk hM ht₀_lt_a hS hSa_eq hTa_pos hS_bounds
      hsin_left t ht_mem_Ioc
    have harg_lo : Real.pi / 4 ≤ (k : ℝ) * (t - t₀) := by
      have h2 := mul_le_mul_of_nonneg_left (show a - δ - t₀ ≤ t - t₀ by linarith [ht.1])
        (le_of_lt hk_pos)
      have h3 : (k : ℝ) * (a - δ - t₀) = θ - Real.pi / 2 := by
        dsimp [t₀, δ]; field_simp [ne_of_gt hk_pos]; ring
      linarith
    have harg_hi : (k : ℝ) * (t - t₀) ≤ Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hta t₀) (le_of_lt hk_pos)
      linarith
    have hcos_le : Real.cos ((k : ℝ) * (t - t₀)) ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) harg_hi harg_lo
    have hγ_le_T : γ * M ≤ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) := by
      rw [hγ_eq]; nlinarith
    exact le_trans hγ_le_T hle_S
  · let t₀ : ℝ := a + θ / (k : ℝ)
    have hk_sub_a : (k : ℝ) * (a - t₀) = -θ := by
      dsimp [t₀]; field_simp [ne_of_gt hk_pos]; ring
    have hSa_eq : S a = (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))) := by
      rw [hk_sub_a, Real.cos_neg, hcos_θ]; dsimp [c, s]; field_simp [ne_of_gt hM]; ring
    have hTa_pos : 0 < (M / 2) * (1 - Real.cos ((k : ℝ) * (a - t₀))) := by
      rw [← hSa_eq]; exact mul_pos hs_pos hM |>.trans_eq (div_mul_cancel₀ _ (ne_of_gt hM))
    have ha_lt_t₀ : a < t₀ := by dsimp [t₀]; linarith
    have hsin_right : ∀ u ∈ Set.Ioo a t₀, Real.sin ((k : ℝ) * (u - t₀)) < 0 := by
      intro u hu
      have harg_pos : 0 < (k : ℝ) * (t₀ - u) := mul_pos hk_pos (sub_pos.mpr hu.2)
      have harg_lt : (k : ℝ) * (t₀ - u) < Real.pi := by
        have h1 := mul_lt_mul_of_pos_left (sub_lt_sub_left hu.1 t₀) hk_pos
        have h2 : (k : ℝ) * (t₀ - a) = θ := by dsimp [t₀]; field_simp [ne_of_gt hk_pos]; ring
        linarith
      have hpos := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hneg : (k : ℝ) * (u - t₀) = -((k : ℝ) * (t₀ - u)) := by ring
      rw [hneg, Real.sin_neg]; linarith
    have ht_mem_Ico : t ∈ Set.Ico a t₀ := ⟨le_of_lt hat, by dsimp [t₀]; linarith [ht.2]⟩
    have hle_S := le_of_mem_realTrigPolys_right hk hM ha_lt_t₀ hS hSa_eq hTa_pos hS_bounds
      hsin_right t ht_mem_Ico
    have harg_pos : Real.pi / 4 ≤ (k : ℝ) * (t₀ - t) := by
      have h2 := mul_le_mul_of_nonneg_left (show t₀ - (a + δ) ≤ t₀ - t by linarith [ht.2])
        (le_of_lt hk_pos)
      have h3 : (k : ℝ) * (t₀ - (a + δ)) = θ - Real.pi / 2 := by
        dsimp [t₀, δ]; field_simp [ne_of_gt hk_pos]; ring
      linarith
    have harg_hi : (k : ℝ) * (t₀ - t) ≤ Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left (le_of_lt hat) t₀) (le_of_lt hk_pos)
      have h2 : (k : ℝ) * (t₀ - a) = θ := by dsimp [t₀]; field_simp [ne_of_gt hk_pos]; ring
      linarith
    have hcos_eq : Real.cos ((k : ℝ) * (t - t₀)) = Real.cos ((k : ℝ) * (t₀ - t)) := by
      have hneg : (k : ℝ) * (t - t₀) = -((k : ℝ) * (t₀ - t)) := by ring
      rw [hneg, Real.cos_neg]
    have hcos_le : Real.cos ((k : ℝ) * (t - t₀)) ≤ Real.cos (Real.pi / 4) := by
      rw [hcos_eq]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) harg_hi harg_pos
    have hγ_le_T : γ * M ≤ (M / 2) * (1 - Real.cos ((k : ℝ) * (t - t₀))) := by
      rw [hγ_eq]; nlinarith
    exact le_trans hγ_le_T hle_S

/-! ### 5. Squared-Modulus Trigonometric Polynomial Bridge -/

private theorem exp_I_mul_nat_mul_star_exp_I_mul_nat (m n : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * t) ^ m * star (Complex.exp (Complex.I * t) ^ n) =
      Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I) := by
  rw [star_pow, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem re_mul_exp_sub_mem_realTrigPolys {k m n : ℕ} (hm : m ≤ k) (hn : n ≤ k) (c : ℂ) :
    (fun t : ℝ ↦ (c * Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)).re) ∈
      realTrigPolys k := by
  let j : ℕ := Int.natAbs ((m : ℤ) - (n : ℤ))
  have hj : j ≤ k := by omega
  have hexp_re : ∀ t : ℝ,
      (c * Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)).re =
        c.re * Real.cos (((m : ℝ) - (n : ℝ)) * t) -
          c.im * Real.sin (((m : ℝ) - (n : ℝ)) * t) := by
    intro t
    have harg : ((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I =
        Complex.ofReal (((m : ℝ) - (n : ℝ)) * t) * Complex.I := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rcases le_or_gt n m with hnm | hmn
  · have hcast : ((m : ℝ) - (n : ℝ)) = (j : ℝ) := by
      have hj_int : ((m : ℤ) - (n : ℤ)) = (j : ℤ) := Int.natAbs_of_nonneg (by omega) |>.symm
      exact_mod_cast hj_int
    have hfun : (fun t : ℝ ↦ (c * Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)).re) =
        c.re • (fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) +
          (-c.im) • (fun t : ℝ ↦ Real.sin ((j : ℝ) * t)) := by
      ext t; rw [hexp_re t, hcast]; simp [sub_eq_add_neg]
    rw [hfun]
    exact add_mem_realTrigPolys (smul_mem_realTrigPolys _ (cos_mul_mem_realTrigPolys hj))
      (smul_mem_realTrigPolys _ (sin_mul_mem_realTrigPolys hj))
  · have hcast : ((m : ℝ) - (n : ℝ)) = -(j : ℝ) := by
      have hj_int : ((n : ℤ) - (m : ℤ)) = (j : ℤ) := by
        have h1 : (j : ℤ) = Int.natAbs (-((m : ℤ) - (n : ℤ))) := by
          dsimp [j]; rw [Int.natAbs_neg]
        have h2 : Int.natAbs (-((m : ℤ) - (n : ℤ))) = -((m : ℤ) - (n : ℤ)) :=
          Int.natAbs_of_nonneg (by omega)
        omega
      have hreal : (n : ℝ) - (m : ℝ) = (j : ℝ) := by exact_mod_cast hj_int
      linarith
    have hfun : (fun t : ℝ ↦ (c * Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)).re) =
        c.re • (fun t : ℝ ↦ Real.cos ((j : ℝ) * t)) +
          c.im • (fun t : ℝ ↦ Real.sin ((j : ℝ) * t)) := by
      ext t; rw [hexp_re t, hcast]; simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
    rw [hfun]
    exact add_mem_realTrigPolys (smul_mem_realTrigPolys _ (cos_mul_mem_realTrigPolys hj))
      (smul_mem_realTrigPolys _ (sin_mul_mem_realTrigPolys hj))

/-- **Polynomial squared-modulus bridge**: for every complex polynomial $P \in \mathbb{C}[X]$ of
degree at most $k$, the real-valued function $t \mapsto \|P(e^{it})\|^2$ is a real trigonometric
polynomial in $\mathcal{T}_k$. -/
theorem norm_sq_eval_exp_mem_realTrigPolys (p : ℂ[X]) (k : ℕ) (hp : p.natDegree ≤ k) :
    (fun t : ℝ ↦ ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2) ∈ realTrigPolys k := by
  have hp_sum : p = ∑ m ∈ Finset.range (k + 1), C (p.coeff m) * X ^ m :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  have hfun : (fun t : ℝ ↦ ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2) =
      ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1),
        (fun t : ℝ ↦
          ((p.coeff m * star (p.coeff n)) *
            Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)).re) := by
    ext t
    have hnorm : ‖p.eval (Complex.exp (Complex.I * t))‖ ^ 2 =
        (p.eval (Complex.exp (Complex.I * t)) *
          star (p.eval (Complex.exp (Complex.I * t)))).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hnorm]
    conv_lhs => rw [hp_sum]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Finset.sum_apply]
    rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, star_mul]
    rw [mul_assoc, ← mul_assoc (Complex.exp (Complex.I * t) ^ m),
      exp_I_mul_nat_mul_star_exp_I_mul_nat, ← mul_assoc]
    congr 1; ring
  rw [hfun]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun n hn ↦ ?_
  exact re_mul_exp_sub_mem_realTrigPolys
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) _

end Papers.arxiv_1406_2233
