module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Inequalities for Lorentz
   Polynomials", arXiv:1406.2843 (v1), https://arxiv.org/abs/1406.2843. Original paper copyright
   (c) 2014 Tamás Erdélyi, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_1406_2843.LorentzCone
public import Papers.arxiv_1406_2843.Norms

import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Sharp Markov-Type Inequalities for Lorentz and Zero-Restricted Polynomials

This module formalizes the sharp uniform Markov-type inequalities and equality characterizations of
Tamás Erdélyi, *Inequalities for Lorentz Polynomials* (`arXiv:1406.2843v1`, Section 2,
Theorems 2.3–2.5), for real polynomials whose derivatives belong to the Lorentz cone
$\mathcal{B}_{d - 1}(-1, 1)$, real polynomials whose derivatives have no zeros in the open complex
unit disk, and real polynomials monotone on $[-1, 1]$ with all complex zeros real and outside
$(-1, 1)$ (confirming a 1940 claim of Erdős).

## Main declarations

* `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_of_derivative_mem_lorentzCone`: sharp
  Markov-type inequality $\|f'\|_\infty \le d \|f\|_\infty$ for $f \in \mathcal{P}_d$ with
  $f' \in \mathcal{B}_{d - 1}(-1, 1)$.
* `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_iff_of_one_le`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_iff_of_derivative_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».pow_X_add_one_sub_two_markov_eq_and_not_pow_X_pm_one`: sharp equality
  characterizations and witness for polynomials with $f' \in \mathcal{B}_{d - 1}(-1, 1)$.
* `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_mul`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_mul`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_mul_iff`,
  `Papers.«arxiv-1406.2843».one_sub_X_cube_sub_four_markov_eq_and_not_pow_X_pm_one_sub`: sharp
  Markov-type inequality $\|f'\|_\infty \le n \|f\|_\infty$, equality characterization, and
  odd-degree witness for $f \in \mathcal{P}_n$ whose derivative is zero-free on the open unit disk.
* `Papers.«arxiv-1406.2843».im_eq_zero_and_re_notMem_Ioo_of_aeval_derivative_eq_zero`,
  `Papers.«arxiv-1406.2843».aeval_derivative_ne_zero_of_norm_lt_one_of_monotoneOn`,
  `Papers.«arxiv-1406.2843».eval_one_mul_eval_neg_one_nonneg`: derivative zero-exclusion on
  $(-1, 1)$ and nonnegative endpoint product $f(1) f(-1) \ge 0$ for monotone real-rooted exterior
  polynomials.
* `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_half_mul`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_half_mul`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff`,
  `Papers.«arxiv-1406.2843».quadratic_monotone_exterior_markov_eq_and_not_pow_X_pm_one`,
  `Papers.«arxiv-1406.2843».cubic_monotone_exterior_strict_witness`: sharp Erdős–Erdélyi Markov
  inequality $\|f'\|_\infty \le \frac{n}{2} \|f\|_\infty$, complete equality characterizations for
  $n \ne 2$ and all $n \in \mathbb{N}$, quadratic extra-extremal witness, and nondegenerate cubic
  witness.

## Source correspondence

* Theorem 2.3 (`main.tex` lines 224–228, proof lines 339–343):
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_of_derivative_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_iff_of_one_le`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_iff_of_derivative_mem_lorentzCone`,
  `Papers.«arxiv-1406.2843».pow_X_add_one_sub_two_markov_eq_and_not_pow_X_pm_one`.
* Theorem 2.4 (`main.tex` lines 49–53, 232–237, proof lines 345–349):
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_mul`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_mul`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_mul_iff`,
  `Papers.«arxiv-1406.2843».one_sub_X_cube_sub_four_markov_eq_and_not_pow_X_pm_one_sub`.
* Theorem 2.5 (`main.tex` lines 244–249, proof lines 351–361):
  `Papers.«arxiv-1406.2843».im_eq_zero_and_re_notMem_Ioo_of_aeval_derivative_eq_zero`,
  `Papers.«arxiv-1406.2843».aeval_derivative_ne_zero_of_norm_lt_one_of_monotoneOn`,
  `Papers.«arxiv-1406.2843».eval_one_mul_eval_neg_one_nonneg`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_le_half_mul`,
  `Papers.«arxiv-1406.2843».sSup_abs_eval_derivative_le_half_mul`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two`,
  `Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff`,
  `Papers.«arxiv-1406.2843».quadratic_monotone_exterior_markov_eq_and_not_pow_X_pm_one`,
  `Papers.«arxiv-1406.2843».cubic_monotone_exterior_strict_witness`.

## Formalization notes

* Three statement discrepancies appear in the equality characterizations of Theorems 2.3–2.5 in
  `arXiv:1406.2843v1` (while all three inequalities hold as stated):
  1. In Theorem 2.3 (`main.tex` line 227), equality is stated for $f(x) := c(x \pm 1)^n$ with
     $c \ge 0$ (writing $n$ for $d$ and omitting the constant shift balancing $f(-1)$ and $f(1)$).
     For $d \ge 1$, equality holds if and only if $f(x) = c((x + 1)^d - 2^{d - 1})$ or
     $f(x) = c(2^{d - 1} - (1 - x)^d)$ with $c \ge 0$
     (`Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_iff_of_one_le`,
     `Papers.«arxiv-1406.2843».pow_X_add_one_sub_two_markov_eq_and_not_pow_X_pm_one`).
  2. In Theorem 2.4 (`main.tex` lines 53 and 236), the second equality family is written as
     $c((x - 1)^n - 2^{n - 1})$ with $c \ne 0$; for odd $n \ge 3$, $(x - 1)^n - 2^{n - 1}$ has
     uniform norm $2^n + 2^{n - 1} = 3 \cdot 2^{n - 1}$ on $[-1, 1]$, whereas the reflected family
     $c((1 - x)^n - 2^{n - 1})$ has uniform norm $2^{n - 1}$ and achieves equality for every
     $n \ge 1$ (`Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_mul_iff`,
     `Papers.«arxiv-1406.2843».one_sub_X_cube_sub_four_markov_eq_and_not_pow_X_pm_one_sub`).
  3. In Theorem 2.5 (`main.tex` line 248), the equality family $f(x) := c(x \pm 1)^n$ ($c \ne 0$)
     is exact for every $n \ne 2$
     (`Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two`), whereas at
     $n = 2$ the shifted quadratics $c(x + 3)(x - 1) = c((x + 1)^2 - 4)$ and
     $c(x + 1)(x - 3) = -c(4 - (1 - x)^2)$ also have all zeros in $\mathbb{R} \setminus (-1, 1)$,
     are monotone on $[-1, 1]$, and satisfy $\|f'\|_\infty = \|f\|_\infty$
     (`Papers.«arxiv-1406.2843».iccLpNorm_top_derivative_eq_half_mul_iff`,
     `Papers.«arxiv-1406.2843».quadratic_monotone_exterior_markov_eq_and_not_pow_X_pm_one`).
* Two minor typographical slips appear in the proofs of Theorems 2.4 and 2.5 (`main.tex` lines 347
  and 356), writing $f' \in \mathcal{B}_n(-1, 1)$ in place of $f' \in \mathcal{B}_{n - 1}(-1, 1)$.
-/

public section

open Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_1406_2843

/-! ### Section 1: Markov inequality for polynomials with derivative in the Lorentz cone -/

private lemma integral_eval_derivative (f : ℝ[X]) (a b : ℝ) :
    ∫ x in a..b, f.derivative.eval x = f.eval b - f.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ f.hasDerivAt x)
    (f.derivative.continuous.intervalIntegrable a b)

private lemma iccLpNorm_top_derivative_le_half_mul_sub {d : ℕ} (hd : 1 ≤ d) {f : ℝ[X]}
    (hf_deriv : f.derivative ∈ lorentzCone (d - 1) (-1) 1) :
    iccLpNorm ⊤ f.derivative ≤ ((d : ℝ) / 2) * (f.eval 1 - f.eval (-1)) := by
  have hbound := rpow_sSup_abs_eval_le_integral_of_mem_lorentzCone zero_lt_one hf_deriv
  rw [← iccLpNorm_top_eq_sSup, Real.rpow_one] at hbound
  have hcast : (1 * ((d - 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 := by
    rw [Nat.cast_sub hd]
    ring
  have hint : (∫ x in (-1 : ℝ)..1, (f.derivative.eval x) ^ (1 : ℝ)) = f.eval 1 - f.eval (-1) := by
    simp only [Real.rpow_one]
    exact integral_eval_derivative f (-1) 1
  rwa [hcast, hint] at hbound

private lemma derivative_pow_X_add_one (d : ℕ) :
    ((X + 1 : ℝ[X]) ^ d).derivative = C (d : ℝ) * (X + 1) ^ (d - 1) := by
  rw [derivative_pow]
  simp

private lemma derivative_pow_one_sub_X (d : ℕ) :
    ((1 - X : ℝ[X]) ^ d).derivative = -C (d : ℝ) * (1 - X) ^ (d - 1) := by
  rw [derivative_pow, derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg_one, neg_mul]

private lemma derivative_pow_X_sub_one (d : ℕ) :
    ((X - 1 : ℝ[X]) ^ d).derivative = C (d : ℝ) * (X - 1) ^ (d - 1) := by
  rw [derivative_pow]
  simp

private lemma exists_eq_add_C_of_derivative_eq {f g : ℝ[X]} (h : f.derivative = g.derivative) :
    ∃ k : ℝ, f = g + C k :=
  ⟨(f - g).coeff 0, by
    have hsub : f - g = C ((f - g).coeff 0) :=
      eq_C_of_derivative_eq_zero (by rw [derivative_sub, h, sub_self])
    linear_combination hsub⟩

private lemma eq_of_derivative_eq_of_eval_eq {f g : ℝ[X]} (hd : f.derivative = g.derivative)
    {x : ℝ} (hx : f.eval x = g.eval x) : f = g := by
  obtain ⟨k, hk⟩ := exists_eq_add_C_of_derivative_eq hd
  have hk0 : k = 0 := by
    have := congrArg (eval x) hk
    simp only [eval_add, eval_C] at this
    linarith
  rw [hk, hk0, map_zero, add_zero]

/-- For every degree bound $d \in \mathbb{N}$ and real polynomial $f \in \mathbb{R}[X]$ of degree at
most $d$ whose derivative belongs to the Lorentz cone $\mathcal{B}_{d - 1}(-1, 1)$, the uniform
Markov-type inequality $\|f'\|_\infty \le d \|f\|_\infty$ holds on $[-1, 1]$. -/
theorem iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone {d : ℕ} {f : ℝ[X]}
    (hf_deg : f.natDegree ≤ d) (hf_deriv : f.derivative ∈ lorentzCone (d - 1) (-1) 1) :
    iccLpNorm ⊤ f.derivative ≤ (d : ℝ) * iccLpNorm ⊤ f := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : f.derivative = 0 := derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hf_deg)
    rw [h0, iccLpNorm_zero]
    simp
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hstep := iccLpNorm_top_derivative_le_half_mul_sub hd hf_deriv
    have h1 : |f.eval 1| ≤ iccLpNorm ⊤ f :=
      abs_eval_le_iccLpNorm_top (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    have h2 : |f.eval (-1)| ≤ iccLpNorm ⊤ f :=
      abs_eval_le_iccLpNorm_top (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    have hsub : f.eval 1 - f.eval (-1) ≤ 2 * iccLpNorm ⊤ f := by
      linarith [le_abs_self (f.eval 1), neg_le_abs (f.eval (-1))]
    calc
      iccLpNorm ⊤ f.derivative ≤ ((d : ℝ) / 2) * (f.eval 1 - f.eval (-1)) := hstep
      _ ≤ ((d : ℝ) / 2) * (2 * iccLpNorm ⊤ f) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (d : ℝ) * iccLpNorm ⊤ f := by ring

/-- Supremum formulation on $[-1, 1]$ of the sharp Markov-type inequality
$\sup_{x \in [-1, 1]} |f'(x)| \le d \sup_{x \in [-1, 1]} |f(x)|$ for $f \in \mathbb{R}[X]$ of
degree at most $d$ with $f' \in \mathcal{B}_{d - 1}(-1, 1)$. -/
theorem sSup_abs_eval_derivative_le_of_derivative_mem_lorentzCone {d : ℕ} {f : ℝ[X]}
    (hf_deg : f.natDegree ≤ d) (hf_deriv : f.derivative ∈ lorentzCone (d - 1) (-1) 1) :
    sSup ((fun x : ℝ ↦ |f.derivative.eval x|) '' Set.Icc (-1) 1) ≤
      (d : ℝ) * sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) := by
  simpa only [← iccLpNorm_top_eq_sSup] using
    iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone hf_deg hf_deriv

/-- For $d \ge 1$ and any real polynomial $f$ with $f' \in \mathcal{B}_{d - 1}(-1, 1)$, equality
$\|f'\|_\infty = d \|f\|_\infty$ holds on $[-1, 1]$ if and only if
$f = c ((X + 1)^d - 2^{d - 1})$ or $f = c (2^{d - 1} - (1 - X)^d)$ for some $c \ge 0$. -/
theorem iccLpNorm_top_derivative_eq_iff_of_one_le {d : ℕ} (hd : 1 ≤ d) {f : ℝ[X]}
    (hf_deriv : f.derivative ∈ lorentzCone (d - 1) (-1) 1) :
    iccLpNorm ⊤ f.derivative = (d : ℝ) * iccLpNorm ⊤ f ↔
      ∃ c ≥ 0, f = C c * ((X + 1) ^ d - C ((2 : ℝ) ^ (d - 1))) ∨
        f = C c * (C ((2 : ℝ) ^ (d - 1)) - (1 - X) ^ d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd
  have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    ring
  constructor
  · intro heq
    have hstep := iccLpNorm_top_derivative_le_half_mul_sub hd hf_deriv
    have h1 := abs_eval_le_iccLpNorm_top (f := f) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
    have h2 := abs_eval_le_iccLpNorm_top (f := f) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    have hle1 : f.eval 1 ≤ iccLpNorm ⊤ f := (le_abs_self _).trans h1
    have hle2 : -f.eval (-1) ≤ iccLpNorm ⊤ f := (neg_le_abs _).trans h2
    have hsub_le : f.eval 1 - f.eval (-1) ≤ 2 * iccLpNorm ⊤ f := by linarith
    have hmul_le : ((d : ℝ) / 2) * (f.eval 1 - f.eval (-1)) ≤ (d : ℝ) * iccLpNorm ⊤ f := by
      have := mul_le_mul_of_nonneg_left hsub_le (by positivity : 0 ≤ (d : ℝ) / 2)
      linarith
    have hint_eq : iccLpNorm ⊤ f.derivative = ((d : ℝ) / 2) * (f.eval 1 - f.eval (-1)) :=
      le_antisymm hstep (hmul_le.trans_eq heq.symm)
    have hsub_eq : f.eval 1 - f.eval (-1) = 2 * iccLpNorm ⊤ f := by
      have : ((d : ℝ) / 2) * (f.eval 1 - f.eval (-1)) = ((d : ℝ) / 2) * (2 * iccLpNorm ⊤ f) := by
        linarith
      exact mul_left_cancel₀ (by positivity) this
    have hsum_zero : f.eval 1 + f.eval (-1) = 0 := by linarith
    have hsSup_eq : (sSup ((fun x : ℝ ↦ |f.derivative.eval x|) '' Set.Icc (-1) 1)) ^ (1 : ℝ) =
        (1 * ((d - 1 : ℕ) : ℝ) + 1) / 2 *
          ∫ x in (-1 : ℝ)..1, (f.derivative.eval x) ^ (1 : ℝ) := by
      rw [← iccLpNorm_top_eq_sSup, Real.rpow_one, Nat.cast_sub hd]
      simp only [Real.rpow_one, integral_eval_derivative]
      linarith
    obtain ⟨a, ha, hderiv_eq⟩ :=
      (rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone zero_lt_one hf_deriv).mp hsSup_eq
    refine ⟨a / (d : ℝ), div_nonneg ha hd_pos.le, ?_⟩
    have had : a / (d : ℝ) * (d : ℝ) = a := div_mul_cancel₀ a hd_pos.ne'
    rcases hderiv_eq with hderiv_eq | hderiv_eq
    · left
      set g : ℝ[X] := C (a / (d : ℝ)) * ((X + 1) ^ d - C ((2 : ℝ) ^ (d - 1)))
      have hg_deriv : f.derivative = g.derivative := by
        rw [hderiv_eq]
        simp only [g, derivative_C_mul, derivative_sub, derivative_C, sub_zero,
          derivative_pow_X_add_one, ← mul_assoc, ← map_mul, had]
      obtain ⟨k, hfg⟩ := exists_eq_add_C_of_derivative_eq hg_deriv
      have hg_sum : g.eval 1 + g.eval (-1) = 0 := by
        simp only [g, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one]
        norm_num [zero_pow hd_ne]
        rw [hpow2]
        ring
      have hk0 : k = 0 := by
        have := congrArg (fun p : ℝ[X] ↦ p.eval 1 + p.eval (-1)) hfg
        simp only [eval_add, eval_C] at this
        linarith
      rw [hfg, hk0, map_zero, add_zero]
    · right
      set g : ℝ[X] := C (a / (d : ℝ)) * (C ((2 : ℝ) ^ (d - 1)) - (1 - X) ^ d)
      have hg_deriv : f.derivative = g.derivative := by
        rw [hderiv_eq]
        simp only [g, derivative_C_mul, derivative_sub, derivative_C, zero_sub,
          derivative_pow_one_sub_X, neg_mul, neg_neg, ← mul_assoc, ← map_mul, had]
      obtain ⟨k, hfg⟩ := exists_eq_add_C_of_derivative_eq hg_deriv
      have hg_sum : g.eval 1 + g.eval (-1) = 0 := by
        simp only [g, eval_mul, eval_C, eval_sub, eval_pow, eval_one, eval_X]
        norm_num [zero_pow hd_ne]
        rw [hpow2]
        ring
      have hk0 : k = 0 := by
        have := congrArg (fun p : ℝ[X] ↦ p.eval 1 + p.eval (-1)) hfg
        simp only [eval_add, eval_C] at this
        linarith
      rw [hfg, hk0, map_zero, add_zero]
  · rintro ⟨c, hc, rfl | rfl⟩
    · have hderiv : (C c * ((X + 1 : ℝ[X]) ^ d - C ((2 : ℝ) ^ (d - 1)))).derivative =
          C (c * (d : ℝ)) * (X + 1) ^ (d - 1) := by
        simp only [derivative_C_mul, derivative_sub, derivative_C, sub_zero,
          derivative_pow_X_add_one, ← mul_assoc, ← map_mul]
      rw [hderiv, iccLpNorm_C_mul, iccLpNorm_top_pow_X_add_one, iccLpNorm_C_mul,
        iccLpNorm_top_pow_X_add_one_sub_two_pow hd, abs_of_nonneg (mul_nonneg hc hd_pos.le),
        abs_of_nonneg hc]
      ring
    · have hderiv : (C c * (C ((2 : ℝ) ^ (d - 1)) - (1 - X : ℝ[X]) ^ d)).derivative =
          C (c * (d : ℝ)) * (1 - X) ^ (d - 1) := by
        simp only [derivative_C_mul, derivative_sub, derivative_C, zero_sub,
          derivative_pow_one_sub_X, neg_mul, neg_neg, ← mul_assoc, ← map_mul]
      rw [hderiv, iccLpNorm_C_mul, iccLpNorm_top_pow_one_sub_X, iccLpNorm_C_mul,
        iccLpNorm_top_two_pow_sub_pow_one_sub_X hd, abs_of_nonneg (mul_nonneg hc hd_pos.le),
        abs_of_nonneg hc]
      ring

/-- Across all degrees $d \in \mathbb{N}$, for $f \in \mathbb{R}[X]$ with $\deg f \le d$ and
$f' \in \mathcal{B}_{d - 1}(-1, 1)$, equality $\|f'\|_\infty = d \|f\|_\infty$ holds on $[-1, 1]$
if and only if either $d = 0$ or $f = c ((X + 1)^d - 2^{d - 1})$ or
$f = c (2^{d - 1} - (1 - X)^d)$ for some $c \ge 0$. -/
theorem iccLpNorm_top_derivative_eq_iff_of_derivative_mem_lorentzCone {d : ℕ} {f : ℝ[X]}
    (hf_deg : f.natDegree ≤ d) (hf_deriv : f.derivative ∈ lorentzCone (d - 1) (-1) 1) :
    iccLpNorm ⊤ f.derivative = (d : ℝ) * iccLpNorm ⊤ f ↔
      d = 0 ∨ ∃ c ≥ 0, f = C c * ((X + 1) ^ d - C ((2 : ℝ) ^ (d - 1))) ∨
        f = C c * (C ((2 : ℝ) ^ (d - 1)) - (1 - X) ^ d) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have h0 : f.derivative = 0 := derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hf_deg)
    rw [h0, iccLpNorm_zero]
    simp
  · simp only [hd0, false_or]
    exact iccLpNorm_top_derivative_eq_iff_of_one_le (Nat.one_le_iff_ne_zero.mpr hd0) hf_deriv

/-- At degree $d = 2$, the shifted quadratic $(X + 1)^2 - 2$ has derivative in
$\mathcal{B}_1(-1, 1)$ and achieves Markov equality $\|f'\|_\infty = 2 \|f\|_\infty$ on $[-1, 1]$,
yet is not of the unshifted form $c (X \pm 1)^2$, whereas $(X + 1)^2$ satisfies the strict
inequality $\|((X + 1)^2)'\|_\infty < 2 \|(X + 1)^2\|_\infty$. -/
theorem pow_X_add_one_sub_two_markov_eq_and_not_pow_X_pm_one :
    ((X + 1 : ℝ[X]) ^ 2 - 2).natDegree ≤ 2 ∧
      ((X + 1 : ℝ[X]) ^ 2 - 2).derivative ∈ lorentzCone 1 (-1) 1 ∧
      iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ 2 - 2).derivative =
        2 * iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ 2 - 2) ∧
      (¬ ∃ c ≥ 0, ((X + 1 : ℝ[X]) ^ 2 - 2 : ℝ[X]) = C c * (X + 1) ^ 2 ∨
        ((X + 1 : ℝ[X]) ^ 2 - 2 : ℝ[X]) = C c * (X - 1) ^ 2) ∧
      iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ 2).derivative < 2 * iccLpNorm ⊤ ((X + 1 : ℝ[X]) ^ 2) := by
  have hdeg : ((X + 1 : ℝ[X]) ^ 2 - 2).natDegree ≤ 2 := by compute_degree!
  have hderiv_form : ((X + 1 : ℝ[X]) ^ 2 - 2).derivative = C 2 * (X - C (-1)) ^ 1 := by
    rw [derivative_sub, derivative_pow_X_add_one,
      show (2 : ℝ[X]) = C 2 from rfl, derivative_C, sub_zero]
    simp [sub_neg_eq_add]
  have hcone : ((X + 1 : ℝ[X]) ^ 2 - 2).derivative ∈ lorentzCone 1 (-1) 1 := by
    rw [hderiv_form]
    exact C_mul_pow_X_sub_C_mem_lorentzCone (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨hdeg, hcone, ?_, ?_, ?_⟩
  · have hform : ((X + 1 : ℝ[X]) ^ 2 - 2) = C 1 * ((X + 1) ^ 2 - C ((2 : ℝ) ^ (2 - 1))) := by
      norm_num
      simp only [map_ofNat]
    have heq := (iccLpNorm_top_derivative_eq_iff_of_one_le (d := 2) (by norm_num) hcone).mpr
      ⟨1, zero_le_one, Or.inl hform⟩
    simpa using heq
  · rintro ⟨c, -, h | h⟩
    · have := congrArg (eval (-1)) h
      norm_num at this
    · have := congrArg (eval 1) h
      norm_num at this
  · rw [derivative_pow_X_add_one, iccLpNorm_C_mul, iccLpNorm_top_pow_X_add_one,
      iccLpNorm_top_pow_X_add_one]
    norm_num

/-! ### Section 2: Markov inequality for polynomials with unit-disk zero-free derivative -/

/-- For every real polynomial $f \in \mathbb{R}[X]$ of degree at most $n$ whose derivative has no
complex zeros in the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$, the sharp Markov-type
inequality $\|f'\|_\infty \le n \|f\|_\infty$ holds on $[-1, 1]$. -/
theorem iccLpNorm_top_derivative_le_mul {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f.derivative ≠ 0) :
    iccLpNorm ⊤ f.derivative ≤ (n : ℝ) * iccLpNorm ⊤ f := by
  have hderiv_deg : f.derivative.natDegree ≤ n - 1 :=
    (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf_deg 1)
  rcases mem_lorentzCone_or_neg_mem hderiv_deg hf_roots with hcone | hcone
  · exact iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone hf_deg hcone
  · rw [← derivative_neg] at hcone
    have hneg := iccLpNorm_top_derivative_le_of_derivative_mem_lorentzCone
      ((natDegree_neg f).trans_le hf_deg) hcone
    rwa [derivative_neg, iccLpNorm_neg, iccLpNorm_neg] at hneg

/-- Supremum formulation on $[-1, 1]$ of the sharp Markov-type inequality
$\sup_{x \in [-1, 1]} |f'(x)| \le n \sup_{x \in [-1, 1]} |f(x)|$ for $f \in \mathbb{R}[X]$ of
degree at most $n$ whose derivative has no zeros in the open complex unit disk. -/
theorem sSup_abs_eval_derivative_le_mul {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f.derivative ≠ 0) :
    sSup ((fun x : ℝ ↦ |f.derivative.eval x|) '' Set.Icc (-1) 1) ≤
      (n : ℝ) * sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) := by
  simpa only [← iccLpNorm_top_eq_sSup] using iccLpNorm_top_derivative_le_mul hf_deg hf_roots

/-- For a real polynomial $f \in \mathbb{R}[X]$ of degree at most $n$ whose derivative has no
complex zeros in the open unit disk, equality $\|f'\|_\infty = n \|f\|_\infty$ holds on $[-1, 1]$
if and only if $f = c ((X + 1)^n - 2^{n - 1})$ or $f = c ((1 - X)^n - 2^{n - 1})$ for some nonzero
constant $c \in \mathbb{R}$. -/
theorem iccLpNorm_top_derivative_eq_mul_iff {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_roots : ∀ z : ℂ, ‖z‖ < 1 → aeval z f.derivative ≠ 0) :
    iccLpNorm ⊤ f.derivative = (n : ℝ) * iccLpNorm ⊤ f ↔
      ∃ c : ℝ, c ≠ 0 ∧ (f = C c * ((X + 1) ^ n - C ((2 : ℝ) ^ (n - 1))) ∨
        f = C c * ((1 - X) ^ n - C ((2 : ℝ) ^ (n - 1)))) := by
  have hf'_ne : f.derivative ≠ 0 := by
    rintro h0
    refine hf_roots 0 (by simp) ?_
    rw [h0, map_zero]
  have hn : 1 ≤ n := by
    have hdeg_pos : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr (derivative_ne_zero.mp hf'_ne)
    exact hdeg_pos.trans hf_deg
  have hderiv_deg : f.derivative.natDegree ≤ n - 1 :=
    (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf_deg 1)
  constructor
  · intro heq
    rcases mem_lorentzCone_or_neg_mem hderiv_deg hf_roots with hcone | hcone
    · obtain ⟨c, -, hform⟩ :=
        (iccLpNorm_top_derivative_eq_iff_of_one_le hn hcone).mp heq
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rcases hform with rfl | rfl <;> simp at hf'_ne
      rcases hform with rfl | rfl
      · exact ⟨c, hc_ne, Or.inl rfl⟩
      · refine ⟨-c, neg_ne_zero.mpr hc_ne, Or.inr ?_⟩
        rw [map_neg]
        ring
    · rw [← derivative_neg] at hcone
      have heq_neg : iccLpNorm ⊤ (-f).derivative = (n : ℝ) * iccLpNorm ⊤ (-f) := by
        rwa [derivative_neg, iccLpNorm_neg, iccLpNorm_neg]
      obtain ⟨c, -, hform⟩ :=
        (iccLpNorm_top_derivative_eq_iff_of_one_le hn hcone).mp heq_neg
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rcases hform with h0 | h0
        · simp [neg_eq_zero.mp (by simpa using h0)] at hf'_ne
        · simp [neg_eq_zero.mp (by simpa using h0)] at hf'_ne
      rcases hform with hform | hform
      · refine ⟨-c, neg_ne_zero.mpr hc_ne, Or.inl ?_⟩
        rw [map_neg, neg_mul, ← hform, neg_neg]
      · refine ⟨c, hc_ne, Or.inr ?_⟩
        have : f = -(C c * (C ((2 : ℝ) ^ (n - 1)) - (1 - X) ^ n)) := neg_eq_iff_eq_neg.mp hform
        rw [this]
        ring
  · rintro ⟨c, -, rfl | rfl⟩
    · have hderiv : (C c * ((X + 1 : ℝ[X]) ^ n - C ((2 : ℝ) ^ (n - 1)))).derivative =
          C (c * (n : ℝ)) * (X + 1) ^ (n - 1) := by
        simp only [derivative_C_mul, derivative_sub, derivative_C, sub_zero,
          derivative_pow_X_add_one, ← mul_assoc, ← map_mul]
      rw [hderiv, iccLpNorm_C_mul, iccLpNorm_top_pow_X_add_one, iccLpNorm_C_mul,
        iccLpNorm_top_pow_X_add_one_sub_two_pow hn, abs_mul,
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      ring
    · have hderiv : (C c * ((1 - X : ℝ[X]) ^ n - C ((2 : ℝ) ^ (n - 1)))).derivative =
          C (-(c * (n : ℝ))) * (1 - X) ^ (n - 1) := by
        simp only [derivative_C_mul, derivative_sub, derivative_C, sub_zero,
          derivative_pow_one_sub_X, map_neg, map_mul]
        ring
      rw [hderiv, iccLpNorm_C_mul, iccLpNorm_top_pow_one_sub_X, iccLpNorm_C_mul,
        iccLpNorm_top_pow_one_sub_X_sub_two_pow hn, abs_neg, abs_mul,
        abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
      ring

/-- At odd degree $n = 3$, the reflected cubic $(1 - X)^3 - 4$ has unit-disk zero-free derivative
and achieves Markov equality $\|f'\|_\infty = 3 \|f\|_\infty$ on $[-1, 1]$, yet is not a scalar
multiple of $(X \pm 1)^3 - 4$, whereas $(X - 1)^3 - 4$ satisfies the strict inequality
$\|((X - 1)^3 - 4)'\|_\infty < 3 \|(X - 1)^3 - 4\|_\infty$. -/
theorem one_sub_X_cube_sub_four_markov_eq_and_not_pow_X_pm_one_sub :
    ((1 - X : ℝ[X]) ^ 3 - 4).natDegree ≤ 3 ∧
      (∀ z : ℂ, ‖z‖ < 1 → aeval z ((1 - X : ℝ[X]) ^ 3 - 4).derivative ≠ 0) ∧
      iccLpNorm ⊤ ((1 - X : ℝ[X]) ^ 3 - 4).derivative =
        3 * iccLpNorm ⊤ ((1 - X : ℝ[X]) ^ 3 - 4) ∧
      (¬ ∃ c : ℝ, ((1 - X : ℝ[X]) ^ 3 - 4 : ℝ[X]) = C c * ((X + 1) ^ 3 - 4) ∨
        ((1 - X : ℝ[X]) ^ 3 - 4 : ℝ[X]) = C c * ((X - 1) ^ 3 - 4)) ∧
      iccLpNorm ⊤ ((X - 1 : ℝ[X]) ^ 3 - 4).derivative <
        3 * iccLpNorm ⊤ ((X - 1 : ℝ[X]) ^ 3 - 4) := by
  have hdeg : ((1 - X : ℝ[X]) ^ 3 - 4).natDegree ≤ 3 := by compute_degree!
  have hderiv_form : ((1 - X : ℝ[X]) ^ 3 - 4).derivative = C (-3) * (X - 1) ^ 2 := by
    rw [derivative_sub, derivative_pow_one_sub_X,
      show (4 : ℝ[X]) = C 4 from rfl, derivative_C, sub_zero, map_neg]
    norm_num
    ring
  have hroots : ∀ z : ℂ, ‖z‖ < 1 → aeval z ((1 - X : ℝ[X]) ^ 3 - 4).derivative ≠ 0 := by
    rw [hderiv_form]
    exact (mem_unitDiskZeroFree_iff.mp
      (C_mul_pow_X_sub_one_mem_unitDiskZeroFree (by norm_num : (-3 : ℝ) ≠ 0) le_rfl)).2
  refine ⟨hdeg, hroots, ?_, ?_, ?_⟩
  · have hform : ((1 - X : ℝ[X]) ^ 3 - 4) = C 1 * ((1 - X) ^ 3 - C ((2 : ℝ) ^ (3 - 1))) := by
      norm_num
      simp only [map_ofNat]
    have heq := (iccLpNorm_top_derivative_eq_mul_iff hdeg hroots).mpr
      ⟨1, one_ne_zero, Or.inr hform⟩
    simpa using heq
  · rintro ⟨c, h | h⟩
    · have h1 := congrArg (eval 1) h
      have h0 := congrArg (eval 0) h
      norm_num at h1 h0
      linarith
    · have h1 := congrArg (eval 1) h
      have hm1 := congrArg (eval (-1)) h
      norm_num at h1 hm1
      linarith
  · have hderiv_lhs : iccLpNorm ⊤ ((X - 1 : ℝ[X]) ^ 3 - 4).derivative = 12 := by
      rw [derivative_sub, derivative_pow_X_sub_one,
        show (4 : ℝ[X]) = C 4 from rfl, derivative_C, sub_zero, iccLpNorm_C_mul,
        iccLpNorm_top_pow_X_sub_one]
      norm_num
    have hrhs_ge : 12 ≤ iccLpNorm ⊤ ((X - 1 : ℝ[X]) ^ 3 - 4) := by
      have h := abs_eval_le_iccLpNorm_top (f := (X - 1 : ℝ[X]) ^ 3 - 4)
        (x := -1) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      norm_num at h
      exact h
    linarith

/-! ### Section 3: Erdős–Erdélyi Markov inequality for monotone exterior-rooted polynomials -/

private lemma ne_zero_of_all_roots_real {f : ℝ[X]}
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) : f ≠ 0 := by
  rintro rfl
  have h := (hf_roots Complex.I (by simp)).1
  simp at h

private lemma splits_of_all_roots_real {f : ℝ[X]}
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) : f.Splits := by
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz ↦ ?_
  have haeval : aeval z f = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots (map_ne_zero (ne_zero_of_all_roots_real hf_roots))).mp hz
  exact ⟨z.re, Complex.ext rfl (by simp [(hf_roots z haeval).1])⟩

private lemma second_derivative_eval_eq_zero_of_monotoneOn {f : ℝ[X]}
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx_deriv : f.derivative.eval x = 0) :
    f.derivative.derivative.eval x = 0 := by
  have hnonneg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f.derivative.eval t := fun t ht ↦ by
    have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hdw : derivWithin (fun s ↦ f.eval s) (Set.Icc (-1) 1) t = f.derivative.eval t := by
      rw [derivWithin_of_mem_nhds hnhds, (f.hasDerivAt t).deriv]
    rw [← hdw]
    exact hf_mono.derivWithin_nonneg
  have hmin : IsLocalMin (fun t ↦ f.derivative.eval t) x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [hx_deriv]
    exact hnonneg t ht
  exact hmin.hasDerivAt_eq_zero (f.derivative.hasDerivAt x)

/-- If a nonconstant real polynomial $f \in \mathbb{R}[X]$ is monotone on $[-1, 1]$ and has all its
complex zeros in $\mathbb{R} \setminus (-1, 1)$, then its derivative $f'$ also has all its complex
zeros in $\mathbb{R} \setminus (-1, 1)$. -/
theorem im_eq_zero_and_re_notMem_Ioo_of_aeval_derivative_eq_zero {f : ℝ[X]}
    (hdeg : 1 ≤ f.natDegree)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) {z : ℂ}
    (hz : aeval z f.derivative = 0) : z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1 := by
  have hf0 : f ≠ 0 := ne_zero_of_all_roots_real hf_roots
  let P : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hP_deg : 0 < P.degree := by
    rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective f, ← natDegree_pos_iff_degree_pos]
    exact hdeg
  have hzP : P.derivative.eval z = 0 := by
    dsimp only [P]
    rwa [derivative_map, eval_map, ← aeval_def]
  have him : z.im = 0 := by
    rw [eq_centerMass_of_eval_derivative_eq_zero hP_deg hzP, Finset.centerMass]
    simp only [id_eq, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.im_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw ↦ ?_)
    have hw_root : aeval w f = 0 := by
      rw [aeval_def, ← eval_map]
      exact (mem_roots (map_ne_zero hf0)).mp (Multiset.mem_toFinset.mp hw)
    rw [(hf_roots w hw_root).1, mul_zero]
  refine ⟨him, fun hx ↦ ?_⟩
  set x : ℝ := z.re
  have hzx : (x : ℂ) = z := Complex.ext rfl (by simp [him])
  have hx_deriv : f.derivative.eval x = 0 := by
    have ha : aeval (x : ℂ) f.derivative = 0 := hzx.symm ▸ hz
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
      Complex.coe_algebraMap, Complex.ofReal_eq_zero] at ha
    exact ha
  have hx_second : f.derivative.derivative.eval x = 0 := by
    rcases hf_mono with hmono | hanti
    · exact second_derivative_eval_eq_zero_of_monotoneOn hmono hx hx_deriv
    · have hmono_neg : MonotoneOn (fun t ↦ (-f).eval t) (Set.Icc (-1) 1) :=
        fun a ha b hb hab ↦ by simpa only [eval_neg, neg_le_neg_iff] using hanti ha hb hab
      have hneg := second_derivative_eval_eq_zero_of_monotoneOn hmono_neg hx
        (by simp [hx_deriv])
      simpa using hneg
  have hf_splits : f.Splits := splits_of_all_roots_real hf_roots
  have hf_ne_on : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, f.eval t ≠ 0 := fun t ht h0 ↦ by
    refine (hf_roots (t : ℂ) ?_).2 ht
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp [h0]
  have hroot_not_Ioo : ∀ α ∈ f.roots.toFinset, x - α ≠ 0 := fun α hα hsub ↦ by
    have hα_root : f.eval α = 0 := (mem_roots hf0).mp (Multiset.mem_toFinset.mp hα)
    have hα_eq : α = x := (sub_eq_zero.mp hsub).symm
    exact hf_ne_on x hx (hα_eq ▸ hα_root)
  have hquot_deriv : HasDerivAt (fun t ↦ f.derivative.eval t / f.eval t) 0 x := by
    have hd := (f.derivative.hasDerivAt x).fun_div (f.hasDerivAt x) (hf_ne_on x hx)
    simpa [hx_deriv, hx_second] using! hd
  have hsum_deriv : HasDerivAt
      (fun t ↦ ∑ α ∈ f.roots.toFinset, (f.roots.count α : ℝ) * (t - α)⁻¹)
      (∑ α ∈ f.roots.toFinset, -((f.roots.count α : ℝ) / (x - α) ^ 2)) x := by
    refine HasDerivAt.fun_sum fun α hα ↦ ?_
    have hinv := ((hasDerivAt_id' x).sub_const α).inv (hroot_not_Ioo α hα)
    exact (hinv.const_mul (f.roots.count α : ℝ)).congr_deriv (by ring)
  have heq_nhds : (fun t ↦ f.derivative.eval t / f.eval t) =ᶠ[nhds x]
      (fun t ↦ ∑ α ∈ f.roots.toFinset, (f.roots.count α : ℝ) * (t - α)⁻¹) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [hf_splits.eval_derivative_div_eval_of_ne_zero (hf_ne_on t ht),
      Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [nsmul_eq_mul, one_div]
  have hsum_eq_zero : ∑ α ∈ f.roots.toFinset, -((f.roots.count α : ℝ) / (x - α) ^ 2) = 0 :=
    hsum_deriv.unique (heq_nhds.hasDerivAt_iff.mp hquot_deriv)
  have hsum_neg : ∑ α ∈ f.roots.toFinset, -((f.roots.count α : ℝ) / (x - α) ^ 2) < 0 := by
    refine Finset.sum_neg (fun α hα ↦ neg_neg_of_pos ?_) ?_
    · have hcnt : 0 < f.roots.count α := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα)
      exact div_pos (Nat.cast_pos.mpr hcnt) (sq_pos_of_ne_zero (hroot_not_Ioo α hα))
    · rw [Multiset.toFinset_nonempty]
      exact hf_splits.roots_ne_zero (Nat.ne_of_gt hdeg)
  exact hsum_neg.ne hsum_eq_zero

/-- For a nonconstant real polynomial $f \in \mathbb{R}[X]$ that is monotone on $[-1, 1]$ and has
all its complex zeros in $\mathbb{R} \setminus (-1, 1)$, its derivative $f'$ has no zeros in the
open complex unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
theorem aeval_derivative_ne_zero_of_norm_lt_one_of_monotoneOn {f : ℝ[X]}
    (hdeg : 1 ≤ f.natDegree)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) : aeval z f.derivative ≠ 0 := by
  intro h0
  obtain ⟨him, hre⟩ :=
    im_eq_zero_and_re_notMem_Ioo_of_aeval_derivative_eq_zero hdeg hf_mono hf_roots h0
  have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  rw [← hzr, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
  exact hre hz

/-- Every real polynomial $f \in \mathbb{R}[X]$ having all its complex zeros in
$\mathbb{R} \setminus (-1, 1)$ satisfies $0 \le f(1) f(-1)$. -/
theorem eval_one_mul_eval_neg_one_nonneg {f : ℝ[X]}
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ f.eval 1 * f.eval (-1) := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) := f.continuous.continuousOn
  rcases mul_neg_iff.mp hlt with ⟨h1, hm1⟩ | ⟨h1, hm1⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) hcont ⟨hm1, h1⟩
    refine (hf_roots (x : ℂ) ?_).2 hx
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp [hx0]
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hcont ⟨h1, hm1⟩
    refine (hf_roots (x : ℂ) ?_).2 hx
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp [hx0]

private lemma sub_le_iccLpNorm_top_of_mul_nonneg {g : ℝ[X]} (hprod : 0 ≤ g.eval 1 * g.eval (-1)) :
    g.eval 1 - g.eval (-1) ≤ iccLpNorm ⊤ g := by
  have h1 := abs_eval_le_iccLpNorm_top (f := g) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
  have hm1 := abs_eval_le_iccLpNorm_top (f := g) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
  rcases le_or_gt 0 (g.eval (-1)) with hm1_nn | hm1_neg
  · linarith [le_abs_self (g.eval 1)]
  · have h1_np : g.eval 1 ≤ 0 := by nlinarith
    linarith [neg_le_abs (g.eval (-1))]

/-- Sharp Markov-type inequality $\|f'\|_\infty \le \frac{n}{2} \|f\|_\infty$ on $[-1, 1]$ for
every real polynomial $f \in \mathbb{R}[X]$ of degree at most $n$ that is monotone on $[-1, 1]$ and
has all its complex zeros in $\mathbb{R} \setminus (-1, 1)$. -/
theorem iccLpNorm_top_derivative_le_half_mul {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) :
    iccLpNorm ⊤ f.derivative ≤ ((n : ℝ) / 2) * iccLpNorm ⊤ f := by
  rcases eq_or_ne f.natDegree 0 with hdeg0 | hdeg_ne
  · rw [derivative_eq_zero.mpr hdeg0, iccLpNorm_zero]
    exact mul_nonneg (by positivity) (iccLpNorm_nonneg ⊤ f)
  · have hdeg1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr hdeg_ne
    have hn : 1 ≤ n := hdeg1.trans hf_deg
    have hderiv_deg : f.derivative.natDegree ≤ n - 1 :=
      (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf_deg 1)
    have hderiv_zf : ∀ z : ℂ, ‖z‖ < 1 → aeval z f.derivative ≠ 0 :=
      fun _ hz ↦ aeval_derivative_ne_zero_of_norm_lt_one_of_monotoneOn hdeg1 hf_mono hf_roots hz
    have hprod : 0 ≤ f.eval 1 * f.eval (-1) := eval_one_mul_eval_neg_one_nonneg hf_roots
    rcases mem_lorentzCone_or_neg_mem hderiv_deg hderiv_zf with hcone | hcone
    · exact (iccLpNorm_top_derivative_le_half_mul_sub hn hcone).trans
        (mul_le_mul_of_nonneg_left (sub_le_iccLpNorm_top_of_mul_nonneg hprod) (by positivity))
    · rw [← derivative_neg] at hcone
      have hprod_neg : 0 ≤ (-f).eval 1 * (-f).eval (-1) := by simpa using hprod
      have hbound := (iccLpNorm_top_derivative_le_half_mul_sub hn hcone).trans
        (mul_le_mul_of_nonneg_left (sub_le_iccLpNorm_top_of_mul_nonneg hprod_neg) (by positivity))
      rwa [derivative_neg, iccLpNorm_neg, iccLpNorm_neg] at hbound

/-- Supremum formulation on $[-1, 1]$ of the sharp Markov-type inequality
$\sup_{x \in [-1, 1]} |f'(x)| \le \frac{n}{2} \sup_{x \in [-1, 1]} |f(x)|$ for $f \in \mathbb{R}[X]$
of degree at most $n$ that is monotone on $[-1, 1]$ with all complex zeros in
$\mathbb{R} \setminus (-1, 1)$. -/
theorem sSup_abs_eval_derivative_le_half_mul {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) :
    sSup ((fun x : ℝ ↦ |f.derivative.eval x|) '' Set.Icc (-1) 1) ≤
      ((n : ℝ) / 2) * sSup ((fun x : ℝ ↦ |f.eval x|) '' Set.Icc (-1) 1) := by
  simpa only [← iccLpNorm_top_eq_sSup] using
    iccLpNorm_top_derivative_le_half_mul hf_deg hf_mono hf_roots

private lemma exists_nonreal_root_pow_X_add_one_sub_two_pow {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z ((X + 1 : ℝ[X]) ^ n - C ((2 : ℝ) ^ n)) = 0 := by
  let θ : ℝ := 2 * Real.pi / (n : ℝ)
  let z : ℂ := (-1 : ℂ) + 2 * Complex.exp ((θ : ℂ) * Complex.I)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_pos : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_lt_pi : θ < Real.pi := by
    have hn_gt : (2 : ℝ) < n := by exact_mod_cast hn
    dsimp only [θ]
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have him : z.im ≠ 0 := by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hz_im : z.im = 2 * Real.sin θ := by
      simp [z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linarith
  refine ⟨z, him, ?_⟩
  have hz1 : z + 1 = 2 * Complex.exp ((θ : ℂ) * Complex.I) := by ring
  have hexp_pow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      dsimp only [θ]
      push_cast
      have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_c]
    rw [harg, Complex.exp_two_pi_mul_I]
  simp only [map_sub, map_pow, map_add, aeval_X, map_one, aeval_C, Complex.coe_algebraMap]
  rw [hz1, mul_pow, hexp_pow, mul_one]
  push_cast
  ring

private lemma cone_derivative_eq_half_mul_cases {n : ℕ} (hn : 1 ≤ n) {g : ℝ[X]} (hg0 : g ≠ 0)
    (hprod : 0 ≤ g.eval 1 * g.eval (-1))
    (hg_roots : ∀ z : ℂ, aeval z g = 0 → z.im = 0)
    (hcone : g.derivative ∈ lorentzCone (n - 1) (-1) 1)
    (heq : iccLpNorm ⊤ g.derivative = ((n : ℝ) / 2) * iccLpNorm ⊤ g) :
    ∃ c : ℝ, c ≠ 0 ∧ (g = C c * (X + 1) ^ n ∨ g = C c * (X - 1) ^ n ∨
      (n = 2 ∧ (g = C c * ((X + 3) * (X - 1)) ∨ g = C c * ((X + 1) * (X - 3))))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hstep := iccLpNorm_top_derivative_le_half_mul_sub hn hcone
  have hsub_le := sub_le_iccLpNorm_top_of_mul_nonneg hprod
  have hmul_le : ((n : ℝ) / 2) * (g.eval 1 - g.eval (-1)) ≤ ((n : ℝ) / 2) * iccLpNorm ⊤ g :=
    mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have hint_eq : iccLpNorm ⊤ g.derivative = ((n : ℝ) / 2) * (g.eval 1 - g.eval (-1)) :=
    le_antisymm hstep (hmul_le.trans_eq heq.symm)
  have hsub_eq : g.eval 1 - g.eval (-1) = iccLpNorm ⊤ g :=
    mul_left_cancel₀ (by positivity) (hint_eq.symm.trans heq)
  have h1_abs := abs_eval_le_iccLpNorm_top (f := g) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
  have hm1_abs := abs_eval_le_iccLpNorm_top (f := g) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
  have hend_zero : g.eval (-1) = 0 ∨ g.eval 1 = 0 := by
    rcases le_or_gt 0 (g.eval (-1)) with hm1_nn | hm1_neg
    · left
      linarith [le_abs_self (g.eval 1)]
    · right
      have h1_np : g.eval 1 ≤ 0 := by nlinarith
      linarith [neg_le_abs (g.eval (-1))]
  have hsSup_eq : (sSup ((fun x : ℝ ↦ |g.derivative.eval x|) '' Set.Icc (-1) 1)) ^ (1 : ℝ) =
      (1 * ((n - 1 : ℕ) : ℝ) + 1) / 2 *
        ∫ x in (-1 : ℝ)..1, (g.derivative.eval x) ^ (1 : ℝ) := by
    rw [← iccLpNorm_top_eq_sSup, Real.rpow_one, Nat.cast_sub hn]
    simp only [Real.rpow_one, integral_eval_derivative]
    linarith
  obtain ⟨a, -, hderiv_eq⟩ :=
    (rpow_sSup_abs_eval_eq_integral_iff_of_mem_lorentzCone zero_lt_one hcone).mp hsSup_eq
  have ha_ne : a ≠ 0 := by
    rintro rfl
    have hg'_zero : g.derivative = 0 := by
      rcases hderiv_eq with h | h <;> simp [h]
    rw [hg'_zero, iccLpNorm_zero] at heq
    have hg_pos : 0 < iccLpNorm ⊤ g := iccLpNorm_pos_of_ne_zero ENNReal.top_ne_zero hg0
    linarith [mul_pos (half_pos hn_pos) hg_pos]
  let c : ℝ := a / (n : ℝ)
  have hc_ne : c ≠ 0 := div_ne_zero ha_ne hn_pos.ne'
  have han : c * (n : ℝ) = a := div_mul_cancel₀ a hn_pos.ne'
  rcases hderiv_eq with hderiv_eq | hderiv_eq
  · rcases hend_zero with hm1_zero | h1_zero
    · refine ⟨c, hc_ne, Or.inl ?_⟩
      refine eq_of_derivative_eq_of_eval_eq ?_ (x := -1) ?_
      · rw [hderiv_eq, derivative_C_mul, derivative_pow_X_add_one, ← mul_assoc, ← map_mul, han]
      · simp [hm1_zero, zero_pow hn_ne]
    · have hg_form : g = C c * ((X + 1) ^ n - C ((2 : ℝ) ^ n)) := by
        refine eq_of_derivative_eq_of_eval_eq ?_ (x := 1) ?_
        · rw [hderiv_eq, derivative_C_mul, derivative_sub, derivative_C, sub_zero,
            derivative_pow_X_add_one, ← mul_assoc, ← map_mul, han]
        · simp only [h1_zero, eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X, eval_one]
          norm_num
      rcases lt_trichotomy n 2 with hn1 | rfl | hn3
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        refine ⟨c, hc_ne, Or.inr (Or.inl ?_)⟩
        rw [hg_form]
        congr 1
        norm_num
        simp only [map_ofNat]
        ring
      · refine ⟨c, hc_ne, Or.inr (Or.inr ⟨rfl, Or.inl ?_⟩)⟩
        rw [hg_form]
        congr 1
        norm_num
        simp only [map_ofNat]
        ring
      · exfalso
        obtain ⟨z, hzim, hz_root⟩ := exists_nonreal_root_pow_X_add_one_sub_two_pow hn3
        have haeval_g : aeval z g = 0 := by
          rw [hg_form, map_mul, hz_root, mul_zero]
        exact hzim (hg_roots z haeval_g)
  · rcases hend_zero with hm1_zero | h1_zero
    · have hg_form : g = C c * (C ((2 : ℝ) ^ n) - (1 - X) ^ n) := by
        refine eq_of_derivative_eq_of_eval_eq ?_ (x := -1) ?_
        · rw [hderiv_eq, derivative_C_mul, derivative_sub, derivative_C, zero_sub,
            derivative_pow_one_sub_X, neg_mul, neg_neg, ← mul_assoc, ← map_mul, han]
        · simp only [hm1_zero, eval_mul, eval_C, eval_sub, eval_pow, eval_one, eval_X]
          norm_num
      rcases lt_trichotomy n 2 with hn1 | rfl | hn3
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        refine ⟨c, hc_ne, Or.inl ?_⟩
        rw [hg_form]
        congr 1
        norm_num
        simp only [map_ofNat]
        ring
      · refine ⟨-c, neg_ne_zero.mpr hc_ne, Or.inr (Or.inr ⟨rfl, Or.inr ?_⟩)⟩
        rw [hg_form, map_neg, neg_mul, ← mul_neg]
        congr 1
        norm_num
        simp only [map_ofNat]
        ring
      · exfalso
        obtain ⟨z, hzim, hz_root⟩ := exists_nonreal_root_pow_X_add_one_sub_two_pow hn3
        have hw_im : (-z).im ≠ 0 := by simpa using hzim
        have haeval_g : aeval (-z) g = 0 := by
          rw [hg_form, map_mul]
          simp only [map_sub, map_pow, map_add, map_one, aeval_X, aeval_C,
            Complex.coe_algebraMap] at hz_root ⊢
          have hsub : (1 : ℂ) - -z = z + 1 := by ring
          rw [hsub, sub_eq_zero.mp hz_root, sub_self, mul_zero]
        exact hw_im (hg_roots (-z) haeval_g)
    · have hg_form : g = C (-c) * (1 - X) ^ n := by
        refine eq_of_derivative_eq_of_eval_eq ?_ (x := 1) ?_
        · rw [hderiv_eq, derivative_C_mul, derivative_pow_one_sub_X, map_neg]
          simp only [← han, map_mul]
          ring
        · simp [h1_zero, zero_pow hn_ne]
      refine ⟨-c * (-1 : ℝ) ^ n, mul_ne_zero (neg_ne_zero.mpr hc_ne) (pow_ne_zero n (by norm_num)),
        Or.inr (Or.inl ?_)⟩
      have h1X : (1 - X : ℝ[X]) = C (-1 : ℝ) * (X - 1) := by
        rw [map_neg, map_one]
        ring
      rw [hg_form, h1X, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]

private lemma iccLpNorm_top_X_add_three_mul_X_sub_one :
    iccLpNorm ⊤ (((X + 3) * (X - 1) : ℝ[X])) = 4 := by
  refine le_antisymm ?_ ?_
  · refine (iccLpNorm_top_le_iff (by norm_num)).2 fun x hx ↦ ?_
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_ofNat, eval_one]
    have hsq : 0 ≤ (x + 1) ^ 2 := sq_nonneg (x + 1)
    have hhi : (x + 1) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have h := abs_eval_le_iccLpNorm_top (f := ((X + 3) * (X - 1) : ℝ[X]))
      (x := -1) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    norm_num at h
    exact h

private lemma iccLpNorm_top_X_add_one_mul_X_sub_three :
    iccLpNorm ⊤ (((X + 1) * (X - 3) : ℝ[X])) = 4 := by
  have hcomp : ((((X + 3) * (X - 1) : ℝ[X])).comp (-X)) = (X + 1) * (X - 3) := by
    simp only [mul_comp, add_comp, sub_comp, X_comp, ofNat_comp, one_comp]
    ring
  rw [← hcomp, iccLpNorm_comp_neg_X, iccLpNorm_top_X_add_three_mul_X_sub_one]

/-- Complete equality characterization across all degrees $n \in \mathbb{N}$ for the sharp
Markov-type inequality $\|f'\|_\infty \le \frac{n}{2} \|f\|_\infty$: for $f \in \mathbb{R}[X]$ of
degree at most $n$ that is monotone on $[-1, 1]$ and has all its complex zeros in
$\mathbb{R} \setminus (-1, 1)$, equality holds if and only if either $f = c (X + 1)^n$,
$f = c (X - 1)^n$, or $n = 2$ and $f = c (X + 3)(X - 1)$ or $f = c (X + 1)(X - 3)$, for some
nonzero $c \in \mathbb{R}$. -/
theorem iccLpNorm_top_derivative_eq_half_mul_iff {n : ℕ} {f : ℝ[X]} (hf_deg : f.natDegree ≤ n)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) :
    iccLpNorm ⊤ f.derivative = ((n : ℝ) / 2) * iccLpNorm ⊤ f ↔
      ∃ c : ℝ, c ≠ 0 ∧ (f = C c * (X + 1) ^ n ∨ f = C c * (X - 1) ^ n ∨
        (n = 2 ∧ (f = C c * ((X + 3) * (X - 1)) ∨ f = C c * ((X + 1) * (X - 3))))) := by
  have hf0 : f ≠ 0 := ne_zero_of_all_roots_real hf_roots
  rcases eq_or_ne n 0 with rfl | hn0
  · have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hf_deg
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf0 (hfC.trans (by simp [h0]))
    constructor
    · intro _
      exact ⟨f.coeff 0, hc0, Or.inl (by rw [pow_zero, mul_one]; exact hfC)⟩
    · intro _
      rw [derivative_eq_zero.mpr hdeg0, iccLpNorm_zero]
      simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      ring
    constructor
    · intro heq
      have hdeg1 : 1 ≤ f.natDegree := by
        by_contra hnot
        have h0 : f.natDegree = 0 := by omega
        rw [derivative_eq_zero.mpr h0, iccLpNorm_zero] at heq
        have hf_pos : 0 < iccLpNorm ⊤ f := iccLpNorm_pos_of_ne_zero ENNReal.top_ne_zero hf0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        linarith [mul_pos (half_pos hn_pos) hf_pos]
      have hderiv_deg : f.derivative.natDegree ≤ n - 1 :=
        (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf_deg 1)
      have hderiv_zf : ∀ z : ℂ, ‖z‖ < 1 → aeval z f.derivative ≠ 0 :=
        fun _ hz ↦ aeval_derivative_ne_zero_of_norm_lt_one_of_monotoneOn hdeg1 hf_mono hf_roots hz
      have hprod : 0 ≤ f.eval 1 * f.eval (-1) := eval_one_mul_eval_neg_one_nonneg hf_roots
      rcases mem_lorentzCone_or_neg_mem hderiv_deg hderiv_zf with hcone | hcone
      · exact cone_derivative_eq_half_mul_cases hn hf0 hprod (fun z hz ↦ (hf_roots z hz).1)
          hcone heq
      · rw [← derivative_neg] at hcone
        have heq_neg : iccLpNorm ⊤ (-f).derivative = ((n : ℝ) / 2) * iccLpNorm ⊤ (-f) := by
          rwa [derivative_neg, iccLpNorm_neg, iccLpNorm_neg]
        obtain ⟨c, hc, hcases⟩ := cone_derivative_eq_half_mul_cases hn (neg_ne_zero.mpr hf0)
          (by simpa using hprod) (fun z hz ↦ (hf_roots z (by simpa using hz)).1) hcone heq_neg
        refine ⟨-c, neg_ne_zero.mpr hc, ?_⟩
        rw [map_neg, neg_mul, neg_mul, neg_mul, neg_mul]
        rcases hcases with h | h | ⟨hn2, h | h⟩
        · exact Or.inl (neg_eq_iff_eq_neg.mp h)
        · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
        · exact Or.inr (Or.inr ⟨hn2, Or.inl (neg_eq_iff_eq_neg.mp h)⟩)
        · exact Or.inr (Or.inr ⟨hn2, Or.inr (neg_eq_iff_eq_neg.mp h)⟩)
    · rintro ⟨c, -, rfl | rfl | ⟨rfl, rfl | rfl⟩⟩
      · rw [derivative_C_mul, derivative_pow_X_add_one, ← mul_assoc, ← map_mul,
          iccLpNorm_C_mul, iccLpNorm_top_pow_X_add_one, iccLpNorm_C_mul,
          iccLpNorm_top_pow_X_add_one, abs_mul,
          abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), hpow2]
        ring
      · rw [derivative_C_mul, derivative_pow_X_sub_one, ← mul_assoc, ← map_mul,
          iccLpNorm_C_mul, iccLpNorm_top_pow_X_sub_one, iccLpNorm_C_mul,
          iccLpNorm_top_pow_X_sub_one, abs_mul,
          abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), hpow2]
        ring
      · have hderiv : (((X + 3) * (X - 1) : ℝ[X])).derivative = C 2 * (X + 1) ^ 1 := by
          simp only [derivative_mul, derivative_add, derivative_sub, derivative_X,
            derivative_one, derivative_ofNat]
          simp only [map_ofNat]
          ring
        rw [derivative_C_mul, hderiv, ← mul_assoc, ← map_mul, iccLpNorm_C_mul,
          iccLpNorm_top_pow_X_add_one, iccLpNorm_C_mul,
          iccLpNorm_top_X_add_three_mul_X_sub_one, abs_mul]
        norm_num
        ring
      · have hderiv : (((X + 1) * (X - 3) : ℝ[X])).derivative = C 2 * (X - 1) ^ 1 := by
          simp only [derivative_mul, derivative_add, derivative_sub, derivative_X,
            derivative_one, derivative_ofNat]
          simp only [map_ofNat]
          ring
        rw [derivative_C_mul, hderiv, ← mul_assoc, ← map_mul, iccLpNorm_C_mul,
          iccLpNorm_top_pow_X_sub_one, iccLpNorm_C_mul,
          iccLpNorm_top_X_add_one_mul_X_sub_three, abs_mul]
        norm_num
        ring

/-- For every degree bound $n \ne 2$, equality $\|f'\|_\infty = \frac{n}{2} \|f\|_\infty$ for a
real polynomial $f \in \mathbb{R}[X]$ of degree at most $n$ that is monotone on $[-1, 1]$ with all
complex zeros in $\mathbb{R} \setminus (-1, 1)$ holds if and only if $f = c (X + 1)^n$ or
$f = c (X - 1)^n$ for some nonzero $c \in \mathbb{R}$. -/
theorem iccLpNorm_top_derivative_eq_half_mul_iff_of_ne_two {n : ℕ} (hn : n ≠ 2) {f : ℝ[X]}
    (hf_deg : f.natDegree ≤ n)
    (hf_mono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) ∨
      AntitoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1))
    (hf_roots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) :
    iccLpNorm ⊤ f.derivative = ((n : ℝ) / 2) * iccLpNorm ⊤ f ↔
      ∃ c : ℝ, c ≠ 0 ∧ (f = C c * (X + 1) ^ n ∨ f = C c * (X - 1) ^ n) := by
  rw [iccLpNorm_top_derivative_eq_half_mul_iff hf_deg hf_mono hf_roots]
  simp [hn]

/-- At degree $n = 2$, the quadratic $(X + 3)(X - 1)$ is monotone on $[-1, 1]$, has all complex
zeros in $\mathbb{R} \setminus (-1, 1)$, and achieves equality
$\|f'\|_\infty = \frac{2}{2} \|f\|_\infty$ on $[-1, 1]$, yet is not a scalar multiple of
$(X + 1)^2$ or $(X - 1)^2$. -/
theorem quadratic_monotone_exterior_markov_eq_and_not_pow_X_pm_one :
    ((X + 3) * (X - 1) : ℝ[X]).natDegree ≤ 2 ∧
      MonotoneOn (fun x ↦ ((X + 3) * (X - 1) : ℝ[X]).eval x) (Set.Icc (-1) 1) ∧
      (∀ z : ℂ, aeval z ((X + 3) * (X - 1) : ℝ[X]) = 0 →
        z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) ∧
      iccLpNorm ⊤ ((X + 3) * (X - 1) : ℝ[X]).derivative =
        ((2 : ℝ) / 2) * iccLpNorm ⊤ ((X + 3) * (X - 1) : ℝ[X]) ∧
      ¬ ∃ c : ℝ, ((X + 3) * (X - 1) : ℝ[X]) = C c * (X + 1) ^ 2 ∨
        ((X + 3) * (X - 1) : ℝ[X]) = C c * (X - 1) ^ 2 := by
  have hdeg : ((X + 3) * (X - 1) : ℝ[X]).natDegree ≤ 2 := by compute_degree!
  have hmono : MonotoneOn (fun x ↦ ((X + 3) * (X - 1) : ℝ[X]).eval x) (Set.Icc (-1) 1) := by
    intro x hx y hy hxy
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_ofNat, eval_one]
    nlinarith [hx.1, hy.1]
  have hroots : ∀ z : ℂ, aeval z ((X + 3) * (X - 1) : ℝ[X]) = 0 →
      z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    simp only [map_mul, map_add, map_sub, aeval_X, map_ofNat, map_one, mul_eq_zero] at hz
    rcases hz with hz3 | hz1
    · have hz_eq : z = -3 := eq_neg_of_add_eq_zero_left hz3
      subst hz_eq
      norm_num [Set.mem_Ioo]
    · have hz_eq : z = 1 := sub_eq_zero.mp hz1
      subst hz_eq
      norm_num [Set.mem_Ioo]
  refine ⟨hdeg, hmono, hroots, ?_, ?_⟩
  · exact (iccLpNorm_top_derivative_eq_half_mul_iff hdeg (Or.inl hmono) hroots).mpr
      ⟨1, one_ne_zero, Or.inr (Or.inr ⟨rfl, Or.inl (by simp)⟩)⟩
  · rintro ⟨c, h | h⟩
    · have := congrArg (eval (-1)) h
      norm_num at this
    · have hm1 := congrArg (eval (-1)) h
      have h0 := congrArg (eval 0) h
      norm_num at hm1 h0
      linarith

/-- Nondegenerate cubic witness $f = (X + 1)(X + 2)(X + 3)$ at $n = 3$ simultaneously inhabiting
$\mathcal{P}_{3, 0}$, $f' \in \mathcal{B}_2(-1, 1)$, monotonicity on $[-1, 1]$, and exterior real
zeros with strict inequality $\|f'\|_\infty < \frac{3}{2} \|f\|_\infty$. -/
theorem cubic_monotone_exterior_strict_witness :
    ((X + 1) * (X + 2) * (X + 3) : ℝ[X]).natDegree ≤ 3 ∧
      ((X + 1) * (X + 2) * (X + 3) : ℝ[X]) ∈ unitDiskZeroFree 3 ∧
      ((X + 1) * (X + 2) * (X + 3) : ℝ[X]).derivative ∈ lorentzCone 2 (-1) 1 ∧
      MonotoneOn (fun x ↦ ((X + 1) * (X + 2) * (X + 3) : ℝ[X]).eval x) (Set.Icc (-1) 1) ∧
      (∀ z : ℂ, aeval z ((X + 1) * (X + 2) * (X + 3) : ℝ[X]) = 0 →
        z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1) ∧
      iccLpNorm ⊤ ((X + 1) * (X + 2) * (X + 3) : ℝ[X]).derivative <
        ((3 : ℝ) / 2) * iccLpNorm ⊤ ((X + 1) * (X + 2) * (X + 3) : ℝ[X]) := by
  set f : ℝ[X] := (X + 1) * (X + 2) * (X + 3)
  have hdeg : f.natDegree ≤ 3 := by dsimp [f]; compute_degree!
  have hroots : ∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ∉ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    simp only [f, map_mul, map_add, aeval_X, map_one, map_ofNat, mul_eq_zero] at hz
    rcases hz with (hz1 | hz2) | hz3
    · have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz1
      subst hz_eq; norm_num [Set.mem_Ioo]
    · have hz_eq : z = -2 := eq_neg_of_add_eq_zero_left hz2
      subst hz_eq; norm_num [Set.mem_Ioo]
    · have hz_eq : z = -3 := eq_neg_of_add_eq_zero_left hz3
      subst hz_eq; norm_num [Set.mem_Ioo]
  have hzf : f ∈ unitDiskZeroFree 3 := by
    refine mem_unitDiskZeroFree_iff.mpr ⟨hdeg, fun z hz h0 ↦ ?_⟩
    obtain ⟨him, hre⟩ := hroots z h0
    have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
    rw [← hzr, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    exact hre hz
  have hcone : f.derivative ∈ lorentzCone 2 (-1) 1 := by
    have hderiv_id : f.derivative =
        C 3 * (X - C (-1)) ^ 2 + C 6 * (X - C (-1)) ^ 1 + C 2 * 1 := by
      simp only [f, derivative_mul, derivative_add, derivative_X, derivative_one,
        derivative_ofNat, map_neg, map_one, map_ofNat]
      ring
    have ht1 : C 3 * (X - C (-1)) ^ 2 ∈ lorentzCone 2 (-1) 1 :=
      C_mul_pow_X_sub_C_mem_lorentzCone (by norm_num)
    have ht2 : C 6 * (X - C (-1)) ^ 1 ∈ lorentzCone 2 (-1) 1 :=
      lorentzCone_mono_degree (by norm_num) (by norm_num : 1 ≤ 2)
        (C_mul_pow_X_sub_C_mem_lorentzCone (by norm_num))
    have ht3 : C 2 * (1 : ℝ[X]) ∈ lorentzCone 2 (-1) 1 :=
      C_mul_mem_lorentzCone (by norm_num) (one_mem_lorentzCone (by norm_num))
    rw [hderiv_id]
    exact add_mem_lorentzCone (add_mem_lorentzCone ht1 ht2) ht3
  have hmono : MonotoneOn (fun x ↦ f.eval x) (Set.Icc (-1) 1) := by
    intro x hx y hy hxy
    simp only [f, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
    have hx2 : 0 ≤ x + 2 := by linarith [hx.1]
    have hy1 : 0 ≤ y + 1 := by linarith [hy.1]
    have hy2 : 0 ≤ y + 2 := by linarith [hy.1]
    have h12 : (x + 1) * (x + 2) ≤ (y + 1) * (y + 2) :=
      mul_le_mul (by linarith) (by linarith) hx2 hy1
    exact mul_le_mul h12 (by linarith) (by linarith [hx.1]) (mul_nonneg hy1 hy2)
  have hlt : iccLpNorm ⊤ f.derivative < ((3 : ℝ) / 2) * iccLpNorm ⊤ f := by
    have hlhs : iccLpNorm ⊤ f.derivative ≤ 26 := by
      refine (iccLpNorm_top_le_iff (by norm_num)).2 fun x hx ↦ ?_
      have heval : f.derivative.eval x = 3 * x ^ 2 + 12 * x + 11 := by
        simp only [f, derivative_mul, derivative_add, derivative_X, derivative_one,
          show (2 : ℝ[X]) = C 2 from rfl, show (3 : ℝ[X]) = C 3 from rfl, derivative_C,
          eval_add, eval_mul, eval_X, eval_one, eval_C, eval_zero]
        ring
      rw [heval]
      have hlo : 0 ≤ 3 * (x + 1) ^ 2 + 6 * (x + 1) + 2 := by
        have : 0 ≤ x + 1 := by linarith [hx.1]
        positivity
      exact abs_le.2 ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
    have hrhs : 24 ≤ iccLpNorm ⊤ f := by
      have h1 := abs_eval_le_iccLpNorm_top (f := f) (x := 1)
        (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      simp only [f, eval_mul, eval_add, eval_X, eval_one, eval_ofNat] at h1
      norm_num at h1
      exact h1
    linarith
  exact ⟨hdeg, hzf, hcone, hmono, hroots, hlt⟩

end Papers.arxiv_1406_2843

end
