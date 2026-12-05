module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_1406_2233.Defs

import PaperLib.NumberTheory.LegendreSymbol.GaussSum

/-!
# Fekete Polynomials, Shifted Littlewood Companions, and Gauss's Modulus Identity

This module formalizes the definitions and exact algebraic and Gauss-sum identities on Fekete
polynomials from Section 5 of Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, lines 397–429).

For a natural number $p$ (specifically a prime $p$ in the source), the $p$-th Fekete polynomial is
$$f_p(z) := \sum_{k=1}^{p-1} \left(\frac{k}{p}\right) z^k \in \mathbb{C}[X],$$
expressed over all $p \in \mathbb{N}$ via the Jacobi symbol `jacobiSym k p` (which agrees
unconditionally with `legendreSym p k` whenever $p$ is prime via `legendreSym.to_jacobiSym`), and
its shifted companion $g_p(z) := f_p(z) / z$ is
$$g_p(z) := \sum_{k=0}^{p-2} \left(\frac{k+1}{p}\right) z^k \in \mathbb{C}[X].$$
We verify for all $p \in \mathbb{N}$ that $X \cdot g_p = f_p$, $f_p \notin \mathcal{L}_n$, and
$M_0(f_p) = M_0(g_p)$, and for every prime $p$ that $\deg f_p = p - 1$, $\deg g_p = p - 2$, and
$g_p \in \mathcal{L}_{p - 2}$. For every odd prime $p$, we establish $f_p(1) = 0$ and Gauss's
evaluation $|f_p(z_p^j)| = \sqrt{p}$ for $1 \le j \le p - 1$ where $z_p = \exp(2 \pi i / p)$,
together with explicit counterexamples showing that both identities fail at the even prime $p = 2$.

## Main declarations

- `feketePoly`, `feketePoly_def`, `feketePoly_eq_sum_legendreSym`, `coeff_feketePoly`,
  `coeff_feketePoly_of_prime`, `coeff_feketePoly_zero`, `eval_feketePoly`,
  `eval_feketePoly_of_prime`: the $p$-th Fekete polynomial
  $f_p(z) = \sum_{k=1}^{p-1} \left(\frac{k}{p}\right) z^k$ over $\mathbb{C}$ and its coefficient
  and evaluation API (including `legendreSym` specializations when `[Fact p.Prime]`).
- `shiftedFeketePoly`, `shiftedFeketePoly_def`, `shiftedFeketePoly_eq_sum_legendreSym`,
  `coeff_shiftedFeketePoly`, `coeff_shiftedFeketePoly_of_prime`, `X_mul_shiftedFeketePoly`,
  `eval_shiftedFeketePoly_eq_div`: the shifted Fekete polynomial
  $g_p(z) = \sum_{k=0}^{p-2} \left(\frac{k+1}{p}\right) z^k$ and the division identity
  $X \cdot g_p = f_p$ ($g_p(z) = f_p(z) / z$ for $z \ne 0$).
- `natDegree_feketePoly`, `natDegree_shiftedFeketePoly`,
  `coeff_shiftedFeketePoly_eq_one_or_neg_one`, `feketePoly_not_mem_littlewoodClass`,
  `shiftedFeketePoly_mem_littlewoodClass`, `mahlerMeasure_feketePoly`,
  `arcMahlerMeasure_feketePoly`: exact degrees $\deg f_p = p - 1$ and $\deg g_p = p - 2$,
  non-Littlewood status of $f_p$, membership $g_p \in \mathcal{L}_{p-2}$, and Mahler measure
  invariance $M_0(f_p, [0, 2\pi]) = M_0(g_p, [0, 2\pi])$.
- `eval_feketePoly_two_one`, `not_forall_prime_eval_feketePoly_one_eq_zero`,
  `not_forall_prime_norm_eval_feketePoly_root_eq_sqrt`: counterexamples at $p = 2$, where
  $f_2(X) = X$ gives $f_2(1) = 1 \ne 0$ and $|f_2(z_2^1)| = 1 \ne \sqrt{2}$.
- `eval_feketePoly_one`, `norm_eval_feketePoly_exp_pow`: repaired Gauss identities $f_p(1) = 0$ and
  $|f_p(\exp(2\pi i / p)^j)| = \sqrt{p}$ ($1 \le j \le p - 1$) for every odd prime $p$.

## Source correspondence

* `main.tex` (`arXiv:1406.2233v1`), Section 5:
  * Lines 403–415 (definition of $f_p$): `feketePoly`, `feketePoly_eq_sum_legendreSym`,
    `coeff_feketePoly`, `coeff_feketePoly_of_prime`, `coeff_feketePoly_zero`, `eval_feketePoly`,
    `eval_feketePoly_of_prime`.
  * Lines 415–417 ($g_p(z) := f_p(z)/z$, degree $p - 2$, Littlewood class membership, and equal
    Mahler measure): `shiftedFeketePoly`, `shiftedFeketePoly_eq_sum_legendreSym`,
    `X_mul_shiftedFeketePoly`, `eval_shiftedFeketePoly_eq_div`, `natDegree_feketePoly`,
    `natDegree_shiftedFeketePoly`, `coeff_shiftedFeketePoly_eq_one_or_neg_one`,
    `feketePoly_not_mem_littlewoodClass`, `shiftedFeketePoly_mem_littlewoodClass`,
    `mahlerMeasure_feketePoly`, `arcMahlerMeasure_feketePoly`.
  * Lines 426–429 (Gauss's identity $|f_p(z_p^j)| = p^{1/2}$ for $1 \le j \le p - 1$ and
    $f_p(1) = 0$): `eval_feketePoly_one`, `norm_eval_feketePoly_exp_pow`.
  * Lines 418–425 and 430–442 survey external asymptotic bounds from the literature as background
    comparison and are intentionally not axiomatized.

## Formalization notes

* Section 5 (`arXiv:1406.2233v1`, lines 403 and 426–428) introduces $f_p$ under the standing
  hypothesis "For a prime number $p$" and states without excluding $p = 2$ that
  $|f_p(z_p^j)| = p^{1/2}$ for $j = 1, \ldots, p - 1$ and $f_p(1) = 0$. At the prime $p = 2$,
  $f_2(z) = z$, so $f_2(1) = 1 \ne 0$ and $|f_2(z_2^1)| = |-1| = 1 \ne \sqrt{2}$
  (`eval_feketePoly_two_one`, `not_forall_prime_eval_feketePoly_one_eq_zero`,
  `not_forall_prime_norm_eval_feketePoly_root_eq_sqrt`). Both identities hold for every odd prime
  $p \ne 2$ (`eval_feketePoly_one`, `norm_eval_feketePoly_exp_pow`); see
  `Papers/arxiv-1406.2233/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial

/-- The `p`-th Fekete polynomial `f_p(X) = ∑_{k=1}^{p-1} (k / p) X^k` over `ℂ`, defined for all
`p : ℕ` via `jacobiSym k p` (which equals `legendreSym p k` whenever `p` is prime). -/
noncomputable def feketePoly (p : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc 1 (p - 1), C (jacobiSym k p : ℂ) * X ^ k

/-- Defining sum formula for `feketePoly`. -/
theorem feketePoly_def (p : ℕ) :
    feketePoly p = ∑ k ∈ Finset.Icc 1 (p - 1), C (jacobiSym k p : ℂ) * X ^ k := by
  rfl

/-- For prime `p`, `feketePoly p` is the Legendre-symbol sum
`∑ k ∈ Finset.Icc 1 (p - 1), C (legendreSym p k : ℂ) * X ^ k`. -/
theorem feketePoly_eq_sum_legendreSym (p : ℕ) [Fact p.Prime] :
    feketePoly p = ∑ k ∈ Finset.Icc 1 (p - 1), C (legendreSym p k : ℂ) * X ^ k := by
  simp_rw [feketePoly_def, ← jacobiSym.legendreSym.to_jacobiSym]

/-- Coefficient formula for `feketePoly`. -/
@[simp, grind =]
theorem coeff_feketePoly (p k : ℕ) :
    (feketePoly p).coeff k = if 1 ≤ k ∧ k ≤ p - 1 then (jacobiSym k p : ℂ) else 0 := by
  simp [feketePoly_def, coeff_X_pow, Finset.mem_Icc]

/-- Coefficient formula for `feketePoly` in terms of `legendreSym` when `p` is prime. -/
theorem coeff_feketePoly_of_prime (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (feketePoly p).coeff k = if 1 ≤ k ∧ k ≤ p - 1 then (legendreSym p k : ℂ) else 0 := by
  rw [coeff_feketePoly, ← jacobiSym.legendreSym.to_jacobiSym]

/-- The constant term of `feketePoly` is `0`. -/
@[grind =]
theorem coeff_feketePoly_zero (p : ℕ) : (feketePoly p).coeff 0 = 0 := by
  simp

/-- Pointwise evaluation formula for `feketePoly` at any `z : ℂ`. -/
theorem eval_feketePoly (p : ℕ) (z : ℂ) :
    (feketePoly p).eval z = ∑ k ∈ Finset.Icc 1 (p - 1), (jacobiSym k p : ℂ) * z ^ k := by
  simp [feketePoly_def, eval_finsetSum]

/-- Pointwise evaluation formula for `feketePoly` in terms of `legendreSym` when `p` is
prime. -/
theorem eval_feketePoly_of_prime (p : ℕ) [Fact p.Prime] (z : ℂ) :
    (feketePoly p).eval z = ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p k : ℂ) * z ^ k := by
  simp_rw [eval_feketePoly, ← jacobiSym.legendreSym.to_jacobiSym]

/-- The shifted Fekete polynomial `g_p(X) = ∑_{k=0}^{p-2} ((k + 1) / p) X^k` over `ℂ`, defined for
all `p : ℕ` via `jacobiSym (k + 1) p` and satisfying `X * g_p = f_p`. -/
noncomputable def shiftedFeketePoly (p : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (p - 1), C (jacobiSym (k + 1) p : ℂ) * X ^ k

/-- Defining sum formula for `shiftedFeketePoly`. -/
theorem shiftedFeketePoly_def (p : ℕ) :
    shiftedFeketePoly p = ∑ k ∈ Finset.range (p - 1), C (jacobiSym (k + 1) p : ℂ) * X ^ k := by
  rfl

/-- For prime `p`, `shiftedFeketePoly p` is the Legendre-symbol sum
`∑ k ∈ Finset.range (p - 1), C (legendreSym p (k + 1) : ℂ) * X ^ k`. -/
theorem shiftedFeketePoly_eq_sum_legendreSym (p : ℕ) [Fact p.Prime] :
    shiftedFeketePoly p = ∑ k ∈ Finset.range (p - 1), C (legendreSym p (k + 1) : ℂ) * X ^ k := by
  simp_rw [shiftedFeketePoly_def, ← jacobiSym.legendreSym.to_jacobiSym]

/-- Coefficient formula for `shiftedFeketePoly`. -/
@[simp, grind =]
theorem coeff_shiftedFeketePoly (p k : ℕ) :
    (shiftedFeketePoly p).coeff k = if k < p - 1 then (jacobiSym (k + 1) p : ℂ) else 0 := by
  simp [shiftedFeketePoly_def, coeff_X_pow]

/-- Coefficient formula for `shiftedFeketePoly` in terms of `legendreSym` when `p` is
prime. -/
theorem coeff_shiftedFeketePoly_of_prime (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (shiftedFeketePoly p).coeff k = if k < p - 1 then (legendreSym p (k + 1) : ℂ) else 0 := by
  rw [coeff_shiftedFeketePoly, ← jacobiSym.legendreSym.to_jacobiSym]

/-- Exact polynomial factorization `X * shiftedFeketePoly p = feketePoly p`. -/
@[simp, grind =]
theorem X_mul_shiftedFeketePoly (p : ℕ) : X * shiftedFeketePoly p = feketePoly p := by
  ext k
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_shiftedFeketePoly, coeff_feketePoly]
    by_cases hk : k < p - 1
    · have hk' : 1 ≤ k + 1 ∧ k + 1 ≤ p - 1 := ⟨by omega, by omega⟩
      simp [hk, hk']
    · simp [hk]

/-- For any nonzero `z : ℂ`, `shiftedFeketePoly p` evaluates to `(feketePoly p).eval z / z`. -/
theorem eval_shiftedFeketePoly_eq_div (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (shiftedFeketePoly p).eval z = (feketePoly p).eval z / z := by
  rw [← X_mul_shiftedFeketePoly p, eval_mul, eval_X, mul_div_cancel_left₀ _ hz]

private lemma legendreSym_natCast_ne_zero_of_prime {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k)
    (hk2 : k ≤ p - 1) : (legendreSym p k : ℂ) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hk_lt : k < p := Nat.lt_of_le_pred hp.pos hk2
  have hzk : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk1 hk_lt
  exact Int.cast_ne_zero.mpr ((legendreSym.eq_zero_iff p k).not.mpr hzk)

/-- For every prime `p`, the degree of `feketePoly p` is `p - 1`. -/
@[simp, grind =]
theorem natDegree_feketePoly (p : ℕ) [Fact p.Prime] : (feketePoly p).natDegree = p - 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
  · rw [coeff_feketePoly_of_prime, ite_eq_right (by omega)]
  · rw [coeff_feketePoly_of_prime, ite_eq_left ⟨by omega, le_rfl⟩]
    exact legendreSym_natCast_ne_zero_of_prime (p := p) (k := p - 1) (by omega) le_rfl

/-- For every prime `p`, the degree of `shiftedFeketePoly p` is `p - 2`. -/
@[simp, grind =]
theorem natDegree_shiftedFeketePoly (p : ℕ) [Fact p.Prime] :
    (shiftedFeketePoly p).natDegree = p - 2 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
  · rw [coeff_shiftedFeketePoly_of_prime, ite_eq_right (by omega)]
  · rw [coeff_shiftedFeketePoly_of_prime, ite_eq_left (by omega)]
    exact_mod_cast legendreSym_natCast_ne_zero_of_prime (p := p) (k := p - 2 + 1)
      (by omega) (by omega)

/-- For every prime `p`, every coefficient of `shiftedFeketePoly p` up to its degree `p - 2` is
`1` or `-1` (so `shiftedFeketePoly p` is a Littlewood polynomial of degree `p - 2`). -/
theorem coeff_shiftedFeketePoly_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] {k : ℕ}
    (hk : k ≤ p - 2) :
    (shiftedFeketePoly p).coeff k = 1 ∨ (shiftedFeketePoly p).coeff k = -1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [coeff_shiftedFeketePoly_of_prime, ite_eq_left (by omega)]
  have hzk : (((k + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rcases legendreSym.eq_one_or_neg_one p hzk with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

private lemma mahlerMeasure_X : (X : ℂ[X]).mahlerMeasure = 1 := by
  simpa using mahlerMeasure_X_sub_C (0 : ℂ)

/-- Since `feketePoly p` has constant coefficient `0`, it is never a Littlewood polynomial. -/
theorem feketePoly_not_mem_littlewoodClass (p n : ℕ) :
    feketePoly p ∉ littlewoodClass n := by
  intro h
  rw [mem_littlewoodClass] at h
  have h0 := h.2 0 (Nat.zero_le n)
  rw [coeff_feketePoly_zero] at h0
  rcases h0 with h1 | hm1
  · exact zero_ne_one h1
  · norm_num at hm1

/-- For every prime `p`, the shifted Fekete polynomial `shiftedFeketePoly p` belongs to
`littlewoodClass (p - 2)`. -/
theorem shiftedFeketePoly_mem_littlewoodClass (p : ℕ) [Fact p.Prime] :
    shiftedFeketePoly p ∈ littlewoodClass (p - 2) :=
  mem_littlewoodClass.mpr
    ⟨natDegree_shiftedFeketePoly p, fun _ hk ↦ coeff_shiftedFeketePoly_eq_one_or_neg_one p hk⟩

/-- The Fekete polynomial `feketePoly p` and its shifted companion `shiftedFeketePoly p` have the
same Mahler measure. -/
@[simp, grind =]
theorem mahlerMeasure_feketePoly (p : ℕ) :
    (feketePoly p).mahlerMeasure = (shiftedFeketePoly p).mahlerMeasure := by
  rw [← X_mul_shiftedFeketePoly p, mahlerMeasure_mul, mahlerMeasure_X, one_mul]

/-- The Fekete polynomial `feketePoly p` and its shifted companion `shiftedFeketePoly p` have the
same full-circle Mahler measure `M_0(·, [0, 2π])`. -/
theorem arcMahlerMeasure_feketePoly (p : ℕ) :
    arcMahlerMeasure (feketePoly p) 0 (2 * Real.pi) =
      arcMahlerMeasure (shiftedFeketePoly p) 0 (2 * Real.pi) := by
  rw [arcMahlerMeasure_zero_two_pi, arcMahlerMeasure_zero_two_pi, mahlerMeasure_feketePoly]

/-- At the even prime `p = 2`, `feketePoly 2 = X` evaluates at `1` to `1`. -/
theorem eval_feketePoly_two_one : (feketePoly 2).eval 1 = 1 := by
  rw [eval_feketePoly]
  simp

/-- Not every prime `p` satisfies `(feketePoly p).eval 1 = 0`: the prime `p = 2` is a
counterexample. -/
theorem not_forall_prime_eval_feketePoly_one_eq_zero :
    ¬ ∀ (p : ℕ), p.Prime → (feketePoly p).eval 1 = 0 := by
  intro h
  have h2 := h 2 Nat.prime_two
  rw [eval_feketePoly_two_one] at h2
  exact one_ne_zero h2

/-- Not every prime `p` satisfies Gauss's root-of-unity modulus formula `|f_p(z_p^j)| = √p` for
`1 ≤ j ≤ p - 1`: at `p = 2` and `j = 1`, `‖(feketePoly 2).eval (exp(2πi / 2)^1)‖ = 1 ≠ √2`. -/
theorem not_forall_prime_norm_eval_feketePoly_root_eq_sqrt :
    ¬ ∀ (p : ℕ), p.Prime → ∀ j ∈ Finset.Icc 1 (p - 1),
      ‖(feketePoly p).eval (Complex.exp (2 * Real.pi * Complex.I / p) ^ j)‖ = Real.sqrt p := by
  intro h
  have h2 := h 2 Nat.prime_two 1 (by simp)
  have heval : (feketePoly 2).eval (Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ 1) =
      Complex.exp (Real.pi * Complex.I) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [eval_feketePoly_of_prime]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      legendreSym.at_one, Int.cast_one, pow_one, one_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [heval, Complex.exp_pi_mul_I, norm_neg, norm_one] at h2
  have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h2
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

private lemma sum_Icc_eq_sum_zmod {p : ℕ} [Fact p.Prime] (g : ℕ → ℂ) (hg0 : g 0 = 0) :
    ∑ k ∈ Finset.Icc 1 (p - 1), g k = ∑ y : ZMod p, g y.val := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbij : ∑ y : ZMod p, g y.val = ∑ k ∈ Finset.range p, g k := by
    refine Finset.sum_bij (fun (y : ZMod p) _ ↦ y.val) (fun y _ ↦ Finset.mem_range.mpr y.val_lt)
      (fun y₁ _ y₂ _ h ↦ ZMod.val_injective p h) (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩)
      (fun _ _ ↦ rfl)
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  rw [hbij]
  have hr : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have := hp.pos
    omega
  rw [hr, Finset.sum_insert (by simp), hg0, zero_add]

/-- For every odd prime `p`, the Fekete polynomial vanishes at `1`: `(feketePoly p).eval 1 = 0`. -/
theorem eval_feketePoly_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (feketePoly p).eval 1 = 0 := by
  rw [eval_feketePoly_of_prime]
  simp only [one_pow, mul_one]
  rw [sum_Icc_eq_sum_zmod (fun k ↦ (legendreSym p k : ℂ)) (by simp)]
  have hsum : ∑ y : ZMod p, quadraticChar (ZMod p) y = 0 :=
    quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])
  have hcast : (∑ y : ZMod p, (legendreSym p y.val : ℂ)) =
      ((∑ y : ZMod p, quadraticChar (ZMod p) y : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun y _ ↦ congrArg Int.cast ?_
    change quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p) = quadraticChar (ZMod p) y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, hsum, Int.cast_zero]

/-- **Gauss's modulus identity for Fekete polynomials**: for every odd prime `p` and every
`j ∈ {1, …, p - 1}`, the Fekete polynomial `feketePoly p` evaluated at the `p`-th root of unity
`exp(2πi / p)^j` has modulus `√p`. -/
theorem norm_eval_feketePoly_exp_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (p - 1)) :
    ‖(feketePoly p).eval (Complex.exp (2 * Real.pi * Complex.I / p) ^ j)‖ = Real.sqrt p := by
  have hprime : p.Prime := Fact.out
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  rw [Finset.mem_Icc] at hj
  have hj_zmod : ((j : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hj.1 (Nat.lt_of_le_pred hprime.pos hj.2)
  have heval : (feketePoly p).eval (Complex.exp (2 * Real.pi * Complex.I / p) ^ j) =
      ∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((j : ZMod p) * y) := by
    rw [eval_feketePoly_of_prime,
      sum_Icc_eq_sum_zmod
        (fun k ↦ (legendreSym p k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / p) ^ j) ^ k)
        (by simp)]
    refine Finset.sum_congr rfl fun y _ ↦ congrArg ((legendreSym p y.val : ℂ) * ·) ?_
    have hy : (j : ZMod p) * y = (((j * y.val : ℕ) : ℤ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hy, ZMod.stdAddChar_coe, ← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hg := ZMod.sum_legendreSym_mul_stdAddChar_prime_eq (p := p) (a := j) hp hj_zmod
  rw [Int.cast_natCast] at hg
  rw [heval, hg, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  have hleg : ‖(legendreSym p j : ℂ)‖ = 1 := by
    rcases legendreSym.eq_one_or_neg_one p hj_zmod with h | h <;> simp [h]
  rw [hleg, one_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg p)]

end Papers.arxiv_1406_2233
