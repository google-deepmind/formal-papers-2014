module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Roberto B. Corcino,
   "More Properties on Multi Poly-Euler Polynomials", arXiv:1401.6271 (v3),
   https://arxiv.org/abs/1401.6271, Boletin de la Sociedad Matematica Mexicana 21(2) (2015),
   149-162, doi:10.1007/s40590-015-0061-y. Original paper copyright (c) 2014 Hassan Jolany and
   Roberto B. Corcino, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_6271.GenPolyEuler

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Multi Poly-Euler Polynomials

This module formalizes Definition 3.1, the specializations on lines 315–318, and Theorems 3.2–3.4
of Section 3 of Hassan Jolany and Roberto B. Corcino, *More Properties on Multi Poly-Euler
Polynomials* (`arXiv:1401.6271v3`):

- Exponential generating series `multiGenPolyEulerSeries` and polynomials `multiGenPolyEuler`
  (`E_n^{(k₁, …, kᵣ)}(x; a, b, c)`), together with the specializations `multiPolyEuler`,
  `multiGenPolyEulerTwo`, and `multiGenPolyEulerNum`.
- Binomial expansion in terms of generalized multi poly-Euler numbers, rescaling relation to
  `multiPolyEuler`, differentiation (`HasDerivAt` and `deriv`), and the addition formula
  (Theorems 3.2 and 3.3).
- Analysis of the explicit formula in Theorem 3.4: proof that the unguarded infinite sum over weak
  compositions / `s ≥ 0` in Equation (17) diverges for `r ≥ 1` (e.g. `r = 1, n = 1, k₁ = 0,
  x = 0, a = 1, b = e, c = e`, where Lean's totalized `tsum` gives `0 ≠ 1`), and the exact finite
  explicit formula `multiGenPolyEuler_eq_repaired`.

## Main declarations

- `Papers.«arxiv-1401.6271».multiGenPolyEulerSeries`, `Papers.«arxiv-1401.6271».multiGenPolyEuler`,
  `Papers.«arxiv-1401.6271».multiPolyEulerSeries`, `Papers.«arxiv-1401.6271».multiPolyEuler`,
  `Papers.«arxiv-1401.6271».multiGenPolyEulerTwoSeries`,
  `Papers.«arxiv-1401.6271».multiGenPolyEulerTwo`,
  `Papers.«arxiv-1401.6271».multiGenPolyEulerNumSeries`,
  `Papers.«arxiv-1401.6271».multiGenPolyEulerNum`: definitions and specialization API.
- `Papers.«arxiv-1401.6271».multiGenPolyEuler_eq_sum_multiGenPolyEulerNum`: binomial expansion in
  terms of generalized multi poly-Euler numbers.
- `Papers.«arxiv-1401.6271».multiGenPolyEuler_rescaling_paper_counterexample`,
  `Papers.«arxiv-1401.6271».multiGenPolyEulerSeries_eq_rescale_multiPolyEulerSeries`,
  `Papers.«arxiv-1401.6271».multiGenPolyEuler_eq_mul_multiPolyEuler`: counterexample to the spurious
  factor `r` in Theorem 3.2(ii) and repaired rescaling identity connecting `multiGenPolyEuler` and
  `multiPolyEuler`.
- `Papers.«arxiv-1401.6271».hasDerivAt_multiGenPolyEuler`,
  `Papers.«arxiv-1401.6271».deriv_multiGenPolyEuler`: derivative identity with respect to `x`.
- `Papers.«arxiv-1401.6271».multiGenPolyEuler_add`: addition formula for `multiGenPolyEuler`.
- `Papers.«arxiv-1401.6271».multiGenPolyEuler_paper_not_summable`,
  `Papers.«arxiv-1401.6271».multiGenPolyEuler_paper_tsum_ne`,
  `Papers.«arxiv-1401.6271».multiGenPolyEuler_eq_repaired`: divergence counterexample and repaired
  explicit finite formula for `multiGenPolyEuler`.

## Source correspondence

Corresponds to Section 3 (Definition 3.1 through Theorem 3.4) of
`main.tex` (`arXiv:1401.6271v3`):
- Definition 3.1 (Eq. (15), lines 306–318): `multiGenPolyEulerSeries`,
  `multiGenPolyEuler`, `multiPolyEuler`, `multiGenPolyEulerTwo`, `multiGenPolyEulerNum`.
- Theorem 3.2 (parts (i)–(ii) unnumbered, part (iii) is Eq. (16), lines 324–331):
  `multiGenPolyEuler_eq_sum_multiGenPolyEulerNum`,
  `multiGenPolyEuler_rescaling_paper_counterexample`,
  `multiGenPolyEulerSeries_eq_rescale_multiPolyEulerSeries`,
  `multiGenPolyEuler_eq_mul_multiPolyEuler`, `hasDerivAt_multiGenPolyEuler`,
  `deriv_multiGenPolyEuler`.
- Theorem 3.3 (lines 336–351): `multiGenPolyEuler_add`.
- Theorem 3.4 (Eq. (17), lines 357–391): `multiGenPolyEuler_paper_not_summable`,
  `multiGenPolyEuler_paper_tsum_ne`, `multiGenPolyEuler_eq_repaired`.

## Formalization notes

1. In Theorem 3.2(ii) (unnumbered second display, line 328 of
   `main.tex`), the rescaled argument is printed as
   `(r x ln c + ln a) / (ln a + ln b)`; because `E_n^{(k₁, …, kᵣ)}(y)` already multiplies `y` by
   `r` in its exponential generating function `e^{r y t}`, the extra factor `r` produces
   `r^2 x ln c` instead of `r x ln c` for `r ≥ 2` (at `r = 2, k = (0, 0), n = 3, x = 1, a = 1,
   b = e, c = e`, `6 ≠ 12`, `multiGenPolyEuler_rescaling_paper_counterexample`). The repaired
   argument is `(x ln c + ln a) / (ln a + ln b)` (`multiGenPolyEuler_eq_mul_multiPolyEuler`).
2. In Theorem 3.4 (Equation (17), lines 357–391 of `main.tex`),
   `(1 + (ab)^t)^{-r}` is expanded via the divergent geometric power series
   `(∑_{n ≥ 0} (-1)^n (ab)^{nt})^r`, yielding an infinite sum over weak compositions
   `c₁ + c₂ + … = r` (`s = c₁ + 2c₂ + … ≥ 0`) whose `s`-th summand
   `(-1)^s C(r + s - 1, s) (s ln(ab) + r ln a)^i` does not converge to `0` for `r ≥ 1` (e.g. at
   `r = 1, n = 1, k₁ = 0, x = 0, a = 1, b = e, c = e`, Lean's totalized `tsum` evaluates to `0`
   whereas `E_1^{(0)}(0; 1, e, e) = 1`). Expanding
   `(1 + (ab)^T)^{-r} = 2^{-r} ∑_{q=0}^i (-1/2)^q C(r + q - 1, q) ((ab)^T - 1)^q` up to degree `i`
   yields an exact finite formula (`multiGenPolyEuler_eq_repaired`).
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

/-! ### Definitions and Specializations -/

section MultiPolyEulerDefs

/-- Exponential generating series `2 Li_{(k₁, …, kᵣ)}(1 - (ab)^{-t}) c^{rxt} / (a^{-t} + b^t)^r`
for the generalized multi poly-Euler polynomials `E_n^{(k₁, …, kᵣ)}(x; a, b, c)`. -/
noncomputable def multiGenPolyEulerSeries {r : ℕ} (k : Fin r → ℤ) (x a b c : ℝ) : ℝ⟦X⟧ :=
  2 * formalMultiplePolylog k
      (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
    PowerSeries.rescale ((r : ℝ) * x * Real.log c) (PowerSeries.exp ℝ) *
    ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r

/-- Explicit defining formula for `multiGenPolyEulerSeries`. -/
theorem multiGenPolyEulerSeries_def {r : ℕ} (k : Fin r → ℤ) (x a b c : ℝ) :
    multiGenPolyEulerSeries k x a b c =
      2 * formalMultiplePolylog k
          (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale ((r : ℝ) * x * Real.log c) (PowerSeries.exp ℝ) *
        ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r := by
  unfold multiGenPolyEulerSeries; rfl

/-- Three-parameter generalized multi poly-Euler polynomial `E_n^{(k₁, …, kᵣ)}(x; a, b, c)`. -/
noncomputable def multiGenPolyEuler {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b c : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (multiGenPolyEulerSeries k x a b c)

/-- Explicit defining formula for `multiGenPolyEuler`. -/
theorem multiGenPolyEuler_def {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b c : ℝ) :
    multiGenPolyEuler k n x a b c =
      (n.factorial : ℝ) * PowerSeries.coeff n (multiGenPolyEulerSeries k x a b c) := by
  unfold multiGenPolyEuler; rfl

/-- Exponential generating series for the standard multi poly-Euler polynomials
`E_n^{(k₁, …, kᵣ)}(x) = E_n^{(k₁, …, kᵣ)}(x; 1, e, e)`. -/
noncomputable def multiPolyEulerSeries {r : ℕ} (k : Fin r → ℤ) (x : ℝ) : ℝ⟦X⟧ :=
  multiGenPolyEulerSeries k x 1 (Real.exp 1) (Real.exp 1)

/-- Explicit defining formula for `multiPolyEulerSeries`. -/
theorem multiPolyEulerSeries_def {r : ℕ} (k : Fin r → ℤ) (x : ℝ) :
    multiPolyEulerSeries k x = multiGenPolyEulerSeries k x 1 (Real.exp 1) (Real.exp 1) := by
  unfold multiPolyEulerSeries; rfl

/-- Standard multi poly-Euler polynomial `E_n^{(k₁, …, kᵣ)}(x) = E_n^{(k₁, …, kᵣ)}(x; 1, e, e)`. -/
noncomputable def multiPolyEuler {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  multiGenPolyEuler k n x 1 (Real.exp 1) (Real.exp 1)

/-- Explicit defining formula for `multiPolyEuler`. -/
theorem multiPolyEuler_def {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x : ℝ) :
    multiPolyEuler k n x = multiGenPolyEuler k n x 1 (Real.exp 1) (Real.exp 1) := by
  unfold multiPolyEuler; rfl

/-- Exponential generating series for the two-parameter generalized multi poly-Euler polynomials
`E_n^{(k₁, …, kᵣ)}(x; a, b) = E_n^{(k₁, …, kᵣ)}(x; a, b, e)`. -/
noncomputable def multiGenPolyEulerTwoSeries {r : ℕ} (k : Fin r → ℤ) (x a b : ℝ) : ℝ⟦X⟧ :=
  multiGenPolyEulerSeries k x a b (Real.exp 1)

/-- Explicit defining formula for `multiGenPolyEulerTwoSeries`. -/
theorem multiGenPolyEulerTwoSeries_def {r : ℕ} (k : Fin r → ℤ) (x a b : ℝ) :
    multiGenPolyEulerTwoSeries k x a b = multiGenPolyEulerSeries k x a b (Real.exp 1) := by
  unfold multiGenPolyEulerTwoSeries; rfl

/-- Two-parameter generalized multi poly-Euler polynomial
`E_n^{(k₁, …, kᵣ)}(x; a, b) = E_n^{(k₁, …, kᵣ)}(x; a, b, e)`. -/
noncomputable def multiGenPolyEulerTwo {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b : ℝ) : ℝ :=
  multiGenPolyEuler k n x a b (Real.exp 1)

/-- Explicit defining formula for `multiGenPolyEulerTwo`. -/
theorem multiGenPolyEulerTwo_def {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b : ℝ) :
    multiGenPolyEulerTwo k n x a b = multiGenPolyEuler k n x a b (Real.exp 1) := by
  unfold multiGenPolyEulerTwo; rfl

/-- Exponential generating series for the two-parameter generalized multi poly-Euler numbers
`E_n^{(k₁, …, kᵣ)}(a, b)`. -/
noncomputable def multiGenPolyEulerNumSeries {r : ℕ} (k : Fin r → ℤ) (a b : ℝ) : ℝ⟦X⟧ :=
  2 * formalMultiplePolylog k
      (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
    ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r

/-- Explicit defining formula for `multiGenPolyEulerNumSeries`. -/
theorem multiGenPolyEulerNumSeries_def {r : ℕ} (k : Fin r → ℤ) (a b : ℝ) :
    multiGenPolyEulerNumSeries k a b =
      2 * formalMultiplePolylog k
          (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
        ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r := by
  unfold multiGenPolyEulerNumSeries; rfl

/-- Two-parameter generalized multi poly-Euler number `E_n^{(k₁, …, kᵣ)}(a, b)`. -/
noncomputable def multiGenPolyEulerNum {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (a b : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (multiGenPolyEulerNumSeries k a b)

/-- Explicit defining formula for `multiGenPolyEulerNum`. -/
theorem multiGenPolyEulerNum_def {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (a b : ℝ) :
    multiGenPolyEulerNum k n a b =
      (n.factorial : ℝ) * PowerSeries.coeff n (multiGenPolyEulerNumSeries k a b) := by
  unfold multiGenPolyEulerNum; rfl

/-- Coefficient of `multiGenPolyEulerSeries` in terms of `multiGenPolyEuler`. -/
theorem coeff_multiGenPolyEulerSeries {r : ℕ} (k : Fin r → ℤ) (x a b c : ℝ) (n : ℕ) :
    PowerSeries.coeff n (multiGenPolyEulerSeries k x a b c) =
      multiGenPolyEuler k n x a b c / (n.factorial : ℝ) := by
  rw [multiGenPolyEuler_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Coefficient of `multiGenPolyEulerNumSeries` in terms of `multiGenPolyEulerNum`. -/
theorem coeff_multiGenPolyEulerNumSeries {r : ℕ} (k : Fin r → ℤ) (a b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (multiGenPolyEulerNumSeries k a b) =
      multiGenPolyEulerNum k n a b / (n.factorial : ℝ) := by
  rw [multiGenPolyEulerNum_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

@[simp]
theorem multiGenPolyEulerSeries_zero_x {r : ℕ} (k : Fin r → ℤ) (a b c : ℝ) :
    multiGenPolyEulerSeries k 0 a b c = multiGenPolyEulerNumSeries k a b := by
  rw [multiGenPolyEulerSeries_def, multiGenPolyEulerNumSeries_def]; simp

@[simp]
theorem multiGenPolyEuler_zero_x {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (a b c : ℝ) :
    multiGenPolyEuler k n 0 a b c = multiGenPolyEulerNum k n a b := by
  rw [multiGenPolyEuler_def, multiGenPolyEulerNum_def, multiGenPolyEulerSeries_zero_x]

@[simp]
theorem multiGenPolyEulerTwo_zero_x {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (a b : ℝ) :
    multiGenPolyEulerTwo k n 0 a b = multiGenPolyEulerNum k n a b := by
  rw [multiGenPolyEulerTwo_def, multiGenPolyEuler_zero_x]

@[simp]
theorem multiGenPolyEulerSeries_one (k : Fin 1 → ℤ) (x a b c : ℝ) :
    multiGenPolyEulerSeries k x a b c = genPolyEulerSeries (k 0) x a b c := by
  rw [multiGenPolyEulerSeries_def, genPolyEulerSeries_def]; simp

@[simp]
theorem multiGenPolyEuler_one (k : Fin 1 → ℤ) (n : ℕ) (x a b c : ℝ) :
    multiGenPolyEuler k n x a b c = genPolyEuler (k 0) n x a b c := by
  rw [multiGenPolyEuler_def, genPolyEuler_def, multiGenPolyEulerSeries_one]

@[simp]
theorem multiGenPolyEulerSeries_zero_len (k : Fin 0 → ℤ) (x a b c : ℝ) :
    multiGenPolyEulerSeries k x a b c = 2 := by
  rw [multiGenPolyEulerSeries_def]; simp

@[simp]
theorem multiGenPolyEuler_zero_len_zero (k : Fin 0 → ℤ) (x a b c : ℝ) :
    multiGenPolyEuler k 0 x a b c = 2 := by
  rw [multiGenPolyEuler_def, multiGenPolyEulerSeries_zero_len,
    PowerSeries.coeff_zero_eq_constantCoeff, ← map_ofNat PowerSeries.C 2,
    PowerSeries.constantCoeff_C]
  simp

@[simp]
theorem multiGenPolyEuler_zero_len_succ (k : Fin 0 → ℤ) (n : ℕ) (x a b c : ℝ) :
    multiGenPolyEuler k (n + 1) x a b c = 0 := by
  rw [multiGenPolyEuler_def, multiGenPolyEulerSeries_zero_len, ← map_ofNat PowerSeries.C 2,
    PowerSeries.coeff_C]
  simp

/-- Explicit formula for `multiPolyEulerSeries k x`. -/
theorem multiPolyEulerSeries_eq {r : ℕ} (k : Fin r → ℤ) (x : ℝ) :
    multiPolyEulerSeries k x =
      2 * formalMultiplePolylog k (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale ((r : ℝ) * x) (PowerSeries.exp ℝ) *
        ((1 + PowerSeries.exp ℝ)⁻¹) ^ r := by
  rw [multiPolyEulerSeries_def, multiGenPolyEulerSeries_def]; simp

end MultiPolyEulerDefs

/-! ### Theorems 3.2 and 3.3: Binomial, Rescaling, Derivative, and Addition Identities -/

section MultiPolyEulerIdentities

private lemma constantCoeff_rescale_exp_add_rescale_exp_multi (a b : ℝ) :
    PowerSeries.constantCoeff
      (PowerSeries.rescale a (PowerSeries.exp ℝ) +
        PowerSeries.rescale b (PowerSeries.exp ℝ)) = 2 := by
  rw [map_add, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_exp]
  norm_num

private lemma constantCoeff_one_add_rescale_exp_multi (c : ℝ) :
    PowerSeries.constantCoeff (1 + PowerSeries.rescale c (PowerSeries.exp ℝ)) = 2 := by
  rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  norm_num

private lemma rescale_add_exp_inv_eq_multi (a b : ℝ) :
    (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ =
      PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
        (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ)) ≠ 0 := by
    rw [constantCoeff_rescale_exp_add_rescale_exp_multi]; norm_num
  have hc2 : PowerSeries.constantCoeff
      (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) ≠ 0 := by
    rw [constantCoeff_one_add_rescale_exp_multi]; norm_num
  have hfac :
      PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
        PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) =
      PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) *
        (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) := by
    rw [mul_add, mul_one, PowerSeries.exp_mul_exp_eq_exp_add]
    have hadd : -Real.log a + (Real.log a + Real.log b) = Real.log b := by ring
    rw [hadd]
  have hmul :
      (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
          (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ)) = 1 := by
    rw [hfac]
    calc
      (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
          (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) *
          (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) *
            (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)))
        = (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ)) *
            ((1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ)) *
              (1 + PowerSeries.rescale (Real.log a + Real.log b) (PowerSeries.exp ℝ))⁻¹) := by
            ring
      _ = 1 := by
            have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.exp ℝ) = 1 := by
              rw [PowerSeries.rescale_zero]
              simp [PowerSeries.constantCoeff_exp]
            rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, h0,
              PowerSeries.mul_inv_cancel _ hc2, mul_one]
  exact (PowerSeries.inv_eq_iff_mul_eq_one hc1).mpr hmul

/-- **Binomial expansion in terms of generalized multi poly-Euler numbers** (Theorem 3.2(i),
line 327 of `main.tex`):
`E_n^{(k₁, …, kᵣ)}(x; a, b, c)` equals
`∑_{i=0}^n C(n, i) (r ln c)^{n - i} E_i^{(k₁, …, kᵣ)}(a, b) x^{n - i}`. -/
theorem multiGenPolyEuler_eq_sum_multiGenPolyEulerNum {r : ℕ} (k : Fin r → ℤ) (n : ℕ)
    (x a b c : ℝ) :
    multiGenPolyEuler k n x a b c =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n - i) *
          multiGenPolyEulerNum k i a b * x ^ (n - i) := by
  have hser :
      multiGenPolyEulerSeries k x a b c =
        multiGenPolyEulerNumSeries k a b *
          PowerSeries.rescale ((r : ℝ) * x * Real.log c) (PowerSeries.exp ℝ) := by
    rw [multiGenPolyEulerSeries_def, multiGenPolyEulerNumSeries_def]
    ring
  rw [multiGenPolyEuler_def, hser, factorial_mul_coeff_mul_rescale_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiGenPolyEulerNum_def, mul_pow, mul_pow]
  ring

/-- **Repaired generating-series rescaling identity** for `multiGenPolyEulerSeries`
(Theorem 3.2(ii), line 328 of `main.tex`, replacing the
spurious `r` factor in `r x ln c` with `(x ln c + ln a) / (ln a + ln b)`):
`multiGenPolyEulerSeries k x a b c` equals `rescale (ln a + ln b)` applied to
`multiPolyEulerSeries k ((x ln c + ln a) / (ln a + ln b))` whenever
`Real.log a + Real.log b ≠ 0`. -/
theorem multiGenPolyEulerSeries_eq_rescale_multiPolyEulerSeries {r : ℕ} (k : Fin r → ℤ) (x : ℝ)
    {a b c : ℝ} (hlog : Real.log a + Real.log b ≠ 0) :
    multiGenPolyEulerSeries k x a b c =
      PowerSeries.rescale (Real.log a + Real.log b)
        (multiPolyEulerSeries k ((x * Real.log c + Real.log a) /
          (Real.log a + Real.log b))) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  have hinv_res :
      PowerSeries.rescale L ((1 + PowerSeries.exp ℝ)⁻¹) =
        (1 + PowerSeries.rescale L (PowerSeries.exp ℝ))⁻¹ := by
    have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
    have hc2 : PowerSeries.constantCoeff (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) ≠ 0 := by
      rw [constantCoeff_one_add_rescale_exp_multi]; norm_num
    have hmul :
        PowerSeries.rescale L ((1 + PowerSeries.exp ℝ)⁻¹) *
          (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) = 1 := by
      have hr : (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) =
          PowerSeries.rescale L (1 + PowerSeries.exp ℝ) := by simp
      rw [hr, ← map_mul, mul_comm, PowerSeries.mul_inv_cancel _ hc1, map_one]
    exact ((PowerSeries.inv_eq_iff_mul_eq_one hc2).mpr hmul).symm
  have hexp_res :
      PowerSeries.rescale L (PowerSeries.rescale ((r : ℝ) * α) (PowerSeries.exp ℝ)) =
        PowerSeries.rescale ((r : ℝ) * x * Real.log c) (PowerSeries.exp ℝ) *
          (PowerSeries.rescale (Real.log a) (PowerSeries.exp ℝ)) ^ r := by
    rw [PowerSeries.rescale_rescale, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp,
      PowerSeries.rescale_rescale, PowerSeries.exp_mul_exp_eq_exp_add]
    have harg : (r : ℝ) * α * L = (r : ℝ) * x * Real.log c + (r : ℝ) * Real.log a := by
      calc
        (r : ℝ) * α * L = (r : ℝ) * (α * L) := by ring
        _ = (r : ℝ) * (x * Real.log c + Real.log a) := by
              rw [div_mul_cancel₀ _ hlog]
        _ = (r : ℝ) * x * Real.log c + (r : ℝ) * Real.log a := by ring
    rw [harg]
  rw [multiPolyEulerSeries_eq, map_mul, map_mul, map_mul, map_ofNat, map_pow,
    formalMultiplePolylog_rescale, map_sub, map_one, PowerSeries.rescale_rescale, hexp_res,
    hinv_res, multiGenPolyEulerSeries_def, rescale_add_exp_inv_eq_multi, mul_pow]
  have hneg : (-1 : ℝ) * L = -L := by ring
  rw [hneg]
  ring

/-- **Repaired rescaling relation for generalized multi poly-Euler polynomials**
(Theorem 3.2(ii), line 328 of `main.tex`):
`E_n^{(k₁, …, kᵣ)}(x; a, b, c)` equals
`(ln a + ln b)^n E_n^{(k₁, …, kᵣ)}((x ln c + ln a) / (ln a + ln b))`
whenever `Real.log a + Real.log b ≠ 0`. -/
theorem multiGenPolyEuler_eq_mul_multiPolyEuler {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x : ℝ)
    {a b c : ℝ} (hlog : Real.log a + Real.log b ≠ 0) :
    multiGenPolyEuler k n x a b c =
      (Real.log a + Real.log b) ^ n *
        multiPolyEuler k n ((x * Real.log c + Real.log a) /
          (Real.log a + Real.log b)) := by
  rw [multiGenPolyEuler_def, multiGenPolyEulerSeries_eq_rescale_multiPolyEulerSeries k x hlog,
    PowerSeries.coeff_rescale, multiPolyEuler_def, multiGenPolyEuler_def,
    ← multiPolyEulerSeries_def]
  ring

/-- Derivative of `x ↦ E_{n+1}^{(k₁, …, kᵣ)}(x; a, b, c)` (Theorem 3.2(iii)):
`HasDerivAt` for `t ↦ multiGenPolyEuler k (n + 1) t a b c` with derivative
`(n + 1) * (r * ln c) * E_n^{(k₁, …, kᵣ)}(x; a, b, c)` at `x`. -/
theorem hasDerivAt_multiGenPolyEuler {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b c : ℝ) :
    HasDerivAt (fun t ↦ multiGenPolyEuler k (n + 1) t a b c)
      (((n + 1 : ℝ) * ((r : ℝ) * Real.log c)) * multiGenPolyEuler k n x a b c) x := by
  have hfn :
      (fun t : ℝ ↦ multiGenPolyEuler k (n + 1) t a b c) =
        fun t ↦ ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n + 1 - i) *
            multiGenPolyEulerNum k i a b * t ^ (n + 1 - i) := by
    ext t; exact multiGenPolyEuler_eq_sum_multiGenPolyEulerNum k (n + 1) t a b c
  rw [hfn, multiGenPolyEuler_eq_sum_multiGenPolyEulerNum k n x a b c]
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n + 1 - i) *
            multiGenPolyEulerNum k i a b * t ^ (n + 1 - i))
        (∑ i ∈ Finset.range (n + 2),
          ((n + 1).choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n + 1 - i) *
            multiGenPolyEulerNum k i a b *
            (((n + 1 - i : ℕ) : ℝ) * x ^ (n + 1 - i - 1))) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (hasDerivAt_pow (n + 1 - i) x).const_mul _
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : n + 1 - i = (n - i) + 1 := by omega
  have hsub2 : n + 1 - i - 1 = n - i := by omega
  have hch : (n + 1).choose i * (n + 1 - i) = (n + 1) * n.choose i := by
    rw [← Nat.choose_mul_succ_eq n i]; ring
  have hchR : ((n + 1).choose i : ℝ) * ((n + 1 - i : ℕ) : ℝ) =
      (n + 1 : ℝ) * (n.choose i : ℝ) := by
    exact_mod_cast hch
  rw [hsub2, hsub1, pow_succ]
  calc
    ((n + 1).choose i : ℝ) *
        (((r : ℝ) * Real.log c) ^ (n - i) * ((r : ℝ) * Real.log c)) *
        multiGenPolyEulerNum k i a b * (((n - i + 1 : ℕ) : ℝ) * x ^ (n - i))
      = (((n + 1).choose i : ℝ) * ((n + 1 - i : ℕ) : ℝ)) *
          (((r : ℝ) * Real.log c) ^ (n - i) * ((r : ℝ) * Real.log c) *
            multiGenPolyEulerNum k i a b * x ^ (n - i)) := by
          rw [hsub1]; ring
    _ = ((n + 1 : ℝ) * (n.choose i : ℝ)) *
          (((r : ℝ) * Real.log c) ^ (n - i) * ((r : ℝ) * Real.log c) *
            multiGenPolyEulerNum k i a b * x ^ (n - i)) := by
          rw [hchR]
    _ = (n + 1 : ℝ) * ((r : ℝ) * Real.log c) *
          ((n.choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n - i) *
            multiGenPolyEulerNum k i a b * x ^ (n - i)) := by
          ring

/-- Derivative formula for generalized multi poly-Euler polynomials (Theorem 3.2(iii) /
Eq. (16) of `main.tex`):
`d/dx E_{n+1}^{(k₁, …, kᵣ)}(x; a, b, c) = (n + 1) (r ln c) E_n^{(k₁, …, kᵣ)}(x; a, b, c)`. -/
theorem deriv_multiGenPolyEuler {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x a b c : ℝ) :
    deriv (fun t ↦ multiGenPolyEuler k (n + 1) t a b c) x =
      ((n + 1 : ℝ) * ((r : ℝ) * Real.log c)) * multiGenPolyEuler k n x a b c :=
  (hasDerivAt_multiGenPolyEuler k n x a b c).deriv

/-- **Addition formula for generalized multi poly-Euler polynomials** (Theorem 3.3,
lines 336–351 of `main.tex`):
`E_n^{(k₁, …, kᵣ)}(x + y; a, b, c)` equals
`∑_{i=0}^n C(n, i) (r ln c)^{n - i} E_i^{(k₁, …, kᵣ)}(x; a, b, c) y^{n - i}`. -/
theorem multiGenPolyEuler_add {r : ℕ} (k : Fin r → ℤ) (n : ℕ) (x y a b c : ℝ) :
    multiGenPolyEuler k n (x + y) a b c =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((r : ℝ) * Real.log c) ^ (n - i) *
          multiGenPolyEuler k i x a b c * y ^ (n - i) := by
  have hser :
      multiGenPolyEulerSeries k (x + y) a b c =
        multiGenPolyEulerSeries k x a b c *
          PowerSeries.rescale ((r : ℝ) * y * Real.log c) (PowerSeries.exp ℝ) := by
    have hadd : (r : ℝ) * (x + y) * Real.log c =
        (r : ℝ) * x * Real.log c + (r : ℝ) * y * Real.log c := by ring
    rw [multiGenPolyEulerSeries_def, multiGenPolyEulerSeries_def, hadd,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  rw [multiGenPolyEuler_def, hser, factorial_mul_coeff_mul_rescale_exp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiGenPolyEuler_def, mul_pow, mul_pow]
  ring

end MultiPolyEulerIdentities

/-! ### Theorem 3.4: Explicit Formula Counterexample and Repaired Finite Expansion -/

section MultiPolyEulerExplicit

/-- Counterexample showing non-summability of the inner infinite `s`-series in Theorem 3.4
(Equation (17) of `main.tex`) at
`r = 1, i = 1, a = 1, b = e`: the `s`-th summand equals `(-1 : ℝ) ^ s * (s : ℝ)`, which is
unbounded. -/
theorem multiGenPolyEuler_paper_not_summable :
    ¬ Summable (fun s : ℕ ↦
      (-1 : ℝ) ^ s * ((1 + s - 1).choose s : ℝ) *
        ((s : ℝ) * (Real.log 1 + Real.log (Real.exp 1)) + 1 * Real.log 1) ^ 1) := by
  intro hs
  have ht : Filter.Tendsto (fun s : ℕ ↦ (-1 : ℝ) ^ s * (s : ℝ)) Filter.atTop (nhds 0) := by
    have h := hs.tendsto_atTop_zero
    refine h.congr fun s ↦ ?_
    simp [Real.log_one, Real.log_exp]
  have hnorm : Filter.Tendsto (fun s : ℕ ↦ (s : ℝ)) Filter.atTop (nhds 0) := by
    simpa using ht.norm
  have h1 : (1 : ℝ) = 0 := by
    have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hnorm
    have hdiff := hshift.sub hnorm
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self] at hdiff
    exact tendsto_nhds_unique tendsto_const_nhds hdiff
  norm_num at h1

/-- Counterexample refuting the unguarded `tsum` form of Theorem 3.4 (Equation (17) of
`main.tex`) under Lean's totalized `tsum`:
at `r = 1, k = (0), n = 1, x = 0, a = 1, b = e, c = e`, `E_1^{(0)}(0; 1, e, e) = 1`, whereas
the paper's `tsum` formula evaluates to `0` (both `i = 0` and `i = 1` inner `s`-sums diverge). -/
theorem multiGenPolyEuler_paper_tsum_ne :
    multiGenPolyEuler (fun _ : Fin 1 ↦ (0 : ℤ)) 1 0 1 (Real.exp 1) (Real.exp 1) ≠
      ∑ i ∈ Finset.range 2,
        (∑' m : {m : Fin 1 → ℕ // (∀ a, 0 < m a) ∧ StrictMono m},
          ∑ j ∈ Finset.range (m.1 0 + 1),
            2 * (1 * 0 * Real.log (Real.exp 1) -
                (j : ℝ) * (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - i) *
              (-1 : ℝ) ^ j * ((m.1 0).choose j : ℝ) * ((1 : ℕ).choose i : ℝ) /
              ((m.1 0 : ℝ) ^ (0 : ℤ))) *
        (∑' s : ℕ, (-1 : ℝ) ^ s * ((1 + s - 1).choose s : ℝ) *
          ((s : ℝ) * (Real.log 1 + Real.log (Real.exp 1)) + 1 * Real.log 1) ^ i) := by
  have hLHS : multiGenPolyEuler (fun _ : Fin 1 ↦ (0 : ℤ)) 1 0 1 (Real.exp 1) (Real.exp 1) = 1 := by
    rw [multiGenPolyEuler_one, genPolyEuler_one_exp_exp, polyEuler_zero_one]
  have hS0_not :
      ¬ Summable (fun s : ℕ ↦
        (-1 : ℝ) ^ s * ((1 + s - 1).choose s : ℝ) *
          ((s : ℝ) * (Real.log 1 + Real.log (Real.exp 1)) + 1 * Real.log 1) ^ 0) := by
    intro hs
    have ht : Filter.Tendsto (fun s : ℕ ↦ (-1 : ℝ) ^ s) Filter.atTop (nhds 0) := by
      have h := hs.tendsto_atTop_zero
      refine h.congr fun s ↦ ?_
      simp
    have hnorm : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
      simpa using ht.norm
    have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
    norm_num at hne
  have hS0 :
      (∑' s : ℕ, (-1 : ℝ) ^ s * ((1 + s - 1).choose s : ℝ) *
        ((s : ℝ) * (Real.log 1 + Real.log (Real.exp 1)) + 1 * Real.log 1) ^ 0) = 0 :=
    tsum_eq_zero_of_not_summable hS0_not
  have hS1 :
      (∑' s : ℕ, (-1 : ℝ) ^ s * ((1 + s - 1).choose s : ℝ) *
        ((s : ℝ) * (Real.log 1 + Real.log (Real.exp 1)) + 1 * Real.log 1) ^ 1) = 0 :=
    tsum_eq_zero_of_not_summable multiGenPolyEuler_paper_not_summable
  rw [hLHS, Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1]
  norm_num

private lemma coeff_one_add_half_smul_inv {Z : ℝ⟦X⟧} (hZ : PowerSeries.constantCoeff Z = 0)
    (n : ℕ) :
    PowerSeries.coeff n ((1 + (1 / 2 : ℝ) • Z)⁻¹) =
      ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q * PowerSeries.coeff n (Z ^ q) := by
  have hc : PowerSeries.constantCoeff (1 + (1 / 2 : ℝ) • Z) ≠ 0 := by simp [hZ]
  let S : ℝ⟦X⟧ := ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q • Z ^ q
  have hmul : S * (1 + (1 / 2 : ℝ) • Z) = 1 - (-1 / 2 : ℝ) ^ (n + 1) • Z ^ (n + 1) := by
    have h1 : S * (1 : ℝ⟦X⟧) = ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q • Z ^ q := mul_one S
    have h2 : S * ((1 / 2 : ℝ) • Z) =
        ∑ q ∈ Finset.range (n + 1), -((-1 / 2 : ℝ) ^ (q + 1) • Z ^ (q + 1)) := by
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
        pow_succ, pow_succ]
      have hC : PowerSeries.C ((-1 / 2 : ℝ) ^ q) * PowerSeries.C (1 / 2 : ℝ) =
          -PowerSeries.C ((-1 / 2 : ℝ) ^ q * (-1 / 2 : ℝ)) := by
        rw [← map_mul, ← map_neg]; congr 1; ring
      calc
        PowerSeries.C ((-1 / 2 : ℝ) ^ q) * Z ^ q * (PowerSeries.C (1 / 2 : ℝ) * Z)
          = (PowerSeries.C ((-1 / 2 : ℝ) ^ q) * PowerSeries.C (1 / 2 : ℝ)) * (Z ^ q * Z) := by ring
        _ = -(PowerSeries.C ((-1 / 2 : ℝ) ^ q * (-1 / 2 : ℝ)) * (Z ^ q * Z)) := by rw [hC]; ring
    rw [mul_add, h1, h2, ← Finset.sum_add_distrib]
    have htel := Finset.sum_range_sub' (fun q ↦ (-1 / 2 : ℝ) ^ q • Z ^ q) (n + 1)
    have hp0 : (-1 / 2 : ℝ) ^ 0 • Z ^ 0 = (1 : ℝ⟦X⟧) := by simp
    simp_rw [← sub_eq_add_neg] at *
    rw [htel, hp0]
  have hcoeff : ∀ m ≤ n, PowerSeries.coeff m S =
      PowerSeries.coeff m ((1 + (1 / 2 : ℝ) • Z)⁻¹) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hprod : PowerSeries.coeff m (S * (1 + (1 / 2 : ℝ) • Z)) =
          PowerSeries.coeff m (1 : ℝ⟦X⟧) := by
        rw [hmul, map_sub, PowerSeries.coeff_smul,
          coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ (n + 1) m (by omega),
          smul_zero, sub_zero]
      have hinv := congrArg (PowerSeries.coeff m) (PowerSeries.inv_mul_cancel _ hc)
      rw [← hinv] at hprod
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        map_add, map_one, PowerSeries.constantCoeff_smul, hZ, smul_zero, add_zero] at hprod
      have hrest :
          ∑ k ∈ Finset.range m,
            PowerSeries.coeff k S * PowerSeries.coeff (m - k) (1 + (1 / 2 : ℝ) • Z) =
          ∑ k ∈ Finset.range m,
            PowerSeries.coeff k ((1 + (1 / 2 : ℝ) • Z)⁻¹) *
              PowerSeries.coeff (m - k) (1 + (1 / 2 : ℝ) • Z) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [ih k hkm (le_trans (le_of_lt hkm) hm)]
      rw [hrest] at hprod
      linarith
  have hS : PowerSeries.coeff n S =
      ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q * PowerSeries.coeff n (Z ^ q) := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
  rw [← hcoeff n le_rfl, hS]

private lemma sum_choose_add_sub_one (r q : ℕ) :
    ∑ a ∈ Finset.range (q + 1), (r + a - 1).choose a = (r + q).choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    cases r with
    | zero => simp
    | succ r =>
      have h1 : r + 1 + q = (r + q) + 1 := by omega
      have h2 : r + 1 + (q + 1) - 1 = (r + q) + 1 := by omega
      have h3 : r + 1 + (q + 1) = ((r + q) + 1) + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (r + q + 1) q).symm

private lemma coeff_one_add_half_smul_inv_pow {Z : ℝ⟦X⟧} (hZ : PowerSeries.constantCoeff Z = 0)
    (r i : ℕ) :
    PowerSeries.coeff i ((1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r) =
      ∑ q ∈ Finset.range (i + 1),
        (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) * PowerSeries.coeff i (Z ^ q) := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero, Finset.sum_range_succ', pow_zero]
    have hzero :
        ∑ q ∈ Finset.range i,
          (-1 / 2 : ℝ) ^ (q + 1) * ((0 + (q + 1) - 1).choose (q + 1) : ℝ) *
            PowerSeries.coeff i (Z ^ (q + 1)) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hc : (0 + (q + 1) - 1).choose (q + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hc, Nat.cast_zero, mul_zero, zero_mul]
    rw [hzero, zero_add]
    simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih, coeff_one_add_half_smul_inv hZ]
    have htrunc_a : ∀ m ∈ Finset.range (i + 1),
        (∑ a ∈ Finset.range (m + 1),
          (-1 / 2 : ℝ) ^ a * ((r + a - 1).choose a : ℝ) * PowerSeries.coeff m (Z ^ a)) =
        ∑ a ∈ Finset.range (i + 1),
          (-1 / 2 : ℝ) ^ a * ((r + a - 1).choose a : ℝ) * PowerSeries.coeff m (Z ^ a) := by
      intro m hm
      have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmi)) fun a _ ha ↦ ?_
      have hma : m < a := by rw [Finset.mem_range] at ha; omega
      rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ a m hma, mul_zero]
    have htrunc_b : ∀ m ∈ Finset.range (i + 1),
        (∑ b ∈ Finset.range (i - m + 1),
          (-1 / 2 : ℝ) ^ b * PowerSeries.coeff (i - m) (Z ^ b)) =
        ∑ b ∈ Finset.range (i + 1),
          (-1 / 2 : ℝ) ^ b * PowerSeries.coeff (i - m) (Z ^ b) := by
      intro m _
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le i m)))
        fun b _ hb ↦ ?_
      have hmb : i - m < b := by rw [Finset.mem_range] at hb; omega
      rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ b (i - m) hmb, mul_zero]
    have hrearr :
        (∑ m ∈ Finset.range (i + 1),
          (∑ a ∈ Finset.range (i + 1),
            (-1 / 2 : ℝ) ^ a * ((r + a - 1).choose a : ℝ) * PowerSeries.coeff m (Z ^ a)) *
          (∑ b ∈ Finset.range (i + 1),
            (-1 / 2 : ℝ) ^ b * PowerSeries.coeff (i - m) (Z ^ b))) =
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1),
          (-1 / 2 : ℝ) ^ (a + b) * ((r + a - 1).choose a : ℝ) *
            PowerSeries.coeff i (Z ^ (a + b)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hprod :
          PowerSeries.coeff i (Z ^ (a + b)) =
            ∑ m ∈ Finset.range (i + 1),
              PowerSeries.coeff m (Z ^ a) * PowerSeries.coeff (i - m) (Z ^ b) := by
        rw [pow_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [hprod, pow_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hdiag :
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1),
          (-1 / 2 : ℝ) ^ (a + b) * ((r + a - 1).choose a : ℝ) *
            PowerSeries.coeff i (Z ^ (a + b))) =
        ∑ q ∈ Finset.range (i + 1),
          (-1 / 2 : ℝ) ^ q * ((r + 1 + q - 1).choose q : ℝ) * PowerSeries.coeff i (Z ^ q) := by
      have hvan : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (i + 1),
          a + b ∉ Finset.range (i + 1) →
            (-1 / 2 : ℝ) ^ (a + b) * ((r + a - 1).choose a : ℝ) *
              PowerSeries.coeff i (Z ^ (a + b)) = 0 := by
        intro a _ b _ hab
        rw [Finset.mem_range] at hab
        rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ (a + b) i (by omega), mul_zero]
      have hfilt :
          (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1),
            (-1 / 2 : ℝ) ^ (a + b) * ((r + a - 1).choose a : ℝ) *
              PowerSeries.coeff i (Z ^ (a + b))) =
          ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range (i + 1)).filter
            (fun p : ℕ × ℕ ↦ p.1 + p.2 ∈ Finset.range (i + 1)),
            (-1 / 2 : ℝ) ^ (p.1 + p.2) * ((r + p.1 - 1).choose p.1 : ℝ) *
              PowerSeries.coeff i (Z ^ (p.1 + p.2)) := by
        have hprod_sum :
            (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i + 1),
              (-1 / 2 : ℝ) ^ (a + b) * ((r + a - 1).choose a : ℝ) *
                PowerSeries.coeff i (Z ^ (a + b))) =
            ∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range (i + 1),
              (-1 / 2 : ℝ) ^ (p.1 + p.2) * ((r + p.1 - 1).choose p.1 : ℝ) *
                PowerSeries.coeff i (Z ^ (p.1 + p.2)) :=
          (Finset.sum_product
            (s := Finset.range (i + 1)) (t := Finset.range (i + 1))
            (f := fun p : ℕ × ℕ ↦ (-1 / 2 : ℝ) ^ (p.1 + p.2) *
              ((r + p.1 - 1).choose p.1 : ℝ) * PowerSeries.coeff i (Z ^ (p.1 + p.2)))).symm
        rw [hprod_sum]
        symm
        refine Finset.sum_subset_zero_on_sdiff
          (fun p hp ↦ (Finset.mem_filter.mp hp).1)
          (fun p hp ↦ ?_)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product] at hp
        exact hvan p.1 hp.1.1 p.2 hp.1.2 fun hmem ↦ hp.2 ⟨hp.1, hmem⟩
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ (Finset.mem_filter.mp hp).2)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hfib :
          ((Finset.range (i + 1) ×ˢ Finset.range (i + 1)).filter
            (fun p : ℕ × ℕ ↦ p.1 + p.2 ∈ Finset.range (i + 1))).filter
            (fun p : ℕ × ℕ ↦ p.1 + p.2 = q) =
          Finset.antidiagonal q := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal]
        constructor
        · exact fun h ↦ h.2
        · intro hp; omega
      rw [hfib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum_q :
          (∑ a ∈ Finset.range (q + 1),
            (-1 / 2 : ℝ) ^ (a + (q - a)) * ((r + a - 1).choose a : ℝ) *
              PowerSeries.coeff i (Z ^ (a + (q - a)))) =
          (∑ a ∈ Finset.range (q + 1), (r + a - 1).choose a : ℕ) *
            ((-1 / 2 : ℝ) ^ q * PowerSeries.coeff i (Z ^ q)) := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Nat.add_sub_cancel' haq]
        ring
      have hrq : r + 1 + q - 1 = r + q := by omega
      rw [hsum_q, sum_choose_add_sub_one, hrq]
      ring
    calc
      ∑ m ∈ Finset.range (i + 1),
          (∑ a ∈ Finset.range (m + 1),
            (-1 / 2 : ℝ) ^ a * ((r + a - 1).choose a : ℝ) * PowerSeries.coeff m (Z ^ a)) *
          (∑ b ∈ Finset.range (i - m + 1),
            (-1 / 2 : ℝ) ^ b * PowerSeries.coeff (i - m) (Z ^ b))
        = ∑ m ∈ Finset.range (i + 1),
            (∑ a ∈ Finset.range (i + 1),
              (-1 / 2 : ℝ) ^ a * ((r + a - 1).choose a : ℝ) * PowerSeries.coeff m (Z ^ a)) *
            (∑ b ∈ Finset.range (i + 1),
              (-1 / 2 : ℝ) ^ b * PowerSeries.coeff (i - m) (Z ^ b)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [htrunc_a m hm, htrunc_b m hm]
      _ = ∑ q ∈ Finset.range (i + 1),
            (-1 / 2 : ℝ) ^ q * ((r + 1 + q - 1).choose q : ℝ) * PowerSeries.coeff i (Z ^ q) := by
            rw [hrearr, hdiag]

private lemma factorial_mul_coeff_den_pow (r i : ℕ) (a b : ℝ) :
    (i.factorial : ℝ) *
      PowerSeries.coeff i
        (((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r) =
      (1 / 2 : ℝ) ^ r *
        ∑ q ∈ Finset.range (i + 1), (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
          ∑ p ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - p) * (q.choose p : ℝ) *
            ((p : ℝ) * (Real.log a + Real.log b) + (r : ℝ) * Real.log a) ^ i := by
  let L : ℝ := Real.log a + Real.log b
  let Z : ℝ⟦X⟧ := PowerSeries.rescale L (PowerSeries.exp ℝ) - 1
  have hZ : PowerSeries.constantCoeff Z = 0 := by
    dsimp only [Z]
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
      sub_self]
  have hinv_id :
      (1 + PowerSeries.rescale L (PowerSeries.exp ℝ) : ℝ⟦X⟧)⁻¹ =
        PowerSeries.C (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) • Z)⁻¹ := by
    have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.rescale L (PowerSeries.exp ℝ)) ≠ 0 := by
      rw [constantCoeff_one_add_rescale_exp_multi]; norm_num
    have hc2 : PowerSeries.constantCoeff (1 + (1 / 2 : ℝ) • Z) ≠ 0 := by simp [hZ]
    have hsplit : (1 + PowerSeries.rescale L (PowerSeries.exp ℝ) : ℝ⟦X⟧) =
        PowerSeries.C 2 * (1 + (1 / 2 : ℝ) • Z) := by
      have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      dsimp only [Z]
      rw [PowerSeries.smul_eq_C_mul, mul_add, mul_one, ← mul_assoc, ← map_mul]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1, map_one, one_mul, ← hC2]
      ring
    refine (PowerSeries.inv_eq_iff_mul_eq_one hc1).mpr ?_
    rw [hsplit]
    calc
      PowerSeries.C (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) • Z)⁻¹ *
          (PowerSeries.C 2 * (1 + (1 / 2 : ℝ) • Z))
        = (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C 2) *
            ((1 + (1 / 2 : ℝ) • Z)⁻¹ * (1 + (1 / 2 : ℝ) • Z)) := by ring
      _ = 1 := by
            rw [← map_mul, PowerSeries.inv_mul_cancel _ hc2, mul_one]
            have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
            rw [h1, map_one]
  have hpow_eq :
      ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ r =
        PowerSeries.C ((1 / 2 : ℝ) ^ r) *
          (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ) *
            (1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r) := by
    rw [rescale_add_exp_inv_eq_multi, hinv_id, mul_pow, mul_pow, ← map_pow, ← map_pow,
      PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    ring
  rw [hpow_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
  simp_rw [coeff_one_add_half_smul_inv_pow hZ r]
  have htrunc : ∀ m ∈ Finset.range (i + 1),
      (∑ q ∈ Finset.range (i - m + 1),
        (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) * PowerSeries.coeff (i - m) (Z ^ q)) =
      ∑ q ∈ Finset.range (i + 1),
        (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) * PowerSeries.coeff (i - m) (Z ^ q) := by
    intro m _
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le i m))) fun q _ hq ↦ ?_
    have hmq : i - m < q := by rw [Finset.mem_range] at hq; omega
    rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ q (i - m) hmq, mul_zero]
  have hswap :
      (∑ m ∈ Finset.range (i + 1),
        (i.factorial : ℝ) * ((1 / 2 : ℝ) ^ r *
          (PowerSeries.coeff m (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ)) *
            ∑ q ∈ Finset.range (i - m + 1),
              (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
                PowerSeries.coeff (i - m) (Z ^ q)))) =
      (1 / 2 : ℝ) ^ r * ∑ q ∈ Finset.range (i + 1),
        (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
          ((i.factorial : ℝ) *
            PowerSeries.coeff i
              (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ) * Z ^ q)) := by
    calc
      (∑ m ∈ Finset.range (i + 1),
          (i.factorial : ℝ) * ((1 / 2 : ℝ) ^ r *
            (PowerSeries.coeff m (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ)) *
              ∑ q ∈ Finset.range (i - m + 1),
                (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
                  PowerSeries.coeff (i - m) (Z ^ q))))
        = ∑ m ∈ Finset.range (i + 1),
            (i.factorial : ℝ) * ((1 / 2 : ℝ) ^ r *
              (PowerSeries.coeff m
                  (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ)) *
                ∑ q ∈ Finset.range (i + 1),
                  (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
                    PowerSeries.coeff (i - m) (Z ^ q))) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [htrunc m hm]
      _ = (1 / 2 : ℝ) ^ r * ∑ q ∈ Finset.range (i + 1),
            (-1 / 2 : ℝ) ^ q * ((r + q - 1).choose q : ℝ) *
              ((i.factorial : ℝ) *
                PowerSeries.coeff i
                  (PowerSeries.rescale ((r : ℝ) * Real.log a) (PowerSeries.exp ℝ) * Z ^ q)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  have hZq : Z ^ q =
      ∑ p ∈ Finset.range (q + 1),
        PowerSeries.C ((-1 : ℝ) ^ (q - p) * (q.choose p : ℝ)) *
          PowerSeries.rescale ((p : ℝ) * L) (PowerSeries.exp ℝ) := by
    dsimp only [Z]
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    have hC1 : ((-1 : ℝ⟦X⟧) ^ (q - p)) = PowerSeries.C ((-1) ^ (q - p)) := by simp
    have hC2 : (q.choose p : ℝ⟦X⟧) = PowerSeries.C (q.choose p : ℝ) := by simp
    calc
      PowerSeries.rescale ((p : ℝ) * L) (PowerSeries.exp ℝ) *
          (-1 : ℝ⟦X⟧) ^ (q - p) * (q.choose p : ℝ⟦X⟧)
        = (PowerSeries.C ((-1 : ℝ) ^ (q - p)) * PowerSeries.C (q.choose p : ℝ)) *
            PowerSeries.rescale ((p : ℝ) * L) (PowerSeries.exp ℝ) := by
            rw [hC1, hC2]; ring
      _ = PowerSeries.C ((-1 : ℝ) ^ (q - p) * (q.choose p : ℝ)) *
            PowerSeries.rescale ((p : ℝ) * L) (PowerSeries.exp ℝ) := by
            rw [← map_mul]
  rw [hZq, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have hfi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have harg : (r : ℝ) * Real.log a + (p : ℝ) * L =
      (p : ℝ) * (Real.log a + Real.log b) + (r : ℝ) * Real.log a := by
    dsimp only [L]; ring
  rw [harg]
  field_simp [hfi]

/-- **Repaired explicit finite formula for generalized multi poly-Euler polynomials**
(Theorem 3.4 / Eq. (17) of `main.tex`, replacing the divergent
geometric series `(∑_{n ≥ 0} (-1)^n (ab)^{nt})^r` with the finite degree-`i` binomial expansion
`2^{-r} ∑_{q=0}^i (-1/2)^q C(r + q - 1, q) ((ab)^t - 1)^q`):
for all `r' n : ℕ`, `k : Fin (r' + 1) → ℤ`, and `x a b c : ℝ`,
`E_n^{(k₁, …, k_{r'+1})}(x; a, b, c)` equals a finite sum over `0 ≤ i ≤ n`, strictly increasing
positive tuples `0 < m₁ < … < m_{r'+1} ≤ n - i`, `0 ≤ j ≤ m_{r'+1}`, `0 ≤ q ≤ i`, and
`0 ≤ p ≤ q`. -/
theorem multiGenPolyEuler_eq_repaired {r' : ℕ} (k : Fin (r' + 1) → ℤ) (n : ℕ) (x a b c : ℝ) :
    multiGenPolyEuler k n x a b c =
      (1 / 2 : ℝ) ^ r' *
        ∑ i ∈ Finset.range (n + 1),
          (∑ m : {m : Fin (r' + 1) → Fin (n - i) // StrictMono m},
            ∑ j ∈ Finset.range ((m.1 (Fin.last r') : ℕ) + 2),
              (-1 : ℝ) ^ j * (((m.1 (Fin.last r') : ℕ) + 1).choose j : ℝ) *
                (((r' + 1 : ℕ) : ℝ) * x * Real.log c -
                  (j : ℝ) * (Real.log a + Real.log b)) ^ (n - i) /
                (∏ u : Fin (r' + 1), (((m.1 u : ℕ) + 1 : ℝ) ^ k u))) *
          ((n.choose i : ℝ) *
            ∑ q ∈ Finset.range (i + 1), (-1 / 2 : ℝ) ^ q * (((r' + 1) + q - 1).choose q : ℝ) *
              ∑ p ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - p) * (q.choose p : ℝ) *
                ((p : ℝ) * (Real.log a + Real.log b) +
                  ((r' + 1 : ℕ) : ℝ) * Real.log a) ^ i) := by
  let F : ℝ⟦X⟧ :=
    formalMultiplePolylog k
        (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
      PowerSeries.rescale (((r' + 1 : ℕ) : ℝ) * x * Real.log c) (PowerSeries.exp ℝ)
  let G : ℝ⟦X⟧ :=
    ((PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹) ^ (r' + 1)
  have hser : multiGenPolyEulerSeries k x a b c = PowerSeries.C 2 * (F * G) := by
    have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [multiGenPolyEulerSeries_def, hC2]
    dsimp only [F, G]
    ring
  rw [multiGenPolyEuler_def, hser, PowerSeries.coeff_C_mul, ← mul_assoc, mul_comm _ (2 : ℝ),
    mul_assoc, factorial_mul_coeff_mul, ← Finset.sum_range_reflect, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hin, Nat.choose_symm hin,
    coeff_formalMultiplePolylog_one_sub_exp_mul_exp, factorial_mul_coeff_den_pow, pow_succ']
  ring

/-- Counterexample refuting the factor `r` inside the rescaled argument of Theorem 3.2(ii)
(unnumbered second display, line 328 of `main.tex`, which writes
`(r x ln c + ln a) / (ln a + ln b)` instead of `(x ln c + ln a) / (ln a + ln b)`):
at `r = 2, k = (0, 0), n = 3, x = 1, a = 1, b = e, c = e`, `E_3^{(0, 0)}(1; 1, e, e) = 6`,
whereas `(ln 1 + ln e)^3 E_3^{(0, 0)}(2) = 12`. -/
theorem multiGenPolyEuler_rescaling_paper_counterexample :
    multiGenPolyEuler (fun _ : Fin 2 ↦ (0 : ℤ)) 3 1 1 (Real.exp 1) (Real.exp 1) ≠
      (Real.log 1 + Real.log (Real.exp 1)) ^ 3 *
        multiPolyEuler (fun _ : Fin 2 ↦ (0 : ℤ)) 3
          (((2 : ℝ) * 1 * Real.log (Real.exp 1) + Real.log 1) /
            (Real.log 1 + Real.log (Real.exp 1))) := by
  have hL : Real.log 1 + Real.log (Real.exp 1) = 1 := by simp
  have h1 :
      multiGenPolyEuler (fun _ : Fin 2 ↦ (0 : ℤ)) 3 1 1 (Real.exp 1) (Real.exp 1) =
        multiPolyEuler (fun _ : Fin 2 ↦ (0 : ℤ)) 3 1 := by
    rw [multiPolyEuler_def, multiGenPolyEuler_def]
  have hcoeff3 : ∀ y : ℝ, multiPolyEuler (fun _ : Fin 2 ↦ (0 : ℤ)) 3 y = 6 * y := by
    intro y
    rw [multiPolyEuler_def, multiGenPolyEuler_eq_repaired]
    simp only [Real.log_one, Real.log_exp, zero_add, add_zero, mul_one, zpow_zero,
      Finset.prod_const_one, div_one, Nat.reduceAdd, pow_one, mul_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hemp1 : (Finset.univ : Finset {m : Fin 2 → Fin 1 // StrictMono m}) = ∅ := by
      ext m
      simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      have h01 := m.2 (by decide : (0 : Fin 2) < 1)
      have := (m.1 0).isLt; have := (m.1 1).isLt; omega
    have hemp0 : (Finset.univ : Finset {m : Fin 2 → Fin 0 // StrictMono m}) = ∅ := by
      ext m
      exact Fin.elim0 (m.1 0)
    have huniv2 : (Finset.univ : Finset {m : Fin 2 → Fin 2 // StrictMono m}) =
        {⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩} := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      have h01 := m.2 (by decide : (0 : Fin 2) < 1)
      fin_cases i
      · change (m.1 0).1 = 0
        have := (m.1 0).isLt; have := (m.1 1).isLt; omega
      · change (m.1 1).1 = 1
        have := (m.1 0).isLt; have := (m.1 1).isLt; omega
    let m01 : {m : Fin 2 → Fin 3 // StrictMono m} :=
      ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let m02 : {m : Fin 2 → Fin 3 // StrictMono m} :=
      ⟨![0, 2], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let m12 : {m : Fin 2 → Fin 3 // StrictMono m} :=
      ⟨![1, 2], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    have huniv3 : (Finset.univ : Finset {m : Fin 2 → Fin 3 // StrictMono m}) =
        {m01, m02, m12} := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h01 := m.2 (by decide : (0 : Fin 2) < 1)
      have h0 : (m.1 0).1 < 3 := (m.1 0).isLt
      have h1' : (m.1 1).1 < 3 := (m.1 1).isLt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1') with hlt1 | heq1
      · left; ext i; fin_cases i
        · change (m.1 0).1 = 0; omega
        · change (m.1 1).1 = 1; omega
      · rcases Nat.lt_or_eq_of_le (by omega : (m.1 0).1 ≤ 1) with hlt0 | heq0
        · right; left; ext i; fin_cases i
          · change (m.1 0).1 = 0; omega
          · change (m.1 1).1 = 2; omega
        · right; right; ext i; fin_cases i
          · change (m.1 0).1 = 1; omega
          · change (m.1 1).1 = 2; omega
    have hnot1 : m01 ∉ ({m02, m12} : Finset {m : Fin 2 → Fin 3 // StrictMono m}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have := congr_arg (fun z ↦ (z.1 1).1) h; simp [m01, m02] at this,
        fun h ↦ by have := congr_arg (fun z ↦ (z.1 0).1) h; simp [m01, m12] at this⟩
    have hnot2 : m02 ∉ ({m12} : Finset {m : Fin 2 → Fin 3 // StrictMono m}) := by
      simp only [Finset.mem_singleton]
      exact fun h ↦ by have := congr_arg (fun z ↦ (z.1 0).1) h; simp [m02, m12] at this
    rw [hemp0, hemp1, huniv2, huniv3, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_singleton, Finset.sum_singleton]
    simp [m01, m02, m12, Finset.sum_range_succ]
    ring
  have harg : ((2 : ℝ) * 1 * Real.log (Real.exp 1) + Real.log 1) /
      (Real.log 1 + Real.log (Real.exp 1)) = 2 := by simp
  rw [h1, harg, hL, one_pow, one_mul, hcoeff3 1, hcoeff3 2]
  norm_num

end MultiPolyEulerExplicit

end Papers.arxiv_1401_6271
