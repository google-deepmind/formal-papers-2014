module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   Jong-Jin Seo, "Barnes-type Daehee polynomials", arXiv:1401.3079,
   https://arxiv.org/abs/1401.3079. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Umbral Algebra, Linear Duality, and Compositional Inversion over $\mathbb{C}$

This module develops the umbral algebra on formal power series $\mathbb{C}\llbracket X \rrbracket$,
its linear duality with the polynomial algebra $\mathbb{C}[X]$, the umbral operator action on
polynomials, invertible and delta series, and compositional inversion of delta series, following
Section 2 of Kim, Kim, Komatsu, and Seo, *Barnes-type Daehee polynomials* (`arXiv:1401.3079`).

## Main declarations

- **Umbral pairing and dual isomorphism**: `umbralToDual`, `umbralPair`, `dualUmbralEquiv`,
  `umbralPair_X_pow`, `umbralPair_X_pow_X_pow`, `umbralPair_mul_X_right`,
  `eq_of_umbralPair_X_pow_eq`, `poly_eq_of_umbralPair_X_pow_eq`, `umbralPair_one_left`,
  `umbralPair_rescale_exp`.
- **Umbral operator action**: `umbralOp`, `umbralOp_X_pow_monomial`,
  `umbralOp_X_pow_eq_sum_choose`, `umbralPair_mul`, `umbralPair_umbralOp_comm`, `umbralOp_mul`,
  `eq_mk_umbralPair_div_factorial`, `eq_sum_umbralPair_X_pow`, `umbralOp_X_pow`,
  `umbralOp_rescale_exp`, `eval_umbralOp_rescale_exp`.
- **Invertible series, delta series, and compositional inverse**: `IsInvertibleSeries`,
  `IsDeltaSeries`, `compInv`, `IsDeltaSeries.subst_compInv_right`,
  `IsDeltaSeries.subst_compInv_left`, `compInv_X`, `compInv_exp_sub_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 2, Eqs. (3)–(5) (lines 124–145):
  `umbralToDual`, `umbralPair`, `dualUmbralEquiv`, `umbralPair_X_pow`, `umbralPair_X_pow_X_pow`.
- Section 2 (lines 146–149): `IsInvertibleSeries`, `IsDeltaSeries`.
- Section 2, Eqs. (6)–(8) (lines 150–165):
  `umbralOp`, `umbralPair_mul`, `umbralPair_umbralOp_comm`, `eq_mk_umbralPair_div_factorial`,
  `eq_sum_umbralPair_X_pow`, `umbralOp_X_pow`, `umbralOp_rescale_exp`, `eval_umbralOp_rescale_exp`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-! ### 1. Umbral pairing and linear duality -/

/-- The $\mathbb{C}$-linear map from formal power series $\mathbb{C}\llbracket X \rrbracket$ to the
algebraic dual $\mathrm{Hom}_{\mathbb{C}}(\mathbb{C}[X], \mathbb{C})$ sending $f$ to the functional
$X^n \mapsto n!\, [X^n] f$. -/
noncomputable def umbralToDual : ℂ⟦X⟧ →ₗ[ℂ] Module.Dual ℂ ℂ[X] where
  toFun f :=
    Polynomial.lsum (R := ℂ) (A := ℂ) (M := ℂ) fun n ↦
      ((n.factorial : ℂ) * PowerSeries.coeff n f) • LinearMap.id
  map_add' f g := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, lsum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, map_add, LinearMap.add_apply, Polynomial.sum_def]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  map_smul' r f := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, lsum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, PowerSeries.coeff_smul, RingHom.id_apply, Polynomial.sum_def]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Definitional unfolding of `umbralToDual` on a power series. -/
theorem umbralToDual_def (f : ℂ⟦X⟧) :
    umbralToDual f =
      Polynomial.lsum (R := ℂ) (A := ℂ) (M := ℂ) fun n ↦
        ((n.factorial : ℂ) * PowerSeries.coeff n f) • LinearMap.id := by
  rfl

/-- The umbral pairing $\langle f(t) \mid p(x) \rangle \in \mathbb{C}$ between a formal power
series $f \in \mathbb{C}\llbracket X \rrbracket$ and a polynomial $p \in \mathbb{C}[X]$, defined by
$\langle f(t) \mid x^n \rangle = n!\, [X^n] f$. -/
noncomputable def umbralPair (f : ℂ⟦X⟧) (p : ℂ[X]) : ℂ :=
  umbralToDual f p

/-- Definitional unfolding of `umbralPair`. -/
theorem umbralPair_def (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f p = umbralToDual f p := by
  rfl

/-- Explicit finite-sum evaluation of `umbralPair` over the support of $p$. -/
theorem umbralPair_eq_sum (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f p =
      p.sum fun n c ↦ (n.factorial : ℂ) * PowerSeries.coeff n f * c := by
  simp [umbralPair_def, umbralToDual_def]

@[simp]
theorem umbralPair_monomial (f : ℂ⟦X⟧) (n : ℕ) (c : ℂ) :
    umbralPair f (Polynomial.monomial n c) = (n.factorial : ℂ) * PowerSeries.coeff n f * c := by
  rw [umbralPair_eq_sum]
  exact Polynomial.sum_monomial_index (n := n) (a := c)
    (f := fun k c ↦ (k.factorial : ℂ) * PowerSeries.coeff k f * c) (mul_zero _)

/-- Evaluation of the umbral pairing on a monomial $x^n$:
$\langle f(t) \mid x^n \rangle = n!\, [X^n] f$. -/
@[simp, grind =]
theorem umbralPair_X_pow (f : ℂ⟦X⟧) (n : ℕ) :
    umbralPair f (Polynomial.X ^ n) = (n.factorial : ℂ) * PowerSeries.coeff n f := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, umbralPair_monomial, mul_one]

@[simp, grind =]
theorem umbralPair_one (f : ℂ⟦X⟧) :
    umbralPair f 1 = PowerSeries.constantCoeff f := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using umbralPair_X_pow f 0

@[simp, grind =]
theorem umbralPair_X (f : ℂ⟦X⟧) :
    umbralPair f Polynomial.X = PowerSeries.coeff 1 f := by
  simpa using umbralPair_X_pow f 1

@[simp, grind =]
theorem umbralPair_C (f : ℂ⟦X⟧) (c : ℂ) :
    umbralPair f (Polynomial.C c) = c * PowerSeries.constantCoeff f := by
  rw [← Polynomial.monomial_zero_left, umbralPair_monomial]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]

@[simp] theorem umbralPair_zero_left (p : ℂ[X]) : umbralPair 0 p = 0 := by simp [umbralPair_def]
@[simp] theorem umbralPair_zero_right (f : ℂ⟦X⟧) : umbralPair f 0 = 0 := by simp [umbralPair_def]
@[simp] theorem umbralPair_add_left (f g : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (f + g) p = umbralPair f p + umbralPair g p := by simp [umbralPair_def]
@[simp] theorem umbralPair_add_right (f : ℂ⟦X⟧) (p q : ℂ[X]) :
    umbralPair f (p + q) = umbralPair f p + umbralPair f q := by simp [umbralPair_def]
@[simp] theorem umbralPair_sub_left (f g : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (f - g) p = umbralPair f p - umbralPair g p := by simp [umbralPair_def]
@[simp] theorem umbralPair_sub_right (f : ℂ⟦X⟧) (p q : ℂ[X]) :
    umbralPair f (p - q) = umbralPair f p - umbralPair f q := by simp [umbralPair_def]
@[simp] theorem umbralPair_neg_left (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (-f) p = -umbralPair f p := by simp [umbralPair_def]
@[simp] theorem umbralPair_neg_right (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f (-p) = -umbralPair f p := by simp [umbralPair_def]
@[simp] theorem umbralPair_smul_left (c : ℂ) (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (c • f) p = c * umbralPair f p := by simp [umbralPair_def]
@[simp] theorem umbralPair_smul_right (c : ℂ) (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f (c • p) = c * umbralPair f p := by simp [umbralPair_def]
@[simp] theorem umbralPair_C_mul_left (c : ℂ) (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (PowerSeries.C c * f) p = c * umbralPair f p := by
  rw [← PowerSeries.smul_eq_C_mul, umbralPair_smul_left]
@[simp] theorem umbralPair_C_mul_right (c : ℂ) (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f (Polynomial.C c * p) = c * umbralPair f p := by
  rw [← Polynomial.smul_eq_C_mul, umbralPair_smul_right]
@[simp] theorem umbralPair_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (∑ i ∈ s, f i) p = ∑ i ∈ s, umbralPair (f i) p := by simp [umbralPair_def]
@[simp] theorem umbralPair_sum_right {ι : Type*} (s : Finset ι) (f : ℂ⟦X⟧) (p : ι → ℂ[X]) :
    umbralPair f (∑ i ∈ s, p i) = ∑ i ∈ s, umbralPair f (p i) := by simp [umbralPair_def]

/-- The $\mathbb{C}$-linear isomorphism
$\mathbb{C}[X]^* \simeq_{\mathbb{C}} \mathbb{C}\llbracket X \rrbracket$ sending a linear functional
$L$ to its exponential generating series $f_L(t) = \sum_{k=0}^\infty \frac{L(x^k)}{k!} t^k$, with
inverse `umbralToDual`. -/
noncomputable def dualUmbralEquiv : Module.Dual ℂ ℂ[X] ≃ₗ[ℂ] ℂ⟦X⟧ where
  toFun L := PowerSeries.mk fun k ↦ L (Polynomial.X ^ k) / (k.factorial : ℂ)
  map_add' L M := by ext k; simp [add_div]
  map_smul' c L := by ext k; simp [mul_div_assoc]
  invFun := umbralToDual
  left_inv L := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply]
    change umbralPair (PowerSeries.mk fun k ↦ L (Polynomial.X ^ k) / (k.factorial : ℂ))
      (Polynomial.monomial n c) = L (Polynomial.monomial n c)
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', umbralPair_smul_right, map_smul,
      smul_eq_mul, umbralPair_X_pow, PowerSeries.coeff_mk, mul_div_cancel₀ _ hn]
  right_inv f := by
    ext k
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [PowerSeries.coeff_mk]
    rw [← umbralPair_def, umbralPair_X_pow, mul_div_cancel_left₀ _ hk]

/-- Explicit power-series expansion of `dualUmbralEquiv L`. -/
theorem dualUmbralEquiv_apply (L : Module.Dual ℂ ℂ[X]) :
    dualUmbralEquiv L = PowerSeries.mk fun k ↦ L (Polynomial.X ^ k) / (k.factorial : ℂ) := by rfl

@[simp] theorem dualUmbralEquiv_symm_apply (f : ℂ⟦X⟧) :
    dualUmbralEquiv.symm f = umbralToDual f := by rfl

@[simp] theorem umbralPair_dualUmbralEquiv (L : Module.Dual ℂ ℂ[X]) (p : ℂ[X]) :
    umbralPair (dualUmbralEquiv L) p = L p := by
  change umbralToDual (dualUmbralEquiv L) p = L p
  rw [← dualUmbralEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- Orthogonality of monomials under the umbral pairing:
$\langle t^k \mid x^n \rangle = n!\, \delta_{n, k}$. -/
theorem umbralPair_X_pow_X_pow (k n : ℕ) :
    umbralPair (PowerSeries.X ^ k) (Polynomial.X ^ n) =
      if n = k then (n.factorial : ℂ) else 0 := by
  rw [umbralPair_X_pow, PowerSeries.coeff_X_pow]; split_ifs <;> simp

/-- Pairing $t^k$ with an arbitrary polynomial $p(x)$ extracts $k!\, [x^k] p$. -/
theorem umbralPair_X_pow_left (k : ℕ) (p : ℂ[X]) :
    umbralPair (PowerSeries.X ^ k) p = (k.factorial : ℂ) * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [umbralPair_add_right, hp, hq, Polynomial.coeff_add, mul_add]
  | monomial n c =>
    rw [umbralPair_monomial, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Differentiating a power series shifts its monomial umbral evaluations:
$\langle f'(t) \mid x^n \rangle = \langle f(t) \mid x^{n+1} \rangle$. -/
theorem umbralPair_derivative_left (f : ℂ⟦X⟧) (n : ℕ) :
    umbralPair (d⁄dX f) (Polynomial.X ^ n) = umbralPair f (Polynomial.X ^ (n + 1)) := by
  rw [umbralPair_X_pow, umbralPair_X_pow, PowerSeries.coeff_derivative, Nat.factorial_succ]
  push_cast; ring

/-- Adjointness of multiplication by $x$ on $\mathbb{C}[X]$ and formal differentiation
$\frac{\mathrm{d}}{\mathrm{d}t}$ on $\mathbb{C}\llbracket X \rrbracket$:
$\langle f(t) \mid x\, p(x) \rangle = \langle f'(t) \mid p(x) \rangle$. -/
theorem umbralPair_mul_X_right (f : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f (Polynomial.X * p) = umbralPair (d⁄dX f) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, umbralPair_add_right, umbralPair_add_right, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C c),
      mul_assoc, ← pow_succ', umbralPair_C_mul_right, umbralPair_C_mul_right,
      umbralPair_derivative_left]

/-- Two formal power series are equal if they have equal umbral pairings against all $x^n$. -/
theorem eq_of_umbralPair_X_pow_eq {f g : ℂ⟦X⟧}
    (h : ∀ n : ℕ, umbralPair f (Polynomial.X ^ n) = umbralPair g (Polynomial.X ^ n)) :
    f = g := by
  ext n
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    ((umbralPair_X_pow f n).symm.trans ((h n).trans (umbralPair_X_pow g n)))

/-- Two polynomials are equal if they have equal umbral pairings against all $t^k$. -/
theorem poly_eq_of_umbralPair_X_pow_eq {p q : ℂ[X]}
    (h : ∀ k : ℕ, umbralPair (PowerSeries.X ^ k) p = umbralPair (PowerSeries.X ^ k) q) :
    p = q := by
  ext k
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    ((umbralPair_X_pow_left k p).symm.trans ((h k).trans (umbralPair_X_pow_left k q)))

/-! ### 2. Umbral operator action on $\mathbb{C}[X]$ -/

/-- The umbral operator action $f(t) \cdot p(x)$ of formal power series
$f \in \mathbb{C}\llbracket X \rrbracket$ on polynomials $p \in \mathbb{C}[X]$, sending $X^n$ to
$\sum_{k=0}^n n^{\underline{k}} ([X^k] f)\, X^{n-k}$. -/
noncomputable def umbralOp : ℂ⟦X⟧ →ₗ[ℂ] (ℂ[X] →ₗ[ℂ] ℂ[X]) where
  toFun f :=
    Polynomial.lsum (R := ℂ) (A := ℂ) (M := ℂ[X]) fun n ↦
      LinearMap.toSpanSingleton ℂ ℂ[X]
        (∑ k ∈ Finset.range (n + 1),
          (n.descFactorial k : ℂ) • PowerSeries.coeff k f • (Polynomial.X : ℂ[X]) ^ (n - k))
  map_add' f g := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, lsum_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.add_apply, map_add, add_smul, Finset.sum_add_distrib, smul_add, Polynomial.sum_def]
  map_smul' r f := by
    refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, lsum_apply, LinearMap.toSpanSingleton_apply,
      PowerSeries.coeff_smul, LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum,
      Polynomial.sum_def, smul_eq_mul, ← Polynomial.C_mul']
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul]; ring

/-- Definitional unfolding of `umbralOp`. -/
theorem umbralOp_def (f : ℂ⟦X⟧) :
    umbralOp f =
      Polynomial.lsum (R := ℂ) (A := ℂ) (M := ℂ[X]) fun n ↦
        LinearMap.toSpanSingleton ℂ ℂ[X]
          (∑ k ∈ Finset.range (n + 1),
            (n.descFactorial k : ℂ) • PowerSeries.coeff k f • (Polynomial.X : ℂ[X]) ^ (n - k)) := by
  rfl

/-- Explicit action of `umbralOp f` on a monomial $X^n$ via falling factorials. -/
theorem umbralOp_X_pow_monomial (f : ℂ⟦X⟧) (n : ℕ) :
    umbralOp f (Polynomial.X ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.descFactorial k : ℂ) • PowerSeries.coeff k f • (Polynomial.X : ℂ[X]) ^ (n - k) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, umbralOp_def, Polynomial.lsum_apply]
  simp

/-- Binomial-umbral expansion of `umbralOp f (X ^ n)`:
$f(t) x^n = \sum_{j=0}^n \binom{n}{j} \langle f(t) \mid x^{n-j} \rangle x^j$. -/
theorem umbralOp_X_pow_eq_sum_choose (f : ℂ⟦X⟧) (n : ℕ) :
    umbralOp f (Polynomial.X ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * umbralPair f (Polynomial.X ^ (n - j))) •
          (Polynomial.X : ℂ[X]) ^ j := by
  rw [umbralOp_X_pow_monomial, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdesc : n.descFactorial (n - j) = n.choose j * (n - j).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hjn, mul_comm]
  rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn, umbralPair_X_pow, smul_smul,
    hdesc]
  push_cast
  rw [mul_assoc]

/-- Adjointness of power-series multiplication and the umbral operator action:
$\langle f(t) g(t) \mid p(x) \rangle = \langle f(t) \mid g(t) p(x) \rangle$. -/
theorem umbralPair_mul (f g : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair (f * g) p = umbralPair f (umbralOp g p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [umbralPair_add_right, hp, hq, map_add, umbralPair_add_right]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', umbralPair_smul_right,
      map_smul, umbralPair_smul_right]
    congr 1
    rw [umbralPair_X_pow, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_reflect, Finset.mul_sum, umbralOp_X_pow_monomial, umbralPair_sum_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : n.descFactorial k * (n - k).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linarith [Nat.choose_mul_factorial_mul_factorial hkn]
    simp only [show n.succ - 1 - k = n - k by omega, Nat.sub_sub_self hkn, umbralPair_smul_right,
      umbralPair_X_pow]
    rw [← hfac]
    push_cast; ring

/-- Symmetry of the umbral pairing with operator action:
$\langle f(t) \mid g(t) p(x) \rangle = \langle g(t) \mid f(t) p(x) \rangle$. -/
theorem umbralPair_umbralOp_comm (f g : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralPair f (umbralOp g p) = umbralPair g (umbralOp f p) := by
  rw [← umbralPair_mul, mul_comm, umbralPair_mul]

/-- Multiplicativity (module associativity) of `umbralOp`:
$(f g) \cdot p = f \cdot (g \cdot p)$. -/
theorem umbralOp_mul (f g : ℂ⟦X⟧) (p : ℂ[X]) :
    umbralOp (f * g) p = umbralOp f (umbralOp g p) := by
  refine poly_eq_of_umbralPair_X_pow_eq fun k ↦ ?_
  rw [← umbralPair_mul, ← mul_assoc, umbralPair_mul, umbralPair_mul]

@[simp]
theorem umbralOp_one (p : ℂ[X]) : umbralOp 1 p = p := by
  refine poly_eq_of_umbralPair_X_pow_eq fun k ↦ ?_
  rw [← umbralPair_mul, mul_one]

@[simp]
theorem umbralOp_C (c : ℂ) (p : ℂ[X]) : umbralOp (PowerSeries.C c) p = c • p := by
  refine poly_eq_of_umbralPair_X_pow_eq fun k ↦ ?_
  rw [← umbralPair_mul, mul_comm, umbralPair_C_mul_left, umbralPair_smul_right]

/-- Exponential generating expansion of any formal power series via its umbral evaluations:
$f(t) = \sum_{k=0}^\infty \langle f(t) \mid x^k \rangle \frac{t^k}{k!}$. -/
theorem eq_mk_umbralPair_div_factorial (f : ℂ⟦X⟧) :
    f = PowerSeries.mk fun k ↦ umbralPair f (Polynomial.X ^ k) / (k.factorial : ℂ) := by
  ext k
  rw [PowerSeries.coeff_mk, umbralPair_X_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- Taylor-umbral expansion of any polynomial via pairings against $t^k$:
$p(x) = \sum_{k} \langle t^k \mid p(x) \rangle \frac{x^k}{k!}$. -/
theorem eq_sum_umbralPair_X_pow (p : ℂ[X]) :
    p = p.sum fun k _ ↦
      (umbralPair (PowerSeries.X ^ k) p / (k.factorial : ℂ)) • (Polynomial.X : ℂ[X]) ^ k := by
  conv_lhs => rw [← p.sum_monomial_eq]
  rw [Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [umbralPair_X_pow_left,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]

/-- The umbral operator of $t$ acts as formal differentiation $\frac{\mathrm{d}}{\mathrm{d}x}$ on
$\mathbb{C}[X]$. -/
@[simp] theorem umbralOp_X (p : ℂ[X]) : umbralOp PowerSeries.X p = Polynomial.derivative p := by
  refine poly_eq_of_umbralPair_X_pow_eq fun k ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, umbralPair_add_right, umbralPair_add_right, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul, map_smul,
      umbralPair_smul_right, umbralPair_smul_right]
    congr 1
    rw [← umbralPair_mul, ← pow_succ, umbralPair_X_pow_X_pow]
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, umbralPair_C_mul_right,
        umbralPair_X_pow_X_pow]
      split_ifs with h1 h2
      · subst h2; rw [Nat.factorial_succ]; push_cast; rfl
      · omega
      · omega
      · simp

/-- The umbral operator of $t^k$ acts as the $k$-th iterated derivative
$\frac{\mathrm{d}^k}{\mathrm{d}x^k}$ on $\mathbb{C}[X]$. -/
theorem umbralOp_X_pow (k : ℕ) (p : ℂ[X]) :
    umbralOp (PowerSeries.X ^ k) p = Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ', umbralOp_mul, umbralOp_X, ih, Function.iterate_succ_apply']

/-- The umbral operator of $e^{y t}$ acts as the translation shift $p(x) \mapsto p(x + y)$. -/
theorem umbralOp_rescale_exp (y : ℂ) (p : ℂ[X]) :
    umbralOp (PowerSeries.rescale y (PowerSeries.exp ℂ)) p =
      p.comp (Polynomial.X + Polynomial.C y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.add_comp, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul,
      Polynomial.smul_comp, Polynomial.X_pow_comp]
    congr 1
    rw [umbralOp_X_pow_eq_sum_choose, Commute.add_pow (Commute.all _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : ((n - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [umbralPair_X_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
    push_cast
    rw [mul_left_comm ((n - j).factorial : ℂ), mul_one_div_cancel hm, mul_one,
      Polynomial.smul_eq_C_mul, Polynomial.C_mul, Polynomial.C_eq_natCast, ← Polynomial.C_pow]
    ring

/-- Pointwise evaluation of the exponential shift operator: $(e^{y t} p)(x) = p(x + y)$. -/
theorem eval_umbralOp_rescale_exp (y x : ℂ) (p : ℂ[X]) :
    (umbralOp (PowerSeries.rescale y (PowerSeries.exp ℂ)) p).eval x = p.eval (x + y) := by
  rw [umbralOp_rescale_exp, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Pairing $1$ with a polynomial evaluates it at $0$: $\langle 1 \mid p(x) \rangle = p(0)$. -/
theorem umbralPair_one_left (p : ℂ[X]) : umbralPair 1 p = p.eval 0 := by
  have h0 := umbralPair_X_pow_left 0 p
  rwa [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.coeff_zero_eq_eval_zero]
    at h0

/-- Pairing $e^{y t}$ with a polynomial evaluates it at $y$:
$\langle e^{y t} \mid p(x) \rangle = p(y)$. -/
theorem umbralPair_rescale_exp (y : ℂ) (p : ℂ[X]) :
    umbralPair (PowerSeries.rescale y (PowerSeries.exp ℂ)) p = p.eval y := by
  rw [← one_mul (PowerSeries.rescale y (PowerSeries.exp ℂ)), umbralPair_mul,
    umbralPair_one_left, eval_umbralOp_rescale_exp, zero_add]

/-! ### 3. Invertible series, delta series, and compositional inverse -/

/-- A formal power series $g \in \mathbb{C}\llbracket X \rrbracket$ is an *invertible series* if
its order $O(g)$ equals $0$, equivalently its constant term is nonzero. -/
def IsInvertibleSeries (g : ℂ⟦X⟧) : Prop :=
  g.order = 0

/-- Definitional unfolding of `IsInvertibleSeries`. -/
theorem isInvertibleSeries_def (g : ℂ⟦X⟧) :
    IsInvertibleSeries g ↔ g.order = 0 := by
  rfl

@[simp, grind =]
theorem isInvertibleSeries_iff {g : ℂ⟦X⟧} :
    IsInvertibleSeries g ↔ PowerSeries.constantCoeff g ≠ 0 := by
  rw [isInvertibleSeries_def, ← not_iff_not]
  exact PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.trans not_not.symm

/-- A formal power series over $\mathbb{C}$ is an invertible series if and only if it is a unit in
$\mathbb{C}\llbracket X \rrbracket$. -/
theorem isInvertibleSeries_iff_isUnit {g : ℂ⟦X⟧} :
    IsInvertibleSeries g ↔ IsUnit g := by
  rw [isInvertibleSeries_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

theorem IsInvertibleSeries.one : IsInvertibleSeries 1 := by simp
theorem IsInvertibleSeries.mul {g h : ℂ⟦X⟧} (hg : IsInvertibleSeries g)
    (hh : IsInvertibleSeries h) : IsInvertibleSeries (g * h) := by simp_all
theorem IsInvertibleSeries.inv {g : ℂ⟦X⟧} (hg : IsInvertibleSeries g) :
    IsInvertibleSeries g⁻¹ := by simp_all
theorem IsInvertibleSeries.pow {g : ℂ⟦X⟧} (hg : IsInvertibleSeries g) (n : ℕ) :
    IsInvertibleSeries (g ^ n) := by simp_all

/-- A formal power series $f \in \mathbb{C}\llbracket X \rrbracket$ is a *delta series* if its
order $O(f)$ equals $1$, equivalently $f(0) = 0$ and $[X^1] f \ne 0$. -/
def IsDeltaSeries (f : ℂ⟦X⟧) : Prop := f.order = 1

/-- Definitional unfolding of `IsDeltaSeries`. -/
theorem isDeltaSeries_def (f : ℂ⟦X⟧) : IsDeltaSeries f ↔ f.order = 1 := by rfl

@[simp, grind =]
theorem isDeltaSeries_iff {f : ℂ⟦X⟧} :
    IsDeltaSeries f ↔ PowerSeries.constantCoeff f = 0 ∧ PowerSeries.coeff 1 f ≠ 0 := by
  rw [isDeltaSeries_def, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  constructor
  · rintro ⟨h1, h0⟩
    exact ⟨by simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0 0 zero_lt_one, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0

theorem isDeltaSeries_X : IsDeltaSeries PowerSeries.X := by simp
theorem isDeltaSeries_exp_sub_one : IsDeltaSeries (PowerSeries.exp ℂ - 1) := by
  simp [PowerSeries.coeff_exp]
theorem isDeltaSeries_log : IsDeltaSeries (PowerSeries.log ℂ) := by simp

/-- The compositional inverse $\bar{f} \in \mathbb{C}\llbracket X \rrbracket$ of a delta series
$f$, constructed via `PowerSeries.substInvOfIsUnit` when $[X^1] f$ is a unit and defaulting to $0$
otherwise. -/
noncomputable def compInv (f : ℂ⟦X⟧) : ℂ⟦X⟧ := by
  classical
  exact if h : IsUnit (PowerSeries.coeff 1 f) then f.substInvOfIsUnit h else 0

/-- Definitional unfolding of `compInv`. -/
theorem compInv_def (f : ℂ⟦X⟧) :
    compInv f =
      have := Classical.propDecidable (IsUnit (PowerSeries.coeff 1 f))
      if h : IsUnit (PowerSeries.coeff 1 f) then f.substInvOfIsUnit h else 0 := by rfl

theorem IsDeltaSeries.isUnit_coeff_one {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    IsUnit (PowerSeries.coeff 1 f) := isUnit_iff_ne_zero.mpr (isDeltaSeries_iff.mp hf).2

theorem IsDeltaSeries.compInv_eq_substInvOfIsUnit {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    compInv f = f.substInvOfIsUnit hf.isUnit_coeff_one := by
  have h1 : PowerSeries.coeff 1 f ≠ 0 := (isDeltaSeries_iff.mp hf).2
  simp [compInv, h1]

@[simp] theorem constantCoeff_compInv (f : ℂ⟦X⟧) :
    PowerSeries.constantCoeff (compInv f) = 0 := by
  classical
  simp only [compInv]; split_ifs with h
  · exact PowerSeries.constantCoeff_substInvOfIsUnit f h
  · simp

/-- Zero constant term of the compositional inverse of a delta series. -/
theorem IsDeltaSeries.constantCoeff_compInv {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    PowerSeries.constantCoeff (compInv f) = 0 := by
  rw [hf.compInv_eq_substInvOfIsUnit, PowerSeries.constantCoeff_substInvOfIsUnit]

/-- Every compositional inverse `compInv f` is valid for formal substitution. -/
theorem IsDeltaSeries.hasSubst_compInv {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    PowerSeries.HasSubst (compInv f) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' hf.constantCoeff_compInv

/-- Every delta series has zero constant term and is valid for formal substitution. -/
theorem IsDeltaSeries.hasSubst {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) : PowerSeries.HasSubst f :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (isDeltaSeries_iff.mp hf).1

/-- Right compositional inversion $f(\bar{f}(t)) = t$ for any delta series $f$. -/
theorem IsDeltaSeries.subst_compInv_right {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    f.subst (compInv f) = PowerSeries.X := by
  rw [hf.compInv_eq_substInvOfIsUnit]
  exact f.subst_substInvOfIsUnit_right (isDeltaSeries_iff.mp hf).1 hf.isUnit_coeff_one

/-- Left compositional inversion $\bar{f}(f(t)) = t$ for any delta series $f$. -/
theorem IsDeltaSeries.subst_compInv_left {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    (compInv f).subst f = PowerSeries.X := by
  rw [hf.compInv_eq_substInvOfIsUnit]
  exact f.subst_substInvOfIsUnit_left (isDeltaSeries_iff.mp hf).1 hf.isUnit_coeff_one

theorem IsDeltaSeries.isDeltaSeries_compInv {f : ℂ⟦X⟧} (hf : IsDeltaSeries f) :
    IsDeltaSeries (compInv f) := by
  rw [isDeltaSeries_iff]
  refine ⟨hf.constantCoeff_compInv, ?_⟩
  rw [hf.compInv_eq_substInvOfIsUnit, PowerSeries.coeff_one_substInvOfIsUnit]
  exact Units.ne_zero _

/-- Uniqueness of the right compositional inverse of a delta series. -/
theorem IsDeltaSeries.compInv_eq_of_subst_right {f q : ℂ⟦X⟧} (hf : IsDeltaSeries f)
    (hq : PowerSeries.HasSubst q) (hfq : f.subst q = PowerSeries.X) : compInv f = q := by
  rw [hf.compInv_eq_substInvOfIsUnit]
  exact (f.eq_substInvOfIsUnit_of_subst_eq_X (isDeltaSeries_iff.mp hf).1
    hf.isUnit_coeff_one hq hfq).symm

@[simp] theorem compInv_X : compInv PowerSeries.X = PowerSeries.X :=
  isDeltaSeries_X.compInv_eq_of_subst_right PowerSeries.HasSubst.X' (PowerSeries.X_subst _)

@[simp] theorem compInv_exp_sub_one : compInv (PowerSeries.exp ℂ - 1) = PowerSeries.log ℂ := by
  refine isDeltaSeries_exp_sub_one.compInv_eq_of_subst_right PowerSeries.HasSubst.log ?_
  rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log ℂ,
    ← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℂ), map_one]
  ring

end Papers.arxiv_1401_3079
