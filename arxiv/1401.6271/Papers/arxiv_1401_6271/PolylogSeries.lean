module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Roberto B. Corcino,
   "More Properties on Multi Poly-Euler Polynomials", arXiv:1401.6271 (v1),
   https://arxiv.org/abs/1401.6271, Boletin de la Sociedad Matematica Mexicana 21(2) (2015),
   149-162, doi:10.1007/s40590-015-0061-y. Original paper copyright (c) 2014 Hassan Jolany and
   Roberto B. Corcino, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal and Real Polylogarithms, Bivariate Factorization, and Poly-Euler Foundations

This module provides the formal power series and real-analytic polylogarithm infrastructure,
finite-difference coefficient expansions, the bivariate negative-index multiple polylogarithm
factorization in `MvPowerSeries (Fin 2) ℝ`, and foundational single-index poly-Euler and
generalized poly-Euler series and polynomial definitions.

## Main declarations

- `Papers.«arxiv-1401.6271».coeff_pow_eq_zero_of_constantCoeff_eq_zero`: vanishing of low-degree
  coefficients of powers of a constant-free univariate formal power series.
- `Papers.«arxiv-1401.6271».formalPolylog`, `Papers.«arxiv-1401.6271».formalMultiplePolylog`: formal
  single- and multiple-index polylogarithms of constant-free formal power series in `ℝ⟦X⟧`,
  together with coefficient, rescaling, and `HasSum` APIs.
- `Papers.«arxiv-1401.6271».realPolylog`, `Papers.«arxiv-1401.6271».summable_realPolylog`,
  `Papers.«arxiv-1401.6271».realPolylog_nat_add_one_eq_multipleZeta_polylog`: real-analytic
  integer-weight polylogarithm series and bridge to `MultipleZeta.polylog`.
- `Papers.«arxiv-1401.6271».factorial_mul_coeff_one_sub_exp_pow_mul_exp`,
  `Papers.«arxiv-1401.6271».coeff_formalMultiplePolylog_one_sub_exp_mul_exp`,
  `Papers.«arxiv-1401.6271».hasSum_formalMultiplePolylog_one_sub_exp_mul_exp`: finite-difference
  binomial coefficient expansions for powers of `1 - exp(-γ X)` times `exp(α X)` and for
  `formalMultiplePolylog k (1 - exp(-γ X)) * exp(α X)`.
- `Papers.«arxiv-1401.6271».negMultiPolylogBivar`,
  `Papers.«arxiv-1401.6271».negMultiPolylogBivar_eq`: bivariate generating series of
  negative-index multiple polylogarithms and its rational product factorization in
  `MvPowerSeries (Fin 2) ℝ`.
- `Papers.«arxiv-1401.6271».polyEulerSeries`, `Papers.«arxiv-1401.6271».polyEuler`,
  `Papers.«arxiv-1401.6271».genPolyEulerSeries`, `Papers.«arxiv-1401.6271».genPolyEuler`,
  `Papers.«arxiv-1401.6271».genPolyEulerNumSeries`, `Papers.«arxiv-1401.6271».genPolyEulerNum`,
  `Papers.«arxiv-1401.6271».genPolyEulerTwoSeries`, `Papers.«arxiv-1401.6271».genPolyEulerTwo`,
  `Papers.«arxiv-1401.6271».symPolyEuler`, `Papers.«arxiv-1401.6271».symPolyEulerDoubleSeries`:
  foundational single-index poly-Euler generating series, polynomials, numbers, and symmetrized
  poly-Euler polynomials, with specializations and weight-zero evaluations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.6271v1`):
- Eq. (3) (line 88): `polyEulerSeries`, `polyEuler`.
- Eq. (4) (line 95): `genPolyEulerSeries`, `genPolyEuler`, `genPolyEulerNumSeries`,
  `genPolyEulerNum`.
- Section 1 polylogarithms (lines 84, 113; Eq. (6)): `formalPolylog`, `formalMultiplePolylog`,
  `realPolylog`.
- Eq. (12) (line 202): `genPolyEulerTwoSeries`, `genPolyEulerTwo`.
- Definition 2.6 / Eq. (13) (lines 219–224): `symPolyEuler`, `symPolyEulerDoubleSeries`.
- Theorems 2.7 and 3.6 / Eqs. (14), (19) (negative-index polylogarithm factorization steps):
  `negMultiPolylogBivar`, `negMultiPolylogBivar_eq`.
- Theorem 3.4 / Eq. (17) (multiple polylogarithm coefficient expansion step):
  `factorial_mul_coeff_one_sub_exp_pow_mul_exp`,
  `coeff_formalMultiplePolylog_one_sub_exp_mul_exp`,
  `hasSum_formalMultiplePolylog_one_sub_exp_mul_exp`.

## Formalization notes

In `main.tex`, the displayed polylogarithm formulas write `n = 0` or
`0 ≤ m₁ ≤ ... ≤ mᵣ` in the index ranges even though the terms divide by `n^k` and
`m₁^{k₁} ... mᵣ^{kᵣ}` and subsequent proofs sum strictly over `m > 0` and
`0 < m₁ < m₂ < ... < mᵣ`. This module uses the standard positive strictly-increasing index domain
`0 < m₁ < ... < mᵣ` (equivalently shifted by `+1` from `0 ≤ m₁ < ... < mᵣ`).
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

/-! ### Low-Degree Vanishing and Formal Single Polylogarithm -/

section FormalPolylog

/-- If `f : ℝ⟦X⟧` has vanishing constant coefficient, then every coefficient of `f ^ m` of degree
strictly less than `m` is zero. -/
theorem coeff_pow_eq_zero_of_constantCoeff_eq_zero {f : ℝ⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ m n : ℕ, n < m → PowerSeries.coeff n (f ^ m) = 0 := by
  intro m n hnm
  have hshift : f = PowerSeries.X * PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) f := by
    simpa [hf] using PowerSeries.sub_const_eq_X_mul_shift f
  rw [hshift, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hnm)]

/-- Formal integer-weight polylogarithm `Li_k(f) = ∑_{m ≥ 1} f ^ m / m ^ k` in `ℝ⟦X⟧`, truncated at
each coefficient `n` to the range `1 ≤ m ≤ n` (which is exact whenever `constantCoeff f = 0`). -/
noncomputable def formalPolylog (k : ℤ) (f : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range n, (((m + 1 : ℝ) ^ k)⁻¹) * PowerSeries.coeff n (f ^ (m + 1))

/-- Explicit defining formula for `formalPolylog`. -/
theorem formalPolylog_def (k : ℤ) (f : ℝ⟦X⟧) :
    formalPolylog k f = PowerSeries.mk fun n ↦
      ∑ m ∈ Finset.range n, (((m + 1 : ℝ) ^ k)⁻¹) * PowerSeries.coeff n (f ^ (m + 1)) := by
  unfold formalPolylog; rfl

@[simp, grind =]
theorem coeff_formalPolylog (k : ℤ) (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (formalPolylog k f) =
      ∑ m ∈ Finset.range n, (((m + 1 : ℝ) ^ k)⁻¹) * PowerSeries.coeff n (f ^ (m + 1)) := by
  rw [formalPolylog_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_formalPolylog (k : ℤ) (f : ℝ⟦X⟧) :
    PowerSeries.constantCoeff (formalPolylog k f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalPolylog]; simp

/-- When `constantCoeff f = 0`, the `n`-th coefficient of `formalPolylog k f` equals the partial
sum over `Finset.range N` for any `N ≥ n`. -/
theorem coeff_formalPolylog_eq_sum_range (k : ℤ) {f : ℝ⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (formalPolylog k f) =
      ∑ m ∈ Finset.range N, (((m + 1 : ℝ) ^ k)⁻¹) * PowerSeries.coeff n (f ^ (m + 1)) := by
  rw [coeff_formalPolylog]
  refine Finset.sum_subset (Finset.range_mono hN) fun m _ hm ↦ ?_
  have hlt : n < m + 1 := by rw [Finset.mem_range] at hm; omega
  rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hf (m + 1) n hlt, mul_zero]

/-- When `constantCoeff f = 0`, the infinite series for the `n`-th coefficient of `formalPolylog`
converges (having finite support) to `PowerSeries.coeff n (formalPolylog k f)`. -/
theorem hasSum_coeff_formalPolylog (k : ℤ) {f : ℝ⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    HasSum (fun m : ℕ ↦ (((m + 1 : ℝ) ^ k)⁻¹) * PowerSeries.coeff n (f ^ (m + 1)))
      (PowerSeries.coeff n (formalPolylog k f)) := by
  rw [coeff_formalPolylog]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  have hlt : n < m + 1 := by rw [Finset.mem_range] at hm; omega
  rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hf (m + 1) n hlt, mul_zero]

/-- Rescaling commutes with `formalPolylog`. -/
theorem formalPolylog_rescale (a : ℝ) (k : ℤ) (f : ℝ⟦X⟧) :
    PowerSeries.rescale a (formalPolylog k f) = formalPolylog k (PowerSeries.rescale a f) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_formalPolylog, coeff_formalPolylog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← map_pow, PowerSeries.coeff_rescale]; ring

end FormalPolylog

/-! ### Formal Multiple Polylogarithm -/

section FormalMultiplePolylog

/-- Formal multiple polylogarithm `Li_{(k₁, …, kᵣ)}(f)` in `ℝ⟦X⟧`, equal to `1` for `r = 0` and
summing over strictly increasing positive indices `0 < m₁ < … < mᵣ ≤ n` at degree `n` for
`r = r' + 1`. -/
noncomputable def formalMultiplePolylog : {r : ℕ} → (Fin r → ℤ) → ℝ⟦X⟧ → ℝ⟦X⟧
  | 0, _, _ => 1
  | r + 1, k, f =>
    PowerSeries.mk fun n ↦
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ ((m.1 (Fin.last r) : ℕ) + 1))

/-- Explicit defining formula for `formalMultiplePolylog`. -/
theorem formalMultiplePolylog_def :
    ∀ {r : ℕ} (k : Fin r → ℤ) (f : ℝ⟦X⟧),
      formalMultiplePolylog k f =
        match r, k with
        | 0, _ => 1
        | r + 1, k =>
          PowerSeries.mk fun n ↦
            ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
              (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
                PowerSeries.coeff n (f ^ ((m.1 (Fin.last r) : ℕ) + 1))
  | 0, _, _ => by simp [formalMultiplePolylog]
  | _ + 1, _, _ => by simp [formalMultiplePolylog]

@[simp]
theorem formalMultiplePolylog_zero (k : Fin 0 → ℤ) (f : ℝ⟦X⟧) :
    formalMultiplePolylog k f = 1 := by
  rw [formalMultiplePolylog_def]

@[simp, grind =]
theorem coeff_formalMultiplePolylog_succ {r : ℕ} (k : Fin (r + 1) → ℤ) (f : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (formalMultiplePolylog k f) =
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ ((m.1 (Fin.last r) : ℕ) + 1)) := by
  rw [formalMultiplePolylog_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_formalMultiplePolylog_succ {r : ℕ} (k : Fin (r + 1) → ℤ) (f : ℝ⟦X⟧) :
    PowerSeries.constantCoeff (formalMultiplePolylog k f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalMultiplePolylog_succ]
  exact Finset.sum_eq_zero fun m _ ↦ Fin.elim0 (m.1 0)

@[simp]
theorem formalMultiplePolylog_one (k : Fin 1 → ℤ) (f : ℝ⟦X⟧) :
    formalMultiplePolylog k f = formalPolylog (k 0) f := by
  ext n
  rw [coeff_formalMultiplePolylog_succ, coeff_formalPolylog]
  let e : {m : Fin 1 → Fin n // StrictMono m} ≃ Fin n :=
    { toFun := fun m ↦ m.1 0
      invFun := fun j ↦ ⟨fun _ ↦ j, fun a b hab ↦
        (ne_of_lt hab (Subsingleton.elim a b)).elim⟩
      left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by rw [Subsingleton.elim i 0])
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun j : Fin n ↦
    (((j : ℕ) + 1 : ℝ) ^ k 0)⁻¹ * PowerSeries.coeff n (f ^ ((j : ℕ) + 1))) (fun m ↦ by simp [e])]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (((j + 1 : ℝ) ^ k 0)⁻¹) * PowerSeries.coeff n (f ^ (j + 1))) n

/-- Rescaling commutes with `formalMultiplePolylog`. -/
theorem formalMultiplePolylog_rescale (a : ℝ) {r : ℕ} (k : Fin r → ℤ) (f : ℝ⟦X⟧) :
    PowerSeries.rescale a (formalMultiplePolylog k f) =
      formalMultiplePolylog k (PowerSeries.rescale a f) := by
  cases r with
  | zero => simp
  | succ r =>
    ext n
    rw [PowerSeries.coeff_rescale, coeff_formalMultiplePolylog_succ,
      coeff_formalMultiplePolylog_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← map_pow, PowerSeries.coeff_rescale]; ring

private def strictMonoSuccEmb (r n : ℕ) :
    {m : Fin (r + 1) → Fin n // StrictMono m} ↪
      {m : Fin (r + 1) → ℕ // (∀ i, 0 < m i) ∧ StrictMono m} where
  toFun m := ⟨fun i ↦ (m.1 i : ℕ) + 1,
    ⟨fun _ ↦ Nat.succ_pos _, fun _ _ hab ↦ Nat.succ_lt_succ (m.2 hab)⟩⟩
  inj' m₁ m₂ h := by
    apply Subtype.ext; funext i; apply Fin.ext
    have hi : (m₁.1 i : ℕ) + 1 = (m₂.1 i : ℕ) + 1 := congrFun (congrArg Subtype.val h) i
    exact Nat.succ.inj hi

@[simp]
private lemma strictMonoSuccEmb_val {r n : ℕ} (m : {m : Fin (r + 1) → Fin n // StrictMono m})
    (i : Fin (r + 1)) : (strictMonoSuccEmb r n m).1 i = (m.1 i : ℕ) + 1 := rfl

private lemma lt_last_of_notMem_map_strictMonoSuccEmb {r n : ℕ}
    {m : {m : Fin (r + 1) → ℕ // (∀ i, 0 < m i) ∧ StrictMono m}}
    (hm : m ∉ Finset.univ.map (strictMonoSuccEmb r n)) :
    n < m.1 (Fin.last r) := by
  by_contra hle
  push Not at hle
  apply hm
  rw [Finset.mem_map]
  have hbound : ∀ i : Fin (r + 1), m.1 i - 1 < n := fun i ↦ by
    have hi1 : 1 ≤ m.1 i := m.2.1 i
    have hi2 : m.1 i ≤ m.1 (Fin.last r) := m.2.2.monotone (Fin.le_last i)
    omega
  refine ⟨⟨fun i ↦ ⟨m.1 i - 1, hbound i⟩, fun a b hab ↦ ?_⟩, Finset.mem_univ _, ?_⟩
  · change m.1 a - 1 < m.1 b - 1
    have ha : 1 ≤ m.1 a := m.2.1 a
    have hab' : m.1 a < m.1 b := m.2.2 hab
    omega
  · apply Subtype.ext; funext i
    have hi : 1 ≤ m.1 i := m.2.1 i
    change m.1 i - 1 + 1 = m.1 i
    omega

/-- When `constantCoeff f = 0`, the infinite series over strictly increasing positive tuples
`0 < m₁ < … < m_{r+1}` converges (with finite support) to the `n`-th coefficient of
`formalMultiplePolylog k f`. -/
theorem hasSum_coeff_formalMultiplePolylog {r : ℕ} (k : Fin (r + 1) → ℤ) {f : ℝ⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    HasSum
      (fun m : {m : Fin (r + 1) → ℕ // (∀ i, 0 < m i) ∧ StrictMono m} ↦
        (∏ i : Fin (r + 1), ((m.1 i : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ m.1 (Fin.last r)))
      (PowerSeries.coeff n (formalMultiplePolylog k f)) := by
  rw [coeff_formalMultiplePolylog_succ]
  have hsum :
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ ((m.1 (Fin.last r) : ℕ) + 1)) =
      ∑ m ∈ Finset.univ.map (strictMonoSuccEmb r n),
        (∏ i : Fin (r + 1), ((m.1 i : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ m.1 (Fin.last r)) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hf _ n
    (lt_last_of_notMem_map_strictMonoSuccEmb hm), mul_zero]

end FormalMultiplePolylog

/-! ### Real-Analytic Integer-Weight Polylogarithm -/

section RealPolylog

/-- Real-analytic integer-weight polylogarithm `Li_k(z) = ∑_{m ≥ 0} z ^ (m + 1) / (m + 1) ^ k`. -/
noncomputable def realPolylog (k : ℤ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℝ) ^ k)

/-- Explicit series definition of `realPolylog`. -/
theorem realPolylog_def (k : ℤ) (z : ℝ) :
    realPolylog k z = ∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℝ) ^ k) := by
  unfold realPolylog; rfl

@[simp, grind =]
theorem realPolylog_zero_right (k : ℤ) : realPolylog k 0 = 0 := by
  rw [realPolylog_def]; simp [pow_succ]

/-- For every integer weight `k : ℤ` and every `z : ℝ` with `|z| < 1`, the defining series of
`realPolylog k z` is summable. -/
theorem summable_realPolylog (k : ℤ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ z ^ (m + 1) / ((m + 1 : ℝ) ^ k)) := by
  cases k with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using MultipleZeta.summable_polylog k hz
  | negSucc k =>
    have hnorm : ‖|z|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hz
    have hdom : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * |z| ^ (m + 1)) := by
      simpa [Function.comp_def] using
        (summable_pow_mul_geometric_of_norm_lt_one (k + 1) hnorm).comp_injective
          (add_left_injective 1)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, zpow_negSucc, abs_inv, abs_pow, abs_of_pos hpos,
      div_inv_eq_mul, mul_comm]
    simp [Nat.cast_add, Nat.cast_one]

/-- Bridge between `realPolylog` at positive integer weights `k + 1` and
`MultipleZeta.polylog`. -/
theorem realPolylog_nat_add_one_eq_multipleZeta_polylog (k : ℕ) (z : ℝ) :
    realPolylog ((k + 1 : ℕ) : ℤ) z = MultipleZeta.polylog (k + 1) z := by
  rw [realPolylog_def, MultipleZeta.polylog_def]; simp only [zpow_natCast]

end RealPolylog

/-! ### Finite-Difference Binomial Expansions -/

section FiniteDifference

private lemma constantCoeff_rescale_exp (c : ℝ) :
    PowerSeries.constantCoeff (PowerSeries.rescale c (PowerSeries.exp ℝ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]

private lemma constantCoeff_one_sub_rescale_exp (c : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.rescale c (PowerSeries.exp ℝ)) = 0 := by
  rw [map_sub, map_one, constantCoeff_rescale_exp, sub_self]

/-- Binomial expansion of `(n!) * coeff n ((1 - exp(-γ X)) ^ m * exp(α X))` as an alternating
finite-difference sum `∑_{j=0}^m (-1)^j C(m, j) (α - j γ)^n`. -/
theorem factorial_mul_coeff_one_sub_exp_pow_mul_exp (m n : ℕ) (α γ : ℝ) :
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        ((1 - PowerSeries.rescale (-γ) (PowerSeries.exp ℝ)) ^ m *
          PowerSeries.rescale α (PowerSeries.exp ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * (α - (j : ℝ) * γ) ^ n := by
  have hbin :
      (1 - PowerSeries.rescale (-γ) (PowerSeries.exp ℝ)) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C ((-1 : ℝ) ^ j * (m.choose j : ℝ)) *
            PowerSeries.rescale (-(j : ℝ) * γ) (PowerSeries.exp ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← map_pow,
      PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
    have hC : ((-1 : ℝ⟦X⟧) ^ j) * (m.choose j : ℝ⟦X⟧) =
        PowerSeries.C ((-1 : ℝ) ^ j * (m.choose j : ℝ)) := by simp
    have h1 :
        ((-1 : ℝ⟦X⟧) ^ j * PowerSeries.rescale (-(j : ℝ) * γ) (PowerSeries.exp ℝ)) *
          (m.choose j : ℝ⟦X⟧) =
        PowerSeries.C ((-1 : ℝ) ^ j * (m.choose j : ℝ)) *
          PowerSeries.rescale (-(j : ℝ) * γ) (PowerSeries.exp ℝ) := by
      rw [← hC]; ring
    have harg : -γ * (j : ℝ) = -(j : ℝ) * γ := by ring
    simpa [harg] using h1
  rw [hbin, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have harg : -(j : ℝ) * γ + α = α - (j : ℝ) * γ := by ring
  rw [harg]
  simp only [map_div₀, map_one, map_natCast]
  field_simp [hfac]

/-- Vanishing of the alternating finite-difference sum for `n < m`. -/
theorem sum_alternating_choose_pow_eq_zero_of_lt {m n : ℕ} (hnm : n < m) (α γ : ℝ) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * (α - (j : ℝ) * γ) ^ n = 0 := by
  rw [← factorial_mul_coeff_one_sub_exp_pow_mul_exp]
  have h0 := constantCoeff_one_sub_rescale_exp (-γ)
  have hcoeff :
      PowerSeries.coeff n
        ((1 - PowerSeries.rescale (-γ) (PowerSeries.exp ℝ)) ^ m *
          PowerSeries.rescale α (PowerSeries.exp ℝ)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp1 : p.1 < m := by rw [Finset.mem_antidiagonal] at hp; omega
    rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero h0 m p.1 hp1, zero_mul]
  rw [hcoeff, mul_zero]

private def strictMonoCastLEEmb {r a b : ℕ} (hab : a ≤ b) :
    {m : Fin r → Fin a // StrictMono m} ↪ {m : Fin r → Fin b // StrictMono m} where
  toFun m := ⟨fun i ↦ Fin.castLE hab (m.1 i), fun _ _ h ↦ m.2 h⟩
  inj' m₁ m₂ h := by
    apply Subtype.ext; funext i; apply Fin.ext
    have hi : Fin.castLE hab (m₁.1 i) = Fin.castLE hab (m₂.1 i) :=
      congrFun (congrArg Subtype.val h) i
    simpa using congrArg Fin.val hi

@[simp]
private lemma strictMonoCastLEEmb_val {r a b : ℕ} (hab : a ≤ b)
    (m : {m : Fin r → Fin a // StrictMono m}) (i : Fin r) :
    ((strictMonoCastLEEmb hab m).1 i : ℕ) = (m.1 i : ℕ) := rfl

private lemma lt_last_of_notMem_map_strictMonoCastLEEmb {r a b : ℕ} (hab : a ≤ b)
    {m : {m : Fin (r + 1) → Fin b // StrictMono m}}
    (hm : m ∉ Finset.univ.map (strictMonoCastLEEmb hab)) :
    a < (m.1 (Fin.last r) : ℕ) + 1 := by
  by_contra hle
  push Not at hle
  apply hm
  rw [Finset.mem_map]
  have hbd : ∀ i : Fin (r + 1), (m.1 i : ℕ) < a := fun i ↦ by
    have hi : (m.1 i : ℕ) ≤ (m.1 (Fin.last r) : ℕ) := m.2.monotone (Fin.le_last i)
    omega
  refine ⟨⟨fun i ↦ ⟨(m.1 i : ℕ), hbd i⟩, fun x y hxy ↦ m.2 hxy⟩, Finset.mem_univ _, ?_⟩
  apply Subtype.ext; funext i; exact Fin.ext rfl

private lemma coeff_formalMultiplePolylog_mul_eq_sum {r : ℕ} (k : Fin (r + 1) → ℤ)
    {f g : ℝ⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    PowerSeries.coeff n (formalMultiplePolylog k f * g) =
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
          PowerSeries.coeff n (f ^ ((m.1 (Fin.last r) : ℕ) + 1) * g) := by
  rw [PowerSeries.coeff_mul]
  have hterm :
      ∀ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (formalMultiplePolylog k f) * PowerSeries.coeff p.2 g =
          ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
            (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
              (PowerSeries.coeff p.1 (f ^ ((m.1 (Fin.last r) : ℕ) + 1)) *
                PowerSeries.coeff p.2 g) := by
    intro p hp
    have hp1 : p.1 ≤ n := by rw [Finset.mem_antidiagonal] at hp; omega
    rw [coeff_formalMultiplePolylog_succ, Finset.sum_mul]
    have hmap :
        ∑ m : {m : Fin (r + 1) → Fin p.1 // StrictMono m},
          (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
            PowerSeries.coeff p.1 (f ^ ((m.1 (Fin.last r) : ℕ) + 1)) *
            PowerSeries.coeff p.2 g =
        ∑ m ∈ Finset.univ.map (strictMonoCastLEEmb hp1),
          (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)⁻¹) *
            (PowerSeries.coeff p.1 (f ^ ((m.1 (Fin.last r) : ℕ) + 1)) *
              PowerSeries.coeff p.2 g) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_assoc]
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hf _ p.1
      (lt_last_of_notMem_map_strictMonoCastLEEmb hp1 hm), zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, PowerSeries.coeff_mul]

/-- Finite-sum coefficient expansion of
`(n!) * coeff n (formalMultiplePolylog k (1 - exp(-γ X)) * exp(α X))`. -/
theorem coeff_formalMultiplePolylog_one_sub_exp_mul_exp (r : ℕ) (k : Fin (r + 1) → ℤ)
    (α γ : ℝ) (n : ℕ) :
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        (formalMultiplePolylog k (1 - PowerSeries.rescale (-γ) (PowerSeries.exp ℝ)) *
          PowerSeries.rescale α (PowerSeries.exp ℝ)) =
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        ∑ j ∈ Finset.range ((m.1 (Fin.last r) : ℕ) + 2),
          (-1 : ℝ) ^ j * (((m.1 (Fin.last r) : ℕ) + 1).choose j : ℝ) *
            (α - (j : ℝ) * γ) ^ n /
              (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)) := by
  rw [coeff_formalMultiplePolylog_mul_eq_sum k (constantCoeff_one_sub_rescale_exp (-γ)) n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc,
    factorial_mul_coeff_one_sub_exp_pow_mul_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv, Finset.prod_inv_distrib, mul_comm]

/-- Infinite-sum form of the coefficient expansion of
`(n!) * coeff n (formalMultiplePolylog k (1 - exp(-γ X)) * exp(α X))` over strictly increasing
positive tuples `0 < m₁ < … < m_{r+1}`. -/
theorem hasSum_formalMultiplePolylog_one_sub_exp_mul_exp (r : ℕ) (k : Fin (r + 1) → ℤ)
    (α γ : ℝ) (n : ℕ) :
    HasSum
      (fun m : {m : Fin (r + 1) → ℕ // (∀ i, 0 < m i) ∧ StrictMono m} ↦
        ∑ j ∈ Finset.range (m.1 (Fin.last r) + 1),
          (-1 : ℝ) ^ j * ((m.1 (Fin.last r)).choose j : ℝ) * (α - (j : ℝ) * γ) ^ n /
            (∏ i : Fin (r + 1), ((m.1 i : ℝ) ^ k i)))
      ((n.factorial : ℝ) *
        PowerSeries.coeff n
          (formalMultiplePolylog k (1 - PowerSeries.rescale (-γ) (PowerSeries.exp ℝ)) *
            PowerSeries.rescale α (PowerSeries.exp ℝ))) := by
  rw [coeff_formalMultiplePolylog_one_sub_exp_mul_exp]
  have hsum :
      ∑ m : {m : Fin (r + 1) → Fin n // StrictMono m},
        ∑ j ∈ Finset.range ((m.1 (Fin.last r) : ℕ) + 2),
          (-1 : ℝ) ^ j * (((m.1 (Fin.last r) : ℕ) + 1).choose j : ℝ) *
            (α - (j : ℝ) * γ) ^ n /
              (∏ i : Fin (r + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ k i)) =
      ∑ m ∈ Finset.univ.map (strictMonoSuccEmb r n),
        ∑ j ∈ Finset.range (m.1 (Fin.last r) + 1),
          (-1 : ℝ) ^ j * ((m.1 (Fin.last r)).choose j : ℝ) * (α - (j : ℝ) * γ) ^ n /
            (∏ i : Fin (r + 1), ((m.1 i : ℝ) ^ k i)) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [← Finset.sum_div,
    sum_alternating_choose_pow_eq_zero_of_lt (lt_last_of_notMem_map_strictMonoSuccEmb hm), zero_div]

end FiniteDifference

/-! ### Bivariate Negative-Index Multiple Polylogarithm Factorization -/

section NegMultiPolylogBivar

/-- Bivariate formal power series
`∑_{k₁, …, k_{r'} ≥ 0} Li_{(-k₁, …, -k_{r'})}(1 - e^{-T}) U^{k₁ + … + k_{r'}} / (k₁! … k_{r'}!)`
in `MvPowerSeries (Fin 2) ℝ`. -/
noncomputable def negMultiPolylogBivar (r' : ℕ) : MvPowerSeries (Fin 2) ℝ :=
  fun d ↦
    ∑ k ∈ Finset.Nat.antidiagonalTuple r' (d 1),
      PowerSeries.coeff (d 0)
        (formalMultiplePolylog (fun i : Fin r' ↦ -(k i : ℤ))
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
        (∏ i : Fin r', ((k i).factorial : ℝ))

/-- Explicit coefficient formula for `negMultiPolylogBivar`. -/
theorem negMultiPolylogBivar_def (r' : ℕ) :
    negMultiPolylogBivar r' = fun d ↦
      ∑ k ∈ Finset.Nat.antidiagonalTuple r' (d 1),
        PowerSeries.coeff (d 0)
          (formalMultiplePolylog (fun i : Fin r' ↦ -(k i : ℤ))
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
          (∏ i : Fin r', ((k i).factorial : ℝ)) := by
  unfold negMultiPolylogBivar; rfl

@[simp, grind =]
theorem coeff_negMultiPolylogBivar (r' : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (negMultiPolylogBivar r') =
      ∑ k ∈ Finset.Nat.antidiagonalTuple r' (d 1),
        PowerSeries.coeff (d 0)
          (formalMultiplePolylog (fun i : Fin r' ↦ -(k i : ℤ))
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
          (∏ i : Fin r', ((k i).factorial : ℝ)) := by
  rw [MvPowerSeries.coeff_apply]; unfold negMultiPolylogBivar; rfl

private lemma coeff_formalExp_smul_X (c : ℝ) (s : Fin 2) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.formalExp (c • MvPowerSeries.X s : MvPowerSeries (Fin 2) ℝ)) =
      if d = Finsupp.single s (d s) then c ^ (d s) / ((d s).factorial : ℝ) else 0 := by
  have hsub : PowerSeries.HasSubst (c • MvPowerSeries.X s : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst hsub]
  have hpow : ∀ n : ℕ,
      (c • MvPowerSeries.X s : MvPowerSeries (Fin 2) ℝ) ^ n =
        MvPowerSeries.monomial (Finsupp.single s n) (c ^ n) := fun n ↦ by
    rw [smul_pow, MvPowerSeries.X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  simp_rw [hpow, MvPowerSeries.coeff_monomial]
  split_ifs with hd
  · rw [finsum_eq_single _ (d s)]
    · rw [ite_eq_left hd, smul_eq_mul, PowerSeries.coeff_exp]
      simp [div_eq_mul_inv, mul_comm]
    · intro n hn
      have hne : Finsupp.single s n ≠ d := fun heq ↦ hn (by
        have := DFunLike.congr_fun heq s; simpa using this)
      rw [ite_eq_right hne.symm, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    have hne : Finsupp.single s n ≠ d := fun heq ↦ hd (by
      have hns : n = d s := by have := DFunLike.congr_fun heq s; simpa using this
      rw [← hns, heq])
    rw [ite_eq_right hne.symm, smul_zero]

private lemma coeff_formalExp_neg_X0 (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2) :
      MvPowerSeries (Fin 2) ℝ)) =
      if d 1 = 0 then PowerSeries.coeff (d 0) (PowerSeries.rescale (-1) (PowerSeries.exp ℝ))
      else 0 := by
  have hneg : (-MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) =
      (-1 : ℝ) • MvPowerSeries.X 0 := by simp
  rw [hneg, coeff_formalExp_smul_X]
  have hiff : d = Finsupp.single (0 : Fin 2) (d 0) ↔ d 1 = 0 :=
    ⟨fun h ↦ by have := DFunLike.congr_fun h 1; simpa using this,
     fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  by_cases hd1 : d 1 = 0
  · rw [ite_eq_left (hiff.mpr hd1), ite_eq_left hd1, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    simp [div_eq_mul_inv]
  · rw [ite_eq_right (mt hiff.mp hd1), ite_eq_right hd1]

private lemma coeff_one_sub_formalExp_neg_X0_pow (m : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      ((1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2) :
        MvPowerSeries (Fin 2) ℝ)) ^ m) =
      if d 1 = 0 then
        PowerSeries.coeff (d 0) ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m)
      else 0 := by
  induction m generalizing d with
  | zero =>
    simp only [pow_zero, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    have hiff : d = 0 ↔ d 1 = 0 ∧ d 0 = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h1, h0⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    by_cases hd1 : d 1 = 0
    · by_cases hd0 : d 0 = 0
      · rw [ite_eq_left (hiff.mpr ⟨hd1, hd0⟩), ite_eq_left hd1, ite_eq_left hd0]
      · rw [ite_eq_right (fun h ↦ hd0 (hiff.mp h).2), ite_eq_left hd1, ite_eq_right hd0]
    · rw [ite_eq_right (fun h ↦ hd1 (hiff.mp h).1), ite_eq_right hd1]
  | succ m ih =>
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
    split_ifs with hd1
    · refine Finset.sum_nbij'
        (fun p ↦ (p.1 0, p.2 0))
        (fun q ↦ (Finsupp.single (0 : Fin 2) q.1, Finsupp.single (0 : Fin 2) q.2))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp ⊢
        have := DFunLike.congr_fun hp 0; simpa using this
      · intro q hq
        rw [Finset.mem_antidiagonal] at hq ⊢
        ext i; fin_cases i <;> simp [hq, hd1]
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have h1 : p.1 1 + p.2 1 = 0 := by have := DFunLike.congr_fun hp 1; simpa [hd1] using this
        have hp1 : p.1 1 = 0 := by omega
        have hp2 : p.2 1 = 0 := by omega
        exact Prod.ext (by ext i; fin_cases i <;> simp [hp1])
          (by ext i; fin_cases i <;> simp [hp2])
      · intro q _; simp
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have h1 : p.1 1 + p.2 1 = 0 := by have := DFunLike.congr_fun hp 1; simpa [hd1] using this
        have hp1 : p.1 1 = 0 := by omega
        have hp2 : p.2 1 = 0 := by omega
        rw [ih p.1, ite_eq_left hp1, map_sub, MvPowerSeries.coeff_one, coeff_formalExp_neg_X0,
          ite_eq_left hp2, map_sub, PowerSeries.coeff_one]
        have hz : p.2 = 0 ↔ p.2 0 = 0 :=
          ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i <;> simp [h, hp2]⟩
        simp [hz]
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have h1 : p.1 1 + p.2 1 = d 1 := by have := DFunLike.congr_fun hp 1; simpa using this
      by_cases hp1 : p.1 1 = 0
      · have hp2 : p.2 1 ≠ 0 := by omega
        have hp2_ne0 : p.2 ≠ 0 := fun h ↦ hp2 (by simp [h])
        rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right hp2_ne0, coeff_formalExp_neg_X0,
          ite_eq_right hp2, sub_self, mul_zero]
      · rw [ih p.1, ite_eq_right hp1, zero_mul]

private lemma coeff_formalExp_smul_X1_mul_one_sub_exp_pow (c : ℝ) (m : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2) :
          MvPowerSeries (Fin 2) ℝ)) ^ m) =
      (c ^ (d 1) / ((d 1).factorial : ℝ)) *
        PowerSeries.coeff (d 0) ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ m) := by
  rw [MvPowerSeries.coeff_mul]
  let p0 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single (1 : Fin 2) (d 1), Finsupp.single (0 : Fin 2) (d 0))
  have hp0 : p0 ∈ Finset.antidiagonal d := by
    rw [Finset.mem_antidiagonal]; ext i; fin_cases i <;> simp [p0]
  rw [Finset.sum_eq_single p0]
  · rw [coeff_formalExp_smul_X, coeff_one_sub_formalExp_neg_X0_pow]; simp [p0]
  · intro p hp hne
    rw [coeff_formalExp_smul_X, coeff_one_sub_formalExp_neg_X0_pow]
    split_ifs with h1 h2
    · exfalso; apply hne
      rw [Finset.mem_antidiagonal] at hp
      have h0 : p.2 0 = d 0 := by
        have := DFunLike.congr_fun hp 0
        rw [Finsupp.add_apply, h1, Finsupp.single_eq_of_ne (by decide), zero_add] at this
        exact this
      have h1' : p.1 1 = d 1 := by
        have := DFunLike.congr_fun hp 1
        rw [Finsupp.add_apply, h2, add_zero] at this
        exact this
      exact Prod.ext (by rw [h1, h1']) (by ext i; fin_cases i <;> simp [p0, h0, h2])
    · simp
    · simp
    · simp
  · intro h; exact (h hp0).elim

private lemma coeff_negMultiPolylogBivar_succ_eq_sum (r' : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (negMultiPolylogBivar (r' + 1)) =
      ∑ m : {m : Fin (r' + 1) → Fin (d 0) // StrictMono m},
        ((∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1 : ℝ)) ^ (d 1) / ((d 1).factorial : ℝ)) *
          PowerSeries.coeff (d 0)
            ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^
              ((m.1 (Fin.last r') : ℕ) + 1)) := by
  rw [coeff_negMultiPolylogBivar]
  simp_rw [coeff_formalMultiplePolylog_succ, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm :
      ∀ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) (d 1),
        (∏ i : Fin (r' + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ (-(k i : ℤ)))⁻¹) *
          PowerSeries.coeff (d 0)
            ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^
              ((m.1 (Fin.last r') : ℕ) + 1)) /
          (∏ i : Fin (r' + 1), ((k i).factorial : ℝ)) =
        ((∏ i : Fin (r' + 1), ((m.1 i : ℕ) + 1 : ℝ) ^ (k i) / ((k i).factorial : ℝ))) *
          PowerSeries.coeff (d 0)
            ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^
              ((m.1 (Fin.last r') : ℕ) + 1)) := by
    intro k _
    have hprod :
        (∏ i : Fin (r' + 1), (((m.1 i : ℕ) + 1 : ℝ) ^ (-(k i : ℤ)))⁻¹) /
          (∏ i : Fin (r' + 1), ((k i).factorial : ℝ)) =
        ∏ i : Fin (r' + 1), ((m.1 i : ℕ) + 1 : ℝ) ^ (k i) / ((k i).factorial : ℝ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [zpow_neg, inv_inv, zpow_natCast]
    rw [mul_div_right_comm, hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hmultinom :
      ((∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1 : ℝ)) ^ (d 1)) =
        ∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) (d 1),
          ((d 1).factorial : ℝ) *
            ∏ i : Fin (r' + 1), ((m.1 i : ℕ) + 1 : ℝ) ^ (k i) / ((k i).factorial : ℝ) := by
    have h := Finset.sum_pow_eq_sum_piAntidiag (s := (Finset.univ : Finset (Fin (r' + 1))))
      (f := fun i : Fin (r' + 1) ↦ ((m.1 i : ℕ) + 1 : ℝ)) (n := d 1)
    rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple] at h
    rw [h]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hspec :
        ((∏ i : Fin (r' + 1), ((k i).factorial : ℝ)) *
          (Nat.multinomial (Finset.univ : Finset (Fin (r' + 1))) k : ℝ)) =
        ((d 1).factorial : ℝ) := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin (r' + 1))) k
      rw [Finset.Nat.mem_antidiagonalTuple.mp hk] at hs
      exact_mod_cast hs
    have hne : (∏ i : Fin (r' + 1), ((k i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_div_distrib, ← hspec]
    field_simp [hne]
  rw [hmultinom, ← Finset.mul_sum, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 1)))]

private lemma negMultiPolylogBivar_zero : negMultiPolylogBivar 0 = 1 := by
  ext d
  rw [coeff_negMultiPolylogBivar, MvPowerSeries.coeff_one]
  cases hd1 : d 1 with
  | zero =>
    rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, Fintype.prod_empty, div_one,
      formalMultiplePolylog_zero, PowerSeries.coeff_one]
    have hiff : d = 0 ↔ d 0 = 0 :=
      ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i <;> simp [h, hd1]⟩
    simp [hiff]
  | succ m =>
    rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty]
    have hne : d ≠ 0 := fun h ↦ by simp [h] at hd1
    rw [ite_eq_right hne]

private noncomputable def bivarTruncSum : ℕ → ℕ → MvPowerSeries (Fin 2) ℝ
  | 0, _ => 1
  | r + 1, N =>
    ∑ m : {m : Fin (r + 1) → Fin N // StrictMono m},
      MvPowerSeries.formalExp
        (((∑ i : Fin (r + 1), ((m.1 i : ℕ) + 1) : ℕ) : ℝ) • MvPowerSeries.X 1) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X 0)) ^ ((m.1 (Fin.last r) : ℕ) + 1)

private lemma coeff_negMultiPolylogBivar_eq_bivarTruncSum (r' : ℕ) (d : Fin 2 →₀ ℕ) {N : ℕ}
    (hN : d 0 ≤ N) :
    MvPowerSeries.coeff d (negMultiPolylogBivar r') =
      MvPowerSeries.coeff d (bivarTruncSum r' N) := by
  cases r' with
  | zero => rw [negMultiPolylogBivar_zero]; rfl
  | succ r =>
    rw [coeff_negMultiPolylogBivar_succ_eq_sum]
    change _ = MvPowerSeries.coeff d (∑ m : {m : Fin (r + 1) → Fin N // StrictMono m}, _)
    rw [map_sum]
    have hmap :
        ∑ m : {m : Fin (r + 1) → Fin (d 0) // StrictMono m},
          ((∑ i : Fin (r + 1), ((m.1 i : ℕ) + 1 : ℝ)) ^ (d 1) / ((d 1).factorial : ℝ)) *
            PowerSeries.coeff (d 0)
              ((1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^
                ((m.1 (Fin.last r) : ℕ) + 1)) =
        ∑ m ∈ Finset.univ.map (strictMonoCastLEEmb hN),
          MvPowerSeries.coeff d
            (MvPowerSeries.formalExp
              (((∑ i : Fin (r + 1), ((m.1 i : ℕ) + 1) : ℕ) : ℝ) • MvPowerSeries.X 1) *
              (1 - MvPowerSeries.formalExp (-MvPowerSeries.X 0)) ^
                ((m.1 (Fin.last r) : ℕ) + 1)) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [coeff_formalExp_smul_X1_mul_one_sub_exp_pow]
      simp [Nat.cast_sum]
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    rw [coeff_formalExp_smul_X1_mul_one_sub_exp_pow,
      coeff_pow_eq_zero_of_constantCoeff_eq_zero (constantCoeff_one_sub_rescale_exp (-1)) _ (d 0)
        (lt_last_of_notMem_map_strictMonoCastLEEmb hN hm),
      mul_zero]

private lemma negMultiPolylogBivar_succ_mul_factor (r' : ℕ) :
    negMultiPolylogBivar (r' + 1) *
      (1 - MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2)))) =
      negMultiPolylogBivar r' *
        (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
          (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2)))) := by
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  let A : MvPowerSeries (Fin 2) ℝ := 1 - MvPowerSeries.formalExp (-T)
  let E : ℕ → MvPowerSeries (Fin 2) ℝ := fun c ↦ MvPowerSeries.formalExp ((c : ℝ) • U)
  have hU0 : ∀ c : ℕ, MvPowerSeries.constantCoeff ((c : ℝ) • U) = 0 := fun c ↦ by simp [U]
  have hEadd : ∀ a b : ℕ, E a * E b = E (a + b) := fun a b ↦ by
    dsimp only [E]
    rw [← MvPowerSeries.formalExp_add (hU0 a) (hU0 b), ← add_smul, Nat.cast_add]
  ext d
  let N : ℕ := d 0 + 1
  have hLHS :
      MvPowerSeries.coeff d (negMultiPolylogBivar (r' + 1) * (1 - E (r' + 1) * A)) =
        MvPowerSeries.coeff d (bivarTruncSum (r' + 1) N * (1 - E (r' + 1) * A)) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p.1 0 ≤ N := by
      rw [Finset.mem_antidiagonal] at hp
      have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply] at this; omega
    rw [coeff_negMultiPolylogBivar_eq_bivarTruncSum (r' + 1) p.1 hp0]
  have hRHS :
      MvPowerSeries.coeff d (negMultiPolylogBivar r' * (E (r' + 1) * A)) =
        MvPowerSeries.coeff d (bivarTruncSum r' N * (E (r' + 1) * A)) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p.1 0 ≤ N := by
      rw [Finset.mem_antidiagonal] at hp
      have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply] at this; omega
    rw [coeff_negMultiPolylogBivar_eq_bivarTruncSum r' p.1 hp0]
  change MvPowerSeries.coeff d (negMultiPolylogBivar (r' + 1) * (1 - E (r' + 1) * A)) =
    MvPowerSeries.coeff d (negMultiPolylogBivar r' * (E (r' + 1) * A))
  rw [hLHS, hRHS, mul_sub, mul_one, map_sub]
  have hvanish : ∀ (c k : ℕ), d 0 < k → MvPowerSeries.coeff d (E c * A ^ k) = 0 := by
    intro c k hk
    dsimp only [E, A, T, U]
    rw [coeff_formalExp_smul_X1_mul_one_sub_exp_pow,
      coeff_pow_eq_zero_of_constantCoeff_eq_zero (constantCoeff_one_sub_rescale_exp (-1)) k (d 0)
        hk,
      mul_zero]
  have hterm_mul : ∀ c k : ℕ,
      E c * A ^ k * (E (r' + 1) * A) = E (c + (r' + 1)) * A ^ (k + 1) := fun c k ↦ by
    calc
      E c * A ^ k * (E (r' + 1) * A) = (E c * E (r' + 1)) * (A ^ k * A) := by ring
      _ = E (c + (r' + 1)) * A ^ (k + 1) := by rw [hEadd, pow_succ]
  have hbivar_succ : bivarTruncSum (r' + 1) N =
      ∑ m : {m : Fin (r' + 1) → Fin N // StrictMono m},
        E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1) := rfl
  rw [hbivar_succ]
  classical
  let S0 := Finset.univ.filter
    (fun m : {m : Fin (r' + 1) → Fin N // StrictMono m} ↦ (m.1 0 : ℕ) = 0)
  let Spos := Finset.univ.filter
    (fun m : {m : Fin (r' + 1) → Fin N // StrictMono m} ↦ ¬ (m.1 0 : ℕ) = 0)
  have hsplit :
      (∑ m : {m : Fin (r' + 1) → Fin N // StrictMono m},
        MvPowerSeries.coeff d
          (E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1))) =
      (∑ m ∈ S0,
        MvPowerSeries.coeff d
          (E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1))) +
      (∑ m ∈ Spos,
        MvPowerSeries.coeff d
          (E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun m : {m : Fin (r' + 1) → Fin N // StrictMono m} ↦ (m.1 0 : ℕ) = 0)]
  have hshift_pos :
      MvPowerSeries.coeff d
        ((∑ m : {m : Fin (r' + 1) → Fin N // StrictMono m},
          E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1)) *
          (E (r' + 1) * A)) =
      ∑ m ∈ Spos,
        MvPowerSeries.coeff d
          (E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1)) := by
    rw [Finset.sum_mul, map_sum]
    simp_rw [hterm_mul]
    let Slt := Finset.univ.filter
      (fun m : {m : Fin (r' + 1) → Fin N // StrictMono m} ↦ (m.1 (Fin.last r') : ℕ) < d 0)
    have hrestrict :
        ∑ m : {m : Fin (r' + 1) → Fin N // StrictMono m},
          MvPowerSeries.coeff d
            (E ((∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) + (r' + 1)) *
              A ^ ((m.1 (Fin.last r') : ℕ) + 1 + 1)) =
        ∑ m ∈ Slt,
          MvPowerSeries.coeff d
            (E ((∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) + (r' + 1)) *
              A ^ ((m.1 (Fin.last r') : ℕ) + 1 + 1)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
      have hge : d 0 ≤ (m.1 (Fin.last r') : ℕ) := by
        by_contra hlt; push Not at hlt; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact hvanish _ _ (by omega)
    rw [hrestrict]
    refine Finset.sum_bij
      (fun m hm ↦ (⟨fun i ↦ ⟨(m.1 i : ℕ) + 1, by
        have hlt := (Finset.mem_filter.mp hm).2
        have hi : (m.1 i : ℕ) ≤ (m.1 (Fin.last r') : ℕ) := m.2.monotone (Fin.le_last i)
        omega⟩, fun a b hab ↦ Nat.succ_lt_succ (m.2 hab)⟩ :
        {m : Fin (r' + 1) → Fin N // StrictMono m}))
      (fun m _ ↦ by simp [Spos])
      (fun m₁ _ m₂ _ heq ↦ by
        apply Subtype.ext; funext i; apply Fin.ext
        have hi := congrArg Fin.val (congrFun (congrArg Subtype.val heq) i)
        exact Nat.succ.inj hi)
      (fun m hm ↦ by
        have hpos : 0 < (m.1 0 : ℕ) := by have hne := (Finset.mem_filter.mp hm).2; omega
        have hall : ∀ i : Fin (r' + 1), 1 ≤ (m.1 i : ℕ) := fun i ↦ by
          have hi := m.2.monotone (Fin.zero_le i); omega
        have hbd : ∀ i : Fin (r' + 1), (m.1 i : ℕ) - 1 < N := fun i ↦ by
          have hi := (m.1 i).2; omega
        let m' : {m : Fin (r' + 1) → Fin N // StrictMono m} :=
          ⟨fun i ↦ ⟨(m.1 i : ℕ) - 1, hbd i⟩, fun a b hab ↦ by
            change (m.1 a : ℕ) - 1 < (m.1 b : ℕ) - 1
            have ha := hall a; have hab' : (m.1 a : ℕ) < (m.1 b : ℕ) := m.2 hab; omega⟩
        have hm' : m' ∈ Slt := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlast := (m.1 (Fin.last r')).2
          have hl1 := hall (Fin.last r')
          change (m.1 (Fin.last r') : ℕ) - 1 < d 0
          omega
        refine ⟨m', hm', ?_⟩
        apply Subtype.ext; funext i; apply Fin.ext
        have hi := hall i
        change (m.1 i : ℕ) - 1 + 1 = (m.1 i : ℕ)
        omega)
      (fun m _ ↦ by
        congr 1; congr 1; congr 1
        change (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) + (r' + 1) =
          ∑ i : Fin (r' + 1), (((m.1 i : ℕ) + 1) + 1)
        symm
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one])
  have hS0_eq :
      (∑ m ∈ S0,
        MvPowerSeries.coeff d
          (E (∑ i : Fin (r' + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last r') : ℕ) + 1))) =
      MvPowerSeries.coeff d (bivarTruncSum r' N * (E (r' + 1) * A)) := by
    cases r' with
    | zero =>
      have hb0 : bivarTruncSum 0 N = 1 := rfl
      rw [hb0, one_mul]
      let m0 : {m : Fin 1 → Fin N // StrictMono m} :=
        ⟨fun _ ↦ ⟨0, Nat.succ_pos _⟩, fun a b hab ↦
          (ne_of_lt hab (Subsingleton.elim (α := Fin 1) a b)).elim⟩
      have hS0_sing : S0 = {m0} := by
        ext m
        rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨_, hm⟩ ↦ ?_, fun h ↦ ?_⟩
        · apply Subtype.ext; funext i
          rw [Subsingleton.elim (α := Fin 1) i 0]; exact Fin.ext hm
        · rw [h]; exact ⟨Finset.mem_univ _, rfl⟩
      rw [hS0_sing, Finset.sum_singleton]
      simp [m0]
    | succ s =>
      have hbs : bivarTruncSum (s + 1) N =
          ∑ m : {m : Fin (s + 1) → Fin N // StrictMono m},
            E (∑ i : Fin (s + 1), ((m.1 i : ℕ) + 1)) * A ^ ((m.1 (Fin.last s) : ℕ) + 1) := rfl
      rw [hbs, Finset.sum_mul, map_sum]
      simp_rw [hterm_mul]
      let Slt' := Finset.univ.filter
        (fun m : {m : Fin (s + 1) → Fin N // StrictMono m} ↦ (m.1 (Fin.last s) : ℕ) < d 0)
      have hrestrict' :
          ∑ m : {m : Fin (s + 1) → Fin N // StrictMono m},
            MvPowerSeries.coeff d
              (E ((∑ i : Fin (s + 1), ((m.1 i : ℕ) + 1)) + (s + 2)) *
                A ^ ((m.1 (Fin.last s) : ℕ) + 1 + 1)) =
          ∑ m ∈ Slt',
            MvPowerSeries.coeff d
              (E ((∑ i : Fin (s + 1), ((m.1 i : ℕ) + 1)) + (s + 2)) *
                A ^ ((m.1 (Fin.last s) : ℕ) + 1 + 1)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
        have hge : d 0 ≤ (m.1 (Fin.last s) : ℕ) := by
          by_contra hlt; push Not at hlt; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact hvanish _ _ (by omega)
      rw [hrestrict']
      symm
      let fwd : ∀ m ∈ Slt', {m : Fin (s + 2) → Fin N // StrictMono m} := fun m hm ↦
        ⟨Fin.cons ⟨0, Nat.succ_pos _⟩ (fun j ↦ ⟨(m.1 j : ℕ) + 1, by
          have hlt := (Finset.mem_filter.mp hm).2
          have hj : (m.1 j : ℕ) ≤ (m.1 (Fin.last s) : ℕ) := m.2.monotone (Fin.le_last j)
          omega⟩), fun a b ↦ by
            refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
            · intro h; exact (lt_irrefl _ h).elim
            · intro _; exact Nat.succ_pos _
            · intro h; exact (not_lt_of_ge (Fin.zero_le _) h).elim
            · intro h
              simp only [Fin.cons_succ]
              exact Nat.succ_lt_succ (m.2 (Fin.succ_lt_succ_iff.mp h))⟩
      refine Finset.sum_bij fwd
        (fun m hm ↦ by simp [S0, fwd])
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by
          apply Subtype.ext; funext j; apply Fin.ext
          have hj := congrArg Fin.val (congrFun (congrArg Subtype.val heq) j.succ)
          simpa [fwd] using hj)
        (fun m hm ↦ by
          have hm0 : (m.1 0 : ℕ) = 0 := (Finset.mem_filter.mp hm).2
          have hpos : ∀ j : Fin (s + 1), 1 ≤ (m.1 j.succ : ℕ) := fun j ↦ by
            have hlt : (m.1 0 : ℕ) < (m.1 j.succ : ℕ) := m.2 (Fin.succ_pos j)
            omega
          have hbd : ∀ j : Fin (s + 1), (m.1 j.succ : ℕ) - 1 < N := fun j ↦ by
            have hj := (m.1 j.succ).2; omega
          let m' : {m : Fin (s + 1) → Fin N // StrictMono m} :=
            ⟨fun j ↦ ⟨(m.1 j.succ : ℕ) - 1, hbd j⟩, fun a b hab ↦ by
              change (m.1 a.succ : ℕ) - 1 < (m.1 b.succ : ℕ) - 1
              have ha := hpos a
              have hab' : (m.1 a.succ : ℕ) < (m.1 b.succ : ℕ) :=
                m.2 (Fin.succ_lt_succ_iff.mpr hab)
              omega⟩
          have hm' : m' ∈ Slt' := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hlast := (m.1 (Fin.last (s + 1))).2
            have hl1 := hpos (Fin.last s)
            have hlast_eq : (Fin.last s).succ = Fin.last (s + 1) := rfl
            change (m.1 (Fin.last s).succ : ℕ) - 1 < d 0
            rw [hlast_eq] at hl1 ⊢
            omega
          refine ⟨m', hm', ?_⟩
          apply Subtype.ext; funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact Fin.ext hm0.symm
          · apply Fin.ext
            have hj := hpos j
            change (m.1 j.succ : ℕ) - 1 + 1 = (m.1 j.succ : ℕ)
            omega)
        (fun m hm ↦ by
          have hsum_eq :
              ∑ i : Fin (s + 2), (((fwd m hm).1 i : ℕ) + 1) =
                (∑ i : Fin (s + 1), ((m.1 i : ℕ) + 1)) + (s + 2) := by
            rw [Fin.sum_univ_succ]
            change (0 + 1) + ∑ j : Fin (s + 1), (((m.1 j : ℕ) + 1) + 1) =
              (∑ i : Fin (s + 1), ((m.1 i : ℕ) + 1)) + (s + 2)
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
            omega
          have hpow_eq :
              (((fwd m hm).1 (Fin.last (s + 1)) : ℕ) + 1) =
                (m.1 (Fin.last s) : ℕ) + 1 + 1 := rfl
          rw [hsum_eq, hpow_eq])
  rw [hshift_pos, map_sum, hsplit, add_sub_cancel_right, hS0_eq]

/-- **Bivariate negative-index multiple polylogarithm factorization**: in `MvPowerSeries (Fin 2) ℝ`,
with `T = X 0` and `U = X 1`,
`negMultiPolylogBivar r' = ∏_{i=0}^{r'-1} (e^{(i+1)U}(1 - e^{-T})) / (1 - e^{(i+1)U}(1 - e^{-T}))`.
-/
theorem negMultiPolylogBivar_eq (r' : ℕ) :
    negMultiPolylogBivar r' =
      ∏ i ∈ Finset.range r',
        ((MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
          (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2)))) *
          (1 - MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
            (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))))⁻¹) := by
  induction r' with
  | zero =>
    rw [Finset.prod_range_zero, negMultiPolylogBivar_zero]
  | succ r' ih =>
    rw [Finset.prod_range_succ, ← ih]
    let Q : MvPowerSeries (Fin 2) ℝ :=
      1 - MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2)))
    have hconst : MvPowerSeries.constantCoeff Q ≠ 0 := by
      have h1 : MvPowerSeries.constantCoeff
          (((r' + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) = 0 := by
        simp
      have h2 : MvPowerSeries.constantCoeff
          (-MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) = 0 := by
        simp
      dsimp only [Q]
      rw [map_sub, map_one, map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_formalExp h1,
        MvPowerSeries.constantCoeff_formalExp h2]
      norm_num
    change negMultiPolylogBivar (r' + 1) =
      negMultiPolylogBivar r' *
        ((MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
          (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2)))) * Q⁻¹)
    rw [← mul_assoc]
    exact (MvPowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr
      (negMultiPolylogBivar_succ_mul_factor r')

end NegMultiPolylogBivar

/-! ### Foundational Single-Index Poly-Euler Definitions and Benchmarks -/

section SingleIndexPolyEuler

/-- Exponential generating series `2 Li_k(1 - e^{-t}) e^{xt} / (1 + e^t)` for the single-index
poly-Euler polynomials `E_n^{(k)}(x)`. -/
noncomputable def polyEulerSeries (k : ℤ) (x : ℝ) : ℝ⟦X⟧ :=
  2 * formalPolylog k (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) *
    PowerSeries.rescale x (PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹

/-- Explicit defining formula for `polyEulerSeries`. -/
theorem polyEulerSeries_def (k : ℤ) (x : ℝ) :
    polyEulerSeries k x =
      2 * formalPolylog k (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale x (PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹ := by
  unfold polyEulerSeries; rfl

/-- Single-index poly-Euler polynomial `E_n^{(k)}(x)`. -/
noncomputable def polyEuler (k : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (polyEulerSeries k x)

/-- Explicit defining formula for `polyEuler`. -/
theorem polyEuler_def (k : ℤ) (n : ℕ) (x : ℝ) :
    polyEuler k n x = (n.factorial : ℝ) * PowerSeries.coeff n (polyEulerSeries k x) := by
  unfold polyEuler; rfl

/-- Exponential generating series for the three-parameter generalized poly-Euler polynomials
`E_n^{(k)}(x; a, b, c)`. -/
noncomputable def genPolyEulerSeries (k : ℤ) (x a b c : ℝ) : ℝ⟦X⟧ :=
  2 * formalPolylog k
      (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
    PowerSeries.rescale (x * Real.log c) (PowerSeries.exp ℝ) *
    (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹

/-- Explicit defining formula for `genPolyEulerSeries`. -/
theorem genPolyEulerSeries_def (k : ℤ) (x a b c : ℝ) :
    genPolyEulerSeries k x a b c =
      2 * formalPolylog k
          (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale (x * Real.log c) (PowerSeries.exp ℝ) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  unfold genPolyEulerSeries; rfl

/-- Three-parameter generalized poly-Euler polynomial `E_n^{(k)}(x; a, b, c)`. -/
noncomputable def genPolyEuler (k : ℤ) (n : ℕ) (x a b c : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (genPolyEulerSeries k x a b c)

/-- Explicit defining formula for `genPolyEuler`. -/
theorem genPolyEuler_def (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyEuler k n x a b c =
      (n.factorial : ℝ) * PowerSeries.coeff n (genPolyEulerSeries k x a b c) := by
  unfold genPolyEuler; rfl

/-- Exponential generating series for the two-parameter generalized poly-Euler numbers
`E_n^{(k)}(a, b)`. -/
noncomputable def genPolyEulerNumSeries (k : ℤ) (a b : ℝ) : ℝ⟦X⟧ :=
  2 * formalPolylog k
      (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
    (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹

/-- Explicit defining formula for `genPolyEulerNumSeries`. -/
theorem genPolyEulerNumSeries_def (k : ℤ) (a b : ℝ) :
    genPolyEulerNumSeries k a b =
      2 * formalPolylog k
          (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  unfold genPolyEulerNumSeries; rfl

/-- Two-parameter generalized poly-Euler number `E_n^{(k)}(a, b)`. -/
noncomputable def genPolyEulerNum (k : ℤ) (n : ℕ) (a b : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (genPolyEulerNumSeries k a b)

/-- Explicit defining formula for `genPolyEulerNum`. -/
theorem genPolyEulerNum_def (k : ℤ) (n : ℕ) (a b : ℝ) :
    genPolyEulerNum k n a b =
      (n.factorial : ℝ) * PowerSeries.coeff n (genPolyEulerNumSeries k a b) := by
  unfold genPolyEulerNum; rfl

/-- Exponential generating series for the two-parameter generalized poly-Euler polynomials
`E_n^{(k)}(x; a, b) = E_n^{(k)}(x; a, b, e)`. -/
noncomputable def genPolyEulerTwoSeries (k : ℤ) (x a b : ℝ) : ℝ⟦X⟧ :=
  genPolyEulerSeries k x a b (Real.exp 1)

/-- Explicit defining formula for `genPolyEulerTwoSeries`. -/
theorem genPolyEulerTwoSeries_def (k : ℤ) (x a b : ℝ) :
    genPolyEulerTwoSeries k x a b = genPolyEulerSeries k x a b (Real.exp 1) := by
  unfold genPolyEulerTwoSeries; rfl

/-- Two-parameter generalized poly-Euler polynomial `E_n^{(k)}(x; a, b) = E_n^{(k)}(x; a, b, e)`. -/
noncomputable def genPolyEulerTwo (k : ℤ) (n : ℕ) (x a b : ℝ) : ℝ :=
  genPolyEuler k n x a b (Real.exp 1)

/-- Explicit defining formula for `genPolyEulerTwo`. -/
theorem genPolyEulerTwo_def (k : ℤ) (n : ℕ) (x a b : ℝ) :
    genPolyEulerTwo k n x a b = genPolyEuler k n x a b (Real.exp 1) := by
  unfold genPolyEulerTwo; rfl

/-- Symmetrized generalized poly-Euler polynomial `D_n^{(m)}(x, y; a, b, c)`. -/
noncomputable def symPolyEuler (m n : ℕ) (x y a b c : ℝ) : ℝ :=
  (1 / (Real.log a + Real.log b) ^ n) *
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * genPolyEuler (-(k : ℤ)) n x a b c *
        ((y * Real.log c + Real.log a) / (Real.log a + Real.log b)) ^ (m - k)

/-- Explicit defining formula for `symPolyEuler`. -/
theorem symPolyEuler_def (m n : ℕ) (x y a b c : ℝ) :
    symPolyEuler m n x y a b c =
      (1 / (Real.log a + Real.log b) ^ n) *
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * genPolyEuler (-(k : ℤ)) n x a b c *
            ((y * Real.log c + Real.log a) / (Real.log a + Real.log b)) ^ (m - k) := by
  unfold symPolyEuler; rfl

/-- Double exponential generating series `∑_{n, m ≥ 0} D_n^{(m)}(x, y; a, b, c) t^n u^m / (n! m!)`
in `MvPowerSeries (Fin 2) ℝ`. -/
noncomputable def symPolyEulerDoubleSeries (x y a b c : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  fun d ↦ symPolyEuler (d 1) (d 0) x y a b c / (((d 0).factorial : ℝ) * ((d 1).factorial : ℝ))

/-- Explicit defining formula for `symPolyEulerDoubleSeries`. -/
theorem symPolyEulerDoubleSeries_def (x y a b c : ℝ) :
    symPolyEulerDoubleSeries x y a b c =
      fun d ↦
        symPolyEuler (d 1) (d 0) x y a b c / (((d 0).factorial : ℝ) * ((d 1).factorial : ℝ)) := by
  unfold symPolyEulerDoubleSeries; rfl

@[simp, grind =]
theorem coeff_symPolyEulerDoubleSeries (x y a b c : ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (symPolyEulerDoubleSeries x y a b c) =
      symPolyEuler (d 1) (d 0) x y a b c / (((d 0).factorial : ℝ) * ((d 1).factorial : ℝ)) := by
  rw [MvPowerSeries.coeff_apply]; unfold symPolyEulerDoubleSeries; rfl

/-- Coefficient of `polyEulerSeries k x` in terms of `polyEuler k n x`. -/
theorem coeff_polyEulerSeries (k : ℤ) (x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (polyEulerSeries k x) = polyEuler k n x / (n.factorial : ℝ) := by
  rw [polyEuler_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Coefficient of `genPolyEulerSeries k x a b c` in terms of `genPolyEuler k n x a b c`. -/
theorem coeff_genPolyEulerSeries (k : ℤ) (x a b c : ℝ) (n : ℕ) :
    PowerSeries.coeff n (genPolyEulerSeries k x a b c) =
      genPolyEuler k n x a b c / (n.factorial : ℝ) := by
  rw [genPolyEuler_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Coefficient of `genPolyEulerNumSeries k a b` in terms of `genPolyEulerNum k n a b`. -/
theorem coeff_genPolyEulerNumSeries (k : ℤ) (a b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (genPolyEulerNumSeries k a b) =
      genPolyEulerNum k n a b / (n.factorial : ℝ) := by
  rw [genPolyEulerNum_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Coefficient of `genPolyEulerTwoSeries k x a b` in terms of `genPolyEulerTwo k n x a b`. -/
theorem coeff_genPolyEulerTwoSeries (k : ℤ) (x a b : ℝ) (n : ℕ) :
    PowerSeries.coeff n (genPolyEulerTwoSeries k x a b) =
      genPolyEulerTwo k n x a b / (n.factorial : ℝ) := by
  rw [genPolyEulerTwoSeries_def, genPolyEulerTwo_def, coeff_genPolyEulerSeries]

@[simp]
theorem genPolyEulerSeries_zero_x (k : ℤ) (a b c : ℝ) :
    genPolyEulerSeries k 0 a b c = genPolyEulerNumSeries k a b := by
  rw [genPolyEulerSeries_def, genPolyEulerNumSeries_def]; simp

@[simp]
theorem genPolyEuler_zero_x (k : ℤ) (n : ℕ) (a b c : ℝ) :
    genPolyEuler k n 0 a b c = genPolyEulerNum k n a b := by
  rw [genPolyEuler_def, genPolyEulerNum_def, genPolyEulerSeries_zero_x]

@[simp]
theorem genPolyEulerSeries_one_exp_exp (k : ℤ) (x : ℝ) :
    genPolyEulerSeries k x 1 (Real.exp 1) (Real.exp 1) = polyEulerSeries k x := by
  rw [genPolyEulerSeries_def, polyEulerSeries_def]; simp

@[simp]
theorem genPolyEuler_one_exp_exp (k : ℤ) (n : ℕ) (x : ℝ) :
    genPolyEuler k n x 1 (Real.exp 1) (Real.exp 1) = polyEuler k n x := by
  rw [genPolyEuler_def, polyEuler_def, genPolyEulerSeries_one_exp_exp]

/-- Explicit formula for `genPolyEulerTwoSeries k x a b` with `exp(x t)`. -/
theorem genPolyEulerTwoSeries_eq (k : ℤ) (x a b : ℝ) :
    genPolyEulerTwoSeries k x a b =
      2 * formalPolylog k
          (1 - PowerSeries.rescale (-(Real.log a + Real.log b)) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale x (PowerSeries.exp ℝ) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  rw [genPolyEulerTwoSeries_def, genPolyEulerSeries_def]; simp

@[simp]
theorem genPolyEulerTwo_zero_x (k : ℤ) (n : ℕ) (a b : ℝ) :
    genPolyEulerTwo k n 0 a b = genPolyEulerNum k n a b := by
  rw [genPolyEulerTwo_def, genPolyEuler_zero_x]

@[simp]
theorem constantCoeff_polyEulerSeries (k : ℤ) (x : ℝ) :
    PowerSeries.constantCoeff (polyEulerSeries k x) = 0 := by
  rw [polyEulerSeries_def]; simp

@[simp]
theorem polyEuler_zero_right (k : ℤ) (x : ℝ) : polyEuler k 0 x = 0 := by
  rw [polyEuler_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_polyEulerSeries,
    mul_zero]

@[simp]
theorem constantCoeff_genPolyEulerSeries (k : ℤ) (x a b c : ℝ) :
    PowerSeries.constantCoeff (genPolyEulerSeries k x a b c) = 0 := by
  rw [genPolyEulerSeries_def]; simp

@[simp]
theorem genPolyEuler_zero_right (k : ℤ) (x a b c : ℝ) : genPolyEuler k 0 x a b c = 0 := by
  rw [genPolyEuler_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_genPolyEulerSeries,
    mul_zero]

/-- For positive real parameters `a, b, c > 0`, `genPolyEulerSeries` can be rewritten with
`Real.log (a * b)` and `Real.log (c ^ x)`. -/
theorem genPolyEulerSeries_of_pos (k : ℤ) (x : ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    genPolyEulerSeries k x a b c =
      2 * formalPolylog k (1 - PowerSeries.rescale (-Real.log (a * b)) (PowerSeries.exp ℝ)) *
        PowerSeries.rescale (Real.log (c ^ x)) (PowerSeries.exp ℝ) *
        (PowerSeries.rescale (-Real.log a) (PowerSeries.exp ℝ) +
          PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ))⁻¹ := by
  rw [genPolyEulerSeries_def, Real.log_mul ha.ne' hb.ne', Real.log_rpow hc]

/-- At weight `k = 0`, `(1 - f) * formalPolylog 0 f = f` whenever `constantCoeff f = 0`. -/
theorem one_sub_mul_formalPolylog_zero {f : ℝ⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    (1 - f) * formalPolylog 0 f = f := by
  ext n
  have hsum :
      PowerSeries.coeff n ((1 - f) * formalPolylog 0 f) =
        PowerSeries.coeff n (formalPolylog 0 f) - PowerSeries.coeff n (f * formalPolylog 0 f) := by
    rw [sub_mul, one_mul, map_sub]
  rw [hsum, coeff_formalPolylog]
  have hmul :
      PowerSeries.coeff n (f * formalPolylog 0 f) =
        ∑ m ∈ Finset.range n, PowerSeries.coeff n (f ^ (m + 2)) := by
    rw [PowerSeries.coeff_mul]
    have hterm :
        ∀ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (formalPolylog 0 f) =
            ∑ m ∈ Finset.range n,
              PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 (f ^ (m + 1)) := by
      intro p hp
      have hp2 : p.2 ≤ n := by rw [Finset.mem_antidiagonal] at hp; omega
      rw [coeff_formalPolylog_eq_sum_range 0 hf hp2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← PowerSeries.coeff_mul, ← pow_succ']
  rw [hmul]
  simp only [zpow_zero, inv_one, one_mul]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hf]
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_one,
      coeff_pow_eq_zero_of_constantCoeff_eq_zero hf (n + 2) (n + 1) (by omega), add_zero]
    ring

/-- At weight `k = 0`, `formalPolylog 0 (1 - exp(-X)) = exp(X) - 1`. -/
theorem formalPolylog_zero_one_sub_exp_neg :
    formalPolylog 0 (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) =
      PowerSeries.exp ℝ - 1 := by
  have hmul := one_sub_mul_formalPolylog_zero (constantCoeff_one_sub_rescale_exp (-1))
  have h1 : 1 - (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) =
      PowerSeries.rescale (-1) (PowerSeries.exp ℝ) := by ring
  rw [h1] at hmul
  have hexp_inv : PowerSeries.exp ℝ * PowerSeries.rescale (-1) (PowerSeries.exp ℝ) = 1 := by
    simpa [PowerSeries.rescale_one] using PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 (-1)
  have hmul' := congrArg (PowerSeries.exp ℝ * ·) hmul
  rw [← mul_assoc, hexp_inv, one_mul, mul_sub, mul_one, hexp_inv] at hmul'
  exact hmul'

/-- At weight `k = 0`, `(1 + exp(X)) * polyEulerSeries 0 x = 2 * (exp(X) - 1) * exp(x X)`. -/
theorem one_add_exp_mul_polyEulerSeries_zero (x : ℝ) :
    (1 + PowerSeries.exp ℝ) * polyEulerSeries 0 x =
      2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ) := by
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
  rw [polyEulerSeries_def, formalPolylog_zero_one_sub_exp_neg]
  calc
    (1 + PowerSeries.exp ℝ) *
        (2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ) *
          (1 + PowerSeries.exp ℝ)⁻¹)
      = (2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ)) *
          ((1 + PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹) := by ring
    _ = 2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ) := by
          rw [PowerSeries.mul_inv_cancel _ hc, mul_one]

private lemma polyEuler_zero_recurrence (x : ℝ) (n : ℕ) :
    2 * PowerSeries.coeff n (polyEulerSeries 0 x) +
      ∑ k ∈ Finset.range n,
        PowerSeries.coeff (n - k) (PowerSeries.exp ℝ) *
          PowerSeries.coeff k (polyEulerSeries 0 x) =
      2 * ((x + 1) ^ n - x ^ n) / (n.factorial : ℝ) := by
  have h := congrArg (PowerSeries.coeff n) (one_add_exp_mul_polyEulerSeries_zero x)
  have hL :
      PowerSeries.coeff n ((1 + PowerSeries.exp ℝ) * polyEulerSeries 0 x) =
        2 * PowerSeries.coeff n (polyEulerSeries 0 x) +
          ∑ k ∈ Finset.range n,
            PowerSeries.coeff (n - k) (PowerSeries.exp ℝ) *
              PowerSeries.coeff k (polyEulerSeries 0 x) := by
    rw [mul_comm (1 + PowerSeries.exp ℝ), mul_add, mul_one, map_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, mul_one]
    have hcomm :
        ∑ k ∈ Finset.range n,
          PowerSeries.coeff k (polyEulerSeries 0 x) *
            PowerSeries.coeff (n - k) (PowerSeries.exp ℝ) =
        ∑ k ∈ Finset.range n,
          PowerSeries.coeff (n - k) (PowerSeries.exp ℝ) *
            PowerSeries.coeff k (polyEulerSeries 0 x) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm]; ring
  have hR :
      PowerSeries.coeff n
        (2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ)) =
        2 * ((x + 1) ^ n - x ^ n) / (n.factorial : ℝ) := by
    have hprod :
        2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ) =
          PowerSeries.C 2 *
            (PowerSeries.rescale (x + 1) (PowerSeries.exp ℝ) -
              PowerSeries.rescale x (PowerSeries.exp ℝ)) := by
      have hexp1 : PowerSeries.exp ℝ * PowerSeries.rescale x (PowerSeries.exp ℝ) =
          PowerSeries.rescale (x + 1) (PowerSeries.exp ℝ) := by
        simpa [PowerSeries.rescale_one, add_comm] using
          PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 x
      have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      calc
        2 * (PowerSeries.exp ℝ - 1) * PowerSeries.rescale x (PowerSeries.exp ℝ)
          = (2 : ℝ⟦X⟧) *
              (PowerSeries.exp ℝ * PowerSeries.rescale x (PowerSeries.exp ℝ) -
                PowerSeries.rescale x (PowerSeries.exp ℝ)) := by ring
        _ = PowerSeries.C 2 *
              (PowerSeries.rescale (x + 1) (PowerSeries.exp ℝ) -
                PowerSeries.rescale x (PowerSeries.exp ℝ)) := by rw [hexp1, hC2]
    rw [hprod, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [map_div₀, map_one, map_natCast]
    ring
  rw [hL, hR] at h
  exact h

/-- Benchmark evaluation: `polyEuler 0 1 x = 1`. -/
theorem polyEuler_zero_one (x : ℝ) : polyEuler 0 1 x = 1 := by
  have h := polyEuler_zero_recurrence x 1
  rw [polyEuler_def]
  simp [Nat.factorial] at h ⊢
  linarith

/-- Benchmark evaluation: `polyEuler 0 2 x = 2 * x`. -/
theorem polyEuler_zero_two (x : ℝ) : polyEuler 0 2 x = 2 * x := by
  have h1 := polyEuler_zero_one x
  have h2 := polyEuler_zero_recurrence x 2
  rw [polyEuler_def] at h1 ⊢
  simp [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢
  linarith

/-- Benchmark evaluation: `polyEuler 0 3 x = 3 * x ^ 2 - 1 / 2`. -/
theorem polyEuler_zero_three (x : ℝ) : polyEuler 0 3 x = 3 * x ^ 2 - 1 / 2 := by
  have h1 := polyEuler_zero_one x
  have h2 := polyEuler_zero_two x
  have h3 := polyEuler_zero_recurrence x 3
  rw [polyEuler_def] at h1 h2 ⊢
  simp [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3 ⊢
  linarith

/-- Concrete benchmark evaluation: `polyEuler 0 3 1 = 5 / 2`. -/
theorem polyEuler_zero_three_one : polyEuler 0 3 1 = 5 / 2 := by
  rw [polyEuler_zero_three]
  norm_num

end SingleIndexPolyEuler

end Papers.arxiv_1401_6271
