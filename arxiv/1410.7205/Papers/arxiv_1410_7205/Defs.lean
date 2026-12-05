module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "Strong convergence of
   two-dimensional Walsh-Fourier series", arXiv:1410.7205v1, https://arxiv.org/abs/1410.7205.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CantorDyadicGroup.Walsh
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Definitions and Foundations for Two-Dimensional Walsh–Fourier Series and Dyadic Hardy Spaces

This module formalizes the foundational definitions, identities, and estimates from Section 2 of
George Tephnadze, *Strong convergence of two-dimensional Walsh-Fourier series*
(`arXiv:1410.7205v1`), under standard Lean axioms on `CantorDyadicGroup` and its product.

## Main declarations

* **1D Walsh–Paley system and Dirichlet kernel**: `basisElem`, `binaryDigit`, `rademacher`,
  `dirichletKernel`, `dirichletKernel_two_pow`, `dirichletKernel_eq_walsh_mul_sum_of_lt`,
  `dirichletKernel_eq_walsh_mul_tsum`, `dirichletKernel_add_of_notMem_of_mem`,
  `abs_dirichletKernel_of_odd_of_notMem`, `exists_bound_setIntegral_compl_sum_dirichletKernel_rpow`,
  `sum_sq_walshCoeff_le_integral_sq`, and `integral_sq_conv_dirichletKernel_le`.
* **2D product Haar measure and Walsh–Fourier partial sums**: `haarProd`, `walsh2D`,
  `walshCoeff2D`, `partialSum2D`, `partialSumFirst`, `partialSumSecond`,
  `partialSum2D_eq_integral_dirichletKernel`, `partialSum2D_comp_add_right`,
  `integral_sq_partialSumSecond_slice_le`, and `integral_sq_partialSum2D_le`.
* **2D dyadic squares, diagonal filtration, and regular martingales**: `dyadicSquare`,
  `dyadicEnumSquare`, `dyadicFiltration`, `stronglyMeasurable_dyadicFiltration_iff`,
  `condExp_dyadicFiltration_apply`, `condExp_dyadicFiltration_eq_partialSum2D`,
  `martingale_condExp_eq`, and `regularMartingale`.
* **Martingale Hardy spaces, martingale Walsh–Fourier series, weak-`L_p`, and `p`-atoms**:
  `eMartingaleMaximal`, `eDyadicMaximal`, `eHardyMartingaleNorm`, `hardyMartingaleNorm`,
  `MemHardyMartingale`, `martingaleWalshCoeff`, `martingalePartialSum2D`, `eWeakLpNorm`,
  `weakLpNorm`, `IsMeanZeroAtom`, and `IsAtom`.

## Source correspondence

* Section 2 (*Definitions and Notations*, lines 150–332) of `main.tex`
* Dyadic Dirichlet kernel identities (3) (lines 212–218), (4) (lines 223–225), (7) (lines 450–457),
  and odd-index evaluation (lines 755–774).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1410_7205

open CantorDyadicGroup

/-! ### 1. 1D Walsh–Paley System, Binary Digits, and Dirichlet Kernel -/

/-- The `n`-th standard unit coordinate vector `e_n` in `CantorDyadicGroup`. -/
def basisElem (n : ℕ) : CantorDyadicGroup := ofSeq (fun i ↦ if i = n then 1 else 0)
theorem basisElem_def (n : ℕ) : basisElem n = ofSeq (fun i ↦ if i = n then 1 else 0) := by rfl
@[simp, grind =] theorem basisElem_apply_self (n : ℕ) : basisElem n n = 1 := by
  rw [basisElem_def, ofSeq_apply]; simp
/-- At any coordinate `i ≠ n`, `basisElem n` evaluates to `0`. -/
theorem basisElem_apply_of_ne {n i : ℕ} (h : i ≠ n) : basisElem n i = 0 := by
  rw [basisElem_def, ofSeq_apply, ite_eq_right_iff]; exact fun hi ↦ absurd hi h

/-- The `i`-th base-`2` digit `(n / 2 ^ i) % 2` of a natural number `n`. -/
def binaryDigit (n i : ℕ) : ℕ := (n / 2 ^ i) % 2
theorem binaryDigit_def (n i : ℕ) : binaryDigit n i = (n / 2 ^ i) % 2 := by rfl
@[simp, grind =] theorem binaryDigit_zero (i : ℕ) : binaryDigit 0 i = 0 := by simp [binaryDigit_def]
/-- The `0`-th binary digit of `n` is `n % 2`. -/
theorem binaryDigit_zero_right (n : ℕ) : binaryDigit n 0 = n % 2 := by simp [binaryDigit_def]
/-- Every binary digit is strictly less than `2`. -/
theorem binaryDigit_lt_two (n i : ℕ) : binaryDigit n i < 2 := Nat.mod_lt _ (by decide)
/-- Every binary digit equals `0` or `1`. -/
theorem binaryDigit_eq_zero_or_one (n i : ℕ) : binaryDigit n i = 0 ∨ binaryDigit n i = 1 :=
  Nat.mod_two_eq_zero_or_one _
/-- If `n < 2 ^ i`, the `i`-th binary digit of `n` is `0`. -/
theorem binaryDigit_eq_zero_of_lt {n i : ℕ} (h : n < 2 ^ i) : binaryDigit n i = 0 := by
  rw [binaryDigit_def, Nat.div_eq_of_lt h, Nat.zero_mod]
private theorem binaryDigit_succ (n i : ℕ) : binaryDigit n (i + 1) = binaryDigit (n / 2) i := by
  rw [binaryDigit_def, binaryDigit_def, pow_succ', ← Nat.div_div_eq_div_mul]

/-- Binary expansion of a natural number `n < 2 ^ N` over `Finset.range N`. -/
theorem sum_binaryDigit_mul_two_pow_eq {n N : ℕ} (h : n < 2 ^ N) :
    ∑ i ∈ Finset.range N, binaryDigit n i * 2 ^ i = n := by
  induction N generalizing n with
  | zero => simp [Nat.lt_one_iff.mp h]
  | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, binaryDigit_zero_right]
    have hdiv : n / 2 < 2 ^ m := by rw [pow_succ'] at h; omega
    have hsum : ∑ k ∈ Finset.range m, binaryDigit n (k + 1) * 2 ^ (k + 1) =
        2 * ∑ k ∈ Finset.range m, binaryDigit (n / 2) k * 2 ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [binaryDigit_succ, pow_succ']; ring
    rw [hsum, ih hdiv]; omega

/-- Odd decomposition `n = 1 + ∑ i ∈ Finset.Icc 1 (Nat.log 2 n), binaryDigit n i * 2 ^ i`. -/
theorem odd_eq_one_add_sum_binaryDigit {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    n = 1 + ∑ i ∈ Finset.Icc 1 (Nat.log 2 n), binaryDigit n i * 2 ^ i := by
  have hlog : 2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) :=
    ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by decide) n⟩
  have hsum := (sum_binaryDigit_mul_two_pow_eq hlog.2).symm
  have hset : Finset.range (Nat.log 2 n + 1) = insert 0 (Finset.Icc 1 (Nat.log 2 n)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), pow_zero, mul_one, binaryDigit_zero_right,
    Nat.odd_iff.mp hodd] at hsum
  exact le_antisymm (by omega) (by have := hlog.1; omega)

/-- The `k`-th Rademacher function `r_k(x) = (-1) ^ x_k` on `CantorDyadicGroup`. -/
def rademacher (k : ℕ) (x : CantorDyadicGroup) : ℝ := (-1 : ℝ) ^ (x k).val
theorem rademacher_def (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x = (-1 : ℝ) ^ (x k).val := by rfl
@[simp, grind =] theorem rademacher_eq_walsh_two_pow (k : ℕ) (x : CantorDyadicGroup) :
    rademacher k x = walsh (2 ^ k) x := by rw [rademacher_def, walsh_two_pow]
/-- Factorization of `walsh n x` for `0 < n` into `rademacher (Nat.log 2 n) x` and lower bits. -/
theorem walsh_pos_eq_rademacher_mul {n : ℕ} (hn : 0 < n) (x : CantorDyadicGroup) :
    walsh n x = rademacher (Nat.log 2 n) x *
      (-1 : ℝ) ^ (∑ k ∈ Finset.range (Nat.log 2 n), binaryDigit n k * (x k).val) := by
  rw [walsh_def, Finset.sum_range_succ, pow_add, mul_comm, rademacher_def]
  have hlo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n < 2 * 2 ^ Nat.log 2 n := by
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide) n
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hlo))
  rw [hdiv]; simp [binaryDigit_def]

/-- The one-dimensional Walsh–Dirichlet kernel `D_n(x) = ∑_{k=0}^{n-1} w_k(x)`. -/
def dirichletKernel (n : ℕ) (x : CantorDyadicGroup) : ℝ := ∑ k ∈ Finset.range n, walsh k x
theorem dirichletKernel_def (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel n x = ∑ k ∈ Finset.range n, walsh k x := by rfl
@[simp, grind =] theorem dirichletKernel_zero (x : CantorDyadicGroup) : dirichletKernel 0 x = 0 :=
  by simp [dirichletKernel_def]
@[simp, grind =] theorem dirichletKernel_one (x : CantorDyadicGroup) : dirichletKernel 1 x = 1 :=
  by simp [dirichletKernel_def]
/-- Every Walsh–Dirichlet kernel `dirichletKernel n` is continuous on `CantorDyadicGroup`. -/
@[fun_prop] theorem continuous_dirichletKernel (n : ℕ) : Continuous (dirichletKernel n) := by
  rw [funext (dirichletKernel_def n)]; exact continuous_finsetSum _ fun k _ ↦ continuous_walsh k
/-- Every Walsh–Dirichlet kernel `dirichletKernel n` is Borel measurable on `CantorDyadicGroup`. -/
@[fun_prop] theorem measurable_dirichletKernel (n : ℕ) : Measurable (dirichletKernel n) :=
  (continuous_dirichletKernel n).measurable
/-- Every `dirichletKernel n` is integrable on any finite Borel measure. -/
theorem integrable_dirichletKernel (n : ℕ) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable (dirichletKernel n) μ :=
  (continuous_dirichletKernel n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- Pointwise bound `|dirichletKernel n x| ≤ n` on `CantorDyadicGroup`. -/
theorem abs_dirichletKernel_le (n : ℕ) (x : CantorDyadicGroup) : |dirichletKernel n x| ≤ n := by
  rw [dirichletKernel_def]; exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp)
/-- For `n ≤ 2 ^ N`, `dirichletKernel n` is constant on cosets of `dyadicSubgroup N`. -/
theorem isCosetConst_dirichletKernel {n N : ℕ} (hn : n ≤ 2 ^ N) :
    IsCosetConst N (dirichletKernel n) :=
  IsCosetConst.finset_sum _ fun _ hk ↦ isCosetConst_walsh ((Finset.mem_range.mp hk).trans_le hn)
/-- On `dyadicSubgroup N`, `dirichletKernel n` equals `n` whenever `n ≤ 2 ^ N`. -/
theorem dirichletKernel_of_mem_dyadicSubgroup {n N : ℕ} (hn : n ≤ 2 ^ N)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSubgroup N) : dirichletKernel n x = n := by
  rw [dirichletKernel_def]
  have hx' : x ∈ dyadicFirstCoset N := by rwa [dyadicFirstCoset_def]
  have hsum : ∑ k ∈ Finset.range n, walsh k x = ∑ _k ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_congr rfl fun _ hk ↦
      walsh_eq_one_of_mem_dyadicFirstCoset ((Finset.mem_range.mp hk).trans_le hn) hx'
  simpa using hsum
/-- Exact evaluation of `dirichletKernel (2 ^ n)`: `2 ^ n` on `dyadicSubgroup n` and `0` outside. -/
theorem dirichletKernel_two_pow (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ n) x = if x ∈ dyadicSubgroup n then (2 : ℝ) ^ n else 0 := by
  rw [dirichletKernel_def, sum_range_two_pow_walsh]

private theorem two_pow_add_eq_xor {k j : ℕ} (hj : j < 2 ^ k) : 2 ^ k + j = 2 ^ k ^^^ j := by
  induction k generalizing j with
  | zero => have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; rfl
  | succ m ih =>
    apply Nat.eq_of_testBit_eq; intro i; cases i with
    | zero =>
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      simp [Nat.testBit_zero, hpow, Nat.add_mod]
    | succ r =>
      have hj_div : j / 2 < 2 ^ m := by rw [pow_succ'] at hj; omega
      have hdiv : (2 ^ (m + 1) + j) / 2 = 2 ^ m + j / 2 := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hpow2 : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ']; omega
      rw [Nat.testBit_succ, hdiv, ih hj_div, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_succ, Nat.testBit_succ, hpow2]
private theorem walsh_two_pow_add {k j : ℕ} (hj : j < 2 ^ k) (x : CantorDyadicGroup) :
    walsh (2 ^ k + j) x = walsh (2 ^ k) x * walsh j x := by rw [two_pow_add_eq_xor hj, walsh_xor]
/-- Dyadic block recurrence for `dirichletKernel` when `m ≤ 2 ^ k`. -/
theorem dirichletKernel_add_two_pow {m k : ℕ} (hm : m ≤ 2 ^ k) (x : CantorDyadicGroup) :
    dirichletKernel (m + 2 ^ k) x =
      dirichletKernel (2 ^ k) x + walsh (2 ^ k) x * dirichletKernel m x := by
  simp only [add_comm m (2 ^ k), dirichletKernel_def, Finset.sum_range_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ hj ↦
    walsh_two_pow_add ((Finset.mem_range.mp hj).trans_le hm) x)
/-- Difference of consecutive dyadic Walsh–Dirichlet kernels. -/
theorem dirichletKernel_two_pow_succ_sub_two_pow (k : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ (k + 1)) x - dirichletKernel (2 ^ k) x =
      walsh (2 ^ k) x * dirichletKernel (2 ^ k) x := by
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, dirichletKernel_add_two_pow le_rfl x,
    add_sub_cancel_left]
private theorem binaryDigit_add_two_pow_of_lt (m : ℕ) {N j : ℕ} (hj : j < N) :
    binaryDigit (m + 2 ^ N) j = binaryDigit m j := by
  rw [binaryDigit_def, binaryDigit_def]
  have hpow : 2 ^ N = (2 * 2 ^ (N - 1 - j)) * 2 ^ j := by
    rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
  rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]; omega
private theorem binaryDigit_add_two_pow_self {m N : ℕ} (hm : m < 2 ^ N) :
    binaryDigit (m + 2 ^ N) N = 1 := by
  rw [binaryDigit_def, show m + 2 ^ N = m + 1 * 2 ^ N by ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm]

/-- Finite Paley representation of `dirichletKernel n` whenever `n < 2 ^ N`. -/
theorem dirichletKernel_eq_walsh_mul_sum_of_lt {n N : ℕ} (hn : n < 2 ^ N) (x : CantorDyadicGroup) :
    dirichletKernel n x = walsh n x *
      ∑ j ∈ Finset.range N,
        (binaryDigit n j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x := by
  induction N generalizing n with
  | zero => simp [Nat.lt_one_iff.mp hn]
  | succ k ih =>
    rcases lt_or_ge n (2 ^ k) with hlt | hge
    · rw [Finset.sum_range_succ, binaryDigit_eq_zero_of_lt hlt]; simp [ih hlt]
    · let m := n - 2 ^ k
      have hm_eq : n = m + 2 ^ k := (Nat.sub_add_cancel hge).symm
      have hm_lt : m < 2 ^ k := by rw [pow_succ'] at hn; omega
      rw [hm_eq, dirichletKernel_add_two_pow hm_lt.le x, ih hm_lt, Finset.sum_range_succ,
        binaryDigit_add_two_pow_self hm_lt]
      have hwn : walsh (m + 2 ^ k) x = walsh (2 ^ k) x * walsh m x := by
        rw [add_comm m (2 ^ k), walsh_two_pow_add hm_lt x]
      have hsum_eq : ∑ j ∈ Finset.range k,
            (binaryDigit (m + 2 ^ k) j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x =
          ∑ j ∈ Finset.range k,
            (binaryDigit m j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [binaryDigit_add_two_pow_of_lt m (Finset.mem_range.mp hj)]
      have htop : walsh (m + 2 ^ k) x * ((1 : ℕ) * walsh (2 ^ k) x * dirichletKernel (2 ^ k) x) =
          dirichletKernel (2 ^ k) x := by
        rw [Nat.cast_one, one_mul, hwn,
          show walsh (2 ^ k) x * walsh m x * (walsh (2 ^ k) x * dirichletKernel (2 ^ k) x) =
            (walsh (2 ^ k) x * walsh (2 ^ k) x) * (walsh m x * dirichletKernel (2 ^ k) x) by ring,
          walsh_mul_self, one_mul, dirichletKernel_two_pow]
        split_ifs with hx
        · have hx' : x ∈ dyadicFirstCoset k := by rwa [dyadicFirstCoset_def]
          rw [walsh_eq_one_of_mem_dyadicFirstCoset hm_lt hx', one_mul]
        · ring
      rw [hsum_eq, mul_add, htop, hwn]; ring

/-- The series in the Paley representation of `dirichletKernel n x` is summable. -/
theorem summable_dirichletKernel_paley_term (n : ℕ) (x : CantorDyadicGroup) :
    Summable (fun j : ℕ ↦ (binaryDigit n j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.log 2 n + 1)) fun j hj ↦ ?_
  have hge : Nat.log 2 n + 1 ≤ j := not_lt.mp (mt Finset.mem_range.mpr hj)
  simp [binaryDigit_eq_zero_of_lt ((Nat.lt_pow_succ_log_self (by decide) n).trans_le
    (Nat.pow_le_pow_right (by decide) hge))]
/-- Infinite-series Paley representation of `dirichletKernel n x`. -/
theorem dirichletKernel_eq_walsh_mul_tsum (n : ℕ) (x : CantorDyadicGroup) :
    dirichletKernel n x = walsh n x *
      ∑' j : ℕ, (binaryDigit n j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x := by
  rw [tsum_eq_sum (s := Finset.range (Nat.log 2 n + 1))]
  · exact dirichletKernel_eq_walsh_mul_sum_of_lt (Nat.lt_pow_succ_log_self (by decide) n) x
  · intro j hj; have hge : Nat.log 2 n + 1 ≤ j := not_lt.mp (mt Finset.mem_range.mpr hj)
    simp [binaryDigit_eq_zero_of_lt ((Nat.lt_pow_succ_log_self (by decide) n).trans_le
      (Nat.pow_le_pow_right (by decide) hge))]

/-- Off-support Paley localization of `dirichletKernel n (x + s)` when `x ∉ dyadicSubgroup N`
and `s ∈ dyadicSubgroup N`. -/
theorem dirichletKernel_add_of_notMem_of_mem (n : ℕ) {N : ℕ} {x s : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup N) (hs : s ∈ dyadicSubgroup N) :
    dirichletKernel n (x + s) = walsh n x * walsh n s *
      ∑ j ∈ Finset.range N,
        (binaryDigit n j : ℝ) * walsh (2 ^ j) x * dirichletKernel (2 ^ j) x := by
  let M := max N (Nat.log 2 n + 1)
  have hnM : n < 2 ^ M := (Nat.lt_pow_succ_log_self (by decide) n).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [dirichletKernel_eq_walsh_mul_sum_of_lt hnM (x + s), walsh_add]; congr 1
  have htrunc : ∑ j ∈ Finset.range M,
        (binaryDigit n j : ℝ) * walsh (2 ^ j) (x + s) * dirichletKernel (2 ^ j) (x + s) =
      ∑ j ∈ Finset.range N,
        (binaryDigit n j : ℝ) * walsh (2 ^ j) (x + s) * dirichletKernel (2 ^ j) (x + s) := by
    symm; refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hjN ↦ ?_
    have hNj : N ≤ j := not_lt.mp (mt Finset.mem_range.mpr hjN)
    have hnot : x + s ∉ dyadicSubgroup j := fun hxs ↦ by
      have hxN := (dyadicSubgroup N).sub_mem (dyadicSubgroup_antitone hNj hxs) hs
      rw [add_sub_cancel_right] at hxN; exact hx hxN
    rw [dirichletKernel_two_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
  rw [htrunc]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hpow_lt : 2 ^ j < 2 ^ N := Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hj)
  rw [(isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_walsh hpow_lt)) x hs,
    (isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_dirichletKernel hpow_lt.le)) x hs]
/-- For every odd index `m` and every `x ∉ dyadicSubgroup 1`, `|dirichletKernel m x| = 1`. -/
theorem abs_dirichletKernel_of_odd_of_notMem {m : ℕ} (hm : Odd m) {x : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup 1) : |dirichletKernel m x| = 1 := by
  have heq := dirichletKernel_add_of_notMem_of_mem m hx (dyadicSubgroup 1).zero_mem
  simp only [add_zero, walsh_apply_zero, mul_one, Finset.sum_range_one, binaryDigit_zero_right,
    Nat.odd_iff.mp hm, Nat.cast_one, one_mul, pow_zero, dirichletKernel_one] at heq
  rw [heq, abs_mul, abs_walsh, abs_walsh, mul_one]

private theorem compl_dyadicSubgroup_eq_biUnion (N : ℕ) :
    (dyadicSubgroup N : Set CantorDyadicGroup)ᶜ =
      ⋃ s ∈ Finset.range N, dyadicSecondCoset (s + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hunion : (⋃ s ∈ Finset.range (m + 1), dyadicSecondCoset (s + 1)) =
        (⋃ s ∈ Finset.range m, dyadicSecondCoset (s + 1)) ∪ dyadicSecondCoset (m + 1) := by
      ext x; simp only [mem_iUnion, Finset.mem_range, mem_union]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
        (fun h ↦ .inr (h ▸ hx)) (fun h ↦ .inl ⟨i, h, hx⟩),
        fun h ↦ h.elim (fun ⟨i, hi, hx⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hx⟩)
          (fun hx ↦ ⟨m, Nat.lt_succ_self m, hx⟩)⟩
    rw [hunion, ← ih]; ext x
    simp only [mem_compl_iff, SetLike.mem_coe, mem_union, dyadicSecondCoset_succ, Set.mem_sdiff,
      dyadicFirstCoset_def]
    by_cases hxm : x ∈ dyadicSubgroup m
    · simp [hxm]
    · exact ⟨fun _ ↦ .inl hxm, fun _ hsucc ↦ hxm (dyadicSubgroup_antitone (Nat.le_succ m) hsucc)⟩
private theorem sum_dirichletKernel_two_pow_le_on_shell {N s : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ dyadicSecondCoset (s + 1)) :
    ∑ i ∈ Finset.range N, dirichletKernel (2 ^ i) x ≤ (2 : ℝ) ^ (s + 1) := by
  obtain ⟨_, hxs⟩ := (mem_dyadicSecondCoset_iff (Nat.le_add_left 1 s)).mp hx
  simp only [Nat.add_sub_cancel] at hxs
  have hle_sub : ∑ i ∈ Finset.range N, dirichletKernel (2 ^ i) x ≤
      ∑ i ∈ Finset.range (s + 1), (2 : ℝ) ^ i := by
    calc
      ∑ i ∈ Finset.range N, dirichletKernel (2 ^ i) x ≤
          ∑ i ∈ Finset.range (max N (s + 1)), dirichletKernel (2 ^ i) x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) fun i _ _ ↦ by
          rw [dirichletKernel_two_pow]; split_ifs <;> positivity
      _ = ∑ i ∈ Finset.range (s + 1), dirichletKernel (2 ^ i) x := by
        symm; refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ his ↦ ?_
        have hgt : s < i := by have := not_lt.mp (mt Finset.mem_range.mpr his); omega
        have hnot : x ∉ dyadicSubgroup i := fun hxi ↦
          (by decide : (1 : ZMod 2) ≠ 0) (hxs ▸ mem_dyadicSubgroup_iff.mp hxi s hgt)
        rw [dirichletKernel_two_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      _ ≤ ∑ i ∈ Finset.range (s + 1), (2 : ℝ) ^ i := Finset.sum_le_sum fun i _ ↦ by
        rw [dirichletKernel_two_pow]; split_ifs; · exact le_rfl
        · positivity
  have hgeom := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (s + 1); linarith

/-- Uniform shell integral bound for `0 < p < 1`: there exists `c > 0` independent of `N`
bounding `∫ x in (dyadicSubgroup N)ᶜ, (∑ i < N, dirichletKernel (2 ^ i) x) ^ p ∂haar`. -/
theorem exists_bound_setIntegral_compl_sum_dirichletKernel_rpow {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : ∃ c > 0, ∀ N : ℕ,
      ∫ x in (dyadicSubgroup N : Set CantorDyadicGroup)ᶜ,
        (∑ i ∈ Finset.range N, dirichletKernel (2 ^ i) x) ^ p ∂haar ≤ c := by
  let r : ℝ := (2 : ℝ) ^ (p - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨(1 - r)⁻¹, inv_pos.mpr (sub_pos.mpr hr_lt), fun N ↦ ?_⟩
  let g : CantorDyadicGroup → ℝ := fun x ↦ (∑ i ∈ Finset.range N, dirichletKernel (2 ^ i) x) ^ p
  have hg_int : Integrable g haar :=
    ((continuous_finsetSum _ fun i _ ↦ continuous_dirichletKernel (2 ^ i)).rpow_const
      fun _ ↦ .inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas_shell : ∀ s : ℕ, MeasurableSet (dyadicSecondCoset (s + 1)) := fun s ↦ by
    rw [dyadicSecondCoset_eq_dyadicEnumCoset (Nat.le_add_left 1 s), dyadicEnumCoset_eq_dyadicCoset]
    exact measurableSet_dyadicCoset _ _
  rw [compl_dyadicSubgroup_eq_biUnion N, integral_biUnion_finset (Finset.range N)
    (fun s _ ↦ hmeas_shell s)
    (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicSecondCoset (Nat.succ_injective.ne hne))
    (fun _ _ ↦ hg_int.integrableOn)]
  have hshell : ∀ s ∈ Finset.range N, ∫ x in dyadicSecondCoset (s + 1), g x ∂haar ≤ r ^ s := by
    intro s _
    have hbound : ∀ x ∈ dyadicSecondCoset (s + 1), g x ≤ ((2 : ℝ) ^ (s + 1)) ^ p := fun x hx ↦
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ by rw [dirichletKernel_two_pow]; split_ifs <;> positivity)
        (sum_dirichletKernel_two_pow_le_on_shell hx) hp0.le
    calc
      ∫ x in dyadicSecondCoset (s + 1), g x ∂haar ≤
          ∫ _x in dyadicSecondCoset (s + 1), ((2 : ℝ) ^ (s + 1)) ^ p ∂haar :=
        setIntegral_mono_on hg_int.integrableOn integrableOn_const (hmeas_shell s) hbound
      _ = haar.real (dyadicSecondCoset (s + 1)) * ((2 : ℝ) ^ (s + 1)) ^ p := by simp
      _ = r ^ (s + 1) := by
        rw [haarReal_dyadicSecondCoset (Nat.le_add_left 1 s), inv_pow,
          ← Real.rpow_natCast (2 : ℝ) (s + 1), ← Real.rpow_neg two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          show -((s + 1 : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ) * p = (p - 1) * ((s + 1 : ℕ) : ℝ) by ring,
          Real.rpow_mul two_pos.le, Real.rpow_natCast]
      _ ≤ r ^ s := pow_le_pow_of_le_one hr_pos.le hr_lt.le (Nat.le_succ s)
  exact (Finset.sum_le_sum hshell).trans
    (((summable_geometric_of_lt_one hr_pos.le hr_lt).sum_le_tsum (Finset.range N)
      fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one hr_pos.le hr_lt))

private theorem integrable_mul_walsh1D {g : CantorDyadicGroup → ℝ} (hg : Integrable g haar)
    (k : ℕ) : Integrable (fun x ↦ g x * walsh k x) haar := by
  simpa [mul_comm] using hg.bdd_mul (c := 1) (measurable_walsh k).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp)
private theorem integral_sq_sum_mul_walsh (S : Finset ℕ) (c : ℕ → ℝ) :
    ∫ x, (∑ k ∈ S, c k * walsh k x) ^ 2 ∂haar = ∑ k ∈ S, (c k) ^ 2 := by
  let F : ℕ → ℕ → CantorDyadicGroup → ℝ := fun j k x ↦ (c j * c k) * (walsh j x * walsh k x)
  have hF_int : ∀ j k, Integrable (F j k) haar := fun j k ↦
    (((continuous_walsh j).mul (continuous_walsh k)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp : (fun x ↦ (∑ k ∈ S, c k * walsh k x) ^ 2) = fun x ↦ ∑ j ∈ S, ∑ k ∈ S, F j k x :=
    funext fun x ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; ring
  rw [hexp, integral_finsetSum S fun j _ ↦ integrable_finsetSum S fun k _ ↦ hF_int j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [integral_finsetSum S fun k _ ↦ hF_int j k]
  have hinner : ∀ k ∈ S, ∫ x, F j k x ∂haar = if j = k then (c j) ^ 2 else 0 := fun k _ ↦ by
    dsimp [F]; rw [integral_const_mul, integral_walsh_mul_walsh]
    split_ifs with hjk; · subst hjk; ring
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq S j]; simp [hj]
/-- Finite Bessel inequality on `CantorDyadicGroup` for `g ∈ L²(haar)`. -/
theorem sum_sq_walshCoeff_le_integral_sq {g : CantorDyadicGroup → ℝ} (hg : MemLp g 2 haar)
    (S : Finset ℕ) : ∑ k ∈ S, (walshCoeff g k) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂haar := by
  let P : CantorDyadicGroup → ℝ := fun x ↦ ∑ k ∈ S, walshCoeff g k * walsh k x
  let G : ℕ → CantorDyadicGroup → ℝ := fun k x ↦ walshCoeff g k * (g x * walsh k x)
  have hg1 : Integrable g haar := hg.integrable one_le_two
  have hg2 : Integrable (fun x ↦ (g x) ^ 2) haar := hg.integrable_sq
  have hG_int : ∀ k, Integrable (G k) haar := fun k ↦ (integrable_mul_walsh1D hg1 k).const_mul _
  have hP2 : Integrable (fun x ↦ (P x) ^ 2) haar :=
    ((continuous_finsetSum S fun k _ ↦ continuous_const.mul (continuous_walsh k)).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgP_eq : (fun x ↦ g x * P x) = fun x ↦ ∑ k ∈ S, G k x := funext fun x ↦ by
    simp only [P, G, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgP : Integrable (fun x ↦ g x * P x) haar :=
    hgP_eq ▸ integrable_finsetSum S fun k _ ↦ hG_int k
  have hcross : ∫ x, g x * P x ∂haar = ∑ k ∈ S, (walshCoeff g k) ^ 2 := by
    rw [hgP_eq, integral_finsetSum S fun k _ ↦ hG_int k]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [G]; rw [integral_const_mul, ← walshCoeff_def, sq]
  have hnonneg : 0 ≤ ∫ x, (g x - P x) ^ 2 ∂haar := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : (fun x ↦ (g x - P x) ^ 2) = fun x ↦ ((g x) ^ 2 - 2 * (g x * P x)) + (P x) ^ 2 :=
    funext fun x ↦ by ring
  have hsplit : ∫ x, (g x - P x) ^ 2 ∂haar =
      (∫ x, (g x) ^ 2 ∂haar - 2 * ∫ x, g x * P x ∂haar) + ∫ x, (P x) ^ 2 ∂haar := by
    rw [hsub]
    exact (integral_add (hg2.sub (hgP.const_mul 2)) hP2).trans
      (congrArg (· + ∫ x, (P x) ^ 2 ∂haar) ((integral_sub hg2 (hgP.const_mul 2)).trans
        (congrArg (∫ x, (g x) ^ 2 ∂haar - ·) (integral_const_mul 2 _))))
  rw [hsplit, hcross, integral_sq_sum_mul_walsh S (walshCoeff g)] at hnonneg; linarith
/-- Square-summability of Walsh–Fourier coefficients for `g ∈ L²(haar)`. -/
theorem summable_sq_walshCoeff {g : CantorDyadicGroup → ℝ} (hg : MemLp g 2 haar) :
    Summable (fun k : ℕ ↦ (walshCoeff g k) ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_sq_walshCoeff_le_integral_sq hg)
/-- Infinite-series Bessel inequality on `CantorDyadicGroup` for `g ∈ L²(haar)`. -/
theorem tsum_sq_walshCoeff_le_integral_sq {g : CantorDyadicGroup → ℝ} (hg : MemLp g 2 haar) :
    (∑' k : ℕ, (walshCoeff g k) ^ 2) ≤ ∫ x, (g x) ^ 2 ∂haar :=
  (summable_sq_walshCoeff hg).tsum_le_of_sum_le (sum_sq_walshCoeff_le_integral_sq hg)
/-- `L²` contraction of convolution with `dirichletKernel n` on `CantorDyadicGroup`. -/
theorem integral_sq_conv_dirichletKernel_le {g : CantorDyadicGroup → ℝ} (hg : MemLp g 2 haar)
    (n : ℕ) : ∫ y, (∫ t, g t * dirichletKernel n (y + t) ∂haar) ^ 2 ∂haar ≤
      ∫ t, (g t) ^ 2 ∂haar := by
  have hg1 : Integrable g haar := hg.integrable one_le_two
  have hconv : ∀ y, ∫ t, g t * dirichletKernel n (y + t) ∂haar =
      ∑ k ∈ Finset.range n, walshCoeff g k * walsh k y := by
    intro y
    let H : ℕ → CantorDyadicGroup → ℝ := fun k t ↦ walsh k y * (g t * walsh k t)
    have hexp : (fun t ↦ g t * dirichletKernel n (y + t)) = fun t ↦ ∑ k ∈ Finset.range n, H k t :=
      funext fun t ↦ by
        rw [dirichletKernel_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [H]; rw [walsh_add]; ring
    rw [hexp,
      integral_finsetSum (Finset.range n) fun k _ ↦ (integrable_mul_walsh1D hg1 k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ∫ t, walsh k y * (g t * walsh k t) ∂haar = walshCoeff g k * walsh k y
    rw [integral_const_mul, ← walshCoeff_def, mul_comm]
  simp_rw [hconv, integral_sq_sum_mul_walsh]
  exact sum_sq_walshCoeff_le_integral_sq hg (Finset.range n)

/-! ### 2. 2D Product Haar Measure, 2D Walsh–Fourier Partial Sums, and 2D Bessel Inequality -/

local notation "G²" => CantorDyadicGroup × CantorDyadicGroup

/-- The normalized product Haar probability measure `haar × haar` on `G × G`. -/
noncomputable def haarProd : Measure G² := haar.prod haar
theorem haarProd_def : haarProd = haar.prod haar := by rfl
/-- `haarProd` is a probability measure on `CantorDyadicGroup × CantorDyadicGroup`. -/
instance instIsProbabilityMeasureHaarProd : IsProbabilityMeasure haarProd := by
  rw [haarProd_def]; infer_instance
/-- `haarProd` is invariant under left addition on `CantorDyadicGroup × CantorDyadicGroup`. -/
instance instIsAddLeftInvariantHaarProd : Measure.IsAddLeftInvariant haarProd := by
  rw [haarProd_def]; infer_instance
/-- `haarProd` is invariant under right addition on `CantorDyadicGroup × CantorDyadicGroup`. -/
instance instIsAddRightInvariantHaarProd : Measure.IsAddRightInvariant haarProd := by
  rw [haarProd_def]; infer_instance
/-- `haarProd` is invariant under negation on `CantorDyadicGroup × CantorDyadicGroup`. -/
instance instIsNegInvariantHaarProd : haarProd.IsNegInvariant where
  neg_eq_self := by
    have hneg : (Neg.neg : CantorDyadicGroup × CantorDyadicGroup → _) = id :=
      funext fun z ↦ Prod.ext (CantorDyadicGroup.neg_eq_self z.1)
        (CantorDyadicGroup.neg_eq_self z.2)
    change Measure.map Neg.neg haarProd = haarProd
    rw [hneg, Measure.map_id]
/-- Evaluation of `haarProd` on measurable rectangles `A ×ˢ B`. -/
theorem haarProd_prod (A B : Set CantorDyadicGroup) : haarProd (A ×ˢ B) = haar A * haar B := by
  rw [haarProd_def, Measure.prod_prod]
/-- Real-valued evaluation of `haarProd` on measurable rectangles `A ×ˢ B`. -/
theorem haarProdReal_prod (A B : Set CantorDyadicGroup) :
    haarProd.real (A ×ˢ B) = haar.real A * haar.real B := by
  simp [Measure.real, haarProd_prod, ENNReal.toReal_mul]
/-- Right-translation invariance of Bochner integration against `haarProd`. -/
theorem integral_haarProd_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : CantorDyadicGroup × CantorDyadicGroup → E) (z₀ : CantorDyadicGroup × CantorDyadicGroup) :
    (∫ z, f (z + z₀) ∂haarProd) = ∫ z, f z ∂haarProd := integral_add_right_eq_self f z₀

/-- The two-dimensional Paley–Walsh character `w_i(z.1) * w_j(z.2)`. -/
def walsh2D (i j : ℕ) (z : CantorDyadicGroup × CantorDyadicGroup) : ℝ := walsh i z.1 * walsh j z.2
theorem walsh2D_def (i j : ℕ) (z : CantorDyadicGroup × CantorDyadicGroup) :
    walsh2D i j z = walsh i z.1 * walsh j z.2 := by rfl
@[simp, grind =] theorem walsh2D_zero_zero (z : CantorDyadicGroup × CantorDyadicGroup) :
    walsh2D 0 0 z = 1 := by simp [walsh2D_def]
/-- Multiplicative character law `walsh2D i j (z + w) = walsh2D i j z * walsh2D i j w`. -/
theorem walsh2D_add (i j : ℕ) (z w : CantorDyadicGroup × CantorDyadicGroup) :
    walsh2D i j (z + w) = walsh2D i j z * walsh2D i j w := by
  simp only [walsh2D_def, Prod.fst_add, Prod.snd_add, walsh_add]; ring
/-- Every two-dimensional Paley–Walsh character `walsh2D i j` is continuous. -/
@[fun_prop] theorem continuous_walsh2D (i j : ℕ) : Continuous (walsh2D i j) :=
  ((continuous_walsh i).comp continuous_fst).mul ((continuous_walsh j).comp continuous_snd)
/-- Every two-dimensional Paley–Walsh character `walsh2D i j` is Borel measurable. -/
@[fun_prop] theorem measurable_walsh2D (i j : ℕ) : Measurable (walsh2D i j) :=
  (continuous_walsh2D i j).measurable
@[simp, grind =] theorem abs_walsh2D (i j : ℕ) (z : CantorDyadicGroup × CantorDyadicGroup) :
    |walsh2D i j z| = 1 := by rw [walsh2D_def, abs_mul, abs_walsh, abs_walsh, mul_one]

/-- `L²(haarProd)` orthonormality of the two-dimensional Paley–Walsh characters. -/
theorem integral_walsh2D_mul_walsh2D (i₁ j₁ i₂ j₂ : ℕ) :
    ∫ z, walsh2D i₁ j₁ z * walsh2D i₂ j₂ z ∂haarProd =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  let f₁ : CantorDyadicGroup → ℝ := fun x ↦ walsh i₁ x * walsh i₂ x
  let f₂ : CantorDyadicGroup → ℝ := fun y ↦ walsh j₁ y * walsh j₂ y
  have hrew : (fun z : CantorDyadicGroup × CantorDyadicGroup ↦
      walsh2D i₁ j₁ z * walsh2D i₂ j₂ z) = fun z ↦ f₁ z.1 * f₂ z.2 :=
    funext fun z ↦ by simp only [walsh2D_def, f₁, f₂]; ring
  rw [hrew, haarProd_def, integral_prod_mul f₁ f₂, integral_walsh_mul_walsh,
    integral_walsh_mul_walsh]
  split_ifs <;> simp_all

/-- The `(i, j)`-th two-dimensional Walsh–Fourier coefficient of `f` against `haarProd`. -/
noncomputable def walshCoeff2D (f : CantorDyadicGroup × CantorDyadicGroup → ℝ) (i j : ℕ) : ℝ :=
  ∫ z, f z * walsh2D i j z ∂haarProd
theorem walshCoeff2D_def (f : CantorDyadicGroup × CantorDyadicGroup → ℝ) (i j : ℕ) :
    walshCoeff2D f i j = ∫ z, f z * walsh2D i j z ∂haarProd := by rfl
@[simp, grind =] theorem walshCoeff2D_zero (i j : ℕ) : walshCoeff2D 0 i j = 0 := by
  simp [walshCoeff2D_def]
section
variable {f g : CantorDyadicGroup × CantorDyadicGroup → ℝ}

private theorem integrable_mul_walsh2D (hf : Integrable f haarProd) (i j : ℕ) :
    Integrable (fun z ↦ f z * walsh2D i j z) haarProd := by
  simpa [mul_comm] using hf.bdd_mul (c := 1) (measurable_walsh2D i j).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs])
/-- Linearity of `walshCoeff2D` under addition of `haarProd`-integrable functions. -/
theorem walshCoeff2D_add (hf : Integrable f haarProd) (hg : Integrable g haarProd) (i j : ℕ) :
    walshCoeff2D (fun z ↦ f z + g z) i j = walshCoeff2D f i j + walshCoeff2D g i j := by
  simp_rw [walshCoeff2D_def, add_mul]
  exact integral_add (integrable_mul_walsh2D hf i j) (integrable_mul_walsh2D hg i j)
/-- Linearity of `walshCoeff2D` under subtraction of `haarProd`-integrable functions. -/
theorem walshCoeff2D_sub (hf : Integrable f haarProd) (hg : Integrable g haarProd) (i j : ℕ) :
    walshCoeff2D (fun z ↦ f z - g z) i j = walshCoeff2D f i j - walshCoeff2D g i j := by
  simp_rw [walshCoeff2D_def, sub_mul]
  exact integral_sub (integrable_mul_walsh2D hf i j) (integrable_mul_walsh2D hg i j)
end

/-- Homogeneity of `walshCoeff2D` under constant multiplication. -/
theorem walshCoeff2D_const_mul (c : ℝ) (f : CantorDyadicGroup × CantorDyadicGroup → ℝ) (i j : ℕ) :
    walshCoeff2D (fun z ↦ c * f z) i j = c * walshCoeff2D f i j := by
  simp_rw [walshCoeff2D_def, mul_assoc, integral_const_mul]
@[simp] theorem walshCoeff2D_walsh2D (i₁ j₁ i₂ j₂ : ℕ) :
    walshCoeff2D (walsh2D i₁ j₁) i₂ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  rw [walshCoeff2D_def, integral_walsh2D_mul_walsh2D]

/-- The rectangular two-dimensional Walsh–Fourier partial sum `S_{M, N} f (z)` of order `(M, N)`. -/
noncomputable def partialSum2D (M N : ℕ) (f : G² → ℝ) (z : G²) : ℝ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, walshCoeff2D f i j * walsh2D i j z
theorem partialSum2D_def (M N : ℕ) (f : G² → ℝ) (z : G²) : partialSum2D M N f z =
    ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, walshCoeff2D f i j * walsh2D i j z := by rfl
@[simp, grind =] theorem partialSum2D_zero_left (N : ℕ) (f : G² → ℝ) (z : G²) :
    partialSum2D 0 N f z = 0 := by simp [partialSum2D_def]
@[simp, grind =] theorem partialSum2D_zero_right (M : ℕ) (f : G² → ℝ) (z : G²) :
    partialSum2D M 0 f z = 0 := by simp [partialSum2D_def]
@[simp, grind =] theorem partialSum2D_zero_fun (M N : ℕ) (z : G²) :
    partialSum2D M N 0 z = 0 := by simp [partialSum2D_def]
/-- Every rectangular Walsh–Fourier partial sum `partialSum2D M N f` is continuous. -/
@[fun_prop] theorem continuous_partialSum2D (M N : ℕ) (f : G² → ℝ) :
    Continuous (partialSum2D M N f) := by
  rw [funext (partialSum2D_def M N f)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_walsh2D i j)
/-- Every rectangular Walsh–Fourier partial sum `partialSum2D M N f` is Borel measurable. -/
@[fun_prop] theorem measurable_partialSum2D (M N : ℕ) (f : G² → ℝ) :
    Measurable (partialSum2D M N f) := (continuous_partialSum2D M N f).measurable
/-- Every `partialSum2D M N f` is integrable against any finite Borel measure on `G × G`. -/
theorem integrable_partialSum2D (M N : ℕ) (f : G² → ℝ) {μ : Measure G²} [IsFiniteMeasure μ] :
    Integrable (partialSum2D M N f) μ :=
  (continuous_partialSum2D M N f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- Additivity of `partialSum2D M N` on `haarProd`-integrable functions. -/
theorem partialSum2D_add {f g : G² → ℝ} (hf : Integrable f haarProd) (hg : Integrable g haarProd)
    (M N : ℕ) (z : G²) :
    partialSum2D M N (fun w ↦ f w + g w) z = partialSum2D M N f z + partialSum2D M N g z := by
  simp_rw [partialSum2D_def, walshCoeff2D_add hf hg, add_mul, Finset.sum_add_distrib]
/-- Homogeneity of `partialSum2D M N` under constant multiplication. -/
theorem partialSum2D_const_mul (c : ℝ) (M N : ℕ) (f : G² → ℝ) (z : G²) :
    partialSum2D M N (fun w ↦ c * f w) z = c * partialSum2D M N f z := by
  simp_rw [partialSum2D_def, walshCoeff2D_const_mul, mul_assoc, ← Finset.mul_sum]
/-- Walsh–Fourier coefficients of `partialSum2D M N f` select `i < M` and `j < N`. -/
theorem walshCoeff2D_partialSum2D (M N : ℕ) (f : G² → ℝ)
    (i₀ j₀ : ℕ) : walshCoeff2D (partialSum2D M N f) i₀ j₀ =
      if i₀ < M ∧ j₀ < N then walshCoeff2D f i₀ j₀ else 0 := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range N
  let F : ℕ × ℕ → CantorDyadicGroup × CantorDyadicGroup → ℝ :=
    fun p z ↦ walshCoeff2D f p.1 p.2 * (walsh2D p.1 p.2 z * walsh2D i₀ j₀ z)
  have hF_int : ∀ p, Integrable (F p) haarProd := fun p ↦
    (((continuous_walsh2D p.1 p.2).mul (continuous_walsh2D i₀ j₀)).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hexp : (fun z ↦ partialSum2D M N f z * walsh2D i₀ j₀ z) = fun z ↦ ∑ p ∈ S, F p z :=
    funext fun z ↦ by
      rw [partialSum2D_def]; symm; rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [F]; ring
  rw [walshCoeff2D_def, hexp, integral_finsetSum S fun p _ ↦ hF_int p]
  have hp_eval : ∀ p ∈ S, ∫ z, F p z ∂haarProd =
      if p = (i₀, j₀) then walshCoeff2D f i₀ j₀ else 0 := fun p _ ↦ by
    dsimp [F]; rw [integral_const_mul, integral_walsh2D_mul_walsh2D]
    by_cases hp : p = (i₀, j₀); · subst hp; simp
    · have hne : ¬ (p.1 = i₀ ∧ p.2 = j₀) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [hp, hne]
  rw [Finset.sum_congr rfl hp_eval, Finset.sum_ite_eq' S (i₀, j₀)]; simp [S]
/-- Convolution representation of `partialSum2D M N f` against the product Dirichlet kernel. -/
theorem partialSum2D_eq_integral_dirichletKernel {f : CantorDyadicGroup × CantorDyadicGroup → ℝ}
    (hf : Integrable f haarProd) (M N : ℕ) (z : CantorDyadicGroup × CantorDyadicGroup) :
    partialSum2D M N f z =
      ∫ w, f w * (dirichletKernel M (z.1 + w.1) * dirichletKernel N (z.2 + w.2)) ∂haarProd := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range N
  let F : ℕ × ℕ → CantorDyadicGroup × CantorDyadicGroup → ℝ :=
    fun p w ↦ walsh2D p.1 p.2 z * (f w * walsh2D p.1 p.2 w)
  have hkernel : (fun w ↦ f w * (dirichletKernel M (z.1 + w.1) * dirichletKernel N (z.2 + w.2))) =
      fun w ↦ ∑ p ∈ S, F p w := funext fun w ↦ by
    symm; rw [Finset.sum_product, dirichletKernel_def, dirichletKernel_def, Finset.sum_mul_sum,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, walsh2D_def, walsh_add]; ring
  rw [hkernel, integral_finsetSum S fun p _ ↦ (integrable_mul_walsh2D hf p.1 p.2).const_mul _,
    partialSum2D_def, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change walshCoeff2D f i j * walsh2D i j z = ∫ w, walsh2D i j z * (f w * walsh2D i j w) ∂haarProd
  rw [integral_const_mul, ← walshCoeff2D_def, mul_comm]
/-- Translation equivariance of `partialSum2D M N` for `haarProd`-integrable functions. -/
theorem partialSum2D_comp_add_right {f : CantorDyadicGroup × CantorDyadicGroup → ℝ}
    (hf : Integrable f haarProd) (M N : ℕ) (z z₀ : CantorDyadicGroup × CantorDyadicGroup) :
    partialSum2D M N (fun w ↦ f (w + z₀)) z = partialSum2D M N f (z + z₀) := by
  rw [partialSum2D_eq_integral_dirichletKernel (Integrable.comp_add_right hf z₀),
    partialSum2D_eq_integral_dirichletKernel hf]
  have hcancel : ∀ a b c : CantorDyadicGroup, (a + c) + (b + c) = a + b := fun a b c ↦ by
    rw [show (a + c) + (b + c) = (a + b) + (c + c) by abel, add_self, add_zero]
  let G : CantorDyadicGroup × CantorDyadicGroup → ℝ :=
    fun u ↦ f u * (dirichletKernel M ((z + z₀).1 + u.1) * dirichletKernel N ((z + z₀).2 + u.2))
  have hrew : (fun w : CantorDyadicGroup × CantorDyadicGroup ↦
      f (w + z₀) * (dirichletKernel M (z.1 + w.1) * dirichletKernel N (z.2 + w.2))) =
    fun w ↦ G (w + z₀) := funext fun w ↦ by simp only [G, Prod.fst_add, Prod.snd_add, hcancel]
  rw [hrew, integral_haarProd_add_right]

/-- The partial Walsh–Fourier sum `S_M^{(1)} f (z)` acting in the first coordinate. -/
noncomputable def partialSumFirst (M : ℕ) (f : G² → ℝ) (z : G²) : ℝ :=
  ∫ s, f (s, z.2) * dirichletKernel M (z.1 + s) ∂haar
theorem partialSumFirst_def (M : ℕ) (f : G² → ℝ) (z : G²) :
    partialSumFirst M f z = ∫ s, f (s, z.2) * dirichletKernel M (z.1 + s) ∂haar := by rfl
/-- The partial Walsh–Fourier sum `S_N^{(2)} f (z)` acting in the second coordinate. -/
noncomputable def partialSumSecond (N : ℕ) (f : G² → ℝ) (z : G²) : ℝ :=
  ∫ t, f (z.1, t) * dirichletKernel N (z.2 + t) ∂haar
theorem partialSumSecond_def (N : ℕ) (f : G² → ℝ) (z : G²) :
    partialSumSecond N f z = ∫ t, f (z.1, t) * dirichletKernel N (z.2 + t) ∂haar := by rfl
/-- Slice `L²` Bessel inequality for `partialSumFirst`. -/
theorem integral_sq_partialSumFirst_slice_le {f : G² → ℝ} {y : CantorDyadicGroup}
    (hf : MemLp (fun s ↦ f (s, y)) 2 haar) (M : ℕ) :
    ∫ x, (partialSumFirst M f (x, y)) ^ 2 ∂haar ≤ ∫ s, (f (s, y)) ^ 2 ∂haar := by
  simp_rw [partialSumFirst_def]; exact integral_sq_conv_dirichletKernel_le hf M
/-- Slice `L²` Bessel inequality for `partialSumSecond`. -/
theorem integral_sq_partialSumSecond_slice_le {f : G² → ℝ} {x : CantorDyadicGroup}
    (hf : MemLp (fun t ↦ f (x, t)) 2 haar) (N : ℕ) :
    ∫ y, (partialSumSecond N f (x, y)) ^ 2 ∂haar ≤ ∫ t, (f (x, t)) ^ 2 ∂haar := by
  simp_rw [partialSumSecond_def]; exact integral_sq_conv_dirichletKernel_le hf N
/-- Parseval energy of a rectangular partial sum `partialSum2D M N f`. -/
theorem integral_sq_partialSum2D_eq (M N : ℕ) (f : G² → ℝ) :
    ∫ z, (partialSum2D M N f z) ^ 2 ∂haarProd =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, (walshCoeff2D f i j) ^ 2 := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range N
  let F : ℕ × ℕ → ℕ × ℕ → CantorDyadicGroup × CantorDyadicGroup → ℝ :=
    fun p q z ↦ (walshCoeff2D f p.1 p.2 * walshCoeff2D f q.1 q.2) *
      (walsh2D p.1 p.2 z * walsh2D q.1 q.2 z)
  have hF_int : ∀ p q, Integrable (F p q) haarProd := fun p q ↦
    (((continuous_walsh2D p.1 p.2).mul (continuous_walsh2D q.1 q.2)).const_mul _
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hrew : ∀ z, partialSum2D M N f z = ∑ p ∈ S, walshCoeff2D f p.1 p.2 * walsh2D p.1 p.2 z :=
    fun z ↦ (partialSum2D_def M N f z).trans (Finset.sum_product (Finset.range M) (Finset.range N)
      (fun p ↦ walshCoeff2D f p.1 p.2 * walsh2D p.1 p.2 z)).symm
  have hexp : (fun z ↦ (partialSum2D M N f z) ^ 2) = fun z ↦ ∑ p ∈ S, ∑ q ∈ S, F p q z :=
    funext fun z ↦ by
      rw [hrew z, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by dsimp [F]; ring
  rw [hexp, integral_finsetSum S fun p _ ↦ integrable_finsetSum S fun q _ ↦ hF_int p q,
    ← Finset.sum_product (f := fun p ↦ (walshCoeff2D f p.1 p.2) ^ 2)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [integral_finsetSum S fun q _ ↦ hF_int p q]
  have hinner : ∀ q ∈ S, ∫ z, F p q z ∂haarProd =
      if p = q then (walshCoeff2D f p.1 p.2) ^ 2 else 0 := fun q _ ↦ by
    dsimp [F]; rw [integral_const_mul, integral_walsh2D_mul_walsh2D]
    by_cases hpq : p = q; · subst hpq; simp [sq]
    · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
      simp [hpq, hne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq S p]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot
/-- Two-dimensional `L²` Bessel inequality for `f ∈ L²(haarProd)`. -/
theorem integral_sq_partialSum2D_le {f : G² → ℝ} (hf : MemLp f 2 haarProd) (M N : ℕ) :
    ∫ z, (partialSum2D M N f z) ^ 2 ∂haarProd ≤ ∫ z, (f z) ^ 2 ∂haarProd := by
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range N
  let P := partialSum2D M N f
  let G : ℕ × ℕ → CantorDyadicGroup × CantorDyadicGroup → ℝ :=
    fun p z ↦ walshCoeff2D f p.1 p.2 * (f z * walsh2D p.1 p.2 z)
  have hf1 : Integrable f haarProd := hf.integrable one_le_two
  have hf2 : Integrable (fun z ↦ (f z) ^ 2) haarProd := hf.integrable_sq
  have hG_int : ∀ p, Integrable (G p) haarProd :=
    fun p ↦ (integrable_mul_walsh2D hf1 p.1 p.2).const_mul _
  have hP2 : Integrable (fun z ↦ (P z) ^ 2) haarProd :=
    ((continuous_partialSum2D M N f).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfP_eq : (fun z ↦ f z * P z) = fun z ↦ ∑ p ∈ S, G p z := funext fun z ↦ by
    have hPz : P z = ∑ p ∈ S, walshCoeff2D f p.1 p.2 * walsh2D p.1 p.2 z :=
      (partialSum2D_def M N f z).trans (Finset.sum_product (Finset.range M) (Finset.range N)
        (fun p ↦ walshCoeff2D f p.1 p.2 * walsh2D p.1 p.2 z)).symm
    rw [hPz, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp [G]; ring
  have hfP : Integrable (fun z ↦ f z * P z) haarProd :=
    hfP_eq ▸ integrable_finsetSum S fun p _ ↦ hG_int p
  have hcross : ∫ z, f z * P z ∂haarProd =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, (walshCoeff2D f i j) ^ 2 := by
    rw [hfP_eq, integral_finsetSum S fun p _ ↦ hG_int p,
      ← Finset.sum_product (f := fun p ↦ (walshCoeff2D f p.1 p.2) ^ 2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [G]; rw [integral_const_mul, ← walshCoeff2D_def, sq]
  have hnonneg : 0 ≤ ∫ z, (f z - P z) ^ 2 ∂haarProd := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : (fun z ↦ (f z - P z) ^ 2) = fun z ↦ ((f z) ^ 2 - 2 * (f z * P z)) + (P z) ^ 2 :=
    funext fun z ↦ by ring
  have hsplit : ∫ z, (f z - P z) ^ 2 ∂haarProd =
      (∫ z, (f z) ^ 2 ∂haarProd - 2 * ∫ z, f z * P z ∂haarProd) + ∫ z, (P z) ^ 2 ∂haarProd := by
    rw [hsub]; exact (integral_add (hf2.sub (hfP.const_mul 2)) hP2).trans
      (congrArg (· + ∫ z, (P z) ^ 2 ∂haarProd) ((integral_sub hf2 (hfP.const_mul 2)).trans
        (congrArg (∫ z, (f z) ^ 2 ∂haarProd - ·) (integral_const_mul 2 _))))
  have hP_eq : ∫ z, (P z) ^ 2 ∂haarProd =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, (walshCoeff2D f i j) ^ 2 :=
    integral_sq_partialSum2D_eq M N f
  rw [hsplit, hcross, hP_eq] at hnonneg; rw [integral_sq_partialSum2D_eq M N f]; linarith

/-! ### 3. 2D Dyadic Squares, Filtration, Conditional Expectation, and Regular Martingales -/

/-- The level-`n` two-dimensional dyadic square `I_n(z.1) × I_n(z.2)` containing `z`. -/
def dyadicSquare (n : ℕ) (z : G²) : Set G² := dyadicCoset n z.1 ×ˢ dyadicCoset n z.2
theorem dyadicSquare_def (n : ℕ) (z : G²) :
    dyadicSquare n z = dyadicCoset n z.1 ×ˢ dyadicCoset n z.2 := by rfl
/-- The `(j, k)`-th enumerated level-`n` two-dimensional dyadic square. -/
def dyadicEnumSquare (n : ℕ) (jk : Fin (2 ^ n) × Fin (2 ^ n)) : Set G² :=
  dyadicEnumCoset n jk.1 ×ˢ dyadicEnumCoset n jk.2
theorem dyadicEnumSquare_def (n : ℕ) (jk : Fin (2 ^ n) × Fin (2 ^ n)) :
    dyadicEnumSquare n jk = dyadicEnumCoset n jk.1 ×ˢ dyadicEnumCoset n jk.2 := by rfl
@[simp, grind =] theorem mem_dyadicSquare_iff {n : ℕ} {z w : G²} :
    w ∈ dyadicSquare n z ↔ w.1 ∈ dyadicCoset n z.1 ∧ w.2 ∈ dyadicCoset n z.2 := by rfl
/-- Every point belongs to its own level-`n` dyadic square. -/
theorem self_mem_dyadicSquare (n : ℕ) (z : G²) : z ∈ dyadicSquare n z :=
  ⟨self_mem_dyadicCoset n z.1, self_mem_dyadicCoset n z.2⟩
@[simp] theorem dyadicSquare_zero (z : G²) : dyadicSquare 0 z = Set.univ := by
  ext w; simp [dyadicSquare_def]
/-- At the origin, `dyadicSquare n 0` equals `dyadicSubgroup n ×ˢ dyadicSubgroup n`. -/
theorem dyadicSquare_zero_right (n : ℕ) : dyadicSquare n 0 =
    (dyadicSubgroup n : Set CantorDyadicGroup) ×ˢ (dyadicSubgroup n : Set CantorDyadicGroup) := by
  rw [dyadicSquare_def, Prod.fst_zero, Prod.snd_zero, dyadicCoset_zero_right]
/-- Translation characterization `w + z₀ ∈ dyadicSquare n z₀ ↔ w ∈ dyadicSquare n 0`. -/
theorem add_mem_dyadicSquare_iff {n : ℕ} (w z₀ : G²) :
    w + z₀ ∈ dyadicSquare n z₀ ↔ w ∈ dyadicSquare n 0 := by
  simp [mem_dyadicSquare_iff, mem_dyadicCoset_iff]
/-- For fixed `z`, the family `n ↦ dyadicSquare n z` is antitone. -/
theorem dyadicSquare_antitone (z : G²) : Antitone (fun n ↦ dyadicSquare n z) :=
  fun _ _ hmn _ hw ↦ ⟨dyadicCoset_antitone z.1 hmn hw.1, dyadicCoset_antitone z.2 hmn hw.2⟩
/-- Every level-`n` dyadic square is clopen. -/
theorem isClopen_dyadicSquare (n : ℕ) (z : G²) : IsClopen (dyadicSquare n z) :=
  (isClopen_dyadicCoset n z.1).prod (isClopen_dyadicCoset n z.2)
/-- Every level-`n` dyadic square is Borel measurable. -/
theorem measurableSet_dyadicSquare (n : ℕ) (z : G²) : MeasurableSet (dyadicSquare n z) :=
  (isClopen_dyadicSquare n z).isOpen.measurableSet
/-- Every level-`n` dyadic square has `haarProd` measure `4⁻¹ ^ n`. -/
theorem haarProd_dyadicSquare (n : ℕ) (z : G²) :
    haarProd (dyadicSquare n z) = (4 : ℝ≥0∞)⁻¹ ^ n := by
  rw [dyadicSquare_def, haarProd_prod, haar_dyadicCoset, haar_dyadicCoset, ← mul_pow,
    ← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]; norm_num
/-- Every level-`n` dyadic square has real-valued `haarProd.real` measure `4⁻¹ ^ n`. -/
theorem haarProdReal_dyadicSquare (n : ℕ) (z : G²) :
    haarProd.real (dyadicSquare n z) = (4 : ℝ)⁻¹ ^ n := by
  rw [dyadicSquare_def, haarProdReal_prod, haarReal_dyadicCoset, haarReal_dyadicCoset, ← mul_pow]
  norm_num
/-- Two level-`n` dyadic squares coincide iff `w ∈ dyadicSquare n z`. -/
theorem dyadicSquare_eq_iff {n : ℕ} {z w : G²} :
    dyadicSquare n z = dyadicSquare n w ↔ w ∈ dyadicSquare n z := by
  refine ⟨fun h ↦ h ▸ self_mem_dyadicSquare n w, fun hw ↦ ?_⟩
  rw [dyadicSquare_def, dyadicSquare_def, dyadicCoset_eq_iff.mpr hw.1, dyadicCoset_eq_iff.mpr hw.2]
/-- Any two level-`n` dyadic squares are either disjoint or equal. -/
theorem disjoint_or_eq_dyadicSquare (n : ℕ) (z w : G²) :
    Disjoint (dyadicSquare n z) (dyadicSquare n w) ∨ dyadicSquare n z = dyadicSquare n w := by
  rcases disjoint_or_eq_dyadicCoset n z.1 w.1 with h1 | h1
  · exact .inl (disjoint_left.mpr fun _ huz huw ↦ disjoint_left.mp h1 huz.1 huw.1)
  · rcases disjoint_or_eq_dyadicCoset n z.2 w.2 with h2 | h2
    · exact .inl (disjoint_left.mpr fun _ huz huw ↦ disjoint_left.mp h2 huz.2 huw.2)
    · rw [dyadicSquare_def, dyadicSquare_def, h1, h2]; exact .inr rfl
/-- For `m ≤ n`, `dyadicSquare n w` is either contained in or disjoint from `dyadicSquare m z`. -/
theorem dyadicSquare_subset_or_disjoint {m n : ℕ} (hmn : m ≤ n) (z w : G²) :
    dyadicSquare n w ⊆ dyadicSquare m z ∨ Disjoint (dyadicSquare n w) (dyadicSquare m z) := by
  rcases disjoint_or_eq_dyadicSquare m w z with hdisj | heq
  · exact .inr (hdisj.mono_left (dyadicSquare_antitone w hmn))
  · exact .inl (heq ▸ dyadicSquare_antitone w hmn)
/-- Every `dyadicEnumSquare n jk` equals the dyadic square of its representative pair. -/
theorem dyadicEnumSquare_eq_dyadicSquare (n : ℕ) (jk : Fin (2 ^ n) × Fin (2 ^ n)) :
    dyadicEnumSquare n jk = dyadicSquare n (dyadicEnumRep n jk.1, dyadicEnumRep n jk.2) := by
  rw [dyadicEnumSquare_def, dyadicSquare_def, dyadicEnumCoset_eq_dyadicCoset,
    dyadicEnumCoset_eq_dyadicCoset]
/-- Distinct indices in `Fin (2 ^ n) × Fin (2 ^ n)` yield disjoint dyadic squares. -/
theorem pairwise_disjoint_dyadicEnumSquare (n : ℕ) :
    Pairwise (fun jk₁ jk₂ : Fin (2 ^ n) × Fin (2 ^ n) ↦
      Disjoint (dyadicEnumSquare n jk₁) (dyadicEnumSquare n jk₂)) := by
  intro jk₁ jk₂ hne; rw [disjoint_left]; intro w hw₁ hw₂
  rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
  · exact disjoint_left.mp (pairwise_disjoint_dyadicEnumCoset n h1) hw₁.1 hw₂.1
  · exact disjoint_left.mp (pairwise_disjoint_dyadicEnumCoset n h2) hw₁.2 hw₂.2
/-- The `4 ^ n` enumerated dyadic squares `dyadicEnumSquare n jk` partition `G × G`. -/
theorem iUnion_dyadicEnumSquare (n : ℕ) :
    (⋃ jk : Fin (2 ^ n) × Fin (2 ^ n), dyadicEnumSquare n jk) = Set.univ := by
  ext w; simp only [mem_iUnion, dyadicEnumSquare_def, mem_prod, mem_univ, iff_true]
  have h1 : w.1 ∈ ⋃ j : Fin (2 ^ n), dyadicEnumCoset n j := by rw [iUnion_dyadicEnumCoset]; trivial
  have h2 : w.2 ∈ ⋃ k : Fin (2 ^ n), dyadicEnumCoset n k := by rw [iUnion_dyadicEnumCoset]; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.mp h1; obtain ⟨k, hk⟩ := mem_iUnion.mp h2; exact ⟨(j, k), hj, hk⟩

/-- The diagonal two-dimensional dyadic filtration `(ℱ_{n,n})_{n ∈ ℕ}`. -/
def dyadicFiltration : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace G²) where
  seq n := MeasurableSpace.generateFrom {dyadicSquare n z | z : G²}
  mono' := by
    classical
    intro m n hmn; refine MeasurableSpace.generateFrom_le ?_; rintro s ⟨z, rfl⟩
    let S : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
      Finset.univ.filter fun jk ↦ dyadicEnumSquare n jk ⊆ dyadicSquare m z
    have hdecomp : dyadicSquare m z = ⋃ jk ∈ S, dyadicEnumSquare n jk := by
      ext w; simp only [mem_iUnion, exists_prop]
      refine ⟨fun hw ↦ ?_, fun ⟨jk, hjk, hwk⟩ ↦ (Finset.mem_filter.mp hjk).2 hwk⟩
      have huniv : w ∈ ⋃ jk : Fin (2 ^ n) × Fin (2 ^ n), dyadicEnumSquare n jk := by
        rw [iUnion_dyadicEnumSquare]; trivial
      obtain ⟨jk, hwk⟩ := mem_iUnion.mp huniv
      refine ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ jk, ?_⟩, hwk⟩
      rw [dyadicEnumSquare_eq_dyadicSquare] at hwk ⊢
      rcases dyadicSquare_subset_or_disjoint hmn z _ with hsub | hdisj
      · exact hsub
      · exact absurd hw (disjoint_left.mp hdisj hwk)
    rw [hdecomp]; refine S.measurableSet_biUnion fun jk _ ↦ ?_
    rw [dyadicEnumSquare_eq_dyadicSquare]; exact MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
  le' := by
    intro n; refine MeasurableSpace.generateFrom_le ?_; rintro s ⟨z, rfl⟩
    exact measurableSet_dyadicSquare n z
theorem dyadicFiltration_apply_def (n : ℕ) :
    dyadicFiltration n = MeasurableSpace.generateFrom {dyadicSquare n z | z : G²} := by rfl
/-- At level `0`, `dyadicFiltration 0` is the trivial σ-algebra `⊥`. -/
theorem dyadicFiltration_zero_eq_bot : dyadicFiltration 0 = ⊥ := by
  apply le_antisymm _ bot_le; rw [dyadicFiltration_apply_def]
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨z, rfl⟩; rw [dyadicSquare_zero]; exact @MeasurableSet.univ _ ⊥
/-- For `m ≤ n`, every level-`m` dyadic square is `dyadicFiltration n`-measurable. -/
theorem measurableSet_dyadicSquare_filtration {m n : ℕ} (hmn : m ≤ n)
    (z : CantorDyadicGroup × CantorDyadicGroup) :
    MeasurableSet[dyadicFiltration n] (dyadicSquare m z) :=
  dyadicFiltration.mono hmn _ (MeasurableSpace.measurableSet_generateFrom ⟨z, rfl⟩)
/-- For `m ≤ n`, every enumerated level-`m` dyadic square is `dyadicFiltration n`-measurable. -/
theorem measurableSet_dyadicEnumSquare_filtration {m n : ℕ} (hmn : m ≤ n)
    (jk : Fin (2 ^ m) × Fin (2 ^ m)) : MeasurableSet[dyadicFiltration n] (dyadicEnumSquare m jk) :=
  dyadicEnumSquare_eq_dyadicSquare m jk ▸ measurableSet_dyadicSquare_filtration hmn _

section
variable {m n : ℕ} {g g₁ g₂ : CantorDyadicGroup × CantorDyadicGroup → ℝ}
  {f : ℕ → CantorDyadicGroup × CantorDyadicGroup → ℝ}
/-- `g` is `StronglyMeasurable[dyadicFiltration n]` iff constant on every `dyadicSquare n z`. -/
theorem stronglyMeasurable_dyadicFiltration_iff :
    StronglyMeasurable[dyadicFiltration n] g ↔ ∀ z w, w ∈ dyadicSquare n z → g w = g z := by
  constructor
  · intro hg z w hw
    let mzw : MeasurableSpace (CantorDyadicGroup × CantorDyadicGroup) :=
      { MeasurableSet' := fun A ↦ w ∈ A ↔ z ∈ A
        measurableSet_empty := by simp
        measurableSet_compl := fun _ hA ↦ not_iff_not.mpr hA
        measurableSet_iUnion := fun f hf ↦ by simp [exists_congr hf] }
    have hle : dyadicFiltration n ≤ mzw := by
      rw [dyadicFiltration_apply_def]; refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨u, rfl⟩; change w ∈ dyadicSquare n u ↔ z ∈ dyadicSquare n u
      rw [← dyadicSquare_eq_iff, ← dyadicSquare_eq_iff, dyadicSquare_eq_iff.mpr hw]
    exact (hle _ (hg.measurable (measurableSet_singleton (g z)))).mpr rfl
  · intro hconst
    let rep : Fin (2 ^ n) × Fin (2 ^ n) → CantorDyadicGroup × CantorDyadicGroup :=
      fun jk ↦ (dyadicEnumRep n jk.1, dyadicEnumRep n jk.2)
    have hsum : g = ∑ jk : Fin (2 ^ n) × Fin (2 ^ n),
        (dyadicEnumSquare n jk).indicator (fun _ ↦ g (rep jk)) := by
      funext w; simp only [Finset.sum_apply]
      have huniv : w ∈ ⋃ jk : Fin (2 ^ n) × Fin (2 ^ n), dyadicEnumSquare n jk := by
        rw [iUnion_dyadicEnumSquare]; trivial
      obtain ⟨jk₀, hw₀⟩ := mem_iUnion.mp huniv; rw [Finset.sum_eq_single jk₀]
      · rw [indicator_of_mem hw₀]; rw [dyadicEnumSquare_eq_dyadicSquare] at hw₀
        exact hconst (rep jk₀) w hw₀
      · intro jk _ hne; exact indicator_of_notMem
          (fun hwk ↦ disjoint_left.mp (pairwise_disjoint_dyadicEnumSquare n hne.symm) hw₀ hwk) _
      · intro hnotMem; exact absurd (Finset.mem_univ jk₀) hnotMem
    rw [hsum]; exact Finset.stronglyMeasurable_sum Finset.univ fun jk _ ↦
      stronglyMeasurable_const.indicator (measurableSet_dyadicEnumSquare_filtration le_rfl jk)
/-- Every `dyadicFiltration n`-strongly measurable function is continuous. -/
theorem continuous_of_stronglyMeasurable_dyadicFiltration
    (hg : StronglyMeasurable[dyadicFiltration n] g) : Continuous g := by
  refine IsLocallyConstant.continuous ?_; rw [IsLocallyConstant.iff_eventually_eq]; intro z
  exact Filter.eventually_of_mem
    ((isClopen_dyadicSquare n z).isOpen.mem_nhds (self_mem_dyadicSquare n z))
    fun w hw ↦ stronglyMeasurable_dyadicFiltration_iff.mp hg z w hw
/-- Every `dyadicFiltration n`-strongly measurable function is Borel measurable. -/
theorem measurable_of_stronglyMeasurable_dyadicFiltration
    (hg : StronglyMeasurable[dyadicFiltration n] g) : Measurable g :=
  (continuous_of_stronglyMeasurable_dyadicFiltration hg).measurable
/-- Every `dyadicFiltration n`-strongly measurable function is uniformly bounded. -/
theorem bdd_range_of_stronglyMeasurable_dyadicFiltration
    (hg : StronglyMeasurable[dyadicFiltration n] g) : ∃ B ≥ 0, ∀ z, |g z| ≤ B := by
  let rep : Fin (2 ^ n) × Fin (2 ^ n) → CantorDyadicGroup × CantorDyadicGroup :=
    fun jk ↦ (dyadicEnumRep n jk.1, dyadicEnumRep n jk.2)
  refine ⟨∑ jk : Fin (2 ^ n) × Fin (2 ^ n), |g (rep jk)|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z ↦ ?_⟩
  have huniv : z ∈ ⋃ jk : Fin (2 ^ n) × Fin (2 ^ n), dyadicEnumSquare n jk := by
    rw [iUnion_dyadicEnumSquare]; trivial
  obtain ⟨jk₀, hz₀⟩ := mem_iUnion.mp huniv; rw [dyadicEnumSquare_eq_dyadicSquare] at hz₀
  rw [stronglyMeasurable_dyadicFiltration_iff.mp hg (rep jk₀) z hz₀]
  exact Finset.single_le_sum (f := fun jk ↦ |g (rep jk)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ jk₀)
/-- Every `dyadicFiltration n`-strongly measurable function is integrable on finite `μ`. -/
theorem integrable_of_stronglyMeasurable_dyadicFiltration
    (hg : StronglyMeasurable[dyadicFiltration n] g)
    {μ : Measure (CantorDyadicGroup × CantorDyadicGroup)} [IsFiniteMeasure μ] : Integrable g μ :=
  (continuous_of_stronglyMeasurable_dyadicFiltration hg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
/-- Every `dyadicFiltration n`-strongly measurable function lies in `L^p(μ)` for finite `μ`. -/
theorem memLp_of_stronglyMeasurable_dyadicFiltration
    (hg : StronglyMeasurable[dyadicFiltration n] g) (p : ℝ≥0∞)
    {μ : Measure (CantorDyadicGroup × CantorDyadicGroup)} [IsFiniteMeasure μ] : MemLp g p μ := by
  obtain ⟨B, _, hB⟩ := bdd_range_of_stronglyMeasurable_dyadicFiltration hg
  exact MemLp.of_bound (measurable_of_stronglyMeasurable_dyadicFiltration hg).aestronglyMeasurable B
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hB z)
/-- Almost-everywhere equality upgrades to pointwise equality on `dyadicFiltration n`. -/
theorem eq_of_ae_eq_of_stronglyMeasurable_dyadicFiltration
    (hg₁ : StronglyMeasurable[dyadicFiltration n] g₁)
    (hg₂ : StronglyMeasurable[dyadicFiltration n] g₂) (hae : g₁ =ᵐ[haarProd] g₂) : g₁ = g₂ := by
  funext z; by_contra hne
  have hsub : dyadicSquare n z ⊆ {w | g₁ w ≠ g₂ w} := fun w hw ↦ by
    change g₁ w ≠ g₂ w
    rw [stronglyMeasurable_dyadicFiltration_iff.mp hg₁ z w hw,
      stronglyMeasurable_dyadicFiltration_iff.mp hg₂ z w hw]; exact hne
  have hzero : haarProd (dyadicSquare n z) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (ae_iff.mp hae).le)
  rw [haarProd_dyadicSquare] at hzero
  exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num)) hzero
/-- Pointwise formula for `haarProd[g | dyadicFiltration n]` when `Integrable g haarProd`. -/
theorem condExp_dyadicFiltration_apply (hg : Integrable g haarProd) (n : ℕ)
    (z : CantorDyadicGroup × CantorDyadicGroup) : (haarProd[g | dyadicFiltration n]) z =
      (4 : ℝ) ^ n * ∫ w in dyadicSquare n z, g w ∂haarProd := by
  have hconst := stronglyMeasurable_dyadicFiltration_iff.mp
    (stronglyMeasurable_condExp (m := dyadicFiltration n) (μ := haarProd) (f := g)) z
  have hint := setIntegral_condExp (dyadicFiltration.le n) hg
    (measurableSet_dyadicSquare_filtration le_rfl z)
  rw [setIntegral_congr_fun (measurableSet_dyadicSquare n z) fun w hw ↦ hconst w hw,
    setIntegral_const, smul_eq_mul, haarProdReal_dyadicSquare] at hint
  calc
    (haarProd[g | dyadicFiltration n]) z =
        (4 : ℝ) ^ n * ((4 : ℝ)⁻¹ ^ n * (haarProd[g | dyadicFiltration n]) z) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    _ = (4 : ℝ) ^ n * ∫ w in dyadicSquare n z, g w ∂haarProd := by rw [hint]
/-- Pointwise equality `haarProd[g | dyadicFiltration n] = partialSum2D (2 ^ n) (2 ^ n) g`. -/
theorem condExp_dyadicFiltration_eq_partialSum2D (hg : Integrable g haarProd) (n : ℕ) :
    haarProd[g | dyadicFiltration n] = partialSum2D (2 ^ n) (2 ^ n) g := by
  funext z; rw [condExp_dyadicFiltration_apply hg n z,
    partialSum2D_eq_integral_dirichletKernel hg (2 ^ n) (2 ^ n) z]
  have hind : (fun w : CantorDyadicGroup × CantorDyadicGroup ↦
        g w * (dirichletKernel (2 ^ n) (z.1 + w.1) * dirichletKernel (2 ^ n) (z.2 + w.2))) =
      (dyadicSquare n z).indicator (fun w ↦ (4 : ℝ) ^ n * g w) := by
    funext w
    have hmem₁ : z.1 + w.1 ∈ dyadicSubgroup n ↔ w.1 ∈ dyadicCoset n z.1 := by
      rw [add_comm, ← sub_eq_add]; rfl
    have hmem₂ : z.2 + w.2 ∈ dyadicSubgroup n ↔ w.2 ∈ dyadicCoset n z.2 := by
      rw [add_comm, ← sub_eq_add]; rfl
    simp only [dirichletKernel_two_pow, hmem₁, hmem₂]
    by_cases hw : w ∈ dyadicSquare n z
    · rw [indicator_of_mem hw]; obtain ⟨hw₁, hw₂⟩ := hw
      simp only [hw₁, hw₂, ↓reduceIte, ← mul_pow]; norm_num; ring
    · rw [indicator_of_notMem hw]; rw [mem_dyadicSquare_iff, not_and_or] at hw
      rcases hw with hw₁ | hw₂; · simp [hw₁]
      · simp [hw₂]
  rw [hind, integral_indicator (measurableSet_dyadicSquare n z), integral_const_mul]
/-- Pointwise martingale projection: `haarProd[f n | dyadicFiltration m] = f m` for `m ≤ n`. -/
theorem martingale_condExp_eq (hf : MeasureTheory.Martingale f dyadicFiltration haarProd)
    (hmn : m ≤ n) : haarProd[f n | dyadicFiltration m] = f m :=
  eq_of_ae_eq_of_stronglyMeasurable_dyadicFiltration
    stronglyMeasurable_condExp (hf.stronglyMeasurable m) (hf.condExp_ae_eq hmn)
/-- Set integral evaluation of a `dyadicFiltration`-martingale `f` on `dyadicSquare m z`. -/
theorem martingale_setIntegral_dyadicSquare_eq
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) (hmn : m ≤ n)
    (z : CantorDyadicGroup × CantorDyadicGroup) :
    ∫ w in dyadicSquare m z, f n w ∂haarProd = (4 : ℝ)⁻¹ ^ m * f m z := by
  rw [← hf.setIntegral_eq hmn (measurableSet_dyadicSquare_filtration le_rfl z),
    setIntegral_congr_fun (measurableSet_dyadicSquare m z) fun w hw ↦
      stronglyMeasurable_dyadicFiltration_iff.mp (hf.stronglyMeasurable m) z w hw]
  simp [haarProdReal_dyadicSquare]
end

/-- The regular martingale `(S_{2^n, 2^n} g)_{n ∈ ℕ}` generated by `g`. -/
noncomputable def regularMartingale (g : G² → ℝ) (n : ℕ) : G² → ℝ := partialSum2D (2 ^ n) (2 ^ n) g
theorem regularMartingale_def (g : G² → ℝ) (n : ℕ) :
    regularMartingale g n = partialSum2D (2 ^ n) (2 ^ n) g := by rfl
/-- For `Integrable g haarProd`, `regularMartingale g n = haarProd[g | dyadicFiltration n]`. -/
theorem regularMartingale_eq_condExp {g : G² → ℝ} (hg : Integrable g haarProd) (n : ℕ) :
    regularMartingale g n = haarProd[g | dyadicFiltration n] :=
  (condExp_dyadicFiltration_eq_partialSum2D hg n).symm
/-- For `Integrable g haarProd`, `regularMartingale g` is a `dyadicFiltration`-martingale. -/
theorem martingale_regularMartingale {g : G² → ℝ} (hg : Integrable g haarProd) :
    MeasureTheory.Martingale (regularMartingale g) dyadicFiltration haarProd := by
  rw [show regularMartingale g = fun n ↦ haarProd[g | dyadicFiltration n] from
    funext (regularMartingale_eq_condExp hg)]
  exact MeasureTheory.martingale_condExp g dyadicFiltration haarProd

/-! ### 4. Martingale Hardy Space, Martingale Walsh–Fourier Series, Weak-`L_p`, and `p`-Atoms -/

/-- Extended-nonnegative maximal function `f*(z) = ⨆ n, ‖f n z‖ₑ` of a sequence `f`. -/
noncomputable def eMartingaleMaximal (f : ℕ → G² → ℝ) (z : G²) : ℝ≥0∞ := ⨆ n : ℕ, ‖f n z‖ₑ
theorem eMartingaleMaximal_def (f : ℕ → G² → ℝ) (z : G²) :
    eMartingaleMaximal f z = ⨆ n : ℕ, ‖f n z‖ₑ := by rfl
/-- `eMartingaleMaximal f` is Borel measurable whenever every `f n` is Borel measurable. -/
@[fun_prop] theorem measurable_eMartingaleMaximal {f : ℕ → G² → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (eMartingaleMaximal f) := by
  rw [funext (eMartingaleMaximal_def f)]; exact Measurable.iSup fun n ↦ (hf n).eNorm
/-- `eMartingaleMaximal f` is Borel measurable when `f` is `dyadicFiltration`-strongly adapted. -/
theorem measurable_eMartingaleMaximal_of_stronglyAdapted {f : ℕ → G² → ℝ}
    (hf : MeasureTheory.StronglyAdapted dyadicFiltration f) : Measurable (eMartingaleMaximal f) :=
  measurable_eMartingaleMaximal fun n ↦ measurable_of_stronglyMeasurable_dyadicFiltration (hf n)
/-- Extended-nonnegative dyadic maximal function of `g` over diagonal dyadic squares. -/
noncomputable def eDyadicMaximal (g : G² → ℝ) (z : G²) : ℝ≥0∞ :=
  ⨆ n : ℕ, (haarProd (dyadicSquare n z))⁻¹ * ‖∫ w in dyadicSquare n z, g w ∂haarProd‖ₑ
theorem eDyadicMaximal_def (g : G² → ℝ) (z : G²) : eDyadicMaximal g z =
    ⨆ n : ℕ, (haarProd (dyadicSquare n z))⁻¹ * ‖∫ w in dyadicSquare n z, g w ∂haarProd‖ₑ := by rfl
/-- For `Integrable g haarProd`, `eMartingaleMaximal (regularMartingale g) = eDyadicMaximal g`. -/
theorem eMartingaleMaximal_regularMartingale_eq {g : G² → ℝ} (hg : Integrable g haarProd) :
    eMartingaleMaximal (regularMartingale g) = eDyadicMaximal g := by
  funext z; rw [eMartingaleMaximal_def, eDyadicMaximal_def]; refine iSup_congr fun n ↦ ?_
  rw [regularMartingale_eq_condExp hg n, condExp_dyadicFiltration_apply hg n z, eNorm_mul,
    haarProd_dyadicSquare, ENNReal.inv_pow]
  have hpow : ‖((4 : ℝ) ^ n)‖ₑ = ((4 : ℝ≥0∞)⁻¹)⁻¹ ^ n := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]; norm_num
  rw [hpow]

/-- Extended-nonnegative martingale Hardy `H_p` quasinorm `‖f*‖_{L^p(haarProd)}`. -/
noncomputable def eHardyMartingaleNorm (p : ℝ) (f : ℕ → G² → ℝ) : ℝ≥0∞ :=
  eLpNorm (eMartingaleMaximal f) (ENNReal.ofReal p) haarProd
theorem eHardyMartingaleNorm_def (p : ℝ) (f : ℕ → G² → ℝ) :
    eHardyMartingaleNorm p f = eLpNorm (eMartingaleMaximal f) (ENNReal.ofReal p) haarProd := by rfl
/-- Real-valued martingale Hardy `H_p` quasinorm `(eHardyMartingaleNorm p f).toReal`. -/
noncomputable def hardyMartingaleNorm (p : ℝ) (f : ℕ → G² → ℝ) : ℝ :=
  (eHardyMartingaleNorm p f).toReal
theorem hardyMartingaleNorm_def (p : ℝ) (f : ℕ → G² → ℝ) :
    hardyMartingaleNorm p f = (eHardyMartingaleNorm p f).toReal := by rfl
/-- Integral formula `(eHardyMartingaleNorm p f) ^ p = ∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd`
for `0 < p` and measurable `f n`. -/
theorem eHardyMartingaleNorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) {f : ℕ → G² → ℝ}
    (hf : ∀ n, Measurable (f n)) :
    eHardyMartingaleNorm p f ^ p = ∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd := by
  rw [eHardyMartingaleNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (measurable_eMartingaleMaximal hf).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl
/-- Membership in the diagonal two-dimensional martingale Hardy space `H_p(G × G)`. -/
def MemHardyMartingale (p : ℝ) (f : ℕ → G² → ℝ) : Prop :=
  0 < p ∧ MeasureTheory.Martingale f dyadicFiltration haarProd ∧ eHardyMartingaleNorm p f < ∞
theorem memHardyMartingale_def (p : ℝ) (f : ℕ → G² → ℝ) : MemHardyMartingale p f =
    (0 < p ∧ MeasureTheory.Martingale f dyadicFiltration haarProd ∧
      eHardyMartingaleNorm p f < ∞) := by rfl
@[simp, grind =] theorem memHardyMartingale_iff {p : ℝ} {f : ℕ → G² → ℝ} :
    MemHardyMartingale p f ↔ 0 < p ∧ MeasureTheory.Martingale f dyadicFiltration haarProd ∧
      eHardyMartingaleNorm p f < ∞ := by rfl
/-- Every constant martingale belongs to `MemHardyMartingale p` for `0 < p`. -/
theorem memHardyMartingale_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    MemHardyMartingale p (fun _ _ ↦ c) := by
  refine ⟨hp, MeasureTheory.martingale_const dyadicFiltration haarProd c, ?_⟩
  have hmax : eMartingaleMaximal (fun _ _ ↦ c) = fun _ ↦ ‖c‖ₑ :=
    funext fun _ ↦ by simp [eMartingaleMaximal_def]
  rw [eHardyMartingaleNorm_def, hmax, eLpNorm_const]
  · exact ENNReal.mul_lt_top eNorm_lt_top (by simp)
  · exact (ENNReal.ofReal_pos.mpr hp).ne'
  · exact IsProbabilityMeasure.ne_zero haarProd

/-- The `(i, j)`-th Walsh–Fourier coefficient of a martingale `f`. -/
noncomputable def martingaleWalshCoeff (f : ℕ → G² → ℝ) (i j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun k ↦ walshCoeff2D (f k) i j)
theorem martingaleWalshCoeff_def (f : ℕ → G² → ℝ) (i j : ℕ) : martingaleWalshCoeff f i j =
    Filter.limUnder Filter.atTop (fun k ↦ walshCoeff2D (f k) i j) := by rfl
/-- The rectangular partial sum `S_{M, N} f` of the Walsh–Fourier series of a martingale `f`. -/
noncomputable def martingalePartialSum2D (M N : ℕ) (f : ℕ → G² → ℝ) (z : G²) : ℝ :=
  ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, martingaleWalshCoeff f i j * walsh2D i j z
theorem martingalePartialSum2D_def (M N : ℕ) (f : ℕ → G² → ℝ) (z : G²) :
    martingalePartialSum2D M N f z =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, martingaleWalshCoeff f i j * walsh2D i j z :=
  by rfl
@[simp, grind =] theorem martingalePartialSum2D_zero_left (N : ℕ) (f : ℕ → G² → ℝ) (z : G²) :
    martingalePartialSum2D 0 N f z = 0 := by simp [martingalePartialSum2D_def]
@[simp, grind =] theorem martingalePartialSum2D_zero_right (M : ℕ) (f : ℕ → G² → ℝ) (z : G²) :
    martingalePartialSum2D M 0 f z = 0 := by simp [martingalePartialSum2D_def]

section
variable {f : ℕ → G² → ℝ} {g : G² → ℝ}
/-- Stabilization of Walsh–Fourier coefficients along a `dyadicFiltration`-martingale. -/
theorem walshCoeff2D_martingale_eq_of_le
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) {m k i j : ℕ} (hmk : m ≤ k)
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) : walshCoeff2D (f k) i j = walshCoeff2D (f m) i j := by
  have hpart : ∀ h : G² → ℝ, Integrable h haarProd →
      walshCoeff2D h i j = ∑ jk : Fin (2 ^ m) × Fin (2 ^ m),
        walsh2D i j (dyadicEnumRep m jk.1, dyadicEnumRep m jk.2) *
          ∫ z in dyadicEnumSquare m jk, h z ∂haarProd := by
    intro h hh
    have hunion : (⋃ jk ∈ (Finset.univ : Finset (Fin (2 ^ m) × Fin (2 ^ m))),
        dyadicEnumSquare m jk) = Set.univ := by simpa using iUnion_dyadicEnumSquare m
    rw [walshCoeff2D_def, ← setIntegral_univ, ← hunion,
      integral_biUnion_finset Finset.univ
        (fun jk _ ↦ dyadicEnumSquare_eq_dyadicSquare m jk ▸ measurableSet_dyadicSquare m _)
        (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicEnumSquare m hne)
        (fun _ _ ↦ (integrable_mul_walsh2D hh i j).integrableOn)]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    let rep := (dyadicEnumRep m jk.1, dyadicEnumRep m jk.2)
    have hconst : ∫ z in dyadicEnumSquare m jk, h z * walsh2D i j z ∂haarProd =
        ∫ z in dyadicEnumSquare m jk, walsh2D i j rep * h z ∂haarProd := by
      rw [dyadicEnumSquare_eq_dyadicSquare]
      refine setIntegral_congr_fun (measurableSet_dyadicSquare m rep) fun z hz ↦ ?_
      rw [walsh2D_def, walsh2D_def, isCosetConst_walsh hi hz.1, isCosetConst_walsh hj hz.2,
        mul_comm]
    rw [hconst, integral_const_mul]
  rw [hpart (f k) (hf.integrable k), hpart (f m) (hf.integrable m)]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [hf.setIntegral_eq hmk (measurableSet_dyadicEnumSquare_filtration le_rfl jk)]
/-- For `i < 2 ^ m` and `j < 2 ^ m`, `martingaleWalshCoeff f i j = walshCoeff2D (f m) i j`. -/
theorem martingaleWalshCoeff_eq_of_lt_two_pow
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) {m i j : ℕ}
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) : martingaleWalshCoeff f i j = walshCoeff2D (f m) i j := by
  have htend : Tendsto (fun k ↦ walshCoeff2D (f k) i j) atTop (𝓝 (walshCoeff2D (f m) i j)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun k hmk ↦
      (walshCoeff2D_martingale_eq_of_le hf hmk hi hj).symm)
  rw [martingaleWalshCoeff_def, htend.limUnder_eq]
/-- Convergence of `k ↦ walshCoeff2D (f k) i j` to `martingaleWalshCoeff f i j`. -/
theorem tendsto_walshCoeff2D_martingaleWalshCoeff
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) (i j : ℕ) :
    Tendsto (fun k ↦ walshCoeff2D (f k) i j) atTop (𝓝 (martingaleWalshCoeff f i j)) := by
  let m := max (Nat.log 2 i + 1) (Nat.log 2 j + 1)
  have hi : i < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) i).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hj : j < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) j).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [martingaleWalshCoeff_eq_of_lt_two_pow hf hi hj]
  exact tendsto_const_nhds.congr'
    ((eventually_ge_atTop m).mono fun k hmk ↦ (walshCoeff2D_martingale_eq_of_le hf hmk hi hj).symm)
/-- For `M ≤ 2 ^ m` and `N ≤ 2 ^ m`, `martingalePartialSum2D M N f = partialSum2D M N (f m)`. -/
theorem martingalePartialSum2D_eq_partialSum2D
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) {m M N : ℕ}
    (hM : M ≤ 2 ^ m) (hN : N ≤ 2 ^ m) (z : G²) :
    martingalePartialSum2D M N f z = partialSum2D M N (f m) z := by
  rw [martingalePartialSum2D_def, partialSum2D_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [martingaleWalshCoeff_eq_of_lt_two_pow hf
    ((Finset.mem_range.mp hi).trans_le hM) ((Finset.mem_range.mp hj).trans_le hN)]
/-- Dyadic partial sums of a `dyadicFiltration`-martingale recover `f n`. -/
theorem martingalePartialSum2D_two_pow
    (hf : MeasureTheory.Martingale f dyadicFiltration haarProd) (n : ℕ) :
    martingalePartialSum2D (2 ^ n) (2 ^ n) f = f n := by
  rw [show martingalePartialSum2D (2 ^ n) (2 ^ n) f = partialSum2D (2 ^ n) (2 ^ n) (f n) from
    funext (martingalePartialSum2D_eq_partialSum2D hf le_rfl le_rfl),
    ← condExp_dyadicFiltration_eq_partialSum2D (hf.integrable n) n, martingale_condExp_eq hf le_rfl]
/-- Martingale Walsh–Fourier coefficients of `regularMartingale g` agree with `walshCoeff2D g`. -/
theorem martingaleWalshCoeff_regularMartingale (hg : Integrable g haarProd) (i j : ℕ) :
    martingaleWalshCoeff (regularMartingale g) i j = walshCoeff2D g i j := by
  let m := max (Nat.log 2 i + 1) (Nat.log 2 j + 1)
  have hi : i < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) i).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hj : j < 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) j).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [martingaleWalshCoeff_eq_of_lt_two_pow (martingale_regularMartingale hg) hi hj,
    regularMartingale_def, walshCoeff2D_partialSum2D, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hj⟩ h]
/-- Rectangular martingale partial sums of `regularMartingale g` agree with `partialSum2D M N g`. -/
theorem martingalePartialSum2D_regularMartingale (hg : Integrable g haarProd) (M N : ℕ) (z : G²) :
    martingalePartialSum2D M N (regularMartingale g) z = partialSum2D M N g z := by
  simp_rw [martingalePartialSum2D_def, partialSum2D_def, martingaleWalshCoeff_regularMartingale hg]
end

/-- Extended-nonnegative weak-`L_p` quasinorm via `MeasureTheory.eLorentzNorm` at `q = ∞`. -/
noncomputable def eWeakLpNorm (p : ℝ) (g : G² → ℝ) : ℝ≥0∞ :=
  MeasureTheory.eLorentzNorm g (ENNReal.ofReal p) ∞ haarProd
theorem eWeakLpNorm_def (p : ℝ) (g : G² → ℝ) :
    eWeakLpNorm p g = MeasureTheory.eLorentzNorm g (ENNReal.ofReal p) ∞ haarProd := by rfl
/-- Real-valued weak-`L_p` quasinorm `(eWeakLpNorm p g).toReal`. -/
noncomputable def weakLpNorm (p : ℝ) (g : G² → ℝ) : ℝ := (eWeakLpNorm p g).toReal
theorem weakLpNorm_def (p : ℝ) (g : G² → ℝ) : weakLpNorm p g = (eWeakLpNorm p g).toReal := by rfl
/-- Distribution-function formula for `eWeakLpNorm p g` when `0 < p`. -/
theorem eWeakLpNorm_eq_iSup_meas_gt {p : ℝ} (hp : 0 < p) (g : G² → ℝ) : eWeakLpNorm p g =
    ⨆ lam ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal lam * haarProd {z | lam < |g z|} ^ (1 / p) := by
  rw [eWeakLpNorm_def, MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt g
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top haarProd,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ← one_div]
  refine iSup_congr fun lam ↦ iSup_congr fun (hlam : 0 < lam) ↦ ?_
  have hset : {z | ENNReal.ofReal lam < ‖g z‖ₑ} = {z | lam < |g z|} := by
    ext z; simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
  rw [hset]
/-- Every uniformly bounded function has finite `eWeakLpNorm p` for `0 < p`. -/
theorem eWeakLpNorm_lt_top_of_bdd {p : ℝ} (hp : 0 < p) {g : G² → ℝ}
    (hbdd : ∃ B : ℝ, ∀ z, |g z| ≤ B) : eWeakLpNorm p g < ∞ := by
  obtain ⟨B, hB⟩ := hbdd; let C : ℝ := max B 0
  have hBC : ∀ z, |g z| ≤ C := fun z ↦ (hB z).trans (le_max_left B 0)
  have hle : eWeakLpNorm p g ≤ ENNReal.ofReal C := by
    rw [eWeakLpNorm_eq_iSup_meas_gt hp g]; refine iSup₂_le fun lam (_ : 0 < lam) ↦ ?_
    rcases le_or_gt lam C with hlamC | hClam
    · have hmeas : haarProd {z | lam < |g z|} ≤ 1 :=
        (measure_mono (subset_univ _)).trans_eq measure_univ
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hlamC)
        (ENNReal.rpow_le_rpow hmeas (one_div_pos.mpr hp).le)).trans_eq (by simp)
    · have hempty : {z | lam < |g z|} = ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hBC z).trans hClam.le
      rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), mul_zero]
      exact zero_le
  exact hle.trans_lt ENNReal.ofReal_lt_top
/-- Level-set lower bound `lam * (haarProd.real S) ^ (1 / p) ≤ weakLpNorm p g` whenever
`S ⊆ {z | lam < |g z|}` and `g` is uniformly bounded. -/
theorem le_weakLpNorm_of_subset {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) {g : G² → ℝ}
    (hbdd : ∃ B : ℝ, ∀ z, |g z| ≤ B) {S : Set G²} (hS : S ⊆ {z | lam < |g z|}) :
    lam * (haarProd.real S) ^ (1 / p) ≤ weakLpNorm p g := by
  rw [weakLpNorm_def]
  refine (ENNReal.ofReal_le_iff_le_toReal (eWeakLpNorm_lt_top_of_bdd hp hbdd).ne).mp ?_
  rw [ENNReal.ofReal_mul hlam.le,
    ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (one_div_pos.mpr hp).le,
    ofReal_measureReal (measure_ne_top haarProd S), eWeakLpNorm_eq_iSup_meas_gt hp g]
  refine le_iSup₂_of_le lam hlam ?_; gcongr

/-- A mean-zero dyadic `p`-atom on `CantorDyadicGroup × CantorDyadicGroup`. -/
def IsMeanZeroAtom (p : ℝ) (a : G² → ℝ) : Prop :=
  Measurable a ∧ (∃ B : ℝ, ∀ z, |a z| ≤ B) ∧ ∃ (N : ℕ) (z₀ : G²),
    (∀ z ∉ dyadicSquare N z₀, a z = 0) ∧ (∫ z in dyadicSquare N z₀, a z ∂haarProd = 0) ∧
    eLpNorm a ∞ haarProd ≤ (haarProd (dyadicSquare N z₀)) ^ (-(1 / p))
theorem isMeanZeroAtom_def (p : ℝ) (a : G² → ℝ) : IsMeanZeroAtom p a =
    (Measurable a ∧ (∃ B : ℝ, ∀ z, |a z| ≤ B) ∧ ∃ (N : ℕ) (z₀ : G²),
      (∀ z ∉ dyadicSquare N z₀, a z = 0) ∧ (∫ z in dyadicSquare N z₀, a z ∂haarProd = 0) ∧
      eLpNorm a ∞ haarProd ≤ (haarProd (dyadicSquare N z₀)) ^ (-(1 / p))) := by rfl
@[simp, grind =] theorem isMeanZeroAtom_iff {p : ℝ} {a : G² → ℝ} : IsMeanZeroAtom p a ↔
    Measurable a ∧ (∃ B : ℝ, ∀ z, |a z| ≤ B) ∧ ∃ (N : ℕ) (z₀ : G²),
      (∀ z ∉ dyadicSquare N z₀, a z = 0) ∧ (∫ z in dyadicSquare N z₀, a z ∂haarProd = 0) ∧
      eLpNorm a ∞ haarProd ≤ (haarProd (dyadicSquare N z₀)) ^ (-(1 / p)) := by rfl
/-- A dyadic `p`-atom on `G × G`: either constant `1` or `IsMeanZeroAtom p a`. -/
def IsAtom (p : ℝ) (a : G² → ℝ) : Prop := (∀ z, a z = 1) ∨ IsMeanZeroAtom p a
theorem isAtom_def (p : ℝ) (a : G² → ℝ) :
    IsAtom p a = ((∀ z, a z = 1) ∨ IsMeanZeroAtom p a) := by rfl
@[simp, grind =] theorem isAtom_iff {p : ℝ} {a : G² → ℝ} :
    IsAtom p a ↔ (∀ z, a z = 1) ∨ IsMeanZeroAtom p a := by rfl

private theorem haarProd_dyadicSquare_rpow_neg_inv (p : ℝ) (N : ℕ) (z₀ : G²) :
    (haarProd (dyadicSquare N z₀)) ^ (-(1 / p)) = ENNReal.ofReal ((4 : ℝ) ^ ((N : ℝ) / p)) := by
  have hinv4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((4 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
  have hreal : ((4 : ℝ)⁻¹ ^ N) ^ (-(1 / p)) = (4 : ℝ) ^ ((N : ℝ) / p) := by
    have hbase : (4 : ℝ)⁻¹ ^ N = (4 : ℝ) ^ (-(N : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast (4 : ℝ) N, Real.rpow_neg (by positivity)]
    rw [hbase, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [haarProd_dyadicSquare, hinv4, ← ENNReal.ofReal_pow (by positivity)]
  exact (ENNReal.ofReal_rpow_of_pos (x := (4 : ℝ)⁻¹ ^ N) (by positivity)).trans
    (congrArg ENNReal.ofReal hreal)

section
variable {p : ℝ} {a : G² → ℝ}
/-- Constructs `IsMeanZeroAtom p a` from a pointwise bound `∀ z, |a z| ≤ 4 ^ (N / p)`. -/
theorem IsMeanZeroAtom.of_forall_abs_le (hm : Measurable a) (N : ℕ) (z₀ : G²)
    (hsupp : ∀ z ∉ dyadicSquare N z₀, a z = 0)
    (hmean : ∫ z in dyadicSquare N z₀, a z ∂haarProd = 0)
    (hbound : ∀ z, |a z| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) : IsMeanZeroAtom p a := by
  refine ⟨hm, ⟨(4 : ℝ) ^ ((N : ℝ) / p), hbound⟩, N, z₀, hsupp, hmean, ?_⟩
  rw [haarProd_dyadicSquare_rpow_neg_inv, eLpNorm_exponent_top hm.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbound z)
/-- Every mean-zero `p`-atom belongs to `L^q(haarProd)` for all `q : ℝ≥0∞`. -/
theorem IsMeanZeroAtom.memLp (ha : IsMeanZeroAtom p a) (q : ℝ≥0∞) : MemLp a q haarProd := by
  obtain ⟨hm, ⟨B, hB⟩, _⟩ := ha
  exact MemLp.of_bound hm.aestronglyMeasurable B
    (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hB z)
/-- Every mean-zero `p`-atom is integrable with respect to `haarProd`. -/
theorem IsMeanZeroAtom.integrable (ha : IsMeanZeroAtom p a) : Integrable a haarProd :=
  memLp_one_iff_integrable.mp (ha.memLp 1)
/-- Every mean-zero `p`-atom has vanishing total integral over `G × G`. -/
theorem IsMeanZeroAtom.integral_eq_zero (ha : IsMeanZeroAtom p a) : ∫ z, a z ∂haarProd = 0 := by
  obtain ⟨_, _, N, z₀, hsupp, hmean, _⟩ := ha
  have hind : a = (dyadicSquare N z₀).indicator a := funext fun z ↦ by
    by_cases hz : z ∈ dyadicSquare N z₀
    · exact (indicator_of_mem hz a).symm
    · rw [indicator_of_notMem hz, hsupp z hz]
  rw [hind, integral_indicator (measurableSet_dyadicSquare N z₀), hmean]
/-- Almost-everywhere bound `|a z| ≤ 4 ^ (N / p)` from the `L^∞` atom bound. -/
theorem IsMeanZeroAtom.ae_abs_le (ha : IsMeanZeroAtom p a) {N : ℕ} {z₀ : G²}
    (h : eLpNorm a ∞ haarProd ≤ (haarProd (dyadicSquare N z₀)) ^ (-(1 / p))) :
    ∀ᵐ z ∂haarProd, |a z| ≤ (4 : ℝ) ^ ((N : ℝ) / p) := by
  rw [eLpNorm_exponent_top ha.1.aestronglyMeasurable, haarProd_dyadicSquare_rpow_neg_inv] at h
  refine (ae_le_eLpNormEssSup (f := a) (μ := haarProd)).mono fun z hz ↦ ?_
  have hle : ‖a z‖ₑ ≤ ENNReal.ofReal ((4 : ℝ) ^ ((N : ℝ) / p)) := hz.trans h
  rw [Real.eNorm_eq_ofReal_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by positivity) _)).mp hle
/-- Unpacks a mean-zero `p`-atom with its almost-everywhere `4 ^ (N / p)` bound. -/
theorem IsMeanZeroAtom.exists_ae_abs_le (ha : IsMeanZeroAtom p a) :
    ∃ (N : ℕ) (z₀ : G²), (∀ z ∉ dyadicSquare N z₀, a z = 0) ∧
      (∫ z in dyadicSquare N z₀, a z ∂haarProd = 0) ∧
      (∀ᵐ z ∂haarProd, |a z| ≤ (4 : ℝ) ^ ((N : ℝ) / p)) := by
  obtain ⟨_, _, N, z₀, hsupp, hmean, hnorm⟩ := isMeanZeroAtom_iff.mp ha
  exact ⟨N, z₀, hsupp, hmean, IsMeanZeroAtom.ae_abs_le ha hnorm⟩
/-- Every `p`-atom belongs to `L^q(haarProd)` for all `q : ℝ≥0∞`. -/
theorem IsAtom.memLp (ha : IsAtom p a) (q : ℝ≥0∞) : MemLp a q haarProd := by
  rcases ha with h1 | h0
  · rw [funext h1]; exact memLp_const 1
  · exact h0.memLp q
/-- Every `p`-atom is integrable with respect to `haarProd`. -/
theorem IsAtom.integrable (ha : IsAtom p a) : Integrable a haarProd :=
  memLp_one_iff_integrable.mp (ha.memLp 1)
end

/-- The zero function is a mean-zero `p`-atom for every `p : ℝ`. -/
theorem IsMeanZeroAtom.zero (p : ℝ) : IsMeanZeroAtom p 0 :=
  IsMeanZeroAtom.of_forall_abs_le measurable_zero 0 0 (fun _ _ ↦ rfl) (by simp) (fun _ ↦ by simp)
/-- The constant-`1` function is a `p`-atom for every `p : ℝ`. -/
theorem IsAtom.const_one (p : ℝ) : IsAtom p (fun _ ↦ 1) := .inl fun _ ↦ rfl
/-- The zero function is a `p`-atom for every `p : ℝ`. -/
theorem IsAtom.zero (p : ℝ) : IsAtom p 0 := .inr (IsMeanZeroAtom.zero p)

end Papers.arxiv_1410_7205
