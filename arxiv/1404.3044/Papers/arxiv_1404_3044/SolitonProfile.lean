module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maohua Li, Jingsong He, "The wronskian solution of the constrained discrete KP hierarchy",
arXiv:1404.3044 (v1), https://arxiv.org/abs/1404.3044 (DOI: 10.1016/j.cnsns.2015.10.021).
Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1404_3044.SolitonExample

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Explicit Soliton Profiles, Discrepancy Witnesses, and $n$-Effect (eqs. (4.15)–(4.21))

This module completes the formalization of Section 4 (equations (4.15)–(4.21))
of Li–He (`arXiv:1404.3044v1`), continuing `Papers/arxiv-1404.3044/SolitonExample.lean` for the
symmetric spectral specialization $(z_1, z_2, z_3) = (z, 0, -z)$ and $(c_1, c_2, c_3) = (c, 0, -c)$
with $-1 < z < 1$, $z \neq 0$:

1. **Global nonvanishing and explicit $\tau$-function**: `solitonTau_neg`, `solitonTau_pos`,
   `solitonTau_ne_zero`, and `solitonTau_eq`.
2. **Repaired equation (4.15) for $q_1$ & counterexample**: proves the repaired identity
   `solitonQ1_eq` (carrying the missing factor $e^{2 z^2 y}$ on $(1+z)^n (1-z)^n$ in the
   denominator) and disproves the printed equation (4.15) at $(z, c, k, n, x, y, t_3) =
   (1/2, 0, 1, 0, 0, 1, 0)$ in `solitonQ1_printed_ne`.
3. **Adjoint eigenfunction $r_1$ (eqs. (4.16)–(4.17))**: verifies `solitonR1_eq_odd`
   (eq. (4.16)) and `solitonR1_eq_even` (eq. (4.17)).
4. **Dynamical soliton potential $u_1$ (eqs. (4.18)–(4.21)), KP limit, and differentiability**:
   proves `solitonU1_den_pos`, `solitonU1_eq` (eq. (4.18)), `solitonU1_zero_t3_c_odd`
   (Y-type soliton, eq. (4.20)), `solitonU1_zero_t3_c_even` (bright-dark soliton,
   eq. (4.21)), `solitonU1_at_n_zero` (classical $n = 0$ KP limit), `deltaU1` / `deltaU1_zero`
   ($n$-effect difference), `solitonU1_half_pos_of_odd` (global positivity at $z = 1/2$, odd $k$),
   and `solitonU1_hasDerivAt_update` (global coordinatewise `HasDerivAt`).

## Main declarations

* `Papers.«arxiv-1404.3044».solitonZ`, `Papers.«arxiv-1404.3044».solitonC`,
  `Papers.«arxiv-1404.3044».solitonEta`: symmetric soliton parameters and phase
  $\eta = c + z x + z^3 t_3$.
* `Papers.«arxiv-1404.3044».solitonTau_neg`, `Papers.«arxiv-1404.3044».solitonTau_pos`,
  `Papers.«arxiv-1404.3044».solitonTau_ne_zero`, `Papers.«arxiv-1404.3044».solitonTau_eq`: global
  nonvanishing and formula for $\tau_{\mathrm{cdKP}}^\Delta$.
* `Papers.«arxiv-1404.3044».solitonQ1_eq`, `Papers.«arxiv-1404.3044».solitonQ1_printed_ne`:
  repaired eq. (4.15) and concrete counterexample to the printed denominator.
* `Papers.«arxiv-1404.3044».solitonR1_eq_odd`, `Papers.«arxiv-1404.3044».solitonR1_eq_even`:
  eqs. (4.16)–(4.17).
* `Papers.«arxiv-1404.3044».solitonU1_eq`, `Papers.«arxiv-1404.3044».solitonU1_zero_t3_c_odd`,
  `Papers.«arxiv-1404.3044».solitonU1_zero_t3_c_even`,
  `Papers.«arxiv-1404.3044».solitonU1_at_n_zero`, `Papers.«arxiv-1404.3044».deltaU1`,
  `Papers.«arxiv-1404.3044».solitonU1_half_pos_of_odd`,
  `Papers.«arxiv-1404.3044».solitonU1_hasDerivAt_update`.

## Source correspondence

* Section 4 (eqs. (4.15)–(4.21), lines 446–508) of
  `wronskian_solution_cdkpv25.tex` (`arXiv:1404.3044v1`).

## Formalization notes

1. **Equation (4.15) (line 448)**: the printed denominator
   $(1+z)^n(1-z)^n + \frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} e^{z^2 y}$ omits the factor
   $e^{2 z^2 y}$ on the first term $(1+z)^n(1-z)^n$; disproved in
   `Papers.«arxiv-1404.3044».solitonQ1_printed_ne` and repaired in
   `Papers.«arxiv-1404.3044».solitonQ1_eq`.
2. **Line 488**: the prose refers to "five conditions" while listing the six pairs
   $(n, k) \in \{0, 1, 2\} \times \{1, 2\}$.
-/

@[expose] public section

namespace Papers.arxiv_1404_3044

section SymmetricSolitonProfile

/-- Symmetric spectral parameters $(z_1, z_2, z_3) = (z, 0, -z)$. -/
def solitonZ (z : ℝ) : Fin 3 → ℝ := ![z, 0, -z]

/-- Symmetric phase parameters $(c_1, c_2, c_3) = (c, 0, -c)$. -/
def solitonC (c : ℝ) : Fin 3 → ℝ := ![c, 0, -c]

/-- Soliton phase $\eta \triangleq c + z x + z^3 t_3$. -/
def solitonEta (z c x t₃ : ℝ) : ℝ := c + z * x + z ^ 3 * t₃

@[simp] theorem solitonZ_zero (z : ℝ) : solitonZ z 0 = z := rfl
@[simp] theorem solitonZ_one (z : ℝ) : solitonZ z 1 = 0 := rfl
@[simp] theorem solitonZ_two (z : ℝ) : solitonZ z 2 = -z := rfl

@[simp] theorem solitonC_zero (c : ℝ) : solitonC c 0 = c := rfl
@[simp] theorem solitonC_one (c : ℝ) : solitonC c 1 = 0 := rfl
@[simp] theorem solitonC_two (c : ℝ) : solitonC c 2 = -c := rfl

private lemma solitonZ_hz {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (i : Fin 3) :
    1 + solitonZ z i ≠ 0 := by
  fin_cases i <;> simp <;> linarith

private lemma solitonZ_vandermonde {z : ℝ} :
    (Matrix.vandermonde (solitonZ z)).det = -2 * z ^ 3 := by
  rw [det_vandermonde_fin_three]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two]
  ring

private lemma solitonZ_hk1 {z : ℝ} (hz : z ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    solitonZ z 2 ^ k - solitonZ z 1 ^ k ≠ 0 := by
  simp only [solitonZ_two, solitonZ_one, zero_pow hk, sub_zero]
  exact pow_ne_zero k (neg_ne_zero.mpr hz)

private lemma solitonZ_hk2 {z : ℝ} (hz : z ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    solitonZ z 0 ^ k - solitonZ z 1 ^ k ≠ 0 := by
  simp only [solitonZ_zero, solitonZ_one, zero_pow hk, sub_zero]
  exact pow_ne_zero k hz

private lemma soliton_exp0 (z c : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    expFun (solitonZ z 0) (solitonC c 0) n ![x, y, t₃] =
      (1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) := by
  rw [expFun_def, solitonZ_zero, solitonC_zero, solitonEta]
  have h0 : (![x, y, t₃] : Fin 3 → ℝ) 0 = x := rfl
  have h1 : (![x, y, t₃] : Fin 3 → ℝ) 1 = y := rfl
  have h2 : (![x, y, t₃] : Fin 3 → ℝ) 2 = t₃ := rfl
  rw [h0, h1, h2]
  congr 2; ring

private lemma soliton_exp1 (z c : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    expFun (solitonZ z 1) (solitonC c 1) n ![x, y, t₃] = 1 := by
  rw [expFun_def, solitonZ_one, solitonC_one]
  simp

private lemma soliton_exp2 (z c : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    expFun (solitonZ z 2) (solitonC c 2) n ![x, y, t₃] =
      (1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) := by
  rw [expFun_def, solitonZ_two, solitonC_two, solitonEta]
  have h0 : (![x, y, t₃] : Fin 3 → ℝ) 0 = x := rfl
  have h1 : (![x, y, t₃] : Fin 3 → ℝ) 1 = y := rfl
  have h2 : (![x, y, t₃] : Fin 3 → ℝ) 2 = t₃ := rfl
  rw [h0, h1, h2, show (1 + -z) = 1 - z by ring]
  congr 2; ring

/-- Global strict negativity of $\tau_{\mathrm{cdKP}}^\Delta$ for $0 < z < 1$. -/
theorem solitonTau_neg {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    cdKPTauFun (solitonZ z) (solitonC c) n t < 0 :=
  wronskian_seqShiftAut_two_expFun_symmetric_neg hz0 hz1 (solitonC c) t n

/-- Global strict positivity of $\tau_{\mathrm{cdKP}}^\Delta$ for $-1 < z < 0$. -/
theorem solitonTau_pos {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) (c : ℝ) (n : ℤ) (t : Fin 3 → ℝ) :
    0 < cdKPTauFun (solitonZ z) (solitonC c) n t := by
  have h1 : solitonZ z 0 < solitonZ z 1 := by simp; linarith
  have h2 : solitonZ z 1 < solitonZ z 2 := by simp; linarith
  have h3 : -1 < solitonZ z 0 := by simp; linarith
  exact wronskian_seqShiftAut_two_expFun_pair_pos h3 h1 h2 (solitonC c) t n

/-- Global nonvanishing of $\tau_{\mathrm{cdKP}}^\Delta$ on all of $\mathbb{Z} \times \mathbb{R}^3$
whenever $-1 < z < 1$ and $z \neq 0$. -/
theorem solitonTau_ne_zero {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    (n : ℤ) (t : Fin 3 → ℝ) :
    cdKPTauFun (solitonZ z) (solitonC c) n t ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact (solitonTau_pos hz0 hneg c n t).ne'
  · exact (solitonTau_neg hpos hz1 c n t).ne

/-- Explicit soliton formula for $\tau_{\mathrm{cdKP}}^\Delta(n, x, y, t_3)$. -/
theorem solitonTau_eq {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (c : ℝ) (n : ℤ) (x y t₃ : ℝ) :
    cdKPTauFun (solitonZ z) (solitonC c) n ![x, y, t₃] =
      -z * (2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
        (1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
        (1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) := by
  rw [cdKPTauFun_eq (solitonZ_hz hz0 hz1), soliton_exp0, soliton_exp1, soliton_exp2]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two]
  have hexp : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
        Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (2 * z ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (0 - z) * ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) * 1 +
        (-z - z) * ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) *
          ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) +
        (-z - 0) * 1 * ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))
      = -z * (2 * (1 + z) ^ n * (1 - z) ^ n *
          (Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
            Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) +
          (1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
          (1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) := by ring
    _ = _ := by rw [hexp]

private lemma solitonR1_den_ne {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (c : ℝ) (m : ℤ)
    (x y t₃ : ℝ) :
    ((1 + z) ^ m * Real.exp (solitonEta z c x t₃) +
        (1 - z) ^ m * Real.exp (-solitonEta z c x t₃)) / 2 +
      (1 - z ^ 2) ^ m * Real.exp (z ^ 2 * y) ≠ 0 := by
  rw [show (1 - z ^ 2 : ℝ) = (1 + z) * (1 - z) by ring, mul_zpow]
  exact ne_of_gt (add_pos (div_pos (add_pos
    (mul_pos (zpow_pos (by linarith) _) (Real.exp_pos _))
    (mul_pos (zpow_pos (by linarith) _) (Real.exp_pos _))) (by norm_num))
    (mul_pos (mul_pos (zpow_pos (by linarith) _) (zpow_pos (by linarith) _)) (Real.exp_pos _)))

/-- Exact symmetric soliton formula for $q_1$: for $k \ge 1$ (`hk : k ≠ 0`), $-1 < z < 1$,
$z \neq 0$,
$$q_1 = \frac{(-1)^{k+2} z^{2k+2} (1+z)^n (1-z)^n e^{2 z^2 y}}
  {(1+z)^n (1-z)^n e^{2 z^2 y} + \frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} e^{z^2 y}},$$
carrying the factor $e^{2 z^2 y}$ on the first denominator term $(1+z)^n (1-z)^n$. -/
theorem solitonQ1_eq {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    {k : ℕ} (hk : k ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    cdKPQ1Fun (solitonZ z) (solitonC c) k n ![x, y, t₃] =
      (-1 : ℝ) ^ (k + 2) * z ^ (2 * k + 2) * (1 + z) ^ n * (1 - z) ^ n *
          Real.exp (2 * z ^ 2 * y) /
        ((1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
          ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
            (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y)) := by
  rw [cdKPQ1Fun_eq (solitonZ_hz hz0 hz1), solitonTau_eq hz0 hz1, solitonZ_vandermonde,
    soliton_exp0, soliton_exp1, soliton_exp2]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two, zero_pow hk, sub_zero]
  have hneg : (-z) ^ k = (-1 : ℝ) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hpow2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by rw [pow_add]; norm_num
  have hpowk : z ^ k * z ^ k * z ^ 3 = z ^ (2 * k + 2) * z := by
    rw [← pow_add, ← pow_add, show k + k + 3 = 2 * k + 2 + 1 by omega, pow_succ]
  have hexp1 : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp2 : Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp3 : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
        Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (2 * z ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden_ne :
      (1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
          ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
            (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y) ≠ 0 := by
    have h1 : 0 < (1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) :=
      mul_pos (mul_pos (zpow_pos (by linarith) n) (zpow_pos (by linarith) n)) (Real.exp_pos _)
    have h2 : 0 < ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
        (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y) :=
      mul_pos (div_pos (add_pos (mul_pos (zpow_pos (by linarith) n) (Real.exp_pos _))
        (mul_pos (zpow_pos (by linarith) n) (Real.exp_pos _))) (by norm_num)) (Real.exp_pos _)
    linarith
  rw [hneg, hpow2]
  calc
    (-1 : ℝ) ^ k * z ^ k * z ^ k * (-2 * z ^ 3) *
          ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * 1 *
            ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) /
        (-z * (2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
          (1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
          (1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)))
      = (-1 : ℝ) ^ k * (z ^ k * z ^ k * z ^ 3) * (-2) * (1 + z) ^ n * (1 - z) ^ n *
            (Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
              Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) /
          (-z * (2 * ((1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
            ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
              (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y)))) := by
            rw [hexp1, hexp2]; ring
    _ = (-1 : ℝ) ^ k * (z ^ (2 * k + 2) * z) * (-2) * (1 + z) ^ n * (1 - z) ^ n *
            Real.exp (2 * z ^ 2 * y) /
          (-z * (2 * ((1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
            ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
              (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y)))) := by
            rw [hexp3, hpowk]
    _ = _ := by
          field_simp [hz, hden_ne]

/-- Counterexample showing that omitting $e^{2 z^2 y}$ from the first denominator term
$(1+z)^n(1-z)^n$ of `q_1` yields a strictly different value at
$(z, c, k, n, x, y, t_3) = (1/2, 0, 1, 0, 0, 1, 0)$. -/
theorem solitonQ1_printed_ne :
    let z : ℝ := 1 / 2
    let c : ℝ := 0
    let k : ℕ := 1
    let n : ℤ := 0
    let x : ℝ := 0
    let y : ℝ := 1
    let t₃ : ℝ := 0
    cdKPQ1Fun (solitonZ z) (solitonC c) k n ![x, y, t₃] ≠
      (-1 : ℝ) ^ (k + 2) * z ^ (2 * k + 2) * (1 + z) ^ n * (1 - z) ^ n *
          Real.exp (2 * z ^ 2 * y) /
        ((1 + z) ^ n * (1 - z) ^ n +
          ((1 + z) ^ n * Real.exp (solitonEta z c x t₃) +
            (1 - z) ^ n * Real.exp (-solitonEta z c x t₃)) / 2 * Real.exp (z ^ 2 * y)) := by
  intro z c k n x y t₃
  rw [solitonQ1_eq (by norm_num : (-1 : ℝ) < z) (by norm_num : z < 1) (by norm_num : z ≠ 0) c
    (by decide : k ≠ 0) n x y t₃]
  have heta : solitonEta z c x t₃ = 0 := by simp [solitonEta, c, x, t₃]
  rw [heta, neg_zero, Real.exp_zero]
  simp only [z, n, y, zpow_zero, one_mul, mul_one, add_self_div_two]
  norm_num [show (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  intro h
  have hden1 : Real.exp (1 / 2 : ℝ) + Real.exp (1 / 4 : ℝ) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hden2 : 1 + Real.exp (1 / 4 : ℝ) ≠ 0 :=
    ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hnum : -(1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.exp_ne_zero _)
  have heq_den : Real.exp (1 / 2 : ℝ) + Real.exp (1 / 4 : ℝ) = 1 + Real.exp (1 / 4 : ℝ) := by
    have hmul := (div_eq_div_iff hden1 hden2).mp h
    rw [show -(1 / 16 * Real.exp (1 / 2)) = -(1 / 16 : ℝ) * Real.exp (1 / 2) by ring] at hmul
    exact mul_left_cancel₀ hnum hmul.symm
  have hexp_lt : (1 / 2 : ℝ) + 1 < Real.exp (1 / 2 : ℝ) := Real.add_one_lt_exp (by norm_num)
  linarith

/-- Symmetric soliton formula for $r_1$ at odd $k$: for odd $k$, $-1 < z < 1$, $z \neq 0$,
$$r_1 = -\frac{1}{z^{k+1}} \Lambda\!\left(
  \frac{\frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} + e^{-z^2 y}}
       {\frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} + (1 - z^2)^n e^{z^2 y}}
\right).$$ -/
theorem solitonR1_eq_odd {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    {k : ℕ} (hk : Odd k) (n : ℤ) (x y t₃ : ℝ) :
    cdKPR1Fun (solitonZ z) (solitonC c) k n ![x, y, t₃] =
      -(1 / z ^ (k + 1)) *
        seqShiftAut (fun m ↦
          (((1 + z) ^ m * Real.exp (solitonEta z c x t₃) +
                (1 - z) ^ m * Real.exp (-solitonEta z c x t₃)) / 2 + Real.exp (-z ^ 2 * y)) /
            (((1 + z) ^ m * Real.exp (solitonEta z c x t₃) +
                (1 - z) ^ m * Real.exp (-solitonEta z c x t₃)) / 2 +
              (1 - z ^ 2) ^ m * Real.exp (z ^ 2 * y))) n := by
  have hk_ne : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
  rw [cdKPR1Fun_eq _ _ _ (solitonZ_hk1 hz hk_ne) (solitonZ_hk2 hz hk_ne), seqShiftAut_apply,
    seqShiftAut_apply, solitonTau_eq hz0 hz1, soliton_exp0, soliton_exp1, soliton_exp2]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two, zero_pow hk_ne]
  rw [show (-z) ^ k = -z ^ k by rw [neg_eq_neg_one_mul, mul_pow, hk.neg_pow]; ring]
  have h1z2 : (1 - z ^ 2) ^ (n + 1) = (1 + z) ^ (n + 1) * (1 - z) ^ (n + 1) := by
    rw [show (1 - z ^ 2 : ℝ) = (1 + z) * (1 - z) by ring, mul_zpow]
  have hexp_ey : Real.exp (z ^ 2 * y) ≠ 0 := Real.exp_ne_zero _
  have hexp_inv : Real.exp (-z ^ 2 * y) * Real.exp (z ^ 2 * y) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_2 : Real.exp (2 * z ^ 2 * y) = Real.exp (z ^ 2 * y) * Real.exp (z ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_p : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp_m : Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  have hden2 := solitonR1_den_ne hz0 hz1 c (n + 1) x y t₃
  have hnum_eq :
      (-z ^ k - 0) * ((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) +
          (-z ^ k - z ^ k) * 1 +
          (0 - z ^ k) * ((1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) =
        -z ^ k * (2 * Real.exp (z ^ 2 * y) *
          (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) +
              (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2 +
            Real.exp (-z ^ 2 * y))) := by
    rw [hexp_p, hexp_m]
    calc
      (-z ^ k - 0) * ((1 + z) ^ (n + 1) * (Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y))) +
          (-z ^ k - z ^ k) * 1 +
          (0 - z ^ k) * ((1 - z) ^ (n + 1) *
            (Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y)))
        = -z ^ k * (2 * Real.exp (z ^ 2 * y) *
            (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) +
                (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2)) -
            2 * z ^ k * 1 := by ring
      _ = -z ^ k * (2 * Real.exp (z ^ 2 * y) *
            (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) +
                (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2)) -
            2 * z ^ k * (Real.exp (-z ^ 2 * y) * Real.exp (z ^ 2 * y)) := by rw [hexp_inv]
      _ = _ := by ring
  have hden_eq :
      (-z ^ k - 0) * (z ^ k - 0) *
          (-z * (2 * (1 + z) ^ (n + 1) * (1 - z) ^ (n + 1) * Real.exp (2 * z ^ 2 * y) +
            (1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
            (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) =
        z ^ k * z ^ k * z * 2 * Real.exp (z ^ 2 * y) *
          (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) +
              (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2 +
            (1 - z ^ 2) ^ (n + 1) * Real.exp (z ^ 2 * y)) := by
    rw [h1z2, hexp_2, hexp_p, hexp_m]; ring
  rw [hnum_eq, hden_eq, pow_succ]
  field_simp [hz, hzk, hexp_ey, hden2]
  ring

/-- Symmetric soliton formula for $r_1$ at even $k \ge 2$ (`hk : Even k`, `hk0 : k ≠ 0`),
$-1 < z < 1$, $z \neq 0$:
$$r_1 = -\frac{1}{z^{k+1}} \Lambda\!\left(
  \frac{\frac{(1+z)^n e^\eta - (1-z)^n e^{-\eta}}{2}}
       {\frac{(1+z)^n e^\eta + (1-z)^n e^{-\eta}}{2} + (1 - z^2)^n e^{z^2 y}}
\right).$$ -/
theorem solitonR1_eq_even {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    cdKPR1Fun (solitonZ z) (solitonC c) k n ![x, y, t₃] =
      -(1 / z ^ (k + 1)) *
        seqShiftAut (fun m ↦
          (((1 + z) ^ m * Real.exp (solitonEta z c x t₃) -
                (1 - z) ^ m * Real.exp (-solitonEta z c x t₃)) / 2) /
            (((1 + z) ^ m * Real.exp (solitonEta z c x t₃) +
                (1 - z) ^ m * Real.exp (-solitonEta z c x t₃)) / 2 +
              (1 - z ^ 2) ^ m * Real.exp (z ^ 2 * y))) n := by
  rw [cdKPR1Fun_eq _ _ _ (solitonZ_hk1 hz hk0) (solitonZ_hk2 hz hk0), seqShiftAut_apply,
    seqShiftAut_apply, solitonTau_eq hz0 hz1, soliton_exp0, soliton_exp1, soliton_exp2]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two, zero_pow hk0]
  rw [show (-z) ^ k = z ^ k by rw [neg_eq_neg_one_mul, mul_pow, hk.neg_pow]; ring]
  have h1z2 : (1 - z ^ 2) ^ (n + 1) = (1 + z) ^ (n + 1) * (1 - z) ^ (n + 1) := by
    rw [show (1 - z ^ 2 : ℝ) = (1 + z) * (1 - z) by ring, mul_zpow]
  have hexp_ey : Real.exp (z ^ 2 * y) ≠ 0 := Real.exp_ne_zero _
  have hexp_2 : Real.exp (2 * z ^ 2 * y) = Real.exp (z ^ 2 * y) * Real.exp (z ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_p : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp_m : Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  have hden2 := solitonR1_den_ne hz0 hz1 c (n + 1) x y t₃
  have hnum_eq :
      (z ^ k - 0) * ((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) +
          (z ^ k - z ^ k) * 1 +
          (0 - z ^ k) * ((1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) =
        z ^ k * (2 * Real.exp (z ^ 2 * y) *
          (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) -
              (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2)) := by
    rw [hexp_p, hexp_m]; ring
  have hden_eq :
      (z ^ k - 0) * (z ^ k - 0) *
          (-z * (2 * (1 + z) ^ (n + 1) * (1 - z) ^ (n + 1) * Real.exp (2 * z ^ 2 * y) +
            (1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
            (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) =
        -(z ^ k * z ^ k * z * 2 * Real.exp (z ^ 2 * y) *
          (((1 + z) ^ (n + 1) * Real.exp (solitonEta z c x t₃) +
              (1 - z) ^ (n + 1) * Real.exp (-solitonEta z c x t₃)) / 2 +
            (1 - z ^ 2) ^ (n + 1) * Real.exp (z ^ 2 * y))) := by
    rw [h1z2, hexp_2, hexp_p, hexp_m]; ring
  rw [hnum_eq, hden_eq, pow_succ]
  field_simp [hz, hzk, hexp_ey, hden2]
  ring

/-- Global strict positivity of the symmetric soliton denominator of $u_1$ for $-1 < z < 1$. -/
theorem solitonU1_den_pos {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (c : ℝ) (n : ℤ)
    (x y t₃ : ℝ) :
    0 < (1 - z ^ 2) ^ n *
      (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
        Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n) ^ 2 := by
  have h1 : 0 < (1 + z) ^ n := zpow_pos (by linarith) n
  have h2 : 0 < (1 - z) ^ n := zpow_pos (by linarith) n
  have h3 : 0 < (1 - z ^ 2) ^ n := by
    rw [show (1 - z ^ 2 : ℝ) = (1 + z) * (1 - z) by ring, mul_zpow]
    exact mul_pos h1 h2
  have hsum : 0 < Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
      Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n :=
    add_pos (add_pos (div_pos (Real.exp_pos _) h2) (mul_pos (by norm_num) (Real.exp_pos _)))
      (div_pos (Real.exp_pos _) h1)
  exact mul_pos h3 (sq_pos_of_pos hsum)

/-- Exact dynamical soliton potential $u_1 = q_1 \Lambda^{-1}(r_1)$ for every $k \ge 1$
(`hk : k ≠ 0`), $-1 < z < 1$, $z \neq 0$:
$$u_1 = 2 z^{k+1} \frac{(1 - (-1)^k) + e^{-\eta + z^2 y}(1-z)^n - e^{\eta + z^2 y}(-1)^k(1+z)^n}
  {(1 - z^2)^n
    \left(\frac{e^\eta}{(1-z)^n} + 2 e^{z^2 y} + \frac{e^{-\eta}}{(1+z)^n}\right)^2}.$$ -/
theorem solitonU1_eq {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    {k : ℕ} (hk : k ≠ 0) (n : ℤ) (x y t₃ : ℝ) :
    cdKPU1Fun (solitonZ z) (solitonC c) k n ![x, y, t₃] =
      2 * z ^ (k + 1) *
          ((1 - (-1 : ℝ) ^ k) + Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) * (1 - z) ^ n -
            Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * (-1 : ℝ) ^ k * (1 + z) ^ n) /
        ((1 - z ^ 2) ^ n *
          (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n) ^ 2) := by
  have htau := solitonTau_ne_zero hz0 hz1 hz c n ![x, y, t₃]
  rw [cdKPU1Fun_eq (solitonZ_hz hz0 hz1) (solitonC c) k (solitonZ_hk1 hz hk)
    (solitonZ_hk2 hz hk) n ![x, y, t₃] htau,
    solitonTau_eq hz0 hz1, solitonZ_vandermonde, soliton_exp0, soliton_exp1, soliton_exp2]
  simp only [solitonZ_zero, solitonZ_one, solitonZ_two, zero_pow hk]
  have h1p : (1 + z) ^ n ≠ 0 := ne_of_gt (zpow_pos (by linarith) n)
  have h1m : (1 - z) ^ n ≠ 0 := ne_of_gt (zpow_pos (by linarith) n)
  have h1z2 : (1 - z ^ 2) ^ n = (1 + z) ^ n * (1 - z) ^ n := by
    rw [show (1 - z ^ 2 : ℝ) = (1 + z) * (1 - z) by ring, mul_zpow]
  have hneg : (-z) ^ k = (-1 : ℝ) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hexp_p : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp_m : Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
      Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y) := Real.exp_add _ _
  have hexp_2 : Real.exp (2 * z ^ 2 * y) = Real.exp (z ^ 2 * y) * Real.exp (z ^ 2 * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_pm : Real.exp (solitonEta z c x t₃) * Real.exp (-solitonEta z c x t₃) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_ey : Real.exp (z ^ 2 * y) ≠ 0 := Real.exp_ne_zero _
  have hden_ne : (1 - z ^ 2) ^ n *
      (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
        Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n) ^ 2 ≠ 0 :=
    ne_of_gt (solitonU1_den_pos hz0 hz1 c n x y t₃)
  have htau_factor :
      2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (2 * z ^ 2 * y) +
          (1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) +
          (1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) =
        (1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) *
          (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n) := by
    rw [hexp_p, hexp_m, hexp_2]; field_simp [h1p, h1m]; ring
  have hpm : Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
      Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) = Real.exp (z ^ 2 * y) ^ 2 := by
    rw [hexp_p, hexp_m]
    calc
      Real.exp (solitonEta z c x t₃) * Real.exp (z ^ 2 * y) *
            (Real.exp (-solitonEta z c x t₃) * Real.exp (z ^ 2 * y))
        = (Real.exp (solitonEta z c x t₃) * Real.exp (-solitonEta z c x t₃)) *
            Real.exp (z ^ 2 * y) ^ 2 := by ring
      _ = Real.exp (z ^ 2 * y) ^ 2 := by rw [hexp_pm, one_mul]
  rw [hneg, htau_factor]
  have hL :
      (-2 * z ^ 3) *
            ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * 1 *
              ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) *
            (((-1 : ℝ) ^ k * z ^ k - 0) *
                ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) +
              ((-1 : ℝ) ^ k * z ^ k - z ^ k) * 1 +
              (0 - z ^ k) * ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) =
          (2 * z ^ (k + 1) *
            ((1 - (-1 : ℝ) ^ k) + Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) * (1 - z) ^ n -
              Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * (-1 : ℝ) ^ k * (1 + z) ^ n)) *
            (z ^ 2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) ^ 2) := by
    have hpowk : z ^ 3 * z ^ k = z ^ (k + 1) * z ^ 2 := by
      rw [← pow_add, ← pow_add, show 3 + k = k + 1 + 2 by omega]
    calc
      (-2 * z ^ 3) *
            ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * 1 *
              ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y))) *
            (((-1 : ℝ) ^ k * z ^ k - 0) *
                ((1 + z) ^ n * Real.exp (solitonEta z c x t₃ + z ^ 2 * y)) +
              ((-1 : ℝ) ^ k * z ^ k - z ^ k) * 1 +
              (0 - z ^ k) * ((1 - z) ^ n * Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)))
        = 2 * (z ^ 3 * z ^ k) * (1 + z) ^ n * (1 - z) ^ n *
            (Real.exp (solitonEta z c x t₃ + z ^ 2 * y) *
              Real.exp (-solitonEta z c x t₃ + z ^ 2 * y)) *
            ((1 - (-1 : ℝ) ^ k) + Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) * (1 - z) ^ n -
              Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * (-1 : ℝ) ^ k * (1 + z) ^ n) := by
            ring
      _ = 2 * (z ^ (k + 1) * z ^ 2) * (1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) ^ 2 *
            ((1 - (-1 : ℝ) ^ k) + Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) * (1 - z) ^ n -
              Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * (-1 : ℝ) ^ k * (1 + z) ^ n) := by
            rw [hpm, hpowk]
      _ = _ := by ring
  have hden_sq :
      (-z * ((1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) *
          (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n))) ^ 2 =
        ((1 - z ^ 2) ^ n *
          (Real.exp (solitonEta z c x t₃) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-solitonEta z c x t₃) / (1 + z) ^ n) ^ 2) *
          (z ^ 2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) ^ 2) := by
    rw [h1z2]; ring
  rw [hL, hden_sq]
  have hfac_ne : z ^ 2 * (1 + z) ^ n * (1 - z) ^ n * Real.exp (z ^ 2 * y) ^ 2 ≠ 0 := by
    positivity
  exact mul_div_mul_right _ _ hfac_ne

/-- Y-type soliton profile: at $t_3 = 0, c = 0$ and odd $k$, $u_1$ simplifies to
$$u_1 = 2 z^{k+1} \frac{2 + e^{-zx + z^2 y}(1-z)^n + e^{zx + z^2 y}(1+z)^n}
  {(1 - z^2)^n \left(\frac{e^{zx}}{(1-z)^n} + 2 e^{z^2 y} + \frac{e^{-zx}}{(1+z)^n}\right)^2}.$$ -/
theorem solitonU1_zero_t3_c_odd {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0)
    {k : ℕ} (hk : Odd k) (n : ℤ) (x y : ℝ) :
    cdKPU1Fun (solitonZ z) (solitonC 0) k n ![x, y, 0] =
      2 * z ^ (k + 1) *
          (2 + Real.exp (-z * x + z ^ 2 * y) * (1 - z) ^ n +
            Real.exp (z * x + z ^ 2 * y) * (1 + z) ^ n) /
        ((1 - z ^ 2) ^ n *
          (Real.exp (z * x) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-z * x) / (1 + z) ^ n) ^ 2) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hk
  rw [solitonU1_eq hz0 hz1 hz 0 hk0 n x y 0]
  have heta : solitonEta z 0 x 0 = z * x := by simp [solitonEta]
  rw [heta, hk.neg_pow, one_pow]
  ring_nf

/-- Bright-dark soliton profile: at $t_3 = 0, c = 0$ and even $k \ge 2$, $u_1$ simplifies to
$$u_1 = 2 z^{k+1} \frac{e^{-zx + z^2 y}(1-z)^n - e^{zx + z^2 y}(1+z)^n}
  {(1 - z^2)^n \left(\frac{e^{zx}}{(1-z)^n} + 2 e^{z^2 y} + \frac{e^{-zx}}{(1+z)^n}\right)^2}.$$ -/
theorem solitonU1_zero_t3_c_even {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0)
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (n : ℤ) (x y : ℝ) :
    cdKPU1Fun (solitonZ z) (solitonC 0) k n ![x, y, 0] =
      2 * z ^ (k + 1) *
          (Real.exp (-z * x + z ^ 2 * y) * (1 - z) ^ n -
            Real.exp (z * x + z ^ 2 * y) * (1 + z) ^ n) /
        ((1 - z ^ 2) ^ n *
          (Real.exp (z * x) / (1 - z) ^ n + 2 * Real.exp (z ^ 2 * y) +
            Real.exp (-z * x) / (1 + z) ^ n) ^ 2) := by
  rw [solitonU1_eq hz0 hz1 hz 0 hk0 n x y 0]
  have heta : solitonEta z 0 x 0 = z * x := by simp [solitonEta]
  rw [heta, hk.neg_pow, one_pow]
  ring_nf

/-- Classical KP reduction at $n = 0$: evaluating `cdKPU1Fun` at $n = 0$ recovers the continuous
KP soliton profile. -/
theorem solitonU1_at_n_zero {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0) (c : ℝ)
    {k : ℕ} (hk : k ≠ 0) (x y t₃ : ℝ) :
    cdKPU1Fun (solitonZ z) (solitonC c) k 0 ![x, y, t₃] =
      2 * z ^ (k + 1) *
          ((1 - (-1 : ℝ) ^ k) + Real.exp (-solitonEta z c x t₃ + z ^ 2 * y) -
            Real.exp (solitonEta z c x t₃ + z ^ 2 * y) * (-1 : ℝ) ^ k) /
        (Real.exp (solitonEta z c x t₃) + 2 * Real.exp (z ^ 2 * y) +
          Real.exp (-solitonEta z c x t₃)) ^ 2 := by
  rw [solitonU1_eq hz0 hz1 hz c hk 0 x y t₃]
  simp

/-- Discrete $n$-effect quantity $\Delta u_1(z, x, y, n) = u_1(z, x, y, n) - u_1(z, x, y, 0)$. -/
noncomputable def deltaU1 (z x y : ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  cdKPU1Fun (solitonZ z) (solitonC 0) k n ![x, y, 0] -
    cdKPU1Fun (solitonZ z) (solitonC 0) k 0 ![x, y, 0]

theorem deltaU1_zero (z x y : ℝ) (k : ℕ) : deltaU1 z x y k 0 = 0 := by
  rw [deltaU1, sub_self]

/-- Strict positivity of the Y-type soliton profile $u_1$ everywhere on $\mathbb{Z} \times
\mathbb{R}^2$ at the concrete parameter $z = 1/2$ and any odd $k$ (including $k = 1$). -/
theorem solitonU1_half_pos_of_odd {k : ℕ} (hk : Odd k) (n : ℤ) (x y : ℝ) :
    0 < cdKPU1Fun (solitonZ (1 / 2)) (solitonC 0) k n ![x, y, 0] := by
  rw [solitonU1_zero_t3_c_odd (by norm_num) (by norm_num) (by norm_num) hk n x y]
  refine div_pos ?_ ?_
  · have hzpow : 0 < 2 * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hnum : 0 < 2 + Real.exp (-(1 / 2) * x + (1 / 2) ^ 2 * y) * (1 - 1 / 2) ^ n +
        Real.exp (1 / 2 * x + (1 / 2) ^ 2 * y) * (1 + 1 / 2) ^ n := by
      have h1 : 0 < Real.exp (-(1 / 2) * x + (1 / 2) ^ 2 * y) * (1 - 1 / 2 : ℝ) ^ n :=
        mul_pos (Real.exp_pos _) (zpow_pos (by norm_num) n)
      have h2 : 0 < Real.exp (1 / 2 * x + (1 / 2) ^ 2 * y) * (1 + 1 / 2 : ℝ) ^ n :=
        mul_pos (Real.exp_pos _) (zpow_pos (by norm_num) n)
      linarith
    exact mul_pos hzpow hnum
  · have hden := solitonU1_den_pos (z := 1 / 2) (by norm_num) (by norm_num) 0 n x y 0
    have heta : solitonEta (1 / 2) 0 x 0 = 1 / 2 * x := by simp [solitonEta]
    rw [heta] at hden
    rwa [neg_mul]

/-- Analytic differentiability (`HasDerivAt`) of the symmetric soliton `cdKPU1Fun` wrt any
coordinate $t_l$ ($l = 0, 1, 2$) everywhere on $\mathbb{Z} \times \mathbb{R}^3$. -/
theorem solitonU1_hasDerivAt_update {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) (hz : z ≠ 0)
    (c : ℝ) {k : ℕ} (hk : k ≠ 0) (n : ℤ) (l : Fin 3) (t : Fin 3 → ℝ) :
    let P := MvPolynomial.C (Matrix.vandermonde (solitonZ z)).det *
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * cdKPR1InnerNumPoly (solitonZ z) k
    let Q := cdKPTauPoly (solitonZ z) ^ 2
    HasDerivAt (fun s ↦ cdKPU1Fun (solitonZ z) (solitonC c) k n (Function.update t l s))
      (expEvalAt (solitonZ z) (solitonC c) n t
          (mvTimeDeriv (solitonZ z) (l.val + 1) P * Q -
            P * mvTimeDeriv (solitonZ z) (l.val + 1) Q) /
        expEvalAt (solitonZ z) (solitonC c) n t (Q ^ 2)) (t l) :=
  cdKPU1Fun_hasDerivAt_update (solitonZ_hz hz0 hz1) (solitonC c) k
    (solitonZ_hk1 hz hk) (solitonZ_hk2 hz hk) n l t
    (fun s ↦ solitonTau_ne_zero hz0 hz1 hz c n (Function.update t l s))

end SymmetricSolitonProfile

end Papers.arxiv_1404_3044
