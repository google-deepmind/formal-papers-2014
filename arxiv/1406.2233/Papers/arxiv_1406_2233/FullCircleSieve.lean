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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1406_2233.SinLogKernel

/-!
# Full-Circle Logarithmic Quadrature Sieve (Lemma 3.2)

This module formalizes Lemma 3.2 and the accompanying single-factor logarithmic quadrature
estimates from Section 3 of Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, lines 204–216).
Given sample nodes $0 < \tau_1 \le \tau_2 \le \cdots \le \tau_m \le 2\pi$ extended periodically via
`τExt` (`τExt_def`) with $\tau_0 := \tau_m - 2\pi$ and $\tau_{m+1} := \tau_1 + 2\pi$ and mesh
$\delta := \max_{1 \le j \le m} (\tau_j - \tau_{j-1}) \le A / N$, we establish:
- **Counterexample for small $A > 0$ (`not_forall_fullCircle_log_quadrature_nine_sq`)**: the remark
  "Moreover, the choice $B = 9 A^2$ is appropriate" (`main.tex`, line 215) fails for small $A > 0$,
  witnessed at $N = 1$, $m = 100$, $P(X) = X - 1$, $\tau_j = 2\pi (j - 1/2)/100$, and
  $A = 2\pi / 100$, where the quadrature sum equals $(2\pi / 100)\log 2 > 9 A^2$ while the Mahler
  integral vanishes.
- **Full-circle logarithmic quadrature bound (`exists_fullCircle_log_quadrature_bound_complex`,
  `exists_fullCircle_log_quadrature_bound`)**: for every $A > 0$ there exists $B > 0$ (explicitly
  $B = 9 A$) such that for every polynomial $P$ of degree at most $N$ nonvanishing at the sample
  points $e^{i\tau_j}$, $$\sum_{j=1}^m \frac{\tau_{j+1} - \tau_{j-1}}{2} \log |P(e^{i\tau_j})|
    \le \int_0^{2\pi} \log |P(e^{i\tau})|\,d\tau + B.$$
- **Validity of $B = 9 A^2$ for $A \ge 1$ (`fullCircle_log_quadrature_bound_nine_sq_of_one_le`)**:
  for all $A \ge 1$ (covering $A = 4\pi$ used in the proof of Theorem 2.1), $B = 9 A^2$ holds.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

/-! ### 1. Periodic Node Extension and Full-Circle Mesh -/
/-- Periodic extension of `0 < τ₁ ≤ ... ≤ τₘ ≤ 2π` with `τ₀ := τₘ - 2π` and `τ_{m+1} := τ₁ + 2π`. -/
noncomputable def τExt (τ : ℕ → ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then τ m - 2 * Real.pi else if j = m + 1 then τ 1 + 2 * Real.pi else τ j
/-- Unfolding equation for `τExt`. -/
theorem τExt_def (τ : ℕ → ℝ) (m : ℕ) (j : ℕ) :
    τExt τ m j =
      if j = 0 then τ m - 2 * Real.pi else if j = m + 1 then τ 1 + 2 * Real.pi else τ j := by
  rfl
/-- At index `0`, `τExt τ m 0 = τ m - 2π`. -/
@[simp, grind =]
theorem τExt_zero (τ : ℕ → ℝ) (m : ℕ) : τExt τ m 0 = τ m - 2 * Real.pi := by simp [τExt_def]
/-- At index `m + 1`, `τExt τ m (m + 1) = τ 1 + 2π`. -/
@[simp, grind =]
theorem τExt_succ_self (τ : ℕ → ℝ) (m : ℕ) : τExt τ m (m + 1) = τ 1 + 2 * Real.pi := by
  simp [τExt_def]
/-- On interior indices `1 ≤ j ≤ m`, `τExt τ m j` agrees with `τ j`. -/
theorem τExt_of_mem_Icc {τ : ℕ → ℝ} {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) : τExt τ m j = τ j := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  simp [τExt_def, show j ≠ 0 by omega, show j ≠ m + 1 by omega]
/-- Maximum gap `δ = max_{1 ≤ j ≤ m} (τ_j - τ_{j-1})` of a full-circle sample partition. -/
noncomputable def meshFullCircle (τ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then Finset.sup' (Finset.Icc 1 m) (Finset.nonempty_Icc.mpr hm)
      (fun j ↦ τExt τ m j - τExt τ m (j - 1)) else 0
/-- Unfolding equation for `meshFullCircle` when `1 ≤ m`. -/
theorem meshFullCircle_eq_sup' {τ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    meshFullCircle τ m = Finset.sup' (Finset.Icc 1 m) (Finset.nonempty_Icc.mpr hm)
        (fun j ↦ τExt τ m j - τExt τ m (j - 1)) := by simp [meshFullCircle, hm]
/-- Each step `τExt τ m j - τExt τ m (j - 1)` for `1 ≤ j ≤ m` is bounded by `meshFullCircle τ m`. -/
theorem sub_le_meshFullCircle {τ : ℕ → ℝ} {m j : ℕ} (hm : 1 ≤ m) (hj : j ∈ Finset.Icc 1 m) :
    τExt τ m j - τExt τ m (j - 1) ≤ meshFullCircle τ m := by
  rw [meshFullCircle_eq_sup' hm]; exact Finset.le_sup' (fun k ↦ τExt τ m k - τExt τ m (k - 1)) hj
/-- The extended nodes `τExt τ m` are monotone on `Set.Icc 0 (m + 1)`. -/
theorem monotoneOn_τExt {τ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hτ : MonotoneOn τ (Set.Icc 1 m))
    (hτ1 : 0 < τ 1) (hτm : τ m ≤ 2 * Real.pi) : MonotoneOn (τExt τ m) (Set.Icc 0 (m + 1)) := by
  intro a ha b hb hab; simp only [Set.mem_Icc] at ha hb
  rcases eq_or_lt_of_le hab with rfl | _; · exact le_rfl
  have h1m : τ 1 ≤ τ m := hτ ⟨le_rfl, hm⟩ ⟨hm, le_rfl⟩ hm
  rcases eq_or_ne a 0 with rfl | ha0 <;> rcases eq_or_ne b (m + 1) with rfl | hbm
  · rw [τExt_zero, τExt_succ_self]; linarith
  · have hb_mem : b ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [τExt_zero, τExt_of_mem_Icc hb_mem]
    linarith [hτ ⟨le_rfl, hm⟩ (Finset.mem_Icc.mp hb_mem) (Finset.mem_Icc.mp hb_mem).1]
  · have ha_mem : a ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [τExt_of_mem_Icc ha_mem, τExt_succ_self]
    linarith [hτ (Finset.mem_Icc.mp ha_mem) ⟨hm, le_rfl⟩ (Finset.mem_Icc.mp ha_mem).2]
  · have ha_mem : a ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb_mem : b ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [τExt_of_mem_Icc ha_mem, τExt_of_mem_Icc hb_mem]
    exact hτ (Finset.mem_Icc.mp ha_mem) (Finset.mem_Icc.mp hb_mem) hab
/-- Every full-circle quadrature weight `(τ_{j+1} - τ_{j-1}) / 2` is nonnegative. -/
theorem half_sub_τExt_nonneg {τ : ℕ → ℝ} {m j : ℕ} (hm : 1 ≤ m)
    (hτ : MonotoneOn τ (Set.Icc 1 m)) (hτ1 : 0 < τ 1) (hτm : τ m ≤ 2 * Real.pi)
    (hj : j ∈ Finset.Icc 1 m) : 0 ≤ (τExt τ m (j + 1) - τExt τ m (j - 1)) / 2 := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  have hle := monotoneOn_τExt hm hτ hτ1 hτm (a := j - 1) (b := j + 1)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  linarith
private lemma sum_Icc_telescope_prev (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (f j - f (j - 1)) = f m - f 0 := by
  have h := sum_Icc_telescope (fun j ↦ f (j - 1)) hm
  have hcongr : ∑ j ∈ Finset.Icc 1 m, (f (j + 1 - 1) - f (j - 1)) =
      ∑ j ∈ Finset.Icc 1 m, (f j - f (j - 1)) := by simp
  rwa [hcongr, Nat.add_sub_cancel, Nat.sub_self] at h
/-- The full-circle quadrature weights `(τ_{j+1} - τ_{j-1}) / 2` sum to `2π`. -/
theorem sum_fullCircle_weights_eq_two_pi (τ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (τExt τ m (j + 1) - τExt τ m (j - 1)) / 2 = 2 * Real.pi := by
  have hsplit : ∑ j ∈ Finset.Icc 1 m, (τExt τ m (j + 1) - τExt τ m (j - 1)) =
      ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m j) + (τExt τ m j - τExt τ m (j - 1))) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← Finset.sum_div, hsplit, Finset.sum_add_distrib, sum_Icc_telescope (τExt τ m) hm,
    sum_Icc_telescope_prev (τExt τ m) hm, τExt_succ_self, τExt_zero,
    τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩),
    τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]; ring
/-- Summation-by-parts identity rewriting the full-circle midpoint-weighted quadrature sum as a
composite trapezoidal sum over `[τExt τ m j, τExt τ m (j + 1)]` for any `2π`-periodic `g`. -/
theorem sum_fullCircle_quadrature_eq_trapezoidal (τ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ)
    (hper : ∀ t, g (t + 2 * Real.pi) = g t) :
    ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τ j) =
      ∑ j ∈ Finset.Icc 1 m,
        ((τExt τ m (j + 1) - τExt τ m j) / 2) * (g (τExt τ m j) + g (τExt τ m (j + 1))) := by
  have hlhs : ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τ j) =
      ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τExt τ m j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [τExt_of_mem_Icc hj]
  rw [hlhs]
  have hdiff : ∑ j ∈ Finset.Icc 1 m,
      (((τExt τ m (j + 1) - τExt τ m j) / 2) * (g (τExt τ m j) + g (τExt τ m (j + 1))) -
        ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τExt τ m j)) = 0 := by
    have hshift : ∑ j ∈ Finset.Icc 1 m,
        (τExt τ m j * g (τExt τ m (j + 1)) - τExt τ m (j - 1) * g (τExt τ m j)) =
        ∑ j ∈ Finset.Icc 1 m,
          (τExt τ m j * g (τExt τ m (j + 1)) - τExt τ m (j - 1) * g (τExt τ m (j - 1 + 1))) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [show j - 1 + 1 = j by have := (Finset.mem_Icc.mp hj).1; omega]
    have hring : ∀ j,
        ((τExt τ m (j + 1) - τExt τ m j) / 2) * (g (τExt τ m j) + g (τExt τ m (j + 1))) -
          ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τExt τ m j) =
        ((τExt τ m (j + 1) * g (τExt τ m (j + 1)) - τExt τ m j * g (τExt τ m j)) -
          (τExt τ m j * g (τExt τ m (j + 1)) - τExt τ m (j - 1) * g (τExt τ m j))) / 2 :=
      fun j ↦ by ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hring j), ← Finset.sum_div, Finset.sum_sub_distrib,
      sum_Icc_telescope (fun j ↦ τExt τ m j * g (τExt τ m j)) hm, hshift,
      sum_Icc_telescope_prev (fun j ↦ τExt τ m j * g (τExt τ m (j + 1))) hm,
      τExt_succ_self, τExt_zero, τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩),
      τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩), hper]; ring
  linarith [Finset.sum_sub_distrib (s := Finset.Icc 1 m)
    (f := fun j ↦ ((τExt τ m (j + 1) - τExt τ m j) / 2) * (g (τExt τ m j) + g (τExt τ m (j + 1))))
    (g := fun j ↦ ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * g (τExt τ m j))]
/-! ### 2. Counterexample to `B = 9 A^2` for Small `A > 0` -/
private noncomputable def counterexampleNodes (j : ℕ) : ℝ := 2 * Real.pi * ((j : ℝ) - 1 / 2) / 100
private lemma prod_one_sub_exp_counterexample :
    ∏ j ∈ Finset.Icc 1 100, (1 - Complex.exp (Complex.I * counterexampleNodes j)) = 2 := by
  let ζ : ℕ → ℂ := fun j ↦ Complex.exp (Complex.I * counterexampleNodes j)
  have hroot : ∀ j ∈ Finset.Icc 1 100, (X ^ 100 + 1 : ℂ[X]).IsRoot (ζ j) := fun j _ ↦ by
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, ζ, counterexampleNodes]
    rw [← Complex.exp_nat_mul,
      show (100 : ℕ) * (Complex.I * (2 * Real.pi * ((j : ℝ) - 1 / 2) / 100 : ℝ)) =
        (((j : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) - 1), Complex.exp_pi_mul_I]; ring
  have hinj : Set.InjOn ζ (Finset.Icc 1 100 : Set ℕ) := by
    intro a ha b hb hab; simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases Complex.exp_eq_exp_iff_exists_int.mp hab with ⟨k, hk⟩
    have hreal : counterexampleNodes a = counterexampleNodes b + (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ 100 := by exact_mod_cast ha.2
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
    have hb2 : (b : ℝ) ≤ 100 := by exact_mod_cast hb.2
    have hpi := Real.pi_pos; dsimp [counterexampleNodes] at hreal
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
    have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
    have hk0 : k = 0 := by omega
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hreal
    exact Nat.cast_inj.mp (by nlinarith [Real.pi_pos] : (a : ℝ) = b)
  have hdvd : (∏ j ∈ Finset.Icc 1 100, (X - C (ζ j))) ∣ (X ^ 100 + 1 : ℂ[X]) :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun h ↦ hij (hinj hi hj h)).isUnit)
      (fun j hj ↦ Polynomial.dvd_iff_isRoot.mpr (hroot j hj))
  rcases hdvd with ⟨Q, hQ⟩
  have hprod_m : (∏ j ∈ Finset.Icc 1 100, (X - C (ζ j))).Monic :=
    Polynomial.monic_prod_of_monic (Finset.Icc 1 100) _ fun j _ ↦ Polynomial.monic_X_sub_C (ζ j)
  have hQ_m : Q.Monic :=
    hprod_m.of_mul_monic_left (hQ ▸ Polynomial.monic_X_pow_add_C (1 : ℂ) (by norm_num))
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [← C_1, Polynomial.natDegree_X_pow_add_C,
      Polynomial.natDegree_mul hprod_m.ne_zero hQ_m.ne_zero,
      Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero (ζ j)] at hd
    simp at hd; omega
  have hQ_one : Q = 1 := by
    have hlc := hQ_m.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, Polynomial.leadingCoeff_C] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, hlc, map_one]
  rw [hQ_one, mul_one] at hQ
  have heval1 := congrArg (Polynomial.eval (1 : ℂ)) hQ.symm
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, one_pow] at heval1
  norm_num at heval1; exact heval1
/-- Counterexample to the remark "Moreover, the choice `B = 9 A^2` is appropriate" in Lemma 3.2
(`main.tex`, line 215): at `N = 1`, `m = 100`, `P = X - 1`, `τ_j = 2π (j - 1/2) / 100`, and
`A = 2π / 100`, the quadrature sum equals `(2π / 100) log 2 > 9 A^2` while the Mahler integral
vanishes. -/
theorem not_forall_fullCircle_log_quadrature_nine_sq :
    ¬ (∀ (N m : ℕ), 1 ≤ N → 1 ≤ m → ∀ (A : ℝ), 0 < A →
        ∀ (P : ℝ[X]), P.natDegree ≤ N → ∀ (τ : ℕ → ℝ),
        StrictMonoOn τ (Set.Icc 1 m) → 0 < τ 1 → τ m ≤ 2 * Real.pi →
        meshFullCircle τ m ≤ A / N → (∀ j ∈ Finset.Icc 1 m,
          (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j)) ≠ 0) →
        ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
            Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j))‖ ≤
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * t))‖) +
            9 * A ^ 2) := by
  intro hall; let A : ℝ := 2 * Real.pi / 100
  have hτ_mono : StrictMonoOn counterexampleNodes (Set.Icc 1 100) := fun a _ b _ hab ↦ by
    dsimp [counterexampleNodes]; have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    nlinarith [Real.pi_pos]
  have hstep : ∀ j ∈ Finset.Icc 1 100,
      τExt counterexampleNodes 100 j - τExt counterexampleNodes 100 (j - 1) = A := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj100⟩
    rw [τExt_of_mem_Icc (m := 100) (Finset.mem_Icc.mpr ⟨hj1, hj100⟩)]
    rcases eq_or_ne j 1 with rfl | hj1'
    · simp only [Nat.sub_self, τExt_zero]; dsimp [counterexampleNodes, A]; push_cast; ring
    · rw [τExt_of_mem_Icc (m := 100) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      dsimp [counterexampleNodes, A]
      rw [show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by simp [Nat.cast_sub hj1]]; ring
  have hne : ∀ j ∈ Finset.Icc 1 100, ((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval
        (Complex.exp (Complex.I * counterexampleNodes j)) ≠ 0 := by
    intro j hj heq; rcases Finset.mem_Icc.mp hj with ⟨hj1_le, hj100_le⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_X,
      eval_one, sub_eq_zero] at heq
    rcases Complex.exp_eq_one_iff.mp heq with ⟨k, hk⟩
    have hreal : counterexampleNodes j = (k : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hk
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1_le
    have hj2 : (j : ℝ) ≤ 100 := by exact_mod_cast hj100_le
    have hpi := Real.pi_pos; dsimp [counterexampleNodes] at hreal
    have hk1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith)
    have hk2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
    omega
  have hbound := hall 1 100 le_rfl (by norm_num) A (by dsimp [A]; positivity) (X - 1)
    ((Polynomial.natDegree_X_sub_C (1 : ℝ)).le) counterexampleNodes hτ_mono
    (by dsimp [counterexampleNodes]; positivity)
    (by dsimp [counterexampleNodes]; linarith [Real.pi_pos])
    (by rw [Nat.cast_one, div_one, meshFullCircle_eq_sup' (by norm_num)]
        exact Finset.sup'_le _ _ fun j hj ↦ (hstep j hj).le) hne
  have hweight : ∀ j ∈ Finset.Icc 1 100,
      (τExt counterexampleNodes 100 (j + 1) - τExt counterexampleNodes 100 (j - 1)) / 2 = A := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hj100⟩
    have h1 := hstep j (Finset.mem_Icc.mpr ⟨hj1, hj100⟩)
    rcases eq_or_ne j 100 with rfl | hj100'
    · simp only [τExt_def, show (100 : ℕ) + 1 ≠ 0 by omega, ↓reduceIte,
        show (100 : ℕ) - 1 ≠ 0 by omega, show (100 : ℕ) - 1 ≠ 100 + 1 by omega] at h1 ⊢
      dsimp [counterexampleNodes, A] at h1 ⊢; push_cast at h1 ⊢; linarith
    · have h2 := hstep (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show j + 1 - 1 = j by omega] at h2; linarith
  have hlhs_eq : ∑ j ∈ Finset.Icc 1 100,
      ((τExt counterexampleNodes 100 (j + 1) - τExt counterexampleNodes 100 (j - 1)) / 2) *
        Real.log ‖((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval
          (Complex.exp (Complex.I * counterexampleNodes j))‖ = A * Real.log 2 := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [hweight j hj]), ← Finset.mul_sum,
      ← Real.log_prod fun j hj ↦ norm_ne_zero_iff.mpr (hne j hj),
      show ∏ j ∈ Finset.Icc 1 100, ‖((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval
          (Complex.exp (Complex.I * counterexampleNodes j))‖ =
        ‖∏ j ∈ Finset.Icc 1 100, (1 - Complex.exp (Complex.I * counterexampleNodes j))‖ by
        rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [norm_sub_rev],
      prod_one_sub_exp_counterexample, Complex.norm_ofNat]
  have hrhs_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * t))‖) = 0 := by
    have hlog := Polynomial.logMahlerMeasure_X_sub_C (1 : ℂ)
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, map_one, norm_one,
      Real.posLog_one, smul_eq_mul, mul_eq_zero] at hlog
    rcases hlog with hpi0 | hint0
    · exact absurd hpi0 (inv_ne_zero (by positivity))
    · convert hint0 using 2 with t; simp [circleMap, mul_comm]
  rw [hlhs_eq, hrhs_int, zero_add] at hbound
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  dsimp [A] at hbound; nlinarith [Real.pi_pos]
/-! ### 3. Single-Factor Quadrature Bound -/

private lemma cos_eq_one_sub_two_sin_sq (u : ℝ) : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (u / 2); rw [show 2 * (u / 2) = u by ring] at h1
  linarith [Real.sin_sq_add_cos_sq (u / 2)]

private lemma sin_eq_two_sin_cos (u : ℝ) :
    Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (u / 2)

private lemma log_norm_exp_sub_eq_sinLogKernel (r : ℂ) (hr0 : r ≠ 0) {t : ℝ}
    (ht : Complex.exp (Complex.I * t) ≠ r) : Real.log ‖Complex.exp (Complex.I * t) - r‖ =
      (1 / 2) * Real.log (4 * ‖r‖) + sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (t - r.arg) := by
  set ρ : ℝ := ‖r‖; set φ : ℝ := r.arg; set a : ℝ := (1 - ρ) ^ 2 / (4 * ρ)
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hr0
  have hpos_norm : 0 < ‖Complex.exp (Complex.I * t) - r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  have hsq : ‖Complex.exp (Complex.I * t) - r‖ ^ 2 = 4 * ρ * (a + Real.sin ((t - φ) / 2) ^ 2) := by
    have hr_polar : r = Complex.exp (Complex.I * (φ : ℂ)) * (ρ : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I r
      rw [mul_comm (φ : ℂ) Complex.I, mul_comm] at h; exact h.symm
    have hdiff : Complex.exp (Complex.I * (t : ℂ)) - r = Complex.exp (Complex.I * (φ : ℂ)) *
        (Complex.exp (Complex.I * ((t - φ : ℝ) : ℂ)) - (ρ : ℂ)) := by
      rw [hr_polar, mul_sub, ← Complex.exp_add,
        show Complex.I * (φ : ℂ) + Complex.I * ((t - φ : ℝ) : ℂ) = Complex.I * (t : ℂ) by
          push_cast; ring]
    rw [hdiff, norm_mul, mul_pow, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul, Complex.sq_norm, Complex.normSq_apply,
      mul_comm Complex.I ((t - φ : ℝ) : ℂ)]
    simp only [sub_re, exp_ofReal_mul_I_re, ofReal_re, sub_im, exp_ofReal_mul_I_im, ofReal_im,
      sub_zero]
    rw [cos_eq_one_sub_two_sin_sq (t - φ), sin_eq_two_sin_cos (t - φ)]; dsimp [a]
    field_simp [hρ_pos.ne']
    linear_combination 4 * Real.sin ((t - φ) / 2) ^ 2 * Real.sin_sq_add_cos_sq ((t - φ) / 2)
  have hpos_rhs : 0 < a + Real.sin ((t - φ) / 2) ^ 2 := by
    have : 0 < 4 * ρ * (a + Real.sin ((t - φ) / 2) ^ 2) := hsq ▸ sq_pos_of_pos hpos_norm; nlinarith
  have h2log : (2 : ℝ) * Real.log ‖Complex.exp (Complex.I * t) - r‖ =
      Real.log (4 * ρ) + Real.log (a + Real.sin ((t - φ) / 2) ^ 2) := by
    rw [← Real.log_rpow hpos_norm (2 : ℝ), show ‖Complex.exp (Complex.I * t) - r‖ ^ (2 : ℝ) =
      ‖Complex.exp (Complex.I * t) - r‖ ^ (2 : ℕ) from Real.rpow_two _, hsq,
      Real.log_mul (by positivity) hpos_rhs.ne']
  rw [sinLogKernel_def]; linarith
/-- Single-factor full-circle logarithmic quadrature bound: for any `r ∈ ℂ` disjoint from the
sample nodes `exp(I * τ_j)`, the quadrature excess over `[0, 2π]` is at most `9 δ`. -/
theorem single_root_quadrature_excess_le (r : ℂ) {m : ℕ} (hm : 1 ≤ m)
    {τ : ℕ → ℝ} (hτ : MonotoneOn τ (Set.Icc 1 m)) (hτ1 : 0 < τ 1) (hτm : τ m ≤ 2 * Real.pi)
    {δ : ℝ} (hδ : 0 < δ) (hmesh : meshFullCircle τ m ≤ δ)
    (hne : ∀ j ∈ Finset.Icc 1 m, Complex.exp (Complex.I * τ j) ≠ r) :
    ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
          Real.log ‖Complex.exp (Complex.I * τ j) - r‖ ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - r‖) + 9 * δ := by
  by_cases hr0 : r = 0
  · subst hr0; simp only [sub_zero, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      Real.log_one, mul_zero, Finset.sum_const_zero, intervalIntegral.integral_zero, zero_add]
    positivity
  set ρ : ℝ := ‖r‖; set φ : ℝ := r.arg; set a : ℝ := (1 - ρ) ^ 2 / (4 * ρ)
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hr0; have ha_nonneg : 0 ≤ a := by positivity
  have hlhs_decomp : ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
        Real.log ‖Complex.exp (Complex.I * τ j) - r‖ =
      Real.pi * Real.log (4 * ρ) + ∑ j ∈ Finset.Icc 1 m,
        ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * sinLogKernel a (τ j - φ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [log_norm_exp_sub_eq_sinLogKernel r hr0 (hne j hj)]]
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fullCircle_weights_eq_two_pi τ hm]; ring
  have hrhs_decomp : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - r‖) =
      Real.pi * Real.log (4 * ρ) + ∫ t in (0 : ℝ)..(2 * Real.pi), sinLogKernel a (t - φ) := by
    have hint_sin : IntervalIntegrable (fun t ↦ sinLogKernel a (t - φ)) volume 0 (2 * Real.pi) := by
      simpa [sub_eq_add_neg] using
        (intervalIntegrable_sinLogKernel ha_nonneg (0 - φ) (2 * Real.pi - φ)).comp_sub_right φ
    have hfin : Set.Finite {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | Complex.exp (Complex.I * t) = r} :=
      ((Set.finite_singleton φ).union (Set.finite_singleton (φ + 2 * Real.pi))).subset fun t ht ↦ by
        rcases ht with ⟨⟨ht0, ht2⟩, hexp⟩
        have hnorm1 : ‖r‖ = 1 := by
          have hn := congrArg norm hexp
          rwa [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, eq_comm] at hn
        have harg_eq : Complex.exp (Complex.I * t) = Complex.exp (Complex.I * φ) := by
          have h := Complex.norm_mul_exp_arg_mul_I r
          rw [hnorm1, ofReal_one, one_mul, mul_comm (φ : ℂ) Complex.I] at h; exact hexp.trans h.symm
        rcases Complex.exp_eq_exp_iff_exists_int.mp harg_eq with ⟨k, hk⟩
        have hreal : t = φ + (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
        have := Complex.neg_pi_lt_arg r; have := Complex.arg_le_pi r; have := Real.pi_pos
        have hk1 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by nlinarith)
        have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith)
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · left; simp [hreal]
        · right; simp [hreal]
    have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - r‖) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ((1 / 2) * Real.log (4 * ρ) + sinLogKernel a (t - φ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (hfin.countable.measure_zero volume)] with t ht hmem
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
      exact log_norm_exp_sub_eq_sinLogKernel r hr0 fun heq ↦ ht ⟨Set.Ioc_subset_Icc_self hmem, heq⟩
    rw [hint_eq, intervalIntegral.integral_add intervalIntegrable_const hint_sin,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hlhs_decomp, hrhs_decomp]
  suffices hkernel : ∑ j ∈ Finset.Icc 1 m,
      ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) * sinLogKernel a (τ j - φ) ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), sinLogKernel a (t - φ)) + 9 * δ by linarith
  rw [sum_fullCircle_quadrature_eq_trapezoidal τ hm (fun t ↦ sinLogKernel a (t - φ))
    fun t ↦ by rw [show t + 2 * Real.pi - φ = (t - φ) + 2 * Real.pi by ring, sinLogKernel_periodic]]
  let k₀ : ℤ := ⌊(τ 1 - φ + Real.pi) / (2 * Real.pi)⌋
  let u : ℕ → ℝ := fun j ↦ τExt τ m j - φ - (k₀ : ℝ) * (2 * Real.pi)
  have hu_step : ∀ j, u (j + 1) - u j = τExt τ m (j + 1) - τExt τ m j := fun j ↦ by dsimp [u]; ring
  have hu_val : ∀ j, sinLogKernel a (u j) = sinLogKernel a (τExt τ m j - φ) :=
    fun j ↦ sinLogKernel_sub_int_mul_two_pi a k₀ (τExt τ m j - φ)
  have hu_mono : MonotoneOn u (Set.Icc 0 (m + 1)) := fun x hx y hy hxy ↦ by
    dsimp [u]; linarith [monotoneOn_τExt hm hτ hτ1 hτm hx hy hxy]
  have hu1_ge : -Real.pi ≤ u 1 := by
    dsimp [u]; rw [τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]
    have hfl := Int.floor_le ((τ 1 - φ + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at hfl; linarith
  have hu1_lt : u 1 < Real.pi := by
    dsimp [u]; rw [τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]
    have hfl := Int.lt_floor_add_one ((τ 1 - φ + Real.pi) / (2 * Real.pi))
    rw [div_lt_iff₀ Real.two_pi_pos] at hfl; linarith
  have hum1 : u (m + 1) = u 1 + 2 * Real.pi := by
    dsimp [u]; rw [τExt_succ_self, τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]; ring
  have hu_mesh : ∀ j ∈ Finset.Icc 1 m, u (j + 1) - u j ≤ δ := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩; rw [hu_step]
    rcases eq_or_lt_of_le hjm with rfl | hj_lt
    · have hle := sub_le_meshFullCircle (τ := τ) (j := 1) hm (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
      simp only [Nat.sub_self, τExt_zero, τExt_succ_self,
        τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩),
        τExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)] at hle ⊢; linarith
    · exact (sub_le_meshFullCircle (τ := τ) (j := j + 1) hm
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans' (by simp) |>.trans hmesh
  have hu_no_zero : ∀ j ∈ Finset.Icc 0 (m + 1), a = 0 → Real.sin (u j / 2) ≠ 0 := by
    intro j hj ha0 hsin
    have hρ1 : ρ = 1 := by
      have : (1 - ρ) ^ 2 = 0 := by
        dsimp [a] at ha0; rw [div_eq_zero_iff] at ha0; exact ha0.resolve_right (by positivity)
      linarith [sq_eq_zero_iff.mp this]
    have hexp_u : Complex.exp (Complex.I * (u j : ℂ)) = 1 := by
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      rw [show (u j : ℂ) = (k : ℂ) * (2 * Real.pi) by
          exact_mod_cast (show u j = (k : ℝ) * (2 * Real.pi) by linarith),
        show Complex.I * ((k : ℂ) * (2 * Real.pi)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hexp_τ : Complex.exp (Complex.I * (τExt τ m j : ℂ)) = r := by
      rw [show (τExt τ m j : ℂ) = (u j : ℂ) + (φ : ℂ) + (k₀ : ℂ) * (2 * Real.pi) by
          dsimp [u]; push_cast; ring, mul_add, mul_add, Complex.exp_add, Complex.exp_add, hexp_u,
        one_mul, show Complex.I * ((k₀ : ℂ) * (2 * Real.pi)) =
          (k₀ : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I k₀, mul_one]
      have h := Complex.norm_mul_exp_arg_mul_I r; rw [mul_comm (φ : ℂ) Complex.I] at h
      simp only [ρ, hρ1, Complex.ofReal_one, one_mul] at h; exact h
    rcases eq_or_ne j 0 with rfl | hj_ne0
    · apply hne m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
      rw [τExt_zero] at hexp_τ; push_cast at hexp_τ
      rw [mul_sub, Complex.exp_sub, show Complex.I * (2 * (Real.pi : ℂ)) =
        2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, div_one] at hexp_τ; exact hexp_τ
    · rcases eq_or_ne j (m + 1) with rfl | hj_nem1
      · apply hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
        rw [τExt_succ_self] at hexp_τ; push_cast at hexp_τ
        rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
          2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one] at hexp_τ
        exact hexp_τ
      · rcases Finset.mem_Icc.mp hj with ⟨_, hjm1⟩
        have hj_icc : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        apply hne j hj_icc; rwa [τExt_of_mem_Icc hj_icc] at hexp_τ
  have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), sinLogKernel a (t - φ)) =
      ∑ j ∈ Finset.Icc 1 m, ∫ x in u j..u (j + 1), sinLogKernel a x := by
    rw [sum_Icc_intervalIntegral (sinLogKernel a) u hm
      (fun j _ ↦ intervalIntegrable_sinLogKernel ha_nonneg _ _), hum1,
      intervalIntegral_sinLogKernel_shift ha_nonneg (u 1)]
    have hc := intervalIntegral.integral_comp_sub_right (fun x ↦ sinLogKernel a x) φ
      (a := 0) (b := 2 * Real.pi)
    rw [show 2 * Real.pi - φ = (0 - φ) + 2 * Real.pi by ring,
      intervalIntegral_sinLogKernel_shift ha_nonneg (0 - φ)] at hc
    simpa [sub_eq_add_neg] using hc
  rw [hint_eq]; simp_rw [← hu_step, ← hu_val]
  exact trapErr_sum_le ha_nonneg hδ hm hu_mono hu1_ge hu1_lt hum1 hu_mesh hu_no_zero
/-! ### 4. Full-Circle Logarithmic Quadrature Sieve (Lemma 3.2) -/
private lemma multiset_sum_map_comm {ι : Type*} (s : Finset ι) (M : Multiset ℂ) (f : ι → ℂ → ℝ) :
    ∑ j ∈ s, (M.map fun r ↦ f j r).sum = (M.map fun r ↦ ∑ j ∈ s, f j r).sum := by
  induction M using Multiset.induction_on with
  | empty => simp | cons a t ih => simp [Finset.sum_add_distrib, ih]
private lemma multiset_sum_map_le {M : Multiset ℂ} {f g : ℂ → ℝ} (h : ∀ r ∈ M, f r ≤ g r) :
    (M.map f).sum ≤ (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih fun _ hr ↦ h _ (Multiset.mem_cons_of_mem hr))
private lemma multiset_sum_map_add_const (M : Multiset ℂ) (f : ℂ → ℝ) (c : ℝ) :
    (M.map fun r ↦ f r + c).sum = (M.map f).sum + (M.card : ℝ) * c := by
  induction M using Multiset.induction_on with
  | empty => simp | cons a t ih => simp [Nat.cast_add, ih]; ring
private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]
/-- Explicit `9 A` full-circle logarithmic quadrature bound for complex polynomials (Lemma 3.2). -/
theorem fullCircle_log_quadrature_bound_nine_mul_complex {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {A : ℝ} (hA : 0 < A) (P : ℂ[X]) (hdeg : P.natDegree ≤ N) (τ : ℕ → ℝ)
    (hτ : MonotoneOn τ (Set.Icc 1 m)) (hτ1 : 0 < τ 1) (hτm : τ m ≤ 2 * Real.pi)
    (hmesh : meshFullCircle τ m ≤ A / N)
    (hne : ∀ j ∈ Finset.Icc 1 m, P.eval (Complex.exp (Complex.I * τ j)) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
        Real.log ‖P.eval (Complex.exp (Complex.I * τ j))‖ ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) + 9 * A := by
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h1 := hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩); simp [h0] at h1
  have hδ : 0 < A / N := div_pos hA (Nat.cast_pos.mpr (by omega))
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let w : ℕ → ℝ := fun j ↦ (τExt τ m (j + 1) - τExt τ m (j - 1)) / 2
  have hlhs_roots : ∑ j ∈ Finset.Icc 1 m, w j * Real.log ‖P.eval (Complex.exp (Complex.I * τ j))‖ =
      2 * Real.pi * Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r ↦ ∑ j ∈ Finset.Icc 1 m,
        w j * Real.log ‖Complex.exp (Complex.I * τ j) - r‖).sum := by
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        w j * Real.log ‖P.eval (Complex.exp (Complex.I * τ j))‖ = w j * Real.log ‖P.leadingCoeff‖ +
          (P.roots.map fun r ↦ w j * Real.log ‖Complex.exp (Complex.I * τ j) - r‖).sum :=
      fun j hj ↦ by
        have hev : P.eval (Complex.exp (Complex.I * τ j)) =
            P.leadingCoeff * (P.roots.map fun r ↦ Complex.exp (Complex.I * τ j) - r).prod := by
          conv_lhs => rw [hsplit]; simp [Polynomial.eval_multiset_prod]
        have hprod_ne : (P.roots.map fun r ↦ Complex.exp (Complex.I * τ j) - r).prod ≠ 0 := by
          have h1 := hne j hj; rw [hev, mul_ne_zero_iff] at h1; exact h1.2
        rw [hev, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr hlc_ne) (norm_ne_zero_iff.mpr hprod_ne),
          norm_multiset_prod_complex, Multiset.map_map, Real.log_multiset_prod]
        · simp [mul_add, Multiset.sum_map_mul_left]
        · intro x hx; rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
          rw [Function.comp_apply, norm_ne_zero_iff]; intro hsub
          exact hprod_ne (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, hsub⟩))
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fullCircle_weights_eq_two_pi τ hm, multiset_sum_map_comm]
  have hrhs_roots :
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) =
      2 * Real.pi * Real.log ‖P.leadingCoeff‖ + (P.roots.map fun r ↦
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - r‖).sum := by
    have hcirc : ∀ f : ℂ[X], (2 * Real.pi) * f.logMahlerMeasure =
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖f.eval (Complex.exp (Complex.I * t))‖ := by
      intro f; rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [circleMap, mul_comm]
    rw [← hcirc P, P.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, mul_add]
    congr 1
    have hmap : P.roots.map (fun a : ℂ ↦ (2 * Real.pi) * log⁺ ‖a‖) = P.roots.map (fun r : ℂ ↦
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Complex.exp (Complex.I * t) - r‖) :=
      Multiset.map_congr rfl fun r _ ↦ by
        rw [← Polynomial.logMahlerMeasure_X_sub_C r, hcirc (X - C r)]; simp
    rw [← hmap, Multiset.sum_map_mul_left]
  change ∑ j ∈ Finset.Icc 1 m, w j * Real.log ‖P.eval (Complex.exp (Complex.I * τ j))‖ ≤ _
  rw [hlhs_roots, hrhs_roots]
  have hroots_sum : (P.roots.map fun r ↦ ∑ j ∈ Finset.Icc 1 m,
      w j * Real.log ‖Complex.exp (Complex.I * τ j) - r‖).sum ≤
      (P.roots.map fun r ↦ (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖Complex.exp (Complex.I * t) - r‖) + 9 * (A / N)).sum :=
    multiset_sum_map_le fun r hr ↦
      single_root_quadrature_excess_le r hm hτ hτ1 hτm hδ hmesh fun j hj heq ↦ hne j hj (by
        rw [hsplit, eval_mul, eval_multiset_prod,
          Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩,
            by simp [heq]⟩), mul_zero])
  rw [multiset_sum_map_add_const] at hroots_sum
  have hcard : (P.roots.card : ℝ) ≤ N := by exact_mod_cast (Polynomial.card_roots' P).trans hdeg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h9 : (P.roots.card : ℝ) * (9 * (A / N)) ≤ 9 * A :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
  linarith
/-- **Full-circle logarithmic quadrature sieve (Lemma 3.2, complex polynomials)**: `B = 9 * A`
depending only on `A`. -/
theorem exists_fullCircle_log_quadrature_bound_complex {A : ℝ} (hA : 0 < A) :
    ∃ B > 0, ∀ {N m : ℕ}, 1 ≤ N → 1 ≤ m → ∀ (P : ℂ[X]), P.natDegree ≤ N → ∀ (τ : ℕ → ℝ),
      MonotoneOn τ (Set.Icc 1 m) → 0 < τ 1 → τ m ≤ 2 * Real.pi → meshFullCircle τ m ≤ A / N →
      (∀ j ∈ Finset.Icc 1 m, P.eval (Complex.exp (Complex.I * τ j)) ≠ 0) →
      ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
          Real.log ‖P.eval (Complex.exp (Complex.I * τ j))‖ ≤
        (∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) + B :=
  ⟨9 * A, by positivity,
    fun {_ _} hN hm ↦ fullCircle_log_quadrature_bound_nine_mul_complex hN hm hA⟩
/-- **Full-circle logarithmic quadrature sieve (Lemma 3.2)**: `B = 9 * A` depending only on `A`,
for `P : ℝ[X]`. -/
theorem exists_fullCircle_log_quadrature_bound {A : ℝ} (hA : 0 < A) :
    ∃ B > 0, ∀ {N m : ℕ}, 1 ≤ N → 1 ≤ m → ∀ (P : ℝ[X]), P.natDegree ≤ N → ∀ (τ : ℕ → ℝ),
      MonotoneOn τ (Set.Icc 1 m) → 0 < τ 1 → τ m ≤ 2 * Real.pi → meshFullCircle τ m ≤ A / N →
      (∀ j ∈ Finset.Icc 1 m, (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j)) ≠ 0) →
      ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
          Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j))‖ ≤
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * t))‖) + B :=
  ⟨9 * A, by positivity, fun hN hm P hdeg τ hτ hτ1 hτm hmesh hne ↦
    fullCircle_log_quadrature_bound_nine_mul_complex hN hm hA (P.map (algebraMap ℝ ℂ))
      ((Polynomial.natDegree_map_le).trans hdeg) τ hτ hτ1 hτm hmesh hne⟩
/-- For every `A ≥ 1` (covering `A = 4π` in Theorem 2.1), `B = 9 A^2` holds in Lemma 3.2. -/
theorem fullCircle_log_quadrature_bound_nine_sq_of_one_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {A : ℝ} (hA : 1 ≤ A) (P : ℝ[X]) (hdeg : P.natDegree ≤ N) (τ : ℕ → ℝ)
    (hτ : MonotoneOn τ (Set.Icc 1 m)) (hτ1 : 0 < τ 1) (hτm : τ m ≤ 2 * Real.pi)
    (hmesh : meshFullCircle τ m ≤ A / N) (hne : ∀ j ∈ Finset.Icc 1 m,
      (P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j)) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 m, ((τExt τ m (j + 1) - τExt τ m (j - 1)) / 2) *
        Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * τ j))‖ ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(P.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * t))‖) + 9 * A ^ 2 := by
  have hbound := fullCircle_log_quadrature_bound_nine_mul_complex hN hm (by linarith : 0 < A)
    (P.map (algebraMap ℝ ℂ)) ((Polynomial.natDegree_map_le).trans hdeg) τ hτ hτ1 hτm hmesh hne
  nlinarith
end Papers.arxiv_1406_2233
