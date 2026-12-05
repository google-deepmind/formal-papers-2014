module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Polynomial.Norm
public import PaperLib.NumberTheory.Analytic.ErdosTuran
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Circle Root Discrepancy and Subarc Counting Bounds

This module formalizes the unit-circle logarithmic integrability helpers, the Fourier–Poisson
root-sum bound, and the Jensen–Erdős–Turán subarc root discrepancy estimate needed in Section 3 of
Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, lines 295–315).

## Main definitions

- `unitExp`, `unitExp_def`: the unit-circle exponential parameterization $t \mapsto e^{it}$.
- `angDist`, `angDist_def`: the $2\pi$-periodic angular distance
  $\mathrm{angDist}(\alpha, c) \in [0, \pi]$ between angles $\alpha$ and $c$.
- `distSubarc`, `distSubarc_def`: the angular distance from $\alpha$ to the $\delta/2$-padded
  subarc $[\omega_1 - \delta/2, \omega_2 + \delta/2]$.

## Main results

- `norm_unitExp`, `circleMap_zero_one_eq_unitExp`, `unitExp_add_int_mul_two_pi`: unit-modulus,
  circle-map compatibility, and $2\pi$-periodicity of `unitExp`.
- `sum_Icc_sub_eq`: telescoping sum identity over `Finset.Icc A B`.
- `roots_ne_zero`, `finite_unitExp_roots`, `log_eval_unitExp_eq`,
  `intervalIntegrable_log_eval_unitExp`, `two_le_ratio_of_circleSupNorm_one`: root nonvanishing,
  finiteness of unit-circle zeros on compact intervals, logarithmic factorization, interval
  integrability of $t \mapsto \log |P(e^{it})|$, and the lower bound $R \ge 2$ when
  $\|P\|_{\partial D} = 1$.
- `angDist_nonneg`, `angDist_le_pi`, `angDist_symm`, `angDist_add_two_pi_left`,
  `angDist_sub_two_pi_left`, `angDist_le_abs_sub`, `sin_half_ge_angDist`: bounds, symmetry,
  periodicity, and chord-arc comparison $|\sin(u/2)| \ge \mathrm{angDist}(u, 0)/\pi$.
- `distSubarc_nonneg`, `distSubarc_le_pi`, `distSubarc_le_angDist`, `card_roots_distSubarc_le`:
  properties of `distSubarc` and the Erdős–Turán subarc root concentration bound for complex
  polynomials normalized by $\|Q\|_{\partial D} = 1$.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

/-! ### 1. Unit-Circle Exponential and Polynomial Root Helpers -/

/-- The unit-circle exponential `t ↦ exp (I * t)`. -/
noncomputable def unitExp (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

/-- Unfolding equation for `unitExp`. -/
theorem unitExp_def (t : ℝ) : unitExp t = Complex.exp (Complex.I * t) := by rfl

/-- Every value `unitExp t` lies on the unit circle. -/
@[simp]
theorem norm_unitExp (t : ℝ) : ‖unitExp t‖ = 1 := by
  simp [unitExp, mul_comm Complex.I]

/-- Compatibility between `circleMap 0 1 t` and `unitExp t`. -/
theorem circleMap_zero_one_eq_unitExp (t : ℝ) : circleMap 0 1 t = unitExp t := by
  simp [circleMap, unitExp, mul_comm Complex.I]

/-- `unitExp` is `2 * π`-periodic with respect to integer multiples of `2 * π`. -/
theorem unitExp_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    unitExp (t + (k : ℝ) * (2 * Real.pi)) = unitExp t := by
  dsimp [unitExp]
  rw [show Complex.I * ((t + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (t : ℂ) + (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Telescoping sum identity `∑ j ∈ Finset.Icc A B, (f (j + 1) - f j) = f (B + 1) - f A`. -/
theorem sum_Icc_sub_eq (f : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ j ∈ Finset.Icc A B, (f (j + 1) - f j) = f (B + 1) - f A := by
  have h1 : ∀ k : ℕ, ∑ j ∈ Finset.Icc A (A + k), (f (j + 1) - f j) = f (A + k + 1) - f A := by
    intro k; induction k with
    | zero => simp
    | succ d ih => rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih]; ring
  rw [show B = A + (B - A) from (Nat.add_sub_of_le hAB).symm, h1 (B - A)]

/-- If `Q.coeff 0 ≠ 0`, then every root of `Q` is nonzero. -/
theorem roots_ne_zero {Q : ℂ[X]} (h0 : Q.coeff 0 ≠ 0) : ∀ r ∈ Q.roots, r ≠ 0 := by
  intro r hr rfl
  have hev0 := congrArg (Polynomial.eval (0 : ℂ)) (IsAlgClosed.splits Q).eq_prod_roots
  rw [← Polynomial.coeff_zero_eq_eval_zero, eval_mul, eval_multiset_prod,
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C 0, Multiset.mem_map.mpr ⟨0, hr, rfl⟩,
      by simp⟩), mul_zero] at hev0
  exact h0 hev0

/-- A nonzero polynomial has only finitely many zeros `t ∈ [a, b]` along `unitExp t`. -/
theorem finite_unitExp_roots {P : ℂ[X]} (hP0 : P ≠ 0) (a b : ℝ) :
    Set.Finite {t ∈ Set.Icc a b | P.eval (unitExp t) = 0} := by
  refine (Set.Finite.biUnion P.roots.toFinset.finite_toSet fun r _ ↦
    (Set.finite_Icc ⌊(a - r.arg) / (2 * Real.pi)⌋ ⌈(b - r.arg) / (2 * Real.pi)⌉).image
      (fun k : ℤ ↦ r.arg + (k : ℝ) * (2 * Real.pi))).subset ?_
  intro t ⟨⟨hta, htb⟩, hev⟩
  rw [(IsAlgClosed.splits P).eq_prod_roots, eval_mul, eval_C, eval_multiset_prod, mul_eq_zero,
    Multiset.prod_eq_zero_iff] at hev
  rcases hev with hlc0 | hp0_mem
  · exact absurd hlc0 (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  · rcases Multiset.mem_map.mp hp0_mem with ⟨p, hp, hp0⟩
    rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hp0
    refine Set.mem_iUnion₂.mpr ⟨r, Multiset.mem_toFinset.mpr hr, ?_⟩
    have hnorm1 : ‖r‖ = 1 := by
      have hn := congrArg norm hp0; rwa [norm_unitExp, eq_comm] at hn
    have harg_eq : Complex.exp (Complex.I * t) = Complex.exp (Complex.I * r.arg) := by
      have h := Complex.norm_mul_exp_arg_mul_I r
      rw [hnorm1, ofReal_one, one_mul, mul_comm (r.arg : ℂ) Complex.I] at h
      exact hp0.trans h.symm
    rcases Complex.exp_eq_exp_iff_exists_int.mp harg_eq with ⟨k, hk⟩
    have hreal : t = r.arg + (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    refine ⟨k, ⟨Int.floor_le_iff.mpr ?_, Int.le_ceil_iff.mpr ?_⟩, hreal.symm⟩
    · rw [div_lt_iff₀ Real.two_pi_pos]; linarith [Real.two_pi_pos]
    · rw [lt_div_iff₀ Real.two_pi_pos]; linarith [Real.two_pi_pos]

/-- Logarithmic root-product factorization for `Q.eval (unitExp t)` away from zeros. -/
theorem log_eval_unitExp_eq {N : ℕ} {Q : ℂ[X]} (hN_ne : Q.coeff N ≠ 0)
    (hnatDeg : Q.natDegree = N) {t : ℝ} (ht : Q.eval (unitExp t) ≠ 0) :
    Real.log ‖Q.eval (unitExp t)‖ =
      Real.log ‖Q.coeff N‖ + (Q.roots.map fun r ↦ Real.log ‖unitExp t - r‖).sum := by
  have hlc : Q.leadingCoeff = Q.coeff N := by rw [Polynomial.leadingCoeff, hnatDeg]
  have hev_prod : Q.eval (unitExp t) =
      Q.coeff N * (Q.roots.map fun r ↦ unitExp t - r).prod := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots, hlc]
    simp [Polynomial.eval_multiset_prod]
  have hprod_ne : (Q.roots.map fun r ↦ unitExp t - r).prod ≠ 0 := by
    rw [hev_prod, mul_ne_zero_iff] at ht; exact ht.2
  have hnorm_prod : ‖(Q.roots.map fun r ↦ unitExp t - r).prod‖ =
      (Q.roots.map fun r ↦ ‖unitExp t - r‖).prod := by
    induction Q.roots using Multiset.induction_on with
    | empty => simp
    | cons a t' ih => simp [ih]
  rw [hev_prod, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hN_ne) (norm_ne_zero_iff.mpr hprod_ne),
    hnorm_prod, Real.log_multiset_prod (fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      rw [norm_ne_zero_iff]; intro hsub
      exact hprod_ne (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, hsub⟩)))]
  congr 1
  induction Q.roots using Multiset.induction_on with
  | empty => simp
  | cons _ _ _ => simp

/-- Interval integrability of `t ↦ log ‖P.eval (unitExp t)‖` on any compact interval `[a, b]`. -/
theorem intervalIntegrable_log_eval_unitExp (P : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖P.eval (unitExp t)‖) volume a b := by
  have h0 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖P.eval (unitExp t)‖)
      volume 0 (2 * Real.pi) := by
    convert P.intervalIntegrable_mahlerMeasure using 2 with t
    rw [circleMap_zero_one_eq_unitExp]
  have hk_step : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ ↦ Real.log ‖P.eval (unitExp t)‖)
      volume ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := fun k ↦ by
    have hc := h0.comp_sub_right ((k : ℝ) * (2 * Real.pi))
    rw [zero_add, show 2 * Real.pi + (k : ℝ) * (2 * Real.pi) =
      ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] at hc
    refine hc.congr_ae (MeasureTheory.ae_restrict_of_ae (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp [Function.comp]
    have hsh : t - (k : ℝ) * (2 * Real.pi) = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hsh, unitExp_add_int_mul_two_pi]
  have hn_step : ∀ (k : ℤ) (n : ℕ),
      IntervalIntegrable (fun t : ℝ ↦ Real.log ‖P.eval (unitExp t)‖)
        volume ((k : ℝ) * (2 * Real.pi)) (((k + n : ℤ) : ℝ) * (2 * Real.pi)) := by
    intro k n; induction n with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      simpa [add_assoc] using hk_step (k + m)
  let k : ℤ := ⌊min a b / (2 * Real.pi)⌋
  let n : ℕ := (⌈max a b / (2 * Real.pi)⌉ - k).toNat + 1
  have hk_le : (k : ℝ) * (2 * Real.pi) ≤ min a b :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
  have hle_kn : max a b ≤ ((k + n : ℤ) : ℝ) * (2 * Real.pi) := by
    have : max a b / (2 * Real.pi) ≤ (k + n : ℤ) := by
      have hc := Int.le_ceil (max a b / (2 * Real.pi))
      have hkn : (⌈max a b / (2 * Real.pi)⌉ : ℝ) ≤ (k + n : ℤ) := by
        exact_mod_cast (show ⌈max a b / (2 * Real.pi)⌉ ≤ k + n by dsimp [n]; omega)
      linarith
    exact (div_le_iff₀ Real.two_pi_pos).mp this
  refine (hn_step k n).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
  · exact Set.mem_uIcc.mpr (Or.inl ⟨hk_le.trans (min_le_left _ _),
      (le_max_left _ _).trans hle_kn⟩)
  · exact Set.mem_uIcc.mpr (Or.inl ⟨hk_le.trans (min_le_right _ _),
      (le_max_right _ _).trans hle_kn⟩)

/-- For `Q` of degree `≤ N` with `1 ≤ N`, `‖Q‖_{∂D} = 1`, and `Q.coeff 0 * Q.coeff N ≠ 0`,
we have `2 ≤ ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))`. -/
theorem two_le_ratio_of_circleSupNorm_one {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]}
    (hQ_sup : Q.circleSupNorm = 1) (hdeg : Q.natDegree ≤ N)
    (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) :
    2 ≤ ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)) := by
  have hvisser : ‖Q.coeff 0‖ + ‖Q.coeff N‖ ≤ 1 := hQ_sup ▸
    Polynomial.norm_coeff_zero_add_norm_coeff_le_circleSupNorm hN
      (fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk))
  have hprod_pos : 0 < ‖Q.coeff 0 * Q.coeff N‖ := norm_pos_iff.mpr hcoeff
  have hprod_le : ‖Q.coeff 0 * Q.coeff N‖ ≤ 1 / 4 := by
    rw [norm_mul]
    have hsq : 4 * (‖Q.coeff 0‖ * ‖Q.coeff N‖) ≤ (‖Q.coeff 0‖ + ‖Q.coeff N‖) ^ 2 := by
      nlinarith [sq_nonneg (‖Q.coeff 0‖ - ‖Q.coeff N‖)]
    have hsum_sq : (‖Q.coeff 0‖ + ‖Q.coeff N‖) ^ 2 ≤ 1 := by
      nlinarith [hvisser, norm_nonneg (Q.coeff 0), norm_nonneg (Q.coeff N)]
    linarith
  have hsqrt_le : Real.sqrt ‖Q.coeff 0 * Q.coeff N‖ ≤ 1 / 2 := by
    have hhalf_sq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [hhalf_sq]; exact Real.sqrt_le_sqrt hprod_le
  rw [Real.rpow_neg hprod_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hprod_pos) hsqrt_le).trans_eq' (by norm_num)

/-! ### 2. Fourier–Poisson Root Sum Bound -/

private lemma sum_abs_log_norm_roots_eq {N : ℕ} {Q : ℂ[X]}
    (hdeg : Q.natDegree ≤ N) (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) :
    (Q.roots.map fun r ↦ |Real.log ‖r‖|).sum =
      2 * (Q.roots.map fun r ↦ log⁺ ‖r‖).sum + Real.log ‖Q.coeff N‖ - Real.log ‖Q.coeff 0‖ := by
  have h0 : Q.coeff 0 ≠ 0 := left_ne_zero_of_mul hcoeff
  have hN_ne : Q.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hnatDeg : Q.natDegree = N := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hN_ne)
  have hlc : Q.leadingCoeff = Q.coeff N := by rw [Polynomial.leadingCoeff, hnatDeg]
  have hroots_ne0 := roots_ne_zero h0
  have hcoeff0_eq : ‖Q.coeff 0‖ = ‖Q.coeff N‖ * (Q.roots.map norm).prod := by
    have hev0 := congrArg (fun p : ℂ[X] ↦ ‖p.eval 0‖) (IsAlgClosed.splits Q).eq_prod_roots
    rw [← Polynomial.coeff_zero_eq_eval_zero, eval_mul, eval_C, norm_mul, hlc,
      eval_multiset_prod, Multiset.map_map, Function.comp_def] at hev0
    have hmap : (Q.roots.map fun r ↦ (X - C r).eval (0 : ℂ)) = Q.roots.map (fun r ↦ -r) :=
      Multiset.map_congr rfl fun r _ ↦ by simp
    have hprod_norm : ‖(Q.roots.map fun r ↦ (X - C r).eval (0 : ℂ)).prod‖ =
        (Q.roots.map norm).prod := by
      rw [hmap]
      induction Q.roots using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, ih]
    rwa [hprod_norm] at hev0
  have hlog0 : Real.log ‖Q.coeff 0‖ =
      Real.log ‖Q.coeff N‖ + (Q.roots.map fun r ↦ Real.log ‖r‖).sum := by
    rw [hcoeff0_eq, Real.log_mul (norm_ne_zero_iff.mpr hN_ne) (fun hprod0 ↦ by
      rcases Multiset.prod_eq_zero_iff.mp hprod0 with hx0
      rcases Multiset.mem_map.mp hx0 with ⟨r, hr, hr0⟩
      exact hroots_ne0 r hr (norm_eq_zero.mp hr0)), Real.log_multiset_prod (fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact norm_ne_zero_iff.mpr (hroots_ne0 r hr)), Multiset.map_map, Function.comp_def]
  have habs_id : (Q.roots.map fun r ↦ |Real.log ‖r‖|).sum =
      2 * (Q.roots.map fun r ↦ log⁺ ‖r‖).sum - (Q.roots.map fun r ↦ Real.log ‖r‖).sum := by
    have hpt : Q.roots.map (fun r ↦ |Real.log ‖r‖|) =
        Q.roots.map (fun r ↦ 2 * log⁺ ‖r‖ - Real.log ‖r‖) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr (hroots_ne0 r hr)
      rcases le_total 1 ‖r‖ with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1),
          Real.posLog_eq_log (by simpa [abs_of_nonneg hr_pos.le] using h1)]; ring
      · rw [abs_of_nonpos (Real.log_nonpos hr_pos.le h1),
          (Real.posLog_eq_zero_iff _).mpr (by simpa [abs_of_nonneg hr_pos.le] using h1)]; ring
    rw [hpt]
    induction Q.roots using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  linarith

private lemma sum_abs_log_norm_roots_le {N : ℕ} {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1)
    (hdeg : Q.natDegree ≤ N) (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) :
    (Q.roots.map fun r ↦ |Real.log ‖r‖|).sum ≤
      2 * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) := by
  have h0 : Q.coeff 0 ≠ 0 := left_ne_zero_of_mul hcoeff
  have hN_ne : Q.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at h0
  have hnatDeg : Q.natDegree = N := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hN_ne)
  have hlc : Q.leadingCoeff = Q.coeff N := by rw [Polynomial.leadingCoeff, hnatDeg]
  have hmahler_le : Q.logMahlerMeasure ≤ 0 := by
    have hm := Q.mahlerMeasure_le_circleSupNorm; rw [hQ_sup] at hm
    have hm_pos : 0 < Q.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hQ0
    rw [Q.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_nonpos hm_pos.le hm
  have hmahler_eq := Q.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots
  rw [hlc] at hmahler_eq
  have habs_eq := sum_abs_log_norm_roots_eq hdeg hcoeff
  have hlogR : 2 * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) =
      -(Real.log ‖Q.coeff 0‖ + Real.log ‖Q.coeff N‖) := by
    rw [Real.log_rpow (norm_pos_iff.mpr hcoeff), norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr hN_ne)]; ring
  linarith

private lemma integral_cos_mul_cos_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) * Real.cos ((k : ℝ) * t) =
      if m = k then Real.pi else 0 := by
  by_cases hmk : m = k
  · subst hmk; simp only [↓reduceIte]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * (m : ℝ) * t) / (4 * (m : ℝ))
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Real.cos ((m : ℝ) * t) * Real.cos ((m : ℝ) * t)) t := fun t _ ↦ by
      refine (((hasDerivAt_id t).div_const 2).add
        (((Real.hasDerivAt_sin (2 * (m : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (2 * (m : ℝ)))).div_const
          (4 * (m : ℝ)))).congr_deriv ?_
      rw [mul_assoc, Real.cos_two_mul]; field_simp [hm_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]
    have hsin0 : Real.sin (2 * (m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show 2 * (m : ℝ) * (2 * Real.pi) = ((4 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (4 * m)
    simp [hsin0]
  · simp only [hmk, ↓reduceIte]
    have hne_sub : (m : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmk)
    have hne_add : (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun t ↦
      Real.sin (((m : ℝ) + (k : ℝ)) * t) / (2 * ((m : ℝ) + (k : ℝ))) +
        Real.sin (((m : ℝ) - (k : ℝ)) * t) / (2 * ((m : ℝ) - (k : ℝ)))
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Real.cos ((m : ℝ) * t) * Real.cos ((k : ℝ) * t)) t := fun t _ ↦ by
      have hd1 := ((Real.hasDerivAt_sin (((m : ℝ) + (k : ℝ)) * t)).comp t
        ((hasDerivAt_id t).const_mul ((m : ℝ) + (k : ℝ)))).div_const (2 * ((m : ℝ) + (k : ℝ)))
      have hd2 := ((Real.hasDerivAt_sin (((m : ℝ) - (k : ℝ)) * t)).comp t
        ((hasDerivAt_id t).const_mul ((m : ℝ) - (k : ℝ)))).div_const (2 * ((m : ℝ) - (k : ℝ)))
      refine (hd1.add hd2).congr_deriv ?_
      have hsum : Real.cos (((m : ℝ) + (k : ℝ)) * t) + Real.cos (((m : ℝ) - (k : ℝ)) * t) =
          2 * Real.cos ((m : ℝ) * t) * Real.cos ((k : ℝ) * t) := by
        rw [show ((m : ℝ) + (k : ℝ)) * t = (m : ℝ) * t + (k : ℝ) * t by ring,
          show ((m : ℝ) - (k : ℝ)) * t = (m : ℝ) * t - (k : ℝ) * t by ring,
          Real.cos_add, Real.cos_sub]; ring
      simp only [mul_one]
      rw [mul_div_mul_right _ 2 hne_add, mul_div_mul_right _ 2 hne_sub, ← add_div, hsum]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [F]
    have hsin1 : Real.sin (((m : ℝ) + (k : ℝ)) * (2 * Real.pi)) = 0 := by
      rw [show ((m : ℝ) + (k : ℝ)) * (2 * Real.pi) = ((2 * (m + k) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (m + k))
    have hsin2 : Real.sin (((m : ℝ) - (k : ℝ)) * (2 * Real.pi)) = 0 := by
      rw [show ((m : ℝ) - (k : ℝ)) * (2 * Real.pi) =
          ((2 * ((m : ℤ) - (k : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * ((m : ℤ) - (k : ℤ)))
    simp [hsin1, hsin2]

private lemma integral_poisson_sub_one_mul_cos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) - 1) * Real.cos ((k : ℝ) * t)) =
      2 * ρ ^ k * Real.pi := by
  have hseries : ∀ t : ℝ,
      HasSum (fun n : ℕ ↦ 2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t))
        ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) - 1) := by
    intro t; let z : ℂ := (ρ : ℂ) * unitExp t
    have hz_norm : ‖z‖ < 1 := by
      simpa [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, norm_unitExp] using hρ1
    have hre_raw := (Complex.reCLM.hasSum
      ((hasSum_geometric_of_norm_lt_one hz_norm).mul_left z)).const_smul (2 : ℝ)
    have hre : HasSum (fun n : ℕ ↦ 2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t))
        (2 * (z * (1 - z)⁻¹).re) := by
      simp only [smul_eq_mul, Complex.reCLM_apply] at hre_raw
      convert hre_raw using 1; ext n
      rw [← pow_succ']
      simp only [z, unitExp, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul,
        show ((n + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ)) =
          ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]; ring
    have hlim : 2 * (z * (1 - z)⁻¹).re =
        (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) - 1 := by
      have hden_pos : 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos t := by
        nlinarith [Real.cos_le_one t, sq_nonneg (1 - ρ)]
      have hz_re : z.re = ρ * Real.cos t := by
        simp [z, unitExp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have hz_im : z.im = ρ * Real.sin t := by
        simp [z, unitExp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hnorm_sq : Complex.normSq (1 - z) = 1 + ρ ^ 2 - 2 * ρ * Real.cos t := by
        rw [Complex.normSq_apply]; simp [sub_re, sub_im, hz_re, hz_im]
        linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq t
      rw [← div_eq_mul_inv, Complex.div_re, hnorm_sq, sub_re, sub_im, one_re, one_im,
        hz_re, hz_im]
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      field_simp [hden_pos.ne']; nlinarith [hsc]
    exact hlim ▸ hre
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hint_eq : ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) - 1) * Real.cos ((k : ℝ) * t) =
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑' n : ℕ, (2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) *
          Real.cos ((k : ℝ) * t) :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ ((hseries t).mul_right _).tsum_eq.symm)
  rw [hint_eq, MeasureTheory.integral_tsum]
  · have hterm_int : ∀ n : ℕ, ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) * Real.cos ((k : ℝ) * t) =
        if n = k - 1 then 2 * ρ ^ k * Real.pi else 0 := fun n ↦ by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hpull : ∫ t in (0 : ℝ)..(2 * Real.pi),
          (2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) * Real.cos ((k : ℝ) * t) =
          (2 * ρ ^ (n + 1)) * ∫ t in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((n + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hpull, integral_cos_mul_cos_eq (by omega) hk]
      simp only [show (n + 1 = k) ↔ (n = k - 1) by omega]
      split_ifs with hnk
      · have hk_eq : n + 1 = k := by omega
        subst hk_eq; ring
      · simp
    simp_rw [hterm_int]; rw [tsum_ite_eq]
  · intro n; exact (Continuous.aestronglyMeasurable (by continuity))
  · have hbound_n : ∀ n : ℕ,
        ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)‖ₑ ≤
          ENNReal.ofReal ((2 * Real.pi) * (2 * ρ ^ (n + 1))) := fun n ↦ by
      have hpt : ∀ t : ℝ,
          ‖2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)‖ₑ ≤
            ENNReal.ofReal (2 * ρ ^ (n + 1)) := fun t ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |2 * ρ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) * Real.cos ((k : ℝ) * t)|
          _ = (2 * ρ ^ (n + 1)) *
              (|Real.cos (((n + 1 : ℕ) : ℝ) * t)| * |Real.cos ((k : ℝ) * t)|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ρ ^ (n + 1)), mul_assoc]
          _ ≤ (2 * ρ ^ (n + 1)) * (1 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
                zero_le_one) (by positivity)
          _ = 2 * ρ ^ (n + 1) := by ring
      refine (MeasureTheory.setLIntegral_mono' measurableSet_Ioc (fun t _ ↦ hpt t)).trans_eq ?_
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    refine ne_of_lt ((tsum_le_tsum hbound_n).trans_lt ?_)
    · have hsum_r : Summable (fun n : ℕ ↦ (2 * Real.pi) * (2 * ρ ^ (n + 1))) :=
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * Real.pi * ρ)).congr
          fun n ↦ by rw [pow_succ']; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r]
      exact ENNReal.ofReal_lt_top

private lemma integral_log_norm_sub_real_mul_cos_of_lt_one {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp t - (r₀ : ℂ)‖ * Real.cos ((k : ℝ) * t) = -(r₀ ^ k / (k : ℝ)) * Real.pi := by
  have hlog_sq : ∀ t : ℝ,
      2 * Real.log ‖unitExp t - (r₀ : ℂ)‖ = Real.log (1 + r₀ ^ 2 - 2 * r₀ * Real.cos t) :=
    fun t ↦ by
      have hden_pos : 0 < 1 + r₀ ^ 2 - 2 * r₀ * Real.cos t := by
        nlinarith [Real.cos_le_one t, sq_nonneg (1 - r₀)]
      have hnorm_sq : ‖unitExp t - (r₀ : ℂ)‖ ^ 2 = 1 + r₀ ^ 2 - 2 * r₀ * Real.cos t := by
        rw [Complex.sq_norm, Complex.normSq_apply, unitExp, mul_comm Complex.I (t : ℂ)]
        simp only [sub_re, exp_ofReal_mul_I_re, ofReal_re, sub_im, exp_ofReal_mul_I_im, ofReal_im,
          sub_zero]; linear_combination Real.sin_sq_add_cos_sq t
      have hpos_n : 0 < ‖unitExp t - (r₀ : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; linarith
      rw [← Real.log_rpow hpos_n (2 : ℝ), show ‖unitExp t - (r₀ : ℂ)‖ ^ (2 : ℝ) =
        ‖unitExp t - (r₀ : ℂ)‖ ^ (2 : ℕ) from Real.rpow_two _, hnorm_sq]
  have hftc_ρ : ∀ t : ℝ, Real.log (1 + r₀ ^ 2 - 2 * r₀ * Real.cos t) =
      ∫ ρ in (0 : ℝ)..r₀,
        (2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) := fun t ↦ by
    have hden : ∀ ρ ∈ Set.uIcc (0 : ℝ) r₀, 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos t := fun ρ hρ ↦ by
      rw [Set.uIcc_of_le hr0] at hρ
      nlinarith [Real.cos_le_one t, sq_nonneg (1 - ρ), hρ.1, hρ.2]
    have hcont : ContinuousOn (fun ρ : ℝ ↦
        (2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) (Set.uIcc 0 r₀) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun ρ hρ ↦ (hden ρ hρ).ne'
    have hderiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) r₀,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2 - 2 * s * Real.cos t))
          ((2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) ρ := fun ρ hρ ↦ by
      have hp := hden ρ hρ
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 - 2 * s * Real.cos t)
          (2 * ρ - 2 * Real.cos t) ρ := by
        refine (((hasDerivAt_const ρ 1).add (hasDerivAt_pow 2 ρ)).sub
          (((hasDerivAt_id ρ).const_mul 2).mul_const (Real.cos t))).congr_deriv ?_
        simp
      exact ((Real.hasDerivAt_log hp.ne').comp ρ hpoly).congr_deriv (by
        rw [inv_mul_eq_div])
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp at h1; exact h1.symm
  have hinner : ∀ ρ ∈ Set.Icc (0 : ℝ) r₀,
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) * Real.cos ((k : ℝ) * t) =
        -2 * ρ ^ (k - 1) * Real.pi := by
    intro ρ hρ; by_cases hρ_zero : ρ = 0
    · subst hρ_zero; simp only [mul_zero, zero_sub]
      rw [intervalIntegral.integral_congr (fun t _ ↦ by
          have hid0 : (-(2 * Real.cos t) / (1 + 0 ^ 2 - 0 * Real.cos t)) * Real.cos ((k : ℝ) * t) =
              (-2 : ℝ) * (Real.cos ((1 : ℕ) * t) * Real.cos ((k : ℝ) * t)) := by
            simp; ring
          exact hid0),
        intervalIntegral.integral_const_mul, integral_cos_mul_cos_eq le_rfl hk]
      rcases eq_or_ne k 1 with rfl | hk1; · simp
      · simp [Ne.symm hk1, zero_pow (by omega : k - 1 ≠ 0)]
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ_zero)
      have hid : ∀ t : ℝ,
          ((2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) * Real.cos ((k : ℝ) * t) =
            (-1 / ρ) * (((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t) - 1) *
              Real.cos ((k : ℝ) * t)) := fun t ↦ by
        have hp : 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos t := by
          nlinarith [Real.cos_le_one t, sq_nonneg (1 - ρ), hρ.1, hρ.2]
        field_simp [hp.ne', hρ_pos.ne']; ring
      rw [intervalIntegral.integral_congr (fun t _ ↦ hid t), intervalIntegral.integral_const_mul,
        integral_poisson_sub_one_mul_cos hρ.1 (lt_of_le_of_lt hρ.2 hr1) hk,
        show ρ ^ k = ρ * ρ ^ (k - 1) by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
      field_simp [hρ_pos.ne']
  have hswap : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log (1 + r₀ ^ 2 - 2 * r₀ * Real.cos t) * Real.cos ((k : ℝ) * t) =
      ∫ ρ in (0 : ℝ)..r₀, ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) *
          Real.cos ((k : ℝ) * t) := by
    rw [intervalIntegral.integral_congr fun t _ ↦ by
      rw [hftc_ρ t, ← intervalIntegral.integral_mul_const]]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le hr0]
    simp_rw [intervalIntegral.integral_of_le hr0,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine (MeasureTheory.integral_integral_swap (f := fun ρ t ↦
      ((2 * ρ - 2 * Real.cos t) / (1 + ρ ^ 2 - 2 * ρ * Real.cos t)) *
        Real.cos ((k : ℝ) * t)) ?_).symm
    have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦
        ((2 * p.1 - 2 * Real.cos p.2) / (1 + p.1 ^ 2 - 2 * p.1 * Real.cos p.2)) *
          Real.cos ((k : ℝ) * p.2)) (Set.Icc 0 r₀ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      refine (ContinuousOn.div
        ((continuous_const.mul continuous_fst).sub
          (continuous_const.mul (Real.continuous_cos.comp continuous_snd))).continuousOn
        ((continuous_const.add (continuous_fst.pow 2)).sub
          ((continuous_const.mul continuous_fst).mul
            (Real.continuous_cos.comp continuous_snd))).continuousOn
        fun p hp ↦ ?_).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn
      have hρ := (Set.mem_prod.mp hp).1
      have hpos : 0 < 1 + p.1 ^ 2 - 2 * p.1 * Real.cos p.2 := by
        nlinarith [Real.cos_le_one p.2, sq_nonneg (1 - p.1), hρ.1, hρ.2]
      exact hpos.ne'
    have hc : IsCompact (Set.Icc (0 : ℝ) r₀ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hcont_on.integrableOn_compact hc).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have houter : ∫ ρ in (0 : ℝ)..r₀, (-2 * ρ ^ (k - 1) * Real.pi) =
      -2 * (r₀ ^ k / (k : ℝ)) * Real.pi := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let G : ℝ → ℝ := fun ρ ↦ -2 * (ρ ^ k / (k : ℝ)) * Real.pi
    have hG : ∀ ρ ∈ Set.uIcc (0 : ℝ) r₀, HasDerivAt G (-2 * ρ ^ (k - 1) * Real.pi) ρ :=
      fun ρ _ ↦
        ((((hasDerivAt_pow k ρ).div_const (k : ℝ)).const_mul (-2 : ℝ)).mul_const
          Real.pi).congr_deriv (by field_simp [hk_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by continuity) _ _)]
    dsimp [G]; simp [zero_pow (by omega : k ≠ 0)]
  have h2_int : (2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp t - (r₀ : ℂ)‖ * Real.cos ((k : ℝ) * t) =
      -2 * (r₀ ^ k / (k : ℝ)) * Real.pi := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (fun t _ ↦ by
        rw [show 2 * (Real.log ‖unitExp t - (r₀ : ℂ)‖ * Real.cos ((k : ℝ) * t)) =
          (2 * Real.log ‖unitExp t - (r₀ : ℂ)‖) * Real.cos ((k : ℝ) * t) by ring, hlog_sq t]),
      hswap]
    exact (intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [Set.uIcc_of_le hr0] at hρ; exact hinner _ hρ).trans houter
  linarith

private lemma integral_log_norm_sub_one_mul_cos {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp t - 1‖ * Real.cos ((k : ℝ) * t) = -(1 / (k : ℝ)) * Real.pi := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_bounds : ∀ n : ℕ, 1 / 2 ≤ r n ∧ r n < 1 := fun n ↦ by
    dsimp [r]; have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (by linarith)
    exact ⟨by linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
    rw [sub_zero] at ht
    refine ht.congr fun n ↦ ?_
    dsimp [r]; push_cast; ring
  let F : ℕ → ℝ → ℝ := fun n t ↦ Real.log ‖unitExp t - (r n : ℂ)‖ * Real.cos ((k : ℝ) * t)
  let bound : ℝ → ℝ := fun t ↦ |Real.log ‖unitExp t - 1‖| + Real.log 4
  have hbound_int : Integrable bound (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    have hint0 := intervalIntegrable_log_eval_unitExp (X - 1 : ℂ[X]) 0 (2 * Real.pi)
    simp only [eval_sub, eval_X, eval_one] at hint0
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hint0
    exact hint0.norm.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hae_pts : ∀ᵐ t ∂volume, t ∉ ({(0 : ℝ), 2 * Real.pi} : Set ℝ) :=
    compl_mem_ae_iff.mpr (((Set.countable_singleton (0 : ℝ)).union
      (Set.countable_singleton (2 * Real.pi))).measure_zero volume)
  have hdom : ∀ n : ℕ,
      ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)), ‖F n t‖ ≤ bound t := by
    intro n; rcases hr_bounds n with ⟨hr_half, hr_lt1⟩
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_pts] with t ht hmem
    have hsin_ne : Real.sin (t / 2) ≠ 0 := by
      intro hs0; rcases Real.sin_eq_zero_iff.mp hs0 with ⟨m, hm⟩
      have hreal : t = (m : ℝ) * (2 * Real.pi) := by linarith
      have hm1 : m < 2 := by
        exact_mod_cast (show (m : ℝ) < 2 by nlinarith [hmem.2, Real.pi_pos])
      have hm2 : -1 < m := by
        exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [hmem.1, Real.pi_pos])
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact ht (by simp [hreal])
      · exact ht (by simp [hreal])
    have hcos_t : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have h1_eq : ‖unitExp t - 1‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, unitExp, mul_comm Complex.I (t : ℂ)]
      simp only [sub_re, exp_ofReal_mul_I_re, one_re, sub_im, exp_ofReal_mul_I_im, one_im, sub_zero]
      nlinarith [Real.sin_sq_add_cos_sq t]
    have h1_pos : 0 < ‖unitExp t - 1‖ := norm_pos_iff.mpr fun heq ↦ by
      rw [heq, norm_zero, zero_pow two_ne_zero] at h1_eq
      exact hsin_ne (sq_eq_zero_iff.mp (by linarith))
    have hrn_sq : ‖unitExp t - (r n : ℂ)‖ ^ 2 =
        (1 - r n) ^ 2 + 4 * r n * Real.sin (t / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, unitExp, mul_comm Complex.I (t : ℂ)]
      simp only [sub_re, exp_ofReal_mul_I_re, ofReal_re, sub_im, exp_ofReal_mul_I_im, ofReal_im,
        sub_zero]; nlinarith [Real.sin_sq_add_cos_sq t]
    have hrn_ge : (1 / 2) * ‖unitExp t - 1‖ ^ 2 ≤ ‖unitExp t - (r n : ℂ)‖ ^ 2 := by
      rw [hrn_sq, h1_eq]; nlinarith [sq_nonneg (1 - r n), sq_nonneg (Real.sin (t / 2))]
    have hrn_le : ‖unitExp t - (r n : ℂ)‖ ≤ 2 := by
      calc ‖unitExp t - (r n : ℂ)‖ ≤ ‖unitExp t‖ + ‖(r n : ℂ)‖ := norm_sub_le _ _
        _ = 1 + r n := by rw [norm_unitExp, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ 2 := by linarith
    have hrn_pos : 0 < ‖unitExp t - (r n : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hrn_ge; linarith [sq_pos_of_pos h1_pos]
    have hlog4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlog_abs : |Real.log ‖unitExp t - (r n : ℂ)‖| ≤ bound t := by
      rw [abs_le]; constructor
      · have h1 := Real.log_le_log (by positivity) hrn_ge
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos h1_pos).ne', Real.log_pow,
          Real.log_pow, Nat.cast_ofNat, one_div, Real.log_inv] at h1
        dsimp [bound]; linarith [neg_abs_le (Real.log ‖unitExp t - 1‖)]
      · have h1 := Real.log_le_log hrn_pos hrn_le
        dsimp [bound]; linarith [abs_nonneg (Real.log ‖unitExp t - 1‖)]
    change |Real.log ‖unitExp t - (r n : ℂ)‖ * Real.cos ((k : ℝ) * t)| ≤ bound t
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one ((k : ℝ) * t),
      abs_nonneg (Real.cos ((k : ℝ) * t)), abs_nonneg (Real.log ‖unitExp t - (r n : ℂ)‖)]
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)),
      Filter.Tendsto (fun n ↦ F n t) Filter.atTop
        (nhds (Real.log ‖unitExp t - 1‖ * Real.cos ((k : ℝ) * t))) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_pts] with t ht hmem
    have hne1 : unitExp t - 1 ≠ 0 := by
      intro heq; rcases Complex.exp_eq_one_iff.mp (sub_eq_zero.mp heq) with ⟨m, hm⟩
      have hreal : t = (m : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hm
      have hm1 : m < 2 := by
        exact_mod_cast (show (m : ℝ) < 2 by nlinarith [hmem.2, Real.pi_pos])
      have hm2 : -1 < m := by
        exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [hmem.1, Real.pi_pos])
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact ht (by simp [hreal])
      · exact ht (by simp [hreal])
    exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hne1)).tendsto.comp
      ((((continuous_const.sub Complex.continuous_ofReal).norm).continuousAt.tendsto).comp
        hr_tendsto)).mul_const _
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n)
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := fun n ↦
    ((Real.measurable_log.comp (((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub
        continuous_const).norm.measurable)).mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
  have ht_int := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hdom) hbound_int hlim
  have hval : ∀ n : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), F n t = -(r n ^ k / (k : ℝ)) * Real.pi :=
    fun n ↦ by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_log_norm_sub_real_mul_cos_of_lt_one (by linarith [(hr_bounds n).1])
        (hr_bounds n).2 hk
  simp_rw [hval] at ht_int
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact tendsto_nhds_unique ht_int
    (by simpa using (((hr_tendsto.pow k).div_const (k : ℝ)).neg.mul_const Real.pi))

private lemma integral_log_norm_sub_complex_mul_cos {r : ℂ} (hr0 : r ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp t - r‖ * Real.cos ((k : ℝ) * (t - φ)) =
      -(min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) / (k : ℝ)) * Real.pi * Real.cos ((k : ℝ) * (r.arg - φ)) := by
  set ρ : ℝ := ‖r‖; set α : ℝ := r.arg; have hρ_pos : 0 < ρ := norm_pos_iff.mpr hr0
  have hint_a : ∀ (a : ℂ) (ψ : ℝ), IntervalIntegrable
      (fun t : ℝ ↦ Real.log ‖unitExp t - a‖ * Real.cos ((k : ℝ) * (t - ψ)))
      volume 0 (2 * Real.pi) := fun a ψ ↦ by
    have h := intervalIntegrable_log_eval_unitExp (X - C a : ℂ[X]) 0 (2 * Real.pi)
    simp only [eval_sub, eval_X, eval_C] at h
    exact h.mul_continuousOn
      (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hreal_int : ∫ u in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.cos ((k : ℝ) * u) =
      -(min (ρ ^ k) (ρ⁻¹ ^ k) / (k : ℝ)) * Real.pi := by
    rcases lt_trichotomy ρ 1 with hlt | heq | hgt
    · rw [min_eq_left
        (pow_le_pow_left₀ hρ_pos.le (hlt.le.trans ((one_le_inv₀ hρ_pos).mpr hlt.le)) k)]
      exact integral_log_norm_sub_real_mul_cos_of_lt_one hρ_pos.le hlt hk
    · simp [heq, integral_log_norm_sub_one_mul_cos hk]
    · have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      rw [min_eq_right (pow_le_pow_left₀ (by positivity) (hinv_lt.le.trans hgt.le) k)]
      have hlog_inv : ∀ u : ℝ,
          Real.log ‖unitExp u - (ρ : ℂ)‖ =
            Real.log ρ + Real.log ‖unitExp u - ((ρ⁻¹ : ℝ) : ℂ)‖ := fun u ↦ by
        have hnorm_eq : ‖unitExp u - (ρ : ℂ)‖ = ρ * ‖unitExp u - ((ρ⁻¹ : ℝ) : ℂ)‖ := by
          have h1 : unitExp u - (ρ : ℂ) =
              -(ρ : ℂ) * unitExp u *
                (Complex.exp (-Complex.I * (u : ℂ)) - ((ρ⁻¹ : ℝ) : ℂ)) := by
            dsimp [unitExp]
            rw [mul_sub, mul_assoc (-(ρ : ℂ)), ← Complex.exp_add,
              show Complex.I * (u : ℂ) + -Complex.I * (u : ℂ) = 0 by ring, Complex.exp_zero,
              mul_one]
            have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
            push_cast
            rw [neg_mul, neg_mul, sub_neg_eq_add, mul_right_comm (ρ : ℂ) _ (ρ : ℂ)⁻¹,
              mul_inv_cancel₀ hρC, one_mul, add_comm, sub_eq_add_neg]
          have hconj : ‖Complex.exp (-Complex.I * (u : ℂ)) - ((ρ⁻¹ : ℝ) : ℂ)‖ =
              ‖unitExp u - ((ρ⁻¹ : ℝ) : ℂ)‖ := by
            rw [← norm_star]; congr 1
            simp [unitExp, star_sub, ← Complex.exp_conj, Complex.conj_ofReal]
          rw [h1, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            norm_unitExp, mul_one, hconj]
        have hu0 : unitExp u - ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := fun heq ↦ by
          have hn := congrArg norm (sub_eq_zero.mp heq)
          rw [norm_unitExp, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
          linarith
        rw [hnorm_eq, Real.log_mul hρ_pos.ne' (norm_ne_zero_iff.mpr hu0)]
      have hzero_cos :
          ∫ u in (0 : ℝ)..(2 * Real.pi), Real.log ρ * Real.cos ((k : ℝ) * u) = 0 := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        let F : ℝ → ℝ := fun u ↦ Real.log ρ * (Real.sin ((k : ℝ) * u) / (k : ℝ))
        have hF : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt F (Real.log ρ * Real.cos ((k : ℝ) * u)) u := fun u _ ↦
          ((((Real.hasDerivAt_sin ((k : ℝ) * u)).comp u
            ((hasDerivAt_id u).const_mul (k : ℝ))).div_const (k : ℝ)).const_mul _).congr_deriv
            (by field_simp [hk_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by continuity) _ _)]
        have hsin0 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
          rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_nat_mul_pi (2 * k)
        dsimp [F]; simp [hsin0]
      rw [intervalIntegral.integral_congr (fun u _ ↦ by rw [hlog_inv u, add_mul]),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by continuity) _ _)
          (by simpa using hint_a ((ρ⁻¹ : ℝ) : ℂ) 0),
        hzero_cos, zero_add,
        integral_log_norm_sub_real_mul_cos_of_lt_one (by positivity) hinv_lt hk]
  have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp t - r‖ * Real.cos ((k : ℝ) * (t - φ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.cos ((k : ℝ) * (u + (α - φ))) := by
    have hrot : ∀ t : ℝ,
        Real.log ‖unitExp t - r‖ = Real.log ‖unitExp (t - α) - (ρ : ℂ)‖ := fun t ↦ by
      have hr_pol : r = unitExp α * (ρ : ℂ) := by
        have h := Complex.norm_mul_exp_arg_mul_I r
        dsimp [unitExp]; rw [mul_comm (α : ℂ) Complex.I, mul_comm] at h; exact h.symm
      have hdiff : unitExp t - r = unitExp α * (unitExp (t - α) - (ρ : ℂ)) := by
        rw [hr_pol]; dsimp [unitExp]; rw [mul_sub, ← Complex.exp_add,
          show Complex.I * (α : ℂ) + Complex.I * ((t - α : ℝ) : ℂ) = Complex.I * (t : ℂ) by
            push_cast; ring]
      rw [hdiff, norm_mul, norm_unitExp, one_mul]
    rw [intervalIntegral.integral_congr (fun t _ ↦ by
      rw [hrot t, show (k : ℝ) * (t - φ) = (k : ℝ) * ((t - α) + (α - φ)) by ring])]
    have hc := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.cos ((k : ℝ) * (u + (α - φ))))
      α (a := 0) (b := 2 * Real.pi)
    have hper : Function.Periodic
        (fun u : ℝ ↦ Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.cos ((k : ℝ) * (u + (α - φ))))
        (2 * Real.pi) := fun u ↦ by
      dsimp only
      have hu2 : unitExp (u + 2 * Real.pi) = unitExp u := by
        simpa using unitExp_add_int_mul_two_pi u 1
      rw [hu2, show (k : ℝ) * (u + 2 * Real.pi + (α - φ)) =
        (k : ℝ) * (u + (α - φ)) + (k : ℕ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
    have hp_int := hper.intervalIntegral_add_eq (0 - α) 0
    rw [show 0 - α + 2 * Real.pi = 2 * Real.pi - α by ring, zero_add] at hp_int
    simpa [sub_eq_add_neg] using hc.trans hp_int
  have hodd_sin : ∫ u in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.sin ((k : ℝ) * u) = 0 := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.sin ((k : ℝ) * u))
      (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    have hneg : ∀ u : ℝ,
        Real.log ‖unitExp (2 * Real.pi - u) - (ρ : ℂ)‖ * Real.sin ((k : ℝ) * (2 * Real.pi - u)) =
        -(Real.log ‖unitExp u - (ρ : ℂ)‖ * Real.sin ((k : ℝ) * u)) := fun u ↦ by
      have hnorm_sym : ‖unitExp (2 * Real.pi - u) - (ρ : ℂ)‖ = ‖unitExp u - (ρ : ℂ)‖ := by
        have h1 : unitExp (2 * Real.pi - u) = Complex.exp (-Complex.I * (u : ℂ)) := by
          dsimp [unitExp]
          rw [show Complex.I * ((2 * Real.pi - u : ℝ) : ℂ) =
            (-Complex.I * (u : ℂ)) + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [h1, ← norm_star]; congr 1
        simp [unitExp, star_sub, ← Complex.exp_conj, Complex.conj_ofReal]
      have hsin_sym : Real.sin ((k : ℝ) * (2 * Real.pi - u)) = -Real.sin ((k : ℝ) * u) := by
        rw [show (k : ℝ) * (2 * Real.pi - u) = ((k : ℕ) : ℝ) * (2 * Real.pi) - (k : ℝ) * u by
          ring]
        exact Real.sin_nat_mul_two_pi_sub ((k : ℝ) * u) k
      rw [hnorm_sym, hsin_sym]; ring
    simp only [sub_self, sub_zero] at hc
    rw [intervalIntegral.integral_congr (fun u _ ↦ hneg u), intervalIntegral.integral_neg] at hc
    linarith
  have hint_ρ := intervalIntegrable_log_eval_unitExp (X - C (ρ : ℂ) : ℂ[X]) 0 (2 * Real.pi)
  simp only [eval_sub, eval_X, eval_C] at hint_ρ
  rw [hshift, intervalIntegral.integral_congr (fun u _ ↦ by
    rw [show (k : ℝ) * (u + (α - φ)) = (k : ℝ) * u + (k : ℝ) * (α - φ) by ring,
      Real.cos_add, mul_sub, ← mul_assoc, ← mul_assoc]),
    intervalIntegral.integral_sub
      ((hint_ρ.mul_continuousOn (by fun_prop)).mul_const _)
      ((hint_ρ.mul_continuousOn (by fun_prop)).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    hreal_int, hodd_sin, zero_mul, sub_zero]

private lemma norm_sum_roots_stdExp_le {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]}
    (hQ_sup : Q.circleSupNorm = 1) (hdeg : Q.natDegree ≤ N) (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖(Q.roots.map fun r ↦ CircleMethod.stdExp ((k : ℝ) * (r.arg / (2 * Real.pi)))).sum‖ ≤
      4 * (k : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) := by
  have h0 : Q.coeff 0 ≠ 0 := left_ne_zero_of_mul hcoeff
  have hN_ne : Q.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at h0
  have hnatDeg : Q.natDegree = N := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hN_ne)
  have hlc : Q.leadingCoeff = Q.coeff N := by rw [Polynomial.leadingCoeff, hnatDeg]
  have hroots_ne0 := roots_ne_zero h0
  set S : ℂ := (Q.roots.map fun r ↦ CircleMethod.stdExp ((k : ℝ) * (r.arg / (2 * Real.pi)))).sum
  set R : ℝ := ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))
  have hR_ge2 : 2 ≤ R := two_le_ratio_of_circleSupNorm_one hN hQ_sup hdeg hcoeff
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hS0 : S = 0
  · rw [hS0, norm_zero]; positivity
  let φ : ℝ := S.arg / (k : ℝ)
  have hS_norm : ‖S‖ = (Q.roots.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum := by
    have hS_eq : ‖S‖ = (S * Complex.exp (-Complex.I * (S.arg : ℂ))).re := by
      nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I S]
      rw [mul_assoc, ← Complex.exp_add,
        show (S.arg : ℂ) * Complex.I + -Complex.I * (S.arg : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one, Complex.ofReal_re]
    rw [hS_eq]; dsimp [S]
    have hmap_re : ∀ M : Multiset ℂ,
        ((M.map fun r ↦ CircleMethod.stdExp ((k : ℝ) * (r.arg / (2 * Real.pi)))).sum *
          Complex.exp (-Complex.I * (S.arg : ℂ))).re =
          (M.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum := by
      intro M; induction M using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, Complex.add_re, ih]
        congr 1; rw [CircleMethod.stdExp_def, ← Complex.exp_add,
          show 2 * Real.pi * Complex.I * (((k : ℝ) * (a.arg / (2 * Real.pi)) : ℝ) : ℂ) +
            -Complex.I * (S.arg : ℂ) = (((k : ℝ) * (a.arg - φ) : ℝ) : ℂ) * Complex.I by
            dsimp [φ]
            have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast; field_simp [hkC, hpiC]; ring,
          Complex.exp_ofReal_mul_I_re]
    exact hmap_re Q.roots
  have hcos_bound : ∀ φ : ℝ,
      (Q.roots.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum ≤ 4 * (k : ℝ) * Real.log R := by
    intro φ
    have hint_Q := intervalIntegrable_log_eval_unitExp Q 0 (2 * Real.pi)
    have hnonpos_int : ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖Q.eval (unitExp t)‖ * (1 - Real.cos ((k : ℝ) * (t - φ))) ≤ 0 := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun t _ ↦ ?_
      have hev_le : ‖Q.eval (unitExp t)‖ ≤ 1 := by
        rw [← hQ_sup]
        exact Polynomial.norm_eval_le_circleSupNorm_of_norm_eq_one (norm_unitExp t)
      have hcos_nn : 0 ≤ 1 - Real.cos ((k : ℝ) * (t - φ)) := by
        linarith [Real.cos_le_one ((k : ℝ) * (t - φ))]
      by_cases hev0 : Q.eval (unitExp t) = 0
      · simp [hev0]
      · exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) hev_le) hcos_nn
    have hmahler_split : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.log ‖Q.eval (unitExp t)‖ =
        (2 * Real.pi) * (Real.log ‖Q.coeff N‖ + (Q.roots.map fun r ↦ log⁺ ‖r‖).sum) := by
      have hm := Q.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots
      rw [hlc, Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul] at hm
      have h1 := congrArg ((2 * Real.pi) * ·) hm
      rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at h1
      convert h1 using 2; ext t; rw [circleMap_zero_one_eq_unitExp]
    have hroots_cos_split : ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖Q.eval (unitExp t)‖ * Real.cos ((k : ℝ) * (t - φ)) =
        (Q.roots.map fun r ↦
          -(min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) / (k : ℝ)) * Real.pi *
            Real.cos ((k : ℝ) * (r.arg - φ))).sum := by
      have hae_eq : ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖Q.eval (unitExp t)‖ * Real.cos ((k : ℝ) * (t - φ)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Real.log ‖Q.coeff N‖ * Real.cos ((k : ℝ) * (t - φ)) +
              (Q.roots.map fun r ↦ Real.log ‖unitExp t - r‖ *
                Real.cos ((k : ℝ) * (t - φ))).sum) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr
          ((finite_unitExp_roots hQ0 0 (2 * Real.pi)).countable.measure_zero volume)] with
          t ht hmem
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hmem
        have hev_ne : Q.eval (unitExp t) ≠ 0 :=
          fun hev0 ↦ ht ⟨Set.Ioc_subset_Icc_self hmem, hev0⟩
        rw [log_eval_unitExp_eq hN_ne hnatDeg hev_ne, add_mul]; congr 1
        induction Q.roots using Multiset.induction_on with
        | empty => simp
        | cons a t' ih => simp [add_mul, ih]
      have hzero_lc : ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.log ‖Q.coeff N‖ * Real.cos ((k : ℝ) * (t - φ)) = 0 := by
        let F : ℝ → ℝ := fun t ↦ Real.log ‖Q.coeff N‖ * (Real.sin ((k : ℝ) * (t - φ)) / (k : ℝ))
        have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt F (Real.log ‖Q.coeff N‖ * Real.cos ((k : ℝ) * (t - φ))) t := fun t _ ↦
          ((((Real.hasDerivAt_sin ((k : ℝ) * (t - φ))).comp t
            (((hasDerivAt_id t).sub_const φ).const_mul (k : ℝ))).div_const (k : ℝ)).const_mul
            _).congr_deriv (by field_simp [hk_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        dsimp [F]
        have hsin_per : Real.sin ((k : ℝ) * (2 * Real.pi - φ)) = Real.sin ((k : ℝ) * (0 - φ)) := by
          rw [show (k : ℝ) * (2 * Real.pi - φ) =
            (k : ℝ) * (0 - φ) + (k : ℕ) * (2 * Real.pi) by ring]
          exact Real.sin_add_nat_mul_two_pi ((k : ℝ) * (0 - φ)) k
        simp [hsin_per]
      have hint_r : ∀ r : ℂ, IntervalIntegrable
          (fun t : ℝ ↦ Real.log ‖unitExp t - r‖ * Real.cos ((k : ℝ) * (t - φ)))
          volume 0 (2 * Real.pi) := fun r ↦ by
        have h := intervalIntegrable_log_eval_unitExp (X - C r : ℂ[X]) 0 (2 * Real.pi)
        simp only [eval_sub, eval_X, eval_C] at h
        exact h.mul_continuousOn (by fun_prop)
      have hint_mult : ∀ M : Multiset ℂ, IntervalIntegrable
          (fun t : ℝ ↦ (M.map fun r ↦ Real.log ‖unitExp t - r‖ *
            Real.cos ((k : ℝ) * (t - φ))).sum) volume 0 (2 * Real.pi) := fun M ↦ by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons b s' ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (hint_r b).add ihs
      have hsum_int : ∀ M : Multiset ℂ, (∀ r ∈ M, r ≠ 0) →
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (M.map fun r ↦ Real.log ‖unitExp t - r‖ * Real.cos ((k : ℝ) * (t - φ))).sum =
            (M.map fun r ↦ -(min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) / (k : ℝ)) * Real.pi *
              Real.cos ((k : ℝ) * (r.arg - φ))).sum := by
        intro M hM; induction M using Multiset.induction_on with
        | empty => simp
        | cons a t' ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rw [intervalIntegral.integral_add (hint_r a) (hint_mult t'),
            integral_log_norm_sub_complex_mul_cos (hM a (Multiset.mem_cons_self _ _)) hk φ,
            ih fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr)]
      rw [hae_eq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (hint_mult Q.roots), hzero_lc, zero_add, hsum_int Q.roots hroots_ne0]
    rw [intervalIntegral.integral_congr (fun t _ ↦ by rw [mul_sub, mul_one]),
      intervalIntegral.integral_sub hint_Q (hint_Q.mul_continuousOn (by fun_prop)),
      hmahler_split, hroots_cos_split] at hnonpos_int
    have hrad_diff : ∀ r : ℂ, r ≠ 0 →
        1 - min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) ≤ (k : ℝ) * |Real.log ‖r‖| := by
      intro r hr0; have hp : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      have h1_sub : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 - x ^ k ≤ (k : ℝ) * (-Real.log x) :=
        fun x hx0 hx1 ↦ by
          have h1 : 1 - x ^ k ≤ (k : ℝ) * (1 - x) := by
            have hgeom := geom_sum₂_mul (1 : ℝ) x k
            simp only [one_pow, one_mul] at hgeom
            have hsum_le : ∑ i ∈ Finset.range k, x ^ (k - 1 - i) ≤ k := by
              calc ∑ i ∈ Finset.range k, x ^ (k - 1 - i)
                _ ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hx0.le hx1
                _ = k := by simp
            nlinarith
          nlinarith [Real.log_le_sub_one_of_pos hx0]
      rcases le_total 1 ‖r‖ with h1 | h1
      · have hinv_le : ‖r‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        rw [min_eq_right (pow_le_pow_left₀ (by positivity) (hinv_le.trans h1) k),
          abs_of_nonneg (Real.log_nonneg h1)]
        simpa [Real.log_inv] using h1_sub ‖r‖⁻¹ (by positivity) hinv_le
      · rw [min_eq_left (pow_le_pow_left₀ hp.le (h1.trans ((one_le_inv₀ hp).mpr h1)) k),
          abs_of_nonpos (Real.log_nonpos hp.le h1)]
        exact h1_sub ‖r‖ hp h1
    have hR_eq : 2 * Real.log R = -(Real.log ‖Q.coeff 0‖ + Real.log ‖Q.coeff N‖) := by
      dsimp [R]; rw [Real.log_rpow (norm_pos_iff.mpr hcoeff), norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr hN_ne)]; ring
    have hsum_abs_eq := sum_abs_log_norm_roots_eq hdeg hcoeff
    have hcos_weighted : (Q.roots.map fun r ↦
        min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) * Real.cos ((k : ℝ) * (r.arg - φ))).sum ≤
        2 * (k : ℝ) * (-Real.log ‖Q.coeff N‖ - (Q.roots.map fun r ↦ log⁺ ‖r‖).sum) := by
      have h1 : (Q.roots.map fun r ↦
          min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) * Real.cos ((k : ℝ) * (r.arg - φ))).sum *
          (Real.pi / (k : ℝ)) ≤
          (2 * Real.pi) * (-Real.log ‖Q.coeff N‖ - (Q.roots.map fun r ↦ log⁺ ‖r‖).sum) := by
        have hid_m : ∀ M : Multiset ℂ,
            (M.map fun r ↦ -(min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) / (k : ℝ)) * Real.pi *
              Real.cos ((k : ℝ) * (r.arg - φ))).sum =
            -((M.map fun r ↦ min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) *
                Real.cos ((k : ℝ) * (r.arg - φ))).sum * (Real.pi / (k : ℝ))) := fun M ↦ by
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a t' ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
        rw [hid_m] at hnonpos_int; linarith
      have hpi_div_pos : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos hk_pos
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpi_div_pos.le)
      rw [mul_assoc, mul_inv_cancel₀ hpi_div_pos.ne', mul_one] at h2
      refine h2.trans_eq ?_; field_simp [Real.pi_ne_zero]
    have hdiff_sum : (Q.roots.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum -
        (Q.roots.map fun r ↦ min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) * Real.cos ((k : ℝ) * (r.arg - φ))).sum ≤
        (k : ℝ) * (Q.roots.map fun r ↦ |Real.log ‖r‖|).sum := by
      have h_ind : ∀ M : Multiset ℂ, (∀ r ∈ M, r ≠ 0) →
          (M.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum -
            (M.map fun r ↦ min (‖r‖ ^ k) (‖r‖⁻¹ ^ k) * Real.cos ((k : ℝ) * (r.arg - φ))).sum ≤
            (k : ℝ) * (M.map fun r ↦ |Real.log ‖r‖|).sum := by
        intro M hM; induction M using Multiset.induction_on with
        | empty => simp
        | cons a t' ih =>
          have ha0 := hM a (Multiset.mem_cons_self _ _)
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 : Real.cos ((k : ℝ) * (a.arg - φ)) -
              min (‖a‖ ^ k) (‖a‖⁻¹ ^ k) * Real.cos ((k : ℝ) * (a.arg - φ)) ≤
              (1 - min (‖a‖ ^ k) (‖a‖⁻¹ ^ k)) := by
            have hnn : 0 ≤ 1 - min (‖a‖ ^ k) (‖a‖⁻¹ ^ k) := by
              rcases le_total 1 ‖a‖ with h1 | h1
              · rw [min_eq_right
                  (pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀ h1).trans h1) k)]
                linarith [pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1) (n := k)]
              · rw [min_eq_left
                  (pow_le_pow_left₀ (norm_nonneg a)
                    (h1.trans ((one_le_inv₀ (norm_pos_iff.mpr ha0)).mpr h1)) k)]
                linarith [pow_le_one₀ (norm_nonneg a) h1 (n := k)]
            nlinarith [Real.cos_le_one ((k : ℝ) * (a.arg - φ))]
          have h2 := hrad_diff a ha0
          have h3 := ih fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr)
          linarith
      exact h_ind Q.roots hroots_ne0
    rw [hsum_abs_eq] at hdiff_sum
    have h2k_le : (Q.roots.map fun r ↦ Real.cos ((k : ℝ) * (r.arg - φ))).sum ≤
        2 * (k : ℝ) * Real.log R := by
      have hid_cancel : 2 * (k : ℝ) *
          (-Real.log ‖Q.coeff N‖ - (Q.roots.map fun r ↦ log⁺ ‖r‖).sum) +
          (k : ℝ) * (2 * (Q.roots.map fun r ↦ log⁺ ‖r‖).sum + Real.log ‖Q.coeff N‖ -
            Real.log ‖Q.coeff 0‖) =
          (k : ℝ) * (2 * Real.log R) := by
        rw [hR_eq]; ring
      linarith
    have hklog_nn : 0 ≤ (k : ℝ) * Real.log R := mul_nonneg hk_pos.le hlogR_pos.le
    dsimp [R] at h2k_le hklog_nn ⊢; linarith
  rw [hS_norm]; exact hcos_bound φ

/-! ### 3. Angular Distance and Erdős–Turán Subarc Root Count -/

/-- Periodic angular distance `2 * π * distInt ((α - c) / (2 * π))` on `ℝ / 2πℤ`. -/
noncomputable def angDist (α c : ℝ) : ℝ :=
  2 * Real.pi * Real.distInt ((α - c) / (2 * Real.pi))

/-- Unfolding equation for `angDist`. -/
theorem angDist_def (α c : ℝ) :
    angDist α c = 2 * Real.pi * Real.distInt ((α - c) / (2 * Real.pi)) := by rfl

/-- `angDist α c` is nonnegative. -/
theorem angDist_nonneg (α c : ℝ) : 0 ≤ angDist α c :=
  mul_nonneg Real.two_pi_pos.le (Real.distInt_nonneg _)

/-- `angDist α c` is at most `π`. -/
theorem angDist_le_pi (α c : ℝ) : angDist α c ≤ Real.pi := by
  dsimp [angDist]; nlinarith [Real.distInt_le_half ((α - c) / (2 * Real.pi)), Real.pi_pos]

/-- `angDist` is symmetric in its two angle arguments. -/
theorem angDist_symm (α c : ℝ) : angDist α c = angDist c α := by
  dsimp [angDist]
  rw [show (α - c) / (2 * Real.pi) = -((c - α) / (2 * Real.pi)) by ring, Real.distInt_neg]

/-- `angDist` is invariant under shifting the first angle by `+2 * π`. -/
theorem angDist_add_two_pi_left (α c : ℝ) : angDist (α + 2 * Real.pi) c = angDist α c := by
  dsimp [angDist]
  rw [show (α + 2 * Real.pi - c) / (2 * Real.pi) = (α - c) / (2 * Real.pi) + (1 : ℤ) by
    field_simp [Real.two_pi_pos.ne']; ring, Real.distInt_add_intCast]

/-- `angDist` is invariant under shifting the first angle by `-2 * π`. -/
theorem angDist_sub_two_pi_left (α c : ℝ) : angDist (α - 2 * Real.pi) c = angDist α c := by
  simpa [sub_add_cancel] using (angDist_add_two_pi_left (α - 2 * Real.pi) c).symm

/-- `angDist α c` is bounded above by `|α - c|`. -/
theorem angDist_le_abs_sub (α c : ℝ) : angDist α c ≤ |α - c| := by
  dsimp [angDist]
  have h1 := Real.distInt_le_abs_sub_int ((α - c) / (2 * Real.pi)) 0
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos Real.two_pi_pos] at h1
  exact (mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le).trans_eq
    (mul_div_cancel₀ _ Real.two_pi_pos.ne')

/-- Jordan-type lower bound `angDist u 0 / π ≤ |sin (u / 2)|`. -/
theorem sin_half_ge_angDist {u : ℝ} : angDist u 0 / Real.pi ≤ |Real.sin (u / 2)| := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (u / (2 * Real.pi))
  have hdist_le : |u / (2 * Real.pi) - m| ≤ 1 / 2 := hm ▸ Real.distInt_le_half _
  have hv_abs : |u - (m : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
    rw [abs_le] at hdist_le ⊢
    have h1 : -(1 / 2) * (2 * Real.pi) ≤ (u / (2 * Real.pi) - m) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hdist_le.1 Real.two_pi_pos.le
    have h2 : (u / (2 * Real.pi) - m) * (2 * Real.pi) ≤ (1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hdist_le.2 Real.two_pi_pos.le
    rw [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1 h2
    constructor <;> linarith
  have hsin_eq : |Real.sin (u / 2)| = |Real.sin ((u - (m : ℝ) * (2 * Real.pi)) / 2)| := by
    rw [show u / 2 = (u - (m : ℝ) * (2 * Real.pi)) / 2 + (m : ℤ) * Real.pi by ring]
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show ((2 * k : ℤ) : ℝ) * Real.pi = (k : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    · rw [show ((2 * k + 1 : ℤ) : ℝ) * Real.pi = (k : ℤ) * (2 * Real.pi) + Real.pi by
          push_cast; ring,
        ← add_assoc, Real.sin_add_pi, abs_neg, Real.sin_add_int_mul_two_pi]
  have hang : angDist u 0 / Real.pi = |u - (m : ℝ) * (2 * Real.pi)| / Real.pi := by
    dsimp [angDist]
    rw [sub_zero, hm, show u / (2 * Real.pi) - (m : ℝ) =
      (u - (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) by
        field_simp [Real.two_pi_pos.ne'],
      abs_div, abs_of_pos Real.two_pi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hang, hsin_eq]; rcases le_total 0 (u - (m : ℝ) * (2 * Real.pi)) with hv0 | hv0
  · rw [abs_of_nonneg hv0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by rw [abs_of_nonneg hv0] at hv_abs; linarith))]
    exact (by ring : (u - (m : ℝ) * (2 * Real.pi)) / Real.pi =
      (2 / Real.pi) * ((u - (m : ℝ) * (2 * Real.pi)) / 2)) ▸
      Real.mul_le_sin (by linarith) (by rw [abs_of_nonneg hv0] at hv_abs; linarith)
  · rw [abs_of_nonpos hv0, ← abs_neg (Real.sin _), ← Real.sin_neg, ← neg_div,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by rw [abs_of_nonpos hv0] at hv_abs; linarith))]
    exact (by ring : -(u - (m : ℝ) * (2 * Real.pi)) / Real.pi =
      (2 / Real.pi) * (-(u - (m : ℝ) * (2 * Real.pi)) / 2)) ▸
      Real.mul_le_sin (by linarith) (by rw [abs_of_nonpos hv0] at hv_abs; linarith)

private lemma list_sum_range_getD {β : Type*} [AddCommMonoid β] (L : List ℂ) (f : ℂ → β) :
    ∑ i ∈ Finset.range L.length, f (L.getD i 0) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

private lemma card_roots_angDist_le {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1)
    (hdeg : Q.natDegree ≤ N) (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) (c : ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη2 : η ≤ 2 * Real.pi) :
    ((Q.roots.filter fun r ↦ angDist r.arg c ≤ η / 2).card : ℝ) ≤
      (η / (2 * Real.pi)) * (N : ℝ) +
        16 * Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) := by
  set R : ℝ := ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))
  have hR_ge2 : 2 ≤ R := two_le_ratio_of_circleSupNorm_one hN hQ_sup hdeg hcoeff
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let L : List ℂ := Q.roots.toList; let s : Finset ℕ := Finset.range L.length
  let x : ℕ → ℝ := fun i ↦ (L.getD i 0).arg / (2 * Real.pi)
  have hpred : ∀ r : ℂ, (angDist r.arg c ≤ η / 2) ↔
      Real.distInt (r.arg / (2 * Real.pi) - c / (2 * Real.pi)) ≤ η / (4 * Real.pi) := fun r ↦ by
    dsimp [angDist]
    rw [← sub_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)]
    constructor <;> intro h <;> linarith
  have hcard_eq : ((Q.roots.filter fun r ↦ angDist r.arg c ≤ η / 2).card : ℝ) =
      ((s.filter fun i ↦ Real.distInt (x i - c / (2 * Real.pi)) ≤ η / (4 * Real.pi)).card : ℝ) := by
    have h1 : ((Q.roots.filter fun r ↦ angDist r.arg c ≤ η / 2).card : ℝ) =
        (L.map fun r ↦ if angDist r.arg c ≤ η / 2 then (1 : ℝ) else 0).sum := by
      have hc : (Q.roots.filter fun r ↦ angDist r.arg c ≤ η / 2).card =
          (L.filter fun r ↦ decide (angDist r.arg c ≤ η / 2)).length := by
        conv_lhs => rw [← Multiset.coe_toList Q.roots]
        rw [show (Q.roots.toList : Multiset ℂ) = (L : Multiset ℂ) from rfl,
          Multiset.filter_coe, Multiset.coe_card]
      rw [hc]; induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
        split_ifs <;> simp [ih, add_comm]
    rw [h1, ← list_sum_range_getD L, Finset.sum_boole]
    congr 1; congr 1; ext i; simp only [Finset.mem_filter, s, x, hpred]
  have hscard_le : (s.card : ℝ) ≤ (N : ℝ) := by
    simp only [s, L, Finset.card_range, Multiset.length_toList]
    exact_mod_cast (Polynomial.card_roots' Q).trans hdeg
  let K : ℕ := ⌊Real.sqrt ((N : ℝ) / Real.log R)⌋.toNat
  have hsq_nn : 0 ≤ Real.sqrt ((N : ℝ) / Real.log R) := Real.sqrt_nonneg _
  have hK_eq_floor : (K : ℝ) = (⌊Real.sqrt ((N : ℝ) / Real.log R)⌋ : ℝ) := by
    dsimp [K]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hsq_nn)
  have hK_le : (K : ℝ) ≤ Real.sqrt ((N : ℝ) / Real.log R) := by
    rw [hK_eq_floor]; exact Int.floor_le _
  have hlt_K1 : Real.sqrt ((N : ℝ) / Real.log R) < (K : ℝ) + 1 := by
    rw [hK_eq_floor]; exact Int.lt_floor_add_one _
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have het := CircleMethod.abs_card_filter_distInt_sub_le_erdos_turan s x (c / (2 * Real.pi))
    (δ := η / (4 * Real.pi)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) K
  have hterm1 : (s.card : ℝ) / ((K : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) * Real.log R) := by
    refine (div_le_div_of_nonneg_right hscard_le hK1_pos.le).trans ?_
    refine (div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr (by positivity))
      hlt_K1.le).trans_eq ?_
    rw [Real.sqrt_div hN_pos.le, div_div_eq_mul_div, Real.sqrt_mul hN_pos.le]
    have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    calc (N : ℝ) * Real.sqrt (Real.log R) / Real.sqrt N
      _ = (Real.sqrt N * Real.sqrt N) * Real.sqrt (Real.log R) / Real.sqrt N := by
        rw [Real.mul_self_sqrt hN_pos.le]
      _ = Real.sqrt N * Real.sqrt (Real.log R) := by field_simp [hsqrtN_ne]
  have hsum_exp : ∑ k ∈ Finset.Icc 1 K,
      (1 / (k : ℝ)) * ‖∑ i ∈ s, CircleMethod.stdExp ((k : ℝ) * x i)‖ ≤
      4 * Real.sqrt ((N : ℝ) * Real.log R) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 4 * Real.log R) fun k hk ↦ ?_).trans ?_
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have heq_c : ∑ i ∈ s, CircleMethod.stdExp ((k : ℝ) * x i) =
          (Q.roots.map fun r ↦ CircleMethod.stdExp ((k : ℝ) * (r.arg / (2 * Real.pi)))).sum := by
        dsimp only [s, x]
        rw [list_sum_range_getD L (fun r ↦ CircleMethod.stdExp ((k : ℝ) * (r.arg / (2 * Real.pi))))]
        conv_rhs => rw [← Multiset.coe_toList Q.roots]
        rw [Multiset.map_coe, Multiset.sum_coe]
      rw [heq_c]
      refine (mul_le_mul_of_nonneg_left (norm_sum_roots_stdExp_le hN hQ_sup hdeg hcoeff hk1)
        (by positivity)).trans_eq ?_; dsimp [R]; field_simp [hk_pos.ne']
    · simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      calc (K : ℝ) * (4 * Real.log R)
        _ ≤ Real.sqrt ((N : ℝ) / Real.log R) * (4 * Real.log R) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 4 * Real.sqrt ((N : ℝ) * Real.log R) := by
          rw [Real.sqrt_div hN_pos.le, Real.sqrt_mul hN_pos.le]
          have hsqrt_ne : Real.sqrt (Real.log R) ≠ 0 := (Real.sqrt_pos.mpr hlogR_pos).ne'
          field_simp [hsqrt_ne]; exact (Real.sq_sqrt hlogR_pos.le).symm
  have h2δ : 2 * (η / (4 * Real.pi)) * (s.card : ℝ) ≤ (η / (2 * Real.pi)) * (N : ℝ) := by
    rw [show 2 * (η / (4 * Real.pi)) = η / (2 * Real.pi) by ring]
    exact mul_le_mul_of_nonneg_left hscard_le (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt ((N : ℝ) * Real.log R) := Real.sqrt_nonneg _
  rw [hcard_eq]; have habs_le := (le_abs_self _).trans het; linarith

/-- Distance from angle `α` to the padded subarc `[ω₁ - δ / 2, ω₂ + δ / 2]` on `ℝ / 2πℤ`. -/
noncomputable def distSubarc (α ω₁ ω₂ δ : ℝ) : ℝ :=
  max 0 (angDist α ((ω₁ + ω₂) / 2) - ((ω₂ - ω₁) / 2 + δ / 2))

/-- Unfolding equation for `distSubarc`. -/
theorem distSubarc_def (α ω₁ ω₂ δ : ℝ) :
    distSubarc α ω₁ ω₂ δ = max 0 (angDist α ((ω₁ + ω₂) / 2) - ((ω₂ - ω₁) / 2 + δ / 2)) := by rfl

/-- `distSubarc` is nonnegative. -/
theorem distSubarc_nonneg (α ω₁ ω₂ δ : ℝ) : 0 ≤ distSubarc α ω₁ ω₂ δ := le_max_left _ _

/-- For `ω₁ < ω₂` and `0 ≤ δ`, `distSubarc α ω₁ ω₂ δ ≤ π`. -/
theorem distSubarc_le_pi (α ω₁ ω₂ δ : ℝ) (hω₁ : ω₁ < ω₂) (hδ : 0 ≤ δ) :
    distSubarc α ω₁ ω₂ δ ≤ Real.pi := by
  dsimp [distSubarc]; exact max_le Real.pi_pos.le (by linarith [angDist_le_pi α ((ω₁ + ω₂) / 2)])

/-- For `0 ≤ δ` and `t ∈ [ω₁ - δ / 2, ω₂]`, `distSubarc α ω₁ ω₂ δ ≤ angDist α t`. -/
theorem distSubarc_le_angDist {α t ω₁ ω₂ δ : ℝ} (hδ : 0 ≤ δ) (ht_lo : ω₁ - δ / 2 ≤ t)
    (ht_hi : t ≤ ω₂) : distSubarc α ω₁ ω₂ δ ≤ angDist α t := by
  dsimp [distSubarc]; refine max_le (angDist_nonneg α t) ?_
  have htri : angDist α ((ω₁ + ω₂) / 2) ≤ angDist α t + angDist t ((ω₁ + ω₂) / 2) := by
    dsimp [angDist]
    have h1 := Real.distInt_add_le ((α - t) / (2 * Real.pi))
      ((t - (ω₁ + ω₂) / 2) / (2 * Real.pi))
    rw [← add_div, sub_add_sub_cancel] at h1; nlinarith [Real.pi_pos]
  have ht_mid : angDist t ((ω₁ + ω₂) / 2) ≤ (ω₂ - ω₁) / 2 + δ / 2 :=
    (angDist_le_abs_sub t ((ω₁ + ω₂) / 2)).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- Erdős–Turán bound on the number of roots of `Q` with `distSubarc r.arg ω₁ ω₂ δ ≤ η`. -/
theorem card_roots_distSubarc_le {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1)
    (hdeg : Q.natDegree ≤ N) (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) {ω₁ ω₂ δ η : ℝ}
    (hω₁ : ω₁ < ω₂) (hδ : 0 ≤ δ) (hη : 0 < η) :
    ((Q.roots.filter fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ η).card : ℝ) ≤
      ((ω₂ - ω₁ + δ + 2 * η) / (2 * Real.pi)) * (N : ℝ) +
        16 * Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) := by
  set W : ℝ := ω₂ - ω₁ + δ + 2 * η
  by_cases hW_le : W ≤ 2 * Real.pi
  · have hsub : Q.roots.filter (fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ η) ≤
        Q.roots.filter (fun r ↦ angDist r.arg ((ω₁ + ω₂) / 2) ≤ W / 2) := by
      refine Multiset.le_iff_count.mpr fun r ↦ ?_
      simp only [Multiset.count_filter]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        dsimp [distSubarc, W] at h1 ⊢
        linarith [le_max_right (0 : ℝ) (angDist r.arg ((ω₁ + ω₂) / 2) - ((ω₂ - ω₁) / 2 + δ / 2))]
      · exact Nat.zero_le _
      · exact le_rfl
    exact (Nat.cast_le.mpr (Multiset.card_le_card hsub)).trans
      (card_roots_angDist_le hN hQ_sup hdeg hcoeff ((ω₁ + ω₂) / 2) (by linarith) hW_le)
  · push Not at hW_le
    have hcard_le : ((Q.roots.filter fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ η).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Multiset.card_le_card (Multiset.filter_le _ _)).trans
        ((Polynomial.card_roots' Q).trans hdeg)
    have h1_le : 1 ≤ W / (2 * Real.pi) := (one_le_div Real.two_pi_pos).mpr hW_le.le
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))))]

end Papers.arxiv_1406_2233
