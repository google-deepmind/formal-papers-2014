module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Baeder, Howard S. Cohl, Hans
   Volkmer, "Generalizations of generating functions for higher continuous hypergeometric
   orthogonal polynomials in the Askey scheme", arXiv:1405.1918,
   https://arxiv.org/abs/1405.1918. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekExt
public import PaperLib.MeasureTheory.Integral.OrthogonalSeries
public import Papers.arxiv_1405_1918.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Polynomial

/-!
# Meixner–Pollaczek Generating Functions and Weighted $L^2$ Series (`arXiv:1405.1918`)

Formalizes Section 5 of Baeder–Cohl–Volkmer (`arXiv:1405.1918`) on the one-parameter connection
relation, polynomial degree growth bound, and generalized generating functions for the
Meixner–Pollaczek polynomials `Polynomial.meixnerPollaczekPoly`, together with the weighted $L^2$
orthogonality and series-summability bounds for `Polynomial.meixnerPollaczekWeight` used in the
definite integrals of Section 6, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».mpConnCoeff`, `mpConnCoeff_def`, `mpConnCoeff_apply`, `mp_connect`,
  `norm_mpConnCoeff_sum_le`: one-parameter connection coefficients and connection formula
  expanding $P_n^{(\lambda)}(x; \phi)$ in $P_k^{(\lambda)}(x; \psi)$, plus the row-sum upper bound.
* `Papers.«arxiv-1405.1918».mp_poly_bound`, `norm_meixnerPollaczekPoly_le`: polynomial-growth
  upper bound $|P_n^{(\lambda)}(x; \phi)| \le (1 + n)^{2|\lambda + i x| + 1}$.
* `Papers.«arxiv-1405.1918».hasSum_mp_genFun_one`, `mp_genFun_one`, `mp_genFun_one_elementary`:
  first generalized generating function and its elementary power-product equivalence.
* `Papers.«arxiv-1405.1918».hasSum_mp_genFun_two`, `mp_genFun_two`: second (confluent
  hypergeometric) generalized generating function.
* `Papers.«arxiv-1405.1918».norm_mpShift_lt_one`, `one_sub_mpShift_ne_zero`,
  `hasSum_mp_genFun_three`, `mp_genFun_three`: third (Gauss hypergeometric) generalized generating
  function.
* `Papers.«arxiv-1405.1918».memLp_mpPoly_meixnerPollaczekWeight`, `exists_mp_l2_bound`,
  `summable_mp_genFun_one_l2`, `summable_mp_genFun_two_l2`, `summable_mp_genFun_three_l2`:
  weighted $L^2(\mathbb{R}, w_{\mathrm{MP}})$ membership, norm growth bound, and $L^2$-series
  summability for Section 6.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v2`):
  * Lemma 5.1 (Eq. (5.2), L1011–1017) and bound (Eq. (5.8),
    L1096): `mpConnCoeff`, `mp_connect`, `norm_mpConnCoeff_sum_le`.
  * Lemma 5.2 (Eq. (5.3), L1042–1048): `norm_meixnerPollaczekPoly_le`,
    `mp_poly_bound`.
  * Theorem 5.3 (Eq. (5.6), L1064–1078) and identity (Eq. (5.9),
    L1109–1111): `hasSum_mp_genFun_one`, `mp_genFun_one`, `mp_genFun_one_elementary`.
  * Theorem 5.4 (Eq. (5.10), L1117–1123): `hasSum_mp_genFun_two`,
    `mp_genFun_two`.
  * Theorem 5.5 (Eq. (5.14), L1158–1167): `norm_mpShift_lt_one`,
    `one_sub_mpShift_ne_zero`, `hasSum_mp_genFun_three`, `mp_genFun_three`.
  * Section 6 (Corollaries 6.8–6.10, L1470–1520):
    `memLp_mpPoly_meixnerPollaczekWeight`, `exists_mp_l2_bound`, `summable_mp_genFun_one_l2`,
    `summable_mp_genFun_two_l2`, `summable_mp_genFun_three_l2`.

## Formalization notes

In Eq. (5.8) at L1096 the left-hand side is printed as $|a_{n,k}|$ rather than
$\sum_{k=0}^n |a_{n,k}|$, which is immediately used as the row sum in L1100; both the
individual-term bound and row-sum bound `norm_mpConnCoeff_sum_le` hold.
-/

public section
noncomputable section

namespace Papers.arxiv_1405_1918

open Complex (I)
open Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Nat

local notation "expC" => Complex.exp
local notation "expR" => Real.exp
local notation "pochC" => ascPochhammer ℂ
local notation "pochR" => ascPochhammer ℝ

/-! ### 1. Private Algebraic, Power-Series, and Trigonometric Helpers -/

private lemma add_natCast_ne_zero_of_pos {u : ℝ} (hu : 0 < u) (k : ℕ) :
    2 * (u : ℂ) + (k : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma choose_div_c {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  linear_combination hc

private lemma poch_split_c {R : Type*} [CommSemiring R] (w : R) {k n : ℕ} (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  have h := Hypergeometric.ascPochhammer_eval_add k (n - k) w
  rwa [Nat.add_sub_of_le hk, eq_comm] at h

private lemma hasSum_one_sub_cpow_neg (w : ℂ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (pochC n).eval w / (n ! : ℂ) * t ^ n) ((1 - t) ^ (-w)) := by
  have hneg : ∀ m : ℕ, (-1 : ℂ) ^ m * Ring.choose (-w) m = (pochC m).eval w / (m ! : ℂ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hp := (eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)).mp ih
      have hc : ((m + 1 : ℕ) : ℂ) * Ring.choose (-w) (m + 1) =
          Ring.choose (-w) m * (-w - (m : ℂ)) := by
        simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
          nsmul_eq_mul] using Ring.choose_smul_choose (-w) (Nat.le_add_right m 1)
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
      linear_combination (-1 : ℂ) ^ m * (m ! : ℂ) * (-hc) + (w + (m : ℂ)) * hp
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero w).hasSum (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr ht)
  rw [zero_add] at h; rw [Complex.cpow_neg, ← one_div]; refine h.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ← hneg n, Ring.choose_neg,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow,
    show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]

private lemma eq_of_hasSum_powerSeries {c₁ c₂ : ℕ → ℂ} {f : ℂ → ℂ}
    (h₁ : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (f z))
    (h₂ : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ ↦ c₂ n * z ^ n) (f z)) (n : ℕ) :
    c₁ n = c₂ n := by
  have hfp {c : ℕ → ℂ} (hc : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun m : ℕ ↦ c m * z ^ m) (f z)) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0
        (ENNReal.ofReal (1 / 2)) := by
    let r : NNReal := ⟨1 / 2, by positivity⟩
    have hn : Summable (fun m : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ c m‖ * (r : ℝ) ^ m) :=
      (summable_norm_iff.mpr (hc ((r : ℝ) : ℂ) (by
        rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
        change (1 / 2 : ℝ) < 1; norm_num)).summable).congr
        fun m ↦ by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq,
          FormalMultilinearSeries.ofScalars_norm]
    have hrad : ENNReal.ofReal (1 / 2) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      have h0 := (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm hn
      rwa [ENNReal.coe_nnreal_eq] at h0
    refine ⟨hrad, ENNReal.ofReal_pos.mpr (by positivity), fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy; rw [zero_add]
    have hy' : ‖y‖ < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    exact (hc y (by linarith)).congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have heq := (hfp h₁).hasFPowerSeriesAt.eq_formalMultilinearSeries (hfp h₂).hasFPowerSeriesAt
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, prod_const_one, one_pow, smul_eq_mul,
    mul_one, one_mul] using DFunLike.congr_fun (congrArg (fun p ↦ p n) heq) (fun _ ↦ 1)

private lemma exp_sub_two_I_mul_exp (θ : ℝ) :
    (expC (-2 * I * (θ : ℂ)) - 1) * expC (I * (θ : ℂ)) = -2 * I * (Real.sin θ : ℂ) := by
  have he : ∀ α : ℝ, expC ((α : ℂ) * I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := fun α ↦ by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [sub_mul, one_mul, ← Complex.exp_add,
    show -2 * I * (θ : ℂ) + I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
    show I * (θ : ℂ) = ((θ : ℝ) : ℂ) * I by ring, he (-θ), he θ, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_phi_sub_sin_ratio {phi ψ : ℝ} (hψ : Real.sin ψ ≠ 0) :
    expC (I * (phi : ℂ)) - ((Real.sin phi / Real.sin ψ : ℝ) : ℂ) * expC (I * (ψ : ℂ)) =
      ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ) := by
  have hs : (Real.sin ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hψ
  have he (θ : ℝ) : expC (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  rw [he phi, he ψ, Real.sin_sub]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
  field_simp [hs]; ring

private lemma norm_exp_I_nat_mul_real (n : ℕ) (phi : ℝ) :
    ‖expC (I * (n : ℂ) * (phi : ℂ))‖ = 1 := by
  simpa only [show I * (n : ℂ) * (phi : ℂ) = (((n : ℝ) * phi : ℝ) : ℂ) * I by push_cast; ring]
    using Complex.norm_exp_ofReal_mul_I ((n : ℝ) * phi)

private lemma norm_exp_neg_I_real (phi : ℝ) : ‖expC (-I * (phi : ℂ))‖ = 1 := by
  simpa only [show -I * (phi : ℂ) = ((-phi : ℝ) : ℂ) * I by push_cast; ring]
    using Complex.norm_exp_ofReal_mul_I (-phi)

private lemma norm_exp_I_real (phi : ℝ) : ‖expC (I * (phi : ℂ))‖ = 1 := by
  simpa only [show I * (phi : ℂ) = (phi : ℂ) * I by ring] using Complex.norm_exp_ofReal_mul_I phi

/-! ### 2. Connection Coefficients, Connection Formula, and Degree Bound -/

/-- One-parameter connection coefficient $a_{n,k}$ (Eqs. (5.2), (5.7))
expanding $P_n^{(\lambda)}(x; \phi)$ in the basis $P_k^{(\lambda)}(x; \psi)$:
$$a_{n,k} = \begin{cases}
  \dfrac{(2\lambda + k)_{n - k}}{(n - k)!\,\sin^n \psi}\,\sin^k \phi\,\sin^{n - k}(\psi - \phi),
  & k \le n,\\[4pt]
  0, & k > n.
\end{cases}$$ -/
def mpConnCoeff (lam phi ψ : ℝ) (n k : ℕ) : ℂ :=
  if k ≤ n then
    (ascPochhammer ℂ (n - k)).eval (2 * (lam : ℂ) + (k : ℂ)) /
      (((n - k)! : ℂ) * (Real.sin ψ : ℂ) ^ n) *
      (Real.sin phi : ℂ) ^ k * (Real.sin (ψ - phi) : ℂ) ^ (n - k)
  else 0

theorem mpConnCoeff_def (lam phi ψ : ℝ) :
    mpConnCoeff lam phi ψ = fun n k : ℕ ↦
      if k ≤ n then
        (ascPochhammer ℂ (n - k)).eval (2 * (lam : ℂ) + (k : ℂ)) /
          (((n - k)! : ℂ) * (Real.sin ψ : ℂ) ^ n) *
          (Real.sin phi : ℂ) ^ k * (Real.sin (ψ - phi) : ℂ) ^ (n - k)
      else 0 := by rfl

@[simp, grind =]
theorem mpConnCoeff_apply (lam phi ψ : ℝ) (n k : ℕ) :
    mpConnCoeff lam phi ψ n k =
      if k ≤ n then
        (ascPochhammer ℂ (n - k)).eval (2 * (lam : ℂ) + (k : ℂ)) /
          (((n - k)! : ℂ) * (Real.sin ψ : ℂ) ^ n) *
          (Real.sin phi : ℂ) ^ k * (Real.sin (ψ - phi) : ℂ) ^ (n - k)
      else 0 := by rfl

/-- **One-parameter Meixner–Pollaczek connection relation** (Lemma 5.1,
Eq. (5.2)): for `0 < lam`, `φ : ℝ`, `ψ ∈ (0, π)`, `x : ℂ`, and `n : ℕ`,
$$P_n^{(\lambda)}(x; \phi) = \sum_{k=0}^n \mathrm{mpConnCoeff}\;\lambda\;\phi\;\psi\;n\;k
  \cdot P_k^{(\lambda)}(x; \psi).$$ -/
theorem mp_connect {lam : ℝ} (hlam : 0 < lam) (phi : ℝ) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo 0 Real.pi)
    (x : ℂ) (n : ℕ) :
    (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval x =
      ∑ k ∈ range (n + 1),
        mpConnCoeff lam phi ψ n k * (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval x := by
  have h2lam := add_natCast_ne_zero_of_pos hlam
  have hsψ_r : Real.sin ψ ≠ 0 := (Real.sin_pos_of_mem_Ioo hψ).ne'
  have hsψ : (Real.sin ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsψ_r
  have h2ne (m : ℕ) : (pochC m).eval (2 * (lam : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [hlam]) m
  let α : ℂ := ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)
  let β : ℂ := ((Real.sin phi / Real.sin ψ : ℝ) : ℂ)
  let F : ℂ → ℂ := fun u ↦
    expC (expC (I * (phi : ℂ)) * u) *
      Complex.kummerM ((lam : ℂ) + I * x) (2 * (lam : ℂ)) (-2 * I * (Real.sin phi : ℂ) * u)
  have hgen_θ (θ : ℝ) (u : ℂ) :
      HasSum (fun m : ℕ ↦ (meixnerPollaczekPoly (lam : ℂ) (θ : ℂ) m).eval x /
        (pochC m).eval (2 * (lam : ℂ)) * u ^ m)
        (expC (expC (I * (θ : ℂ)) * u) *
          Complex.kummerM ((lam : ℂ) + I * x) (2 * (lam : ℂ))
            (-2 * I * (Real.sin θ : ℂ) * u)) := by
    have hg := hasSum_meixnerPollaczekPoly_confluent_genFun θ x (expC (I * (θ : ℂ)) * u) h2lam
    rw [show (expC (-2 * I * (θ : ℂ)) - 1) * (expC (I * (θ : ℂ)) * u) =
        -2 * I * (Real.sin θ : ℂ) * u by
        rw [← mul_assoc, exp_sub_two_I_mul_exp θ]] at hg
    refine hg.congr_fun fun m ↦ ?_
    have he_pow : expC (I * (θ : ℂ)) ^ m = expC (I * (m : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [mul_pow, he_pow]; field_simp [h2ne m, Complex.exp_ne_zero (I * (m : ℂ) * (θ : ℂ))]
  have hF_rhs (u : ℂ) :
      HasSum (fun m : ℕ ↦ (∑ k ∈ range (m + 1), mpConnCoeff lam phi ψ m k *
        (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval x /
        (pochC m).eval (2 * (lam : ℂ))) * u ^ m) (F u) := by
    have hf : HasSum (fun j : ℕ ↦ (α * u) ^ j / (j ! : ℂ)) (expC (α * u)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (α * u)).hasSum
    have hg := hgen_θ ψ (β * u)
    have hp := hasSum_sum_range_mul_of_summable_norm (summable_norm_iff.mpr hg.summable)
      (summable_norm_iff.mpr hf.summable)
    have hF_eq : Complex.kummerM ((lam : ℂ) + I * x) (2 * (lam : ℂ))
          (-2 * I * (Real.sin ψ : ℂ) * (β * u)) =
        Complex.kummerM ((lam : ℂ) + I * x) (2 * (lam : ℂ))
          (-2 * I * (Real.sin phi : ℂ) * u) := by
      congr 1; dsimp only [β]; rw [Complex.ofReal_div]; field_simp [hsψ]
    have hexp_eq : (expC (expC (I * (ψ : ℂ)) * (β * u)) *
          Complex.kummerM ((lam : ℂ) + I * x) (2 * (lam : ℂ))
            (-2 * I * (Real.sin phi : ℂ) * u)) * expC (α * u) = F u := by
      dsimp only [F]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      have hlin := exp_phi_sub_sin_ratio (phi := phi) hsψ_r
      dsimp only [α, β]; linear_combination u * (-hlin)
    rw [hg.tsum_eq, hf.tsum_eq, hF_eq, hexp_eq] at hp
    refine hp.congr_fun fun m ↦ ?_
    rw [sum_mul]; refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsp := poch_split_c (2 * (lam : ℂ)) hkm
    simp only [mpConnCoeff_apply, hkm, ↓reduceIte]
    dsimp only [α, β]; rw [Complex.ofReal_div, Complex.ofReal_div]
    rw [mul_pow, mul_pow, div_pow, div_pow, ← hsp,
      ← show u ^ k * u ^ (m - k) = u ^ m by rw [← pow_add, Nat.add_sub_of_le hkm],
      ← show (Real.sin ψ : ℂ) ^ k * (Real.sin ψ : ℂ) ^ (m - k) = (Real.sin ψ : ℂ) ^ m by
        rw [← pow_add, Nat.add_sub_of_le hkm]]
    field_simp [h2ne k, right_ne_zero_of_mul (hsp.symm ▸ h2ne m),
      Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero, hsψ]
  have heq := eq_of_hasSum_powerSeries (fun u _ ↦ hgen_θ phi u) (fun u _ ↦ hF_rhs u) n
  have hmul := congrArg (· * (pochC n).eval (2 * (lam : ℂ))) heq
  rw [div_mul_cancel₀ _ (h2ne n), sum_mul] at hmul
  rw [hmul]
  exact sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (h2ne n)

/-- Row-sum upper bound for `mpConnCoeff` (Eq. (5.8), `higher.tex:1096`): for
`0 < lam`, `φ ∈ (0, π)`, `ψ ∈ (0, π)`, and `n : ℕ`,
$$\sum_{k=0}^n \left|\mathrm{mpConnCoeff}\;\lambda\;\phi\;\psi\;n\;k\right| \le
  (1 + n)^{2\lambda} \left(\frac{\sin\phi + |\sin(\psi - \phi)|}{\sin\psi}\right)^n.$$ -/
theorem norm_mpConnCoeff_sum_le {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (n : ℕ) :
    ∑ k ∈ range (n + 1), ‖mpConnCoeff lam phi ψ n k‖ ≤
      (1 + (n : ℝ)) ^ (2 * lam) *
        ((Real.sin phi + |Real.sin (ψ - phi)|) / Real.sin ψ) ^ n := by
  have hsφ : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hφ
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have h2lam_norm : ‖(2 : ℂ) * (lam : ℂ)‖ = 2 * lam := by
    rw [show (2 : ℂ) * (lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hterm : ∀ k ∈ range (n + 1), ‖mpConnCoeff lam phi ψ n k‖ ≤
      (1 + (n : ℝ)) ^ (2 * lam) / Real.sin ψ ^ n *
        ((n.choose k : ℝ) * Real.sin phi ^ k * |Real.sin (ψ - phi)| ^ (n - k)) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpb := Hypergeometric.norm_ascPochhammer_add_natCast_sub_le (2 * (lam : ℂ)) hkn
    rw [h2lam_norm] at hpb
    simp only [mpConnCoeff_apply, hkn, ↓reduceIte, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsφ, abs_of_pos hsψ]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    calc ‖(pochC (n - k)).eval (2 * (lam : ℂ) + (k : ℂ))‖ /
            (((n - k)! : ℝ) * Real.sin ψ ^ n) *
            Real.sin phi ^ k * |Real.sin (ψ - phi)| ^ (n - k)
        ≤ ((1 + (n : ℝ)) ^ (2 * lam) * ((n ! : ℝ) / (k ! : ℝ))) /
            (((n - k)! : ℝ) * Real.sin ψ ^ n) *
            Real.sin phi ^ k * |Real.sin (ψ - phi)| ^ (n - k) := by gcongr
      _ = _ := by rw [choose_div_c (K := ℝ) hkn]; field_simp [hkf, hnkf, hsψ.ne']
  refine (sum_le_sum hterm).trans_eq ?_
  rw [← mul_sum, show (∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * Real.sin phi ^ k * |Real.sin (ψ - phi)| ^ (n - k)) =
      (Real.sin phi + |Real.sin (ψ - phi)|) ^ n by
      rw [add_pow]; exact sum_congr rfl fun k _ ↦ by ring, div_pow]
  field_simp [hsψ.ne']

/-- Explicit polynomial-growth bound on `meixnerPollaczekPoly` (Lemma 5.2,
Eq. (5.3), `higher.tex:1045, 1060`): for all `lam φ x : ℝ` and `n : ℕ`,
$$|P_n^{(\lambda)}(x; \phi)| \le (1 + n)^{2|\lambda + i x| + 1}.$$ -/
theorem norm_meixnerPollaczekPoly_le (lam phi x : ℝ) (n : ℕ) :
    ‖(meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)‖ ≤
      (1 + (n : ℝ)) ^ (2 * ‖(lam : ℂ) + I * (x : ℂ)‖ + 1) := by
  let u : ℂ := (lam : ℂ) + I * (x : ℂ)
  have hconj : (lam : ℂ) - I * (x : ℂ) = starRingEnd ℂ u := by
    dsimp only [u]; simp [sub_eq_add_neg]
  have hnu : ‖(lam : ℂ) - I * (x : ℂ)‖ = ‖u‖ := by rw [hconj, RCLike.norm_conj]
  have h1n : 0 < 1 + (n : ℝ) := by positivity
  rw [eval_meixnerPollaczekPoly_eq_sum_pochhammer]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ range (n + 1),
      ‖(pochC k).eval ((lam : ℂ) - I * (x : ℂ)) / (k ! : ℂ) *
        ((pochC (n - k)).eval ((lam : ℂ) + I * (x : ℂ)) / ((n - k)! : ℂ)) *
        expC (I * (phi : ℂ) * (2 * (k : ℂ) - (n : ℂ)))‖ ≤
        (1 + (n : ℝ)) ^ (2 * ‖u‖) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hexp : ‖expC (I * (phi : ℂ) * (2 * (k : ℂ) - (n : ℂ)))‖ = 1 := by
      simpa only [show I * (phi : ℂ) * (2 * (k : ℂ) - (n : ℂ)) =
        ((phi * (2 * (k : ℝ) - (n : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
        using Complex.norm_exp_ofReal_mul_I (phi * (2 * (k : ℝ) - (n : ℝ)))
    have hb1 : ‖(pochC k).eval ((lam : ℂ) - I * (x : ℂ))‖ / (k ! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖u‖ := by
      have h0 := Hypergeometric.norm_ascPochhammer_div_factorial_le ((lam : ℂ) - I * (x : ℂ)) k
      rw [hnu] at h0
      exact h0.trans (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hkn 1) (norm_nonneg u))
    have hb2 : ‖(pochC (n - k)).eval u‖ / ((n - k)! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖u‖ :=
      (Hypergeometric.norm_ascPochhammer_div_factorial_le u (n - k)).trans
        (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le n k) 1) (norm_nonneg u))
    rw [norm_mul, hexp, mul_one, norm_mul, norm_div, norm_div, Complex.norm_natCast,
      Complex.norm_natCast]
    exact (mul_le_mul hb1 hb2 (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add h1n, two_mul])
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul,
    show ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; push_cast; ring,
    mul_comm, ← Real.rpow_add h1n]

/-- Existential degree-independent exponent bound (Lemma 5.2, Eq. (5.3),
`higher.tex:1042–1048`): for any `lam phi x : ℝ` (in particular `0 < lam` and `φ ∈ (0, π)`), there
exists `σ : ℝ` such that `‖P_n^(lam)(x; φ)‖ ≤ (1 + n) ^ σ` for all `n : ℕ`. -/
theorem mp_poly_bound (lam phi x : ℝ) :
    ∃ σ : ℝ, ∀ n : ℕ,
      ‖(meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)‖ ≤ (1 + (n : ℝ)) ^ σ :=
  ⟨2 * ‖(lam : ℂ) + I * (x : ℂ)‖ + 1, norm_meixnerPollaczekPoly_le lam phi x⟩

/-! ### 3. Main Generating Function Theorems (Theorems 5.3, 5.4, 5.5) -/

private lemma mp_ratio_lt_one {phi ψ : ℝ} (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    ‖ρ‖ * ((Real.sin phi + |Real.sin (ψ - phi)|) / Real.sin ψ) < 1 := by
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  rw [mpRadiusCond_iff] at hρ
  rwa [← mul_div_assoc, div_lt_one hsψ]

private lemma norm_mpShift_real_lt_one {phi ψ : ℝ} (hφ : phi ∈ Set.Ioo 0 Real.pi)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ} (hρ : MpRadiusCond phi ψ ρ) :
    ‖ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)‖ < 1 := by
  have hsφ : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hφ
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have hr := mp_ratio_lt_one hψ hρ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsψ]
  have hle : |Real.sin (ψ - phi)| / Real.sin ψ ≤
      (Real.sin phi + |Real.sin (ψ - phi)|) / Real.sin ψ :=
    div_le_div_of_nonneg_right (by linarith) hsψ.le
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg ρ)).trans_lt hr

private lemma one_sub_mpShift_real_ne_zero {phi ψ : ℝ} (hφ : phi ∈ Set.Ioo 0 Real.pi)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ} (hρ : MpRadiusCond phi ψ ρ) :
    1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ) ≠ 0 := by
  have hlt := norm_mpShift_real_lt_one hφ hψ hρ
  intro h0; rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Under `φ, ψ ∈ (0, π)` and `MpRadiusCond φ ψ ρ`, the shifted ratio
`ρ * sin (ψ - φ) / (exp (I * φ) * sin ψ)` in Theorem 5.5 has norm strictly less than
`1`. -/
theorem norm_mpShift_lt_one {phi ψ : ℝ} (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi)
    {ρ : ℂ} (hρ : MpRadiusCond phi ψ ρ) :
    ‖ρ * (Real.sin (ψ - phi) : ℂ) / (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))‖ < 1 := by
  rw [norm_div, norm_mul, norm_mul, norm_exp_I_real, one_mul, mul_div_assoc]
  simpa only [Complex.ofReal_div, norm_mul, norm_div] using norm_mpShift_real_lt_one hφ hψ hρ

/-- Under `φ, ψ ∈ (0, π)` and `MpRadiusCond φ ψ ρ`, the base
`1 - ρ * sin (ψ - φ) / (exp (I * φ) * sin ψ)` in Theorem 5.5 is nonzero. -/
theorem one_sub_mpShift_ne_zero {phi ψ : ℝ} (hφ : phi ∈ Set.Ioo 0 Real.pi)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ} (hρ : MpRadiusCond phi ψ ρ) :
    1 - ρ * (Real.sin (ψ - phi) : ℂ) / (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ)) ≠ 0 := by
  have hlt := norm_mpShift_lt_one hφ hψ hρ
  intro h0; rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma summable_mp_conn_double {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {c : ℕ → ℂ} {τ : ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hc : ∀ n : ℕ, ‖c n‖ ≤ K * (1 + (n : ℝ)) ^ τ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    Summable (fun n : ℕ ↦
      ∑ k ∈ range (n + 1),
        ‖c n * ρ ^ n * mpConnCoeff lam phi ψ n k *
          (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖) := by
  let σ : ℝ := 2 * ‖(lam : ℂ) + I * (x : ℂ)‖ + 1
  have hσ_pos : 0 ≤ σ := by dsimp only [σ]; positivity
  let R : ℝ := ‖ρ‖ * ((Real.sin phi + |Real.sin (ψ - phi)|) / Real.sin ψ)
  have hR_nn : 0 ≤ R := by
    have := Real.sin_pos_of_mem_Ioo hφ; have := Real.sin_pos_of_mem_Ioo hψ
    dsimp only [R]; positivity
  have hR_lt : ‖(R : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR_nn]
    exact mp_ratio_lt_one hψ hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (τ + 2 * lam + σ) hR_lt).mul_left K)
  have h1n : 0 < 1 + (n : ℝ) := by positivity
  have hle_k : ∀ k ∈ range (n + 1),
      ‖c n * ρ ^ n * mpConnCoeff lam phi ψ n k *
          (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ≤
        (K * (1 + (n : ℝ)) ^ τ * ‖ρ‖ ^ n * (1 + (n : ℝ)) ^ σ) *
          ‖mpConnCoeff lam phi ψ n k‖ := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpk : ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ≤ (1 + (n : ℝ)) ^ σ :=
      (norm_meixnerPollaczekPoly_le lam ψ x k).trans
        (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.add_le_add_left hkn 1) hσ_pos)
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    calc ‖c n‖ * ‖ρ‖ ^ n * ‖mpConnCoeff lam phi ψ n k‖ *
            ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖
        ≤ (K * (1 + (n : ℝ)) ^ τ) * ‖ρ‖ ^ n * ‖mpConnCoeff lam phi ψ n k‖ *
            (1 + (n : ℝ)) ^ σ := by gcongr; exact hc n
      _ = _ := by ring
  refine (sum_le_sum hle_k).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_mpConnCoeff_sum_le hlam hφ hψ n)
    (by positivity)).trans_eq ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR_nn]
  dsimp only [R]; rw [mul_pow]
  conv_rhs => rw [Real.rpow_add h1n, Real.rpow_add h1n]
  ring

/-- **First generalized Meixner–Pollaczek generating function (`HasSum` form, Theorem 5.3,
Eq. (5.6))**: for `0 < lam`, `φ, ψ ∈ (0, π)`, `x : ℝ`, and `MpRadiusCond φ ψ ρ`,
$$\sum_{k=0}^\infty \left(1 - \rho\frac{\sin(\psi - \phi)}{\sin\psi}\right)^{-2\lambda}
  P_k^{(\lambda)}(x; \psi)\,\tilde{\rho}^k =
  (1 - e^{i\phi}\rho)^{-\lambda + i x} (1 - e^{-i\phi}\rho)^{-\lambda - i x}.$$ -/
theorem hasSum_mp_genFun_one {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    HasSum
      (fun k : ℕ ↦
        (1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ)) *
          ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) * mpTildeRho phi ψ ρ ^ k))
      ((1 - Complex.exp (I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) + I * (x : ℂ)) *
        (1 - Complex.exp (-I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) - I * (x : ℂ))) := by
  have hsψ : (Real.sin ψ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hψ).ne'
  have hρ1 : ‖ρ‖ < 1 := norm_lt_one_of_mpRadiusCond hφ hρ
  let q : ℂ := ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)
  have hq : ‖q‖ < 1 := norm_mpShift_real_lt_one hφ hψ hρ
  have h1q : 1 - q ≠ 0 := one_sub_mpShift_real_ne_zero hφ hψ hρ
  let A : ℕ → ℕ → ℂ := fun n k ↦
    1 * ρ ^ n * mpConnCoeff lam phi ψ n k *
      (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) :=
    summable_mp_conn_double hlam hφ hψ x zero_le_one
      (fun n : ℕ ↦ by simp : ∀ n : ℕ, ‖(1 : ℂ)‖ ≤ 1 * (1 + (n : ℝ)) ^ (0 : ℝ)) hρ
  have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k =
      (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) * ρ ^ n := by
    rw [mp_connect hlam phi hψ (x : ℂ) n, sum_mul]
    exact sum_congr rfl fun k _ ↦ by dsimp only [A]; ring
  obtain ⟨_, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have htilde_eq (k : ℕ) :
      ((Real.sin phi / Real.sin ψ : ℝ) : ℂ) ^ k * ρ ^ k * ((1 - q) ^ k)⁻¹ =
        mpTildeRho phi ψ ρ ^ k := by
    have hbase : ((Real.sin phi / Real.sin ψ : ℝ) : ℂ) * ρ * (1 - q)⁻¹ = mpTildeRho phi ψ ρ := by
      have hden := (norm_mpTildeRho_lt_one hφ hψ hρ).1
      rw [mpTildeRho_apply]; dsimp only [q]
      simp only [Complex.ofReal_div]; field_simp [hsψ, h1q, hden]
    rw [← inv_pow, ← mul_pow, ← mul_pow, hbase]
  have hinner (k : ℕ) : ∑' m : ℕ, A (k + m) k =
      (1 - q) ^ (-2 * (lam : ℂ)) *
        ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) * mpTildeRho phi ψ ρ ^ k) := by
    have hkm (m : ℕ) : A (k + m) k =
        ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) *
          ((Real.sin phi / Real.sin ψ : ℝ) : ℂ) ^ k * ρ ^ k) *
          ((pochC m).eval (2 * (lam : ℂ) + (k : ℂ)) / (m ! : ℂ) * q ^ m) := by
      have hle : k ≤ k + m := Nat.le_add_right k m
      simp only [A, mpConnCoeff_apply, hle, ↓reduceIte, Nat.add_sub_cancel_left]
      dsimp only [q]; simp only [Complex.ofReal_div]
      rw [pow_add ρ k m, pow_add (Real.sin ψ : ℂ) k m, div_pow, mul_pow, div_pow]
      field_simp [hsψ, Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    simp_rw [hkm]
    rw [tsum_mul_left, (hasSum_one_sub_cpow_neg (2 * (lam : ℂ) + (k : ℂ)) hq).tsum_eq,
      show -(2 * (lam : ℂ) + (k : ℂ)) = -2 * (lam : ℂ) + -(k : ℂ) by ring,
      Complex.cpow_add _ _ h1q, Complex.cpow_neg, Complex.cpow_natCast, ← htilde_eq k]
    ring
  have hgf1 := (hasSum_meixnerPollaczekPoly_genFun (lam : ℂ) phi (x : ℂ) hρ1).tsum_eq
  simp_rw [← hA_row] at hgf1; rw [hswap, tsum_congr hinner] at hgf1
  rw [← hgf1]; exact (hcol_sum.congr hinner).hasSum

/-- **First generalized Meixner–Pollaczek generating function (`tsum` form, Theorem 5.3,
Eq. (5.6))**: verbatim identity Eq. (5.6) from `higher.tex:1071–1072`. -/
theorem mp_genFun_one {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    (1 - Complex.exp (I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) + I * (x : ℂ)) *
        (1 - Complex.exp (-I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) - I * (x : ℂ)) =
      (1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ)) *
        ∑' k : ℕ, (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) *
          mpTildeRho phi ψ ρ ^ k := by
  rw [← (hasSum_mp_genFun_one hlam hφ hψ x hρ).tsum_eq, tsum_mul_left]

/-- **Elementary power-product form Eq. (5.9)** (`higher.tex:1109–1111`),
combining `mp_genFun_one` with `hasSum_meixnerPollaczekPoly_genFun` at `mpTildeRho φ ψ ρ`. -/
theorem mp_genFun_one_elementary {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    (1 - Complex.exp (I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) + I * (x : ℂ)) *
        (1 - Complex.exp (-I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) - I * (x : ℂ)) =
      (1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ)) *
        ((1 - Complex.exp (I * (ψ : ℂ)) * mpTildeRho phi ψ ρ) ^ (-(lam : ℂ) + I * (x : ℂ)) *
          (1 - Complex.exp (-I * (ψ : ℂ)) * mpTildeRho phi ψ ρ) ^ (-(lam : ℂ) - I * (x : ℂ))) := by
  rw [mp_genFun_one hlam hφ hψ x hρ,
    (hasSum_meixnerPollaczekPoly_genFun (lam : ℂ) ψ (x : ℂ)
      (norm_mpTildeRho_lt_one hφ hψ hρ).2).tsum_eq]

/-- **Second generalized Meixner–Pollaczek generating function (`HasSum` form, Theorem 5.4,
Eq. (5.10), `higher.tex:1117–1123`)**: for `0 < lam`, `φ, ψ ∈ (0, π)`, `x : ℝ`, and all
`ρ : ℂ`. -/
theorem hasSum_mp_genFun_two {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) (ρ : ℂ) :
    HasSum
      (fun k : ℕ ↦
        Complex.exp (ρ * Complex.exp (-I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) /
            (Real.sin ψ : ℂ)) *
          (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
            ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
              ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
                Complex.exp (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k))
      (Complex.exp ρ *
        Complex.kummerM ((lam : ℂ) + I * (x : ℂ)) (2 * (lam : ℂ))
          ((Complex.exp (-2 * I * (phi : ℂ)) - 1) * ρ)) := by
  have hsφ : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hφ
  have hsψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have hsψ : (Real.sin ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsψ_pos.ne'
  have h2pos : 0 < (2 * (lam : ℂ)).re := by simp [hlam]
  have h2ne (m : ℕ) : (pochC m).eval (2 * (lam : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos h2pos m
  let A : ℕ → ℕ → ℂ := fun n k ↦
    (ρ ^ n / ((pochC n).eval (2 * (lam : ℂ)) * expC (I * (n : ℂ) * (phi : ℂ)))) *
      mpConnCoeff lam phi ψ n k *
      (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)
  let σ : ℝ := 2 * ‖(lam : ℂ) + I * (x : ℂ)‖ + 1
  have hσ_pos : 0 ≤ σ := by dsimp only [σ]; positivity
  let K₁ : ℝ := max 1 ((2 * (lam : ℂ)).re⁻¹)
  let R : ℝ := ‖ρ‖ * ((Real.sin phi + |Real.sin (ψ - phi)|) / Real.sin ψ)
  have hR_nn : 0 ≤ R := by positivity
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial
        (1 + σ + 2 * lam) hR_nn).mul_left K₁)
    have h1n : 0 < 1 + (n : ℝ) := by positivity
    have hcn : ‖ρ ^ n / ((pochC n).eval (2 * (lam : ℂ)) * expC (I * (n : ℂ) * (phi : ℂ)))‖ ≤
        K₁ * (1 + (n : ℝ)) * ‖ρ‖ ^ n / (n ! : ℝ) := by
      have hinv := Hypergeometric.inv_norm_ascPochhammer_le h2pos n
      rw [norm_div, norm_pow, norm_mul, norm_exp_I_nat_mul_real, mul_one, div_eq_mul_inv]
      calc ‖ρ‖ ^ n * (‖(pochC n).eval (2 * (lam : ℂ))‖)⁻¹
          ≤ ‖ρ‖ ^ n * (K₁ * (1 + (n : ℝ)) / (n ! : ℝ)) := by gcongr
        _ = _ := by ring
    have hle_k : ∀ k ∈ range (n + 1), ‖A n k‖ ≤
        (K₁ * (1 + (n : ℝ)) * ‖ρ‖ ^ n / (n ! : ℝ) * (1 + (n : ℝ)) ^ σ) *
          ‖mpConnCoeff lam phi ψ n k‖ := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hpk : ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ≤ (1 + (n : ℝ)) ^ σ :=
        (norm_meixnerPollaczekPoly_le lam ψ x k).trans
          (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_left hkn 1) hσ_pos)
      dsimp only [A]; rw [norm_mul, norm_mul]
      calc ‖ρ ^ n / ((pochC n).eval (2 * (lam : ℂ)) * expC (I * (n : ℂ) * (phi : ℂ)))‖ *
              ‖mpConnCoeff lam phi ψ n k‖ *
              ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖
          ≤ (K₁ * (1 + (n : ℝ)) * ‖ρ‖ ^ n / (n ! : ℝ)) *
              ‖mpConnCoeff lam phi ψ n k‖ * (1 + (n : ℝ)) ^ σ := by gcongr
        _ = _ := by ring
    refine (sum_le_sum hle_k).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_mpConnCoeff_sum_le hlam hφ hψ n)
      (by positivity)).trans_eq ?_
    dsimp only [R]; rw [mul_pow]
    conv_rhs => rw [Real.rpow_add h1n, Real.rpow_add h1n, Real.rpow_one]
    ring
  have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k =
      (meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) /
        ((pochC n).eval (2 * (lam : ℂ)) * expC (I * (n : ℂ) * (phi : ℂ))) * ρ ^ n := by
    rw [mp_connect hlam phi hψ (x : ℂ) n, sum_div, sum_mul]
    exact sum_congr rfl fun k _ ↦ by dsimp only [A]; ring
  obtain ⟨_, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  let w : ℂ := ρ * expC (-I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) / (Real.sin ψ : ℂ)
  have hinner (k : ℕ) : ∑' m : ℕ, A (k + m) k =
      expC w * (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
        ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
          ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k) := by
    have hkm (m : ℕ) : A (k + m) k =
        (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
          ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
            ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k) *
          (w ^ m / (m ! : ℂ)) := by
      have hle : k ≤ k + m := Nat.le_add_right k m
      have hsp := poch_split_c (2 * (lam : ℂ)) hle
      rw [Nat.add_sub_cancel_left] at hsp
      have hexp_km : expC (I * ((k + m : ℕ) : ℂ) * (phi : ℂ)) =
          expC (I * (k : ℂ) * (phi : ℂ)) * expC (I * (m : ℂ) * (phi : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_pow : expC (-I * (phi : ℂ)) ^ m = (expC (I * (m : ℂ) * (phi : ℂ)))⁻¹ := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
      simp only [A, mpConnCoeff_apply, hle, ↓reduceIte, Nat.add_sub_cancel_left]
      dsimp only [w]
      rw [pow_add ρ k m, pow_add (Real.sin ψ : ℂ) k m, ← hsp, hexp_km, div_pow, mul_pow, mul_pow,
        hexp_pow]
      have hck := h2ne k
      have hcm := right_ne_zero_of_mul (hsp.symm ▸ h2ne (k + m))
      have hek := Complex.exp_ne_zero (I * (k : ℂ) * (phi : ℂ))
      have hem := Complex.exp_ne_zero (I * (m : ℂ) * (phi : ℂ))
      have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hsψ, hck, hcm, hek, hem, hmf]
    have hexp_w : ∑' m : ℕ, w ^ m / (m ! : ℂ) = expC w := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    simp_rw [hkm]; rw [tsum_mul_left, hexp_w, mul_comm]
  have hgf2 := (hasSum_meixnerPollaczekPoly_confluent_genFun phi (x : ℂ) ρ
    (add_natCast_ne_zero_of_pos hlam)).tsum_eq
  simp_rw [← hA_row] at hgf2; rw [hswap, tsum_congr hinner] at hgf2
  rw [← hgf2]; exact (hcol_sum.congr hinner).hasSum

/-- **Second generalized Meixner–Pollaczek generating function (`tsum` form, Theorem 5.4,
Eq. (5.10))**: verbatim identity Eq. (5.10) from `higher.tex:1120–1121`. -/
theorem mp_genFun_two {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) (ρ : ℂ) :
    Complex.exp ρ *
        Complex.kummerM ((lam : ℂ) + I * (x : ℂ)) (2 * (lam : ℂ))
          ((Complex.exp (-2 * I * (phi : ℂ)) - 1) * ρ) =
      Complex.exp (ρ * Complex.exp (-I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) /
          (Real.sin ψ : ℂ)) *
        ∑' k : ℕ, ((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
          ((meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
            ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
              Complex.exp (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k := by
  rw [← (hasSum_mp_genFun_two hlam hφ hψ x ρ).tsum_eq, tsum_mul_left]

/-- **Third generalized Meixner–Pollaczek generating function (`HasSum` form, Theorem 5.5,
Eq. (5.14), `higher.tex:1158–1167`)**: for `0 < lam`, `γ ρ : ℂ`, `φ, ψ ∈ (0, π)`, `x : ℝ`,
and `MpRadiusCond φ ψ ρ`. -/
theorem hasSum_mp_genFun_three {lam phi ψ : ℝ} (hlam : 0 < lam) (γ : ℂ)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    HasSum
      (fun k : ℕ ↦
        (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
            (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-γ) *
          (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
            (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
              (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-(k : ℂ)) *
            ((ascPochhammer ℂ k).eval γ *
              (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
              ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
                Complex.exp (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k))
      ((1 - ρ) ^ (-γ) *
        Hypergeometric.generalizedSlit ![γ, (lam : ℂ) + I * (x : ℂ)] ![2 * (lam : ℂ)]
          ((1 - Complex.exp (-2 * I * (phi : ℂ))) * ρ / (ρ - 1))) := by
  have hsψ : (Real.sin ψ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hψ).ne'
  have hρ1 : ‖ρ‖ < 1 := norm_lt_one_of_mpRadiusCond hφ hρ
  have h2pos : 0 < (2 * (lam : ℂ)).re := by simp [hlam]
  have h2ne (m : ℕ) : (pochC m).eval (2 * (lam : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos h2pos m
  let q : ℂ := ρ * (Real.sin (ψ - phi) : ℂ) / (expC (I * (phi : ℂ)) * (Real.sin ψ : ℂ))
  have hq : ‖q‖ < 1 := norm_mpShift_lt_one hφ hψ hρ
  have h1q : 1 - q ≠ 0 := one_sub_mpShift_ne_zero hφ hψ hρ
  let c : ℕ → ℂ := fun n ↦
    (pochC n).eval γ / ((pochC n).eval (2 * (lam : ℂ)) * expC (I * (n : ℂ) * (phi : ℂ)))
  let K₁ : ℝ := max 1 ((2 * (lam : ℂ)).re⁻¹)
  have hc_bd (n : ℕ) : ‖c n‖ ≤ K₁ * (1 + (n : ℝ)) ^ (‖γ‖ + 1) := by
    have h1n : 0 < 1 + (n : ℝ) := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hg := Hypergeometric.norm_ascPochhammer_le γ n
    have hinv := Hypergeometric.inv_norm_ascPochhammer_le h2pos n
    dsimp only [c]
    rw [norm_div, norm_mul, norm_exp_I_nat_mul_real, mul_one, div_eq_mul_inv]
    calc ‖(pochC n).eval γ‖ * (‖(pochC n).eval (2 * (lam : ℂ))‖)⁻¹
        ≤ ((n ! : ℝ) * (1 + (n : ℝ)) ^ ‖γ‖) * (K₁ * (1 + (n : ℝ)) / (n ! : ℝ)) := by gcongr
      _ = K₁ * ((1 + (n : ℝ)) ^ ‖γ‖ * (1 + (n : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; field_simp [hnf]
      _ = _ := by rw [← Real.rpow_add h1n]
  let A : ℕ → ℕ → ℂ := fun n k ↦
    c n * ρ ^ n * mpConnCoeff lam phi ψ n k *
      (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)
  have hA_abs : Summable (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ‖A n k‖) :=
    summable_mp_conn_double hlam hφ hψ x (zero_le_one.trans (le_max_left 1 _)) hc_bd hρ
  have hA_row (n : ℕ) : ∑ k ∈ range (n + 1), A n k =
      (pochC n).eval γ / (pochC n).eval (2 * (lam : ℂ)) *
        ((meixnerPollaczekPoly (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) /
          expC (I * (n : ℂ) * (phi : ℂ))) * ρ ^ n := by
    rw [mp_connect hlam phi hψ (x : ℂ) n, sum_div, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ ↦ by dsimp only [A, c]; ring
  obtain ⟨_, hcol_sum, hswap⟩ := MeasureTheory.tsum_sum_range_eq_tsum_add hA_abs
  have hinner (k : ℕ) : ∑' m : ℕ, A (k + m) k =
      (1 - q) ^ (-γ) *
        (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) * (1 - q) ^ (-(k : ℂ)) *
          ((pochC k).eval γ * (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
            ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k) := by
    have hkm (m : ℕ) : A (k + m) k =
        (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
          ((pochC k).eval γ * (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
            ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k) *
          ((pochC m).eval (γ + (k : ℂ)) / (m ! : ℂ) * q ^ m) := by
      have hle : k ≤ k + m := Nat.le_add_right k m
      have hsp := poch_split_c (2 * (lam : ℂ)) hle
      rw [Nat.add_sub_cancel_left] at hsp
      have hexp_km : expC (I * ((k + m : ℕ) : ℂ) * (phi : ℂ)) =
          expC (I * (k : ℂ) * (phi : ℂ)) * expC (I * (phi : ℂ)) ^ m := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [A, c, mpConnCoeff_apply, hle, ↓reduceIte, Nat.add_sub_cancel_left]
      dsimp only [q]
      rw [Hypergeometric.ascPochhammer_eval_add k m γ, pow_add ρ k m,
        pow_add (Real.sin ψ : ℂ) k m, ← hsp, hexp_km, div_pow, mul_pow, mul_pow]
      field_simp [hsψ, h2ne k, right_ne_zero_of_mul (hsp.symm ▸ h2ne (k + m)),
        Complex.exp_ne_zero (I * (k : ℂ) * (phi : ℂ)), Complex.exp_ne_zero (I * (phi : ℂ)),
        Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    simp_rw [hkm]
    rw [tsum_mul_left, (hasSum_one_sub_cpow_neg (γ + (k : ℂ)) hq).tsum_eq,
      show -(γ + (k : ℂ)) = -γ + -(k : ℂ) by ring, Complex.cpow_add _ _ h1q]
    ring
  have hgf3 := (hasSum_meixnerPollaczekPoly_hypergeometric_genFun γ (x : ℂ) phi hρ1
    (add_natCast_ne_zero_of_pos hlam)).tsum_eq
  simp_rw [← hA_row] at hgf3; rw [hswap, tsum_congr hinner] at hgf3
  rw [← hgf3]; exact (hcol_sum.congr hinner).hasSum

/-- **Third generalized Meixner–Pollaczek generating function (`tsum` form, Theorem 5.5,
Eq. (5.14))**: verbatim identity Eq. (5.14) from `higher.tex:1161–1165`. -/
theorem mp_genFun_three {lam phi ψ : ℝ} (hlam : 0 < lam) (γ : ℂ)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (x : ℝ) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    (1 - ρ) ^ (-γ) *
        Hypergeometric.generalizedSlit ![γ, (lam : ℂ) + I * (x : ℂ)] ![2 * (lam : ℂ)]
          ((1 - Complex.exp (-2 * I * (phi : ℂ))) * ρ / (ρ - 1)) =
      (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
          (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-γ) *
        ∑' k : ℕ, ((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
          (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
            (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-(k : ℂ)) *
          ((ascPochhammer ℂ k).eval γ *
            (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) /
            ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
              Complex.exp (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k := by
  rw [← (hasSum_mp_genFun_three hlam γ hφ hψ x hρ).tsum_eq, tsum_mul_left]

/-! ### 4. Weighted $L^2(\mathbb{R}, w_{\mathrm{MP}})$ Bounds and Summability for Section 6 -/

/-- Every Meixner–Pollaczek polynomial belongs to
`MemLp · 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)))` for
`0 < lam` and `ψ ∈ (0, π)`. -/
theorem memLp_mpPoly_meixnerPollaczekWeight {lam ψ : ℝ} (hlam : 0 < lam)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)) 2
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)) := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_meixnerPollaczekWeight hlam ψ).measurable
  have hw_lt : ∀ᵐ x : ℝ ∂volume, w x < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hp_cont :
      Continuous (fun x : ℝ ↦ (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)) :=
    (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).continuous.comp Complex.continuous_ofReal
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hp_cont.aestronglyMeasurable,
    MeasureTheory.integrable_withDensity_iff hw_meas hw_lt]
  have hint_c := integrable_poly_mul_meixnerPollaczekWeight hlam hψ
    (meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n ^ 2)
  refine (hint_c.norm).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [w]
  rw [ENNReal.toReal_ofReal (meixnerPollaczekWeight_nonneg lam ψ x), eval_pow, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (meixnerPollaczekWeight_nonneg lam ψ x)]

/-- Polynomial-in-degree $L^2$ upper bound for `meixnerPollaczekPoly` with respect to
`meixnerPollaczekWeight lam ψ`: for `0 < lam` and `ψ ∈ (0, π)`, there exist `C > 0` and `τ : ℝ`
such that `∫ x, ‖P_n^(lam)(x; ψ)‖^2 * meixnerPollaczekWeight lam ψ x ≤ (C * (1 + n) ^ τ) ^ 2` for
all `n : ℕ`. -/
theorem exists_mp_l2_bound {lam ψ : ℝ} (hlam : 0 < lam) (hψ : ψ ∈ Set.Ioo 0 Real.pi) :
    ∃ C τ : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)‖ ^ 2 *
          meixnerPollaczekWeight lam ψ x ≤
        (C * (1 + (n : ℝ)) ^ τ) ^ 2 := by
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  let M : ℝ := 2 * Real.pi * Real.Gamma (2 * lam) / (2 * Real.sin ψ) ^ (2 * lam)
  have hM : 0 < M := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * lam)
    dsimp only [M]; positivity
  refine ⟨Real.sqrt M, lam, Real.sqrt_pos.mpr hM, fun n ↦ ?_⟩
  have hg_poch : ∀ k : ℕ, Real.Gamma ((k : ℝ) + 2 * lam) =
      Real.Gamma (2 * lam) * (pochR k).eval (2 * lam) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 2 * lam = ((k : ℝ) + 2 * lam) + 1 by ring,
        Real.Gamma_add_one (by positivity : 0 < (k : ℝ) + 2 * lam).ne', ih,
        ascPochhammer_succ_eval, show (k : ℝ) + 2 * lam = 2 * lam + (k : ℝ) by ring]; ring
  have hp_bd : (pochR n).eval (2 * lam) / (n ! : ℝ) ≤ (1 + (n : ℝ)) ^ (2 * lam) := by
    have hofR : ∀ k : ℕ,
        (((pochR k).eval (2 * lam) : ℝ) : ℂ) = (pochC k).eval (2 * (lam : ℂ)) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
        push_cast; rfl
    have hnn : 0 ≤ (pochR n).eval (2 * lam) := by
      induction n with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
    have h0 := Hypergeometric.norm_ascPochhammer_div_factorial_le (2 * (lam : ℂ)) n
    rwa [← hofR n, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
      show ‖(2 : ℂ) * (lam : ℂ)‖ = 2 * lam by
        rw [show (2 : ℂ) * (lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]] at h0
  have h1n : 0 < 1 + (n : ℝ) := by positivity
  have hint : (∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)‖ ^ 2 *
        meixnerPollaczekWeight lam ψ x) = M * ((pochR n).eval (2 * lam) / (n ! : ℝ)) := by
    rw [integral_norm_sq_meixnerPollaczekPoly hlam hψ n, hg_poch n]
    dsimp only [M]; field_simp [(by positivity : (2 * Real.sin ψ) ^ (2 * lam) ≠ 0),
      Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [hint, mul_pow, Real.sq_sqrt hM.le, ← Real.rpow_natCast ((1 + (n : ℝ)) ^ lam) 2,
    ← Real.rpow_mul h1n.le, show lam * ((2 : ℕ) : ℝ) = 2 * lam by push_cast; ring]
  exact mul_le_mul_of_nonneg_left hp_bd hM.le

private lemma l2_norm_le_sqrt_bound {lam ψ : ℝ} (hlam : 0 < lam) {C τ : ℝ}
    (hbd : ∀ n : ℕ, ∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)‖ ^ 2 *
      meixnerPollaczekWeight lam ψ x ≤ (C * (1 + (n : ℝ)) ^ τ) ^ 2) (n : ℕ) :
    (∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)‖ ^ 2
      ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x))) ≤
      (C * (1 + (n : ℝ)) ^ τ) ^ 2 := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (continuous_meixnerPollaczekWeight hlam ψ).measurable
  have hw_lt : ∀ᵐ x : ℝ ∂volume, w x < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))).trans (hbd n)
  dsimp only [w]
  rw [smul_eq_mul, mul_comm, ENNReal.toReal_ofReal (meixnerPollaczekWeight_nonneg lam ψ x)]

/-- $L^2(\mathbb{R}, w_{\mathrm{MP}})$-norm summability for the series in Theorem 5.3
(used directly by Corollary 6.8 in Section 6). -/
theorem summable_mp_genFun_one_l2 {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ, (∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x))) ≤
        (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ)) *
          mpTildeRho phi ψ ρ ^ k‖ * s k) := by
  obtain ⟨C, τ, hC, hbd⟩ := exists_mp_l2_bound hlam hψ
  refine ⟨fun k ↦ C * (1 + (k : ℝ)) ^ τ, fun k ↦ by positivity,
    l2_norm_le_sqrt_bound hlam hbd, ?_⟩
  have hsum := (Hypergeometric.summable_one_add_nat_rpow_mul_pow τ
    (norm_mpTildeRho_lt_one hφ hψ hρ).2).mul_left
    (‖(1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ))‖ * C)
  refine hsum.congr fun k ↦ ?_
  rw [norm_mul, norm_pow]; ring

/-- $L^2(\mathbb{R}, w_{\mathrm{MP}})$-norm summability for the series in Theorem 5.4
(used directly by Corollary 6.9 in Section 6). -/
theorem summable_mp_genFun_two_l2 {lam ψ : ℝ} (phi : ℝ) (hlam : 0 < lam)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) (ρ : ℂ) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ, (∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x))) ≤
        (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖Complex.exp (ρ * Complex.exp (-I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) /
            (Real.sin ψ : ℂ)) *
          (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) /
            ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
              Complex.exp (I * (k : ℂ) * (phi : ℂ))) * ρ ^ k)‖ * s k) := by
  obtain ⟨C, τ, hC, hbd⟩ := exists_mp_l2_bound hlam hψ
  refine ⟨fun k ↦ C * (1 + (k : ℝ)) ^ τ, fun k ↦ by positivity,
    l2_norm_le_sqrt_bound hlam hbd, ?_⟩
  have h2pos : 0 < (2 * (lam : ℂ)).re := by simp [hlam]
  let E : ℝ := ‖expC (ρ * expC (-I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) / (Real.sin ψ : ℂ))‖
  let K₁ : ℝ := max 1 ((2 * (lam : ℂ)).re⁻¹)
  let R : ℝ := ‖(Real.sin phi : ℂ) / (Real.sin ψ : ℂ)‖ * ‖ρ‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (1 + τ)
      (R := R) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mul_left (E * K₁ * C))
  have h1k : 0 < 1 + (k : ℝ) := by positivity
  have hinv := Hypergeometric.inv_norm_ascPochhammer_le h2pos k
  have hfrac : ‖(Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k‖ =
      ‖(Real.sin phi : ℂ) / (Real.sin ψ : ℂ)‖ ^ k := by rw [← div_pow, norm_pow]
  rw [norm_mul, norm_mul, norm_div, hfrac, norm_pow, norm_mul,
    norm_exp_I_nat_mul_real, mul_one, div_eq_mul_inv]
  calc E * (‖(Real.sin phi : ℂ) / (Real.sin ψ : ℂ)‖ ^ k *
          (‖(pochC k).eval (2 * (lam : ℂ))‖)⁻¹ * ‖ρ‖ ^ k) * (C * (1 + (k : ℝ)) ^ τ)
      ≤ E * (‖(Real.sin phi : ℂ) / (Real.sin ψ : ℂ)‖ ^ k *
          (K₁ * (1 + (k : ℝ)) / (k ! : ℝ)) * ‖ρ‖ ^ k) * (C * (1 + (k : ℝ)) ^ τ) := by gcongr
    _ = E * K₁ * C * (((1 + (k : ℝ)) ^ (1 : ℝ) * (1 + (k : ℝ)) ^ τ) * R ^ k / (k ! : ℝ)) := by
        dsimp only [R]; rw [Real.rpow_one, mul_pow]; ring
    _ = _ := by rw [← Real.rpow_add h1k]

/-- $L^2(\mathbb{R}, w_{\mathrm{MP}})$-norm summability for the series in Theorem 5.5
(used directly by Corollary 6.10 in Section 6). -/
theorem summable_mp_genFun_three_l2 {lam phi ψ : ℝ} (hlam : 0 < lam) (γ : ℂ)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ, (∫ x : ℝ, ‖(meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x))) ≤
        (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(1 - ρ * (Real.sin (ψ - phi) : ℂ) /
            (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-γ) *
          (((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) *
            (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
              (Complex.exp (I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-(k : ℂ)) *
            ((ascPochhammer ℂ k).eval γ /
              ((ascPochhammer ℂ k).eval (2 * (lam : ℂ)) *
                Complex.exp (I * (k : ℂ) * (phi : ℂ)))) * ρ ^ k)‖ * s k) := by
  obtain ⟨C, τ, hC, hbd⟩ := exists_mp_l2_bound hlam hψ
  refine ⟨fun k ↦ C * (1 + (k : ℝ)) ^ τ, fun k ↦ by positivity,
    l2_norm_le_sqrt_bound hlam hbd, ?_⟩
  have hsφ : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hφ
  have hsψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have h2pos : 0 < (2 * (lam : ℂ)).re := by simp [hlam]
  let q : ℂ := ρ * (Real.sin (ψ - phi) : ℂ) / (expC (I * (phi : ℂ)) * (Real.sin ψ : ℂ))
  have h1q : 1 - q ≠ 0 := one_sub_mpShift_ne_zero hφ hψ hρ
  let r₃ : ℂ := ((Real.sin phi : ℂ) / (Real.sin ψ : ℂ)) * ρ * (1 - q)⁻¹
  have hr₃ : ‖r₃‖ < 1 := by
    have hq_norm : ‖q‖ = ‖ρ‖ * |Real.sin (ψ - phi)| / Real.sin ψ := by
      dsimp only [q]
      rw [norm_div, norm_mul, norm_mul, norm_exp_I_real, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hsψ_pos]
    have hsub : 0 < Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)| := by
      rw [mpRadiusCond_iff] at hρ; have := mul_nonneg (norm_nonneg ρ) hsφ.le; linarith
    have h1q_ge : (Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)|) / Real.sin ψ ≤ ‖(1 : ℂ) - q‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) q
      rw [norm_one, hq_norm] at htri
      calc (Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)|) / Real.sin ψ
          = 1 - ‖ρ‖ * |Real.sin (ψ - phi)| / Real.sin ψ := by field_simp [hsψ_pos.ne']
        _ ≤ ‖(1 : ℂ) - q‖ := htri
    have h1q_pos : 0 < ‖(1 : ℂ) - q‖ := norm_pos_iff.mpr h1q
    have hden_pos : 0 < (Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)|) / Real.sin ψ :=
      div_pos hsub hsψ_pos
    dsimp only [r₃]
    rw [norm_mul, norm_mul, norm_div, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsφ, abs_of_pos hsψ_pos]
    calc Real.sin phi / Real.sin ψ * ‖ρ‖ * (‖1 - q‖)⁻¹
        ≤ Real.sin phi / Real.sin ψ * ‖ρ‖ *
            ((Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)|) / Real.sin ψ)⁻¹ := by gcongr
      _ = (‖ρ‖ * Real.sin phi) / (Real.sin ψ - ‖ρ‖ * |Real.sin (ψ - phi)|) := by
          field_simp [hsψ_pos.ne', hsub.ne']
      _ < 1 := by
          rw [div_lt_one hsub]
          rw [mpRadiusCond_iff] at hρ; linarith
  let E : ℝ := ‖(1 - q) ^ (-γ)‖
  let K₁ : ℝ := max 1 ((2 * (lam : ℂ)).re⁻¹)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (‖γ‖ + 1 + τ) hr₃).mul_left
      (E * K₁ * C))
  have h1k : 0 < 1 + (k : ℝ) := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hg := Hypergeometric.norm_ascPochhammer_le γ k
  have hinv := Hypergeometric.inv_norm_ascPochhammer_le h2pos k
  have hpow_eq : ((Real.sin phi : ℂ) ^ k / (Real.sin ψ : ℂ) ^ k) * (1 - q) ^ (-(k : ℂ)) *
      ((pochC k).eval γ / ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) *
      ρ ^ k =
      ((pochC k).eval γ / ((pochC k).eval (2 * (lam : ℂ)) * expC (I * (k : ℂ) * (phi : ℂ)))) *
        r₃ ^ k := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, ← div_pow, ← inv_pow]
    dsimp only [r₃]; rw [mul_pow, mul_pow]; ring
  dsimp only [q] at hpow_eq ⊢
  rw [hpow_eq, norm_mul, norm_mul, norm_div, norm_mul, norm_exp_I_nat_mul_real, mul_one,
    norm_pow, div_eq_mul_inv]
  calc E * (‖(pochC k).eval γ‖ * (‖(pochC k).eval (2 * (lam : ℂ))‖)⁻¹ *
          ‖r₃‖ ^ k) * (C * (1 + (k : ℝ)) ^ τ)
      ≤ E * (((k ! : ℝ) * (1 + (k : ℝ)) ^ ‖γ‖) * (K₁ * (1 + (k : ℝ)) / (k ! : ℝ)) *
          ‖r₃‖ ^ k) * (C * (1 + (k : ℝ)) ^ τ) := by gcongr
    _ = E * K₁ * C * (((1 + (k : ℝ)) ^ ‖γ‖ * (1 + (k : ℝ)) ^ (1 : ℝ) * (1 + (k : ℝ)) ^ τ) *
          ‖r₃‖ ^ k) := by
        rw [Real.rpow_one]; field_simp [hkf]
    _ = _ := by rw [← Real.rpow_add h1k, ← Real.rpow_add h1k]

end Papers.arxiv_1405_1918

end
