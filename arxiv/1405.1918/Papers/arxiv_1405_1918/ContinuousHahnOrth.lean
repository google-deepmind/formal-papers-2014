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

public import Papers.arxiv_1405_1918.ContinuousHahn

import PaperLib.Analysis.SpecialFunctions.BarnesIntegral
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Continuous Hahn Orthogonality and $L^2$ Summability (`arXiv:1405.1918`)

Reflection/conjugation identities of `chRawWeight` and `continuousHahnPoly`, polynomial moment
integrability, weighted $L^2(\mathbb{R}, w_{\mathrm{CH}})$ membership, direct continuous Hahn
orthogonality `(9.4.2)` via Barnes's first lemma and Pfaff–Saalschütz, weighted $L^2$ growth, and
$L^2$ coefficient summability for Corollaries 6.6 and 6.7 under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

private abbrev chPch (n : ℕ) (z : ℂ) : ℂ := (ascPochhammer ℂ n).eval z

private lemma gamma_add_nat_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) :
    Complex.Gamma (u + (n : ℂ)) = Complex.Gamma u * chPch n u :=
  Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer fun m _ h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### 1. Weight Factorization, Reflection, Conjugation, and Weighted $L^2$ Membership -/

/-- Gamma-product factorization of the unnormalized continuous Hahn weight `chRawWeight`:
`(chRawWeight a c x : ℂ) = Γ(a + i x) Γ(c + i x) Γ(ā - i x) Γ(c̄ - i x)`. -/
theorem chRawWeight_eq_gamma_prod (a c : ℂ) (x : ℝ) :
    (chRawWeight a c x : ℂ) =
      Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ a - Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ c - Complex.I * (x : ℂ)) := by
  have hconj (w : ℂ) : starRingEnd ℂ (Gamma (w + I * (x : ℂ))) =
      Gamma (starRingEnd ℂ w - I * (x : ℂ)) := by
    rw [← Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  rw [chRawWeight_apply, ← normSq_eq_norm_sq, ← Complex.mul_conj, map_mul, hconj a, hconj c]
  ring

/-- Reflection-swap symmetry of continuous Hahn polynomials:
`p_n(x; a, b, c, d) = (-1)^n p_n(-x; c, d, a, b)`. -/
theorem eval_chPoly_neg_swap (a b c d x : ℂ) (n : ℕ) :
    (Polynomial.continuousHahnPoly a b c d n).eval x =
      (-1 : ℂ) ^ n * (Polynomial.continuousHahnPoly c d a b n).eval (-x) := by
  rw [eval_chPoly_eq_sum_pochhammer, eval_chPoly_eq_sum_pochhammer, mul_left_comm]
  refine congrArg (Complex.I ^ n * ·) ?_
  conv_rhs => rw [mul_sum, ← sum_range_reflect _ (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsign : (-1 : ℂ) ^ k = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) := by
    rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]; simp
  rw [Nat.sub_sub_self hkn, hsign]; simp only [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring

private lemma conj_eval_ascPochhammer (m : ℕ) (z : ℂ) :
    starRingEnd ℂ ((ascPochhammer ℂ m).eval z) = (ascPochhammer ℂ m).eval (starRingEnd ℂ z) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, map_mul, ih]; simp

/-- Reality on `ℝ` for conjugate-pair continuous Hahn parameters:
`starRingEnd ℂ (p_n(x; a, b, ā, b̄)) = p_n(x; a, b, ā, b̄)` for `x : ℝ`. -/
theorem conj_eval_chPoly_ofReal (a b : ℂ) (x : ℝ) (n : ℕ) :
    starRingEnd ℂ
        ((Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval
          (x : ℂ)) =
      (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ) := by
  suffices starRingEnd ℂ ((Polynomial.continuousHahnPoly a b (starRingEnd ℂ a)
        (starRingEnd ℂ b) n).eval (x : ℂ)) = (-1 : ℂ) ^ n *
      (Polynomial.continuousHahnPoly (starRingEnd ℂ a) (starRingEnd ℂ b) a b n).eval (-(x : ℂ))
    from this.trans (eval_chPoly_neg_swap _ _ _ _ _ _).symm
  rw [eval_chPoly_eq_sum_pochhammer, eval_chPoly_eq_sum_pochhammer, map_mul, map_pow,
    Complex.conj_I, neg_eq_neg_one_mul, mul_pow, mul_assoc, map_sum]
  refine congrArg ((-1 : ℂ) ^ n * ·) (congrArg (Complex.I ^ n * ·)
    (sum_congr rfl fun k _ ↦ ?_))
  simp only [map_div₀, map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_natCast,
    conj_eval_ascPochhammer, Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply,
    mul_neg, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add]

private lemma chRawWeight_nonneg (a c : ℂ) (x : ℝ) : 0 ≤ chRawWeight a c x := by
  rw [chRawWeight_apply]; positivity

private lemma continuous_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    Continuous (chRawWeight a c) := by
  have hγ (w : ℂ) (hw : 0 < w.re) :
      Continuous (fun x : ℝ ↦ Complex.Gamma (w + Complex.I * (x : ℂ))) :=
    continuous_iff_continuousAt.mpr fun x ↦ (Complex.analyticAt_Gamma fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)
  simp_rw [chRawWeight_def]
  exact ((hγ a ha).mul (hγ c hc)).norm.pow 2

/-- Integrability of `chRawWeight a c` on `ℝ` when `0 < a.re` and `0 < c.re`. -/
theorem integrable_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    Integrable (chRawWeight a c) volume := by
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, chRawWeight_def] using
    Complex.reCLM.integrable_comp (Complex.integrable_barnes_gamma_prod_conj_sq ha hc)

private lemma abs_im_pow_le_norm_ascPochhammer (a : ℂ) (x : ℝ) (N : ℕ) :
    |a.im + x| ^ N ≤ ‖chPch N (a + Complex.I * (x : ℂ))‖ := by
  induction N with
  | zero => simp [chPch]
  | succ m ih =>
    have him : |a.im + x| ≤ ‖a + Complex.I * (x : ℂ) + (m : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (a + Complex.I * (x : ℂ) + (m : ℂ))
    rw [pow_succ, chPch, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul ih him (abs_nonneg _) (norm_nonneg _)

/-- Absolute polynomial-moment integrability `|x| ^ N * chRawWeight a c x` on `ℝ` for
`0 < a.re` and `0 < c.re`. -/
theorem integrable_abs_pow_mul_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (N : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ N * chRawWeight a c x) volume := by
  have haN : 0 < (a + (N : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hmaj : Integrable (fun x : ℝ ↦
      2 ^ N * (1 + |a.im| ^ N) * chRawWeight a c x + 2 ^ N * chRawWeight (a + (N : ℂ)) c x)
      volume :=
    ((integrable_chRawWeight ha hc).const_mul _).add ((integrable_chRawWeight haN hc).const_mul _)
  refine hmaj.mono'
    (((continuous_abs.pow N).mul (continuous_chRawWeight ha hc)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) N) (chRawWeight_nonneg a c x))]
  let y : ℝ := |a.im + x|
  have hy_nn : 0 ≤ y := abs_nonneg _
  have hx_le : |x| ≤ y + |a.im| := by
    simpa [y, sub_neg_eq_add, sub_zero, abs_neg, add_comm] using abs_sub_le x (-a.im) 0
  have hmax_pow : (max y |a.im|) ^ N ≤ y ^ N + |a.im| ^ N := by
    rcases le_total y |a.im| with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith [pow_nonneg hy_nn N, pow_nonneg (abs_nonneg a.im) N]
  have hy_sq : y ^ N ≤ 1 + y ^ (2 * N) := by
    rcases le_total y 1 with hy1 | hy1
    · exact (pow_le_one₀ hy_nn hy1).trans (by linarith [pow_nonneg hy_nn (2 * N)])
    · exact (pow_le_pow_right₀ hy1 (by omega : N ≤ 2 * N)).trans (by linarith)
  have hxN : |x| ^ N ≤ 2 ^ N * (1 + |a.im| ^ N) + 2 ^ N * y ^ (2 * N) :=
    calc |x| ^ N ≤ (y + |a.im|) ^ N := pow_le_pow_left₀ (abs_nonneg x) hx_le N
      _ ≤ (2 * max y |a.im|) ^ N := pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left y |a.im|, le_max_right y |a.im|]) N
      _ = 2 ^ N * (max y |a.im|) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (y ^ N + |a.im| ^ N) := by gcongr
      _ ≤ 2 ^ N * (1 + y ^ (2 * N) + |a.im| ^ N) := by gcongr
      _ = 2 ^ N * (1 + |a.im| ^ N) + 2 ^ N * y ^ (2 * N) := by ring
  have hgamma_shift : y ^ (2 * N) * chRawWeight a c x ≤ chRawWeight (a + (N : ℂ)) c x := by
    have hGa := gamma_add_nat_of_re_pos (u := a + I * (x : ℂ)) (by simpa using ha) N
    rw [chRawWeight_apply, chRawWeight_apply, norm_mul, mul_pow, norm_mul, mul_pow,
      show a + (N : ℂ) + I * (x : ℂ) = a + I * (x : ℂ) + (N : ℂ) by ring, hGa, norm_mul, mul_pow]
    have hy2N : y ^ (2 * N) ≤ ‖chPch N (a + I * (x : ℂ))‖ ^ 2 := by
      rw [mul_comm 2 N, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hy_nn N) (abs_im_pow_le_norm_ascPochhammer a x N) 2
    exact (mul_le_mul_of_nonneg_right hy2N (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hxN (chRawWeight_nonneg a c x)).trans
    (by rw [add_mul, mul_assoc (2 ^ N) (y ^ (2 * N))]; gcongr)

/-- Polynomial-moment integrability `x ^ N * chRawWeight a c x` on `ℝ` for `0 < a.re` and
`0 < c.re`. -/
theorem integrableOn_pow_mul_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (N : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ N * chRawWeight a c x) volume := by
  refine (integrable_abs_pow_mul_chRawWeight ha hc N).mono'
    (((continuous_id.pow N).mul (continuous_chRawWeight ha hc)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (chRawWeight_nonneg a c x)]

private lemma integrable_poly_mul_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    (P : ℂ[X]) :
    Integrable (fun x : ℝ ↦ P.eval (x : ℂ) * (chRawWeight a c x : ℂ)) volume := by
  rw [show (fun x : ℝ ↦ P.eval (x : ℂ) * (chRawWeight a c x : ℂ)) = fun x : ℝ ↦
      ∑ k ∈ range (P.natDegree + 1), P.coeff k * ((x ^ k * chRawWeight a c x : ℝ) : ℂ) by
    ext x; rw [Polynomial.eval_eq_sum_range, sum_mul]
    exact sum_congr rfl fun k _ ↦ by push_cast; ring]
  exact integrable_finsetSum _ fun k _ ↦
    ((integrableOn_pow_mul_chRawWeight ha hc k).ofReal).const_mul (P.coeff k)

/-- Weighted $L^2(\mathbb{R}, w_{\mathrm{CH}})$ membership of
`x ↦ p_n(x; a, c, ā, c̄)` whenever `0 < a.re` and `0 < c.re`. -/
theorem memLp_chPoly_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (n : ℕ) :
    MemLp
      (fun x : ℝ ↦
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval (x : ℂ))
      2 (volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) := by
  let P := Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n
  have hcont : Continuous (fun x : ℝ ↦ P.eval (x : ℂ)) :=
    P.continuous.comp Complex.continuous_ofReal
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) :=
    ENNReal.measurable_ofReal.comp (continuous_chRawWeight ha hc).measurable
  rw [MeasureTheory.integrable_withDensity_iff hw_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (Complex.reCLM.integrable_comp (integrable_poly_mul_chRawWeight ha hc
    (P * P.map (starRingEnd ℂ)))).congr (Eventually.of_forall fun x ↦ ?_)
  have hmap : (P.map (starRingEnd ℂ)).eval (x : ℂ) = starRingEnd ℂ (P.eval (x : ℂ)) := by
    simpa only [Complex.conj_ofReal] using eval_map_apply (starRingEnd ℂ) (x : ℂ)
  have hsq : ((‖P.eval (x : ℂ)‖ ^ 2 * chRawWeight a c x : ℝ) : ℂ) =
      (P * P.map (starRingEnd ℂ)).eval (x : ℂ) * (chRawWeight a c x : ℂ) := by
    rw [eval_mul, hmap, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, ← Complex.mul_conj]
  simp only [Complex.reCLM_apply, ← hsq, Complex.ofReal_re,
    ENNReal.toReal_ofReal (chRawWeight_nonneg a c x)]

/-! ### 2. Direct Orthogonality `(9.4.2)` via Barnes First Lemma + Pfaff–Saalschütz -/

private lemma inner_sum_pfaffSaalschutz {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) {m s : ℕ} :
    ∑ r ∈ range (m + 1),
        ((m.choose r : ℂ) * (-1 : ℂ) ^ r * chPch r ((m : ℂ) + (a + b + c + d) - 1) *
          chPch (m - r) (a + c + (r : ℂ)) * chPch (m - r) (a + d + (r : ℂ))) *
        ((2 * Real.pi : ℂ) *
          (Complex.Gamma ((a + (r : ℂ)) + (c + (s : ℂ))) *
            Complex.Gamma ((a + (r : ℂ)) + d) * Complex.Gamma (b + (c + (s : ℂ))) *
            Complex.Gamma (b + d) /
            Complex.Gamma ((a + (r : ℂ)) + b + (c + (s : ℂ)) + d))) =
      (2 * Real.pi : ℂ) * Complex.Gamma (a + d + (m : ℂ)) *
        Complex.Gamma (a + c + (s : ℂ)) * Complex.Gamma (b + c + (s : ℂ)) *
        Complex.Gamma (b + d) *
        (chPch m (1 - (b + d) - (m : ℂ)) * chPch m (-(s : ℂ))) /
        (Complex.Gamma (a + b + c + d + (s : ℂ)) *
          chPch m (1 - (a + b + c + d + (s : ℂ)) - (m : ℂ))) := by
  let S := a + b + c + d
  have hac : 0 < (a + c).re := by simp; linarith
  have hS : 0 < S.re := by simp [S]; linarith
  have hSs : 0 < (S + (s : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hE : chPch m (a + c) ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac m
  have hEAB : chPch m ((a + c) - ((m : ℂ) + S - 1) - (a + c + (s : ℂ))) ≠ 0 := by
    rw [show (a + c) - ((m : ℂ) + S - 1) - (a + c + (s : ℂ)) = 1 - (S + (s : ℂ)) - (m : ℂ) by
      dsimp [S]; ring]
    dsimp only [chPch]; rw [Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
    exact mul_ne_zero (pow_ne_zero m (by norm_num))
      (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hSs m)
  have hps := Hypergeometric.terminatingGeneralized_pfaffSaalschutz m ((m : ℂ) + S - 1)
    (a + c + (s : ℂ)) (a + c) hE hEAB
  rw [show (a + c) - ((m : ℂ) + S - 1) - (a + c + (s : ℂ)) = 1 - (S + (s : ℂ)) - (m : ℂ) by
      dsimp [S]; ring,
    show 1 + ((m : ℂ) + S - 1) + (a + c + (s : ℂ)) - (a + c) - (m : ℂ) = S + (s : ℂ) by ring,
    show (a + c) - ((m : ℂ) + S - 1) = 1 - (b + d) - (m : ℂ) by dsimp [S]; ring,
    show (a + c) - (a + c + (s : ℂ)) = -(s : ℂ) by ring] at hps
  let C := (2 * Real.pi : ℂ) * chPch m (a + c) * Gamma (a + c + (s : ℂ)) *
    Gamma (a + d + (m : ℂ)) * Gamma (b + c + (s : ℂ)) * Gamma (b + d) / Gamma (S + (s : ℂ))
  have hterm : ∀ r ∈ range (m + 1),
      ((m.choose r : ℂ) * (-1 : ℂ) ^ r * chPch r ((m : ℂ) + S - 1) *
          chPch (m - r) (a + c + (r : ℂ)) * chPch (m - r) (a + d + (r : ℂ))) *
        ((2 * Real.pi : ℂ) *
          (Gamma ((a + (r : ℂ)) + (c + (s : ℂ))) * Gamma ((a + (r : ℂ)) + d) *
            Gamma (b + (c + (s : ℂ))) * Gamma (b + d) /
            Gamma ((a + (r : ℂ)) + b + (c + (s : ℂ)) + d))) =
        C * Hypergeometric.generalizedCoeff ![-(m : ℂ), (m : ℂ) + S - 1, a + c + (s : ℂ)]
          ![a + c, S + (s : ℂ)] 1 r := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hchoose : (m.choose r : ℂ) * (-1 : ℂ) ^ r = chPch r (-(m : ℂ)) / (r ! : ℂ) := by
      rw [Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial]; ring
    have hsplit_ac : chPch r (a + c) * chPch (m - r) (a + c + (r : ℂ)) = chPch m (a + c) := by
      rw [chPch, chPch, chPch, ← Hypergeometric.ascPochhammer_eval_add, Nat.add_sub_of_le hrm]
    have hG_ad : chPch (m - r) (a + d + (r : ℂ)) * Gamma ((a + (r : ℂ)) + d) =
        Gamma (a + d + (m : ℂ)) := by
      have h1 := gamma_add_nat_of_re_pos (u := a + d + (r : ℂ))
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) r]) (m - r)
      rw [add_assoc (a + d) (r : ℂ), ← Nat.cast_add, Nat.add_sub_of_le hrm] at h1
      rw [h1, show (a + (r : ℂ)) + d = a + d + (r : ℂ) by ring]; ring
    have hG_ac : Gamma ((a + (r : ℂ)) + (c + (s : ℂ))) =
        Gamma (a + c + (s : ℂ)) * chPch r (a + c + (s : ℂ)) := by
      rw [show (a + (r : ℂ)) + (c + (s : ℂ)) = a + c + (s : ℂ) + (r : ℂ) by ring,
        gamma_add_nat_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) s]) r]
    have hG_S : Gamma ((a + (r : ℂ)) + b + (c + (s : ℂ)) + d) =
        Gamma (S + (s : ℂ)) * chPch r (S + (s : ℂ)) := by
      rw [show (a + (r : ℂ)) + b + (c + (s : ℂ)) + d = S + (s : ℂ) + (r : ℂ) by dsimp [S]; ring,
        gamma_add_nat_of_re_pos hSs r]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, hchoose, hG_ac, hG_S]
    dsimp only [C]
    rw [show b + (c + (s : ℂ)) = b + c + (s : ℂ) by ring, ← hsplit_ac, ← hG_ad,
      show (a + (r : ℂ)) + d = a + d + (r : ℂ) by ring]
    simp only [div_eq_mul_inv, mul_inv]
    conv_lhs => rw [show chPch r (-(m : ℂ)) =
      chPch r (a + c) * (chPch r (a + c))⁻¹ * chPch r (-(m : ℂ)) by
        rw [mul_inv_cancel₀ (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac r), one_mul]]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, ← Hypergeometric.terminatingGeneralized_def, hps]
  dsimp only [C, S]; simp only [div_eq_mul_inv, mul_inv]
  conv_rhs => rw [show (2 * Real.pi : ℂ) =
    chPch m (a + c) * (chPch m (a + c))⁻¹ * (2 * Real.pi : ℂ) by rw [mul_inv_cancel₀ hE, one_mul]]
  ring

private lemma integral_chPoly_mul_general_le {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) {m n : ℕ} (hnm : n ≤ m) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a b c d m).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a b c d n).eval (x : ℂ) *
          (Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
            Complex.Gamma (c - Complex.I * (x : ℂ)) *
            Complex.Gamma (d - Complex.I * (x : ℂ))) =
      if m = n then
        (2 * Real.pi : ℂ) * chPch n ((n : ℂ) + a + b + c + d - 1) *
          Complex.Gamma ((n : ℂ) + a + c) * Complex.Gamma ((n : ℂ) + a + d) *
          Complex.Gamma ((n : ℂ) + b + c) * Complex.Gamma ((n : ℂ) + b + d) /
          ((n ! : ℂ) * Complex.Gamma (2 * (n : ℂ) + a + b + c + d))
      else 0 := by
  let S := a + b + c + d
  let pmCoeff : ℕ → ℂ := fun r ↦ (m.choose r : ℂ) * (-1 : ℂ) ^ r *
    chPch r ((m : ℂ) + S - 1) * chPch (m - r) (a + c + (r : ℂ)) * chPch (m - r) (a + d + (r : ℂ))
  let pnCoeff : ℕ → ℂ := fun s ↦ (n.choose s : ℂ) * (-1 : ℂ) ^ s *
    chPch s ((n : ℂ) + S - 1) * chPch (n - s) (c + a + (s : ℂ)) * chPch (n - s) (c + b + (s : ℂ))
  let K : ℕ → ℕ → ℝ → ℂ := fun r s x ↦
    Gamma ((a + (r : ℂ)) + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
      Gamma ((c + (s : ℂ)) - I * (x : ℂ)) * Gamma (d - I * (x : ℂ))
  have har (r : ℕ) : 0 < (a + (r : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hcs (s : ℕ) : 0 < (c + (s : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hK_int (r s : ℕ) : Integrable (K r s) volume :=
    Complex.integrable_barnes_gamma_prod_I_mul (har r) hb (hcs s) hd
  have hpre :
      (fun x : ℝ ↦
          (Polynomial.continuousHahnPoly a b c d m).eval (x : ℂ) *
            (Polynomial.continuousHahnPoly a b c d n).eval (x : ℂ) *
            (Gamma (a + I * (x : ℂ)) * Gamma (b + I * (x : ℂ)) *
              Gamma (c - I * (x : ℂ)) * Gamma (d - I * (x : ℂ)))) =
        fun x : ℝ ↦
          (I ^ m / (m ! : ℂ)) * ((-1 : ℂ) ^ n * (I ^ n / (n ! : ℂ))) *
            ∑ s ∈ range (n + 1), ∑ r ∈ range (m + 1), (pnCoeff s * pmCoeff r) • K r s x := by
    ext x
    rw [Polynomial.eval_continuousHahnPoly a b c d (x : ℂ) m,
      eval_chPoly_neg_swap a b c d (x : ℂ) n,
      Polynomial.eval_continuousHahnPoly c d a b (-(x : ℂ)) n]
    have hGa (r : ℕ) : chPch r (a + I * (x : ℂ)) * Gamma (a + I * (x : ℂ)) =
        Gamma ((a + (r : ℂ)) + I * (x : ℂ)) := by
      rw [mul_comm, ← gamma_add_nat_of_re_pos (u := a + I * (x : ℂ)) (by simpa using ha) r]
      congr 1; ring
    have hGc (s : ℕ) : chPch s (c - I * (x : ℂ)) * Gamma (c - I * (x : ℂ)) =
        Gamma ((c + (s : ℂ)) - I * (x : ℂ)) := by
      rw [mul_comm, ← gamma_add_nat_of_re_pos (u := c - I * (x : ℂ)) (by simpa using hc) s]
      congr 1; ring
    rw [show c + I * (-(x : ℂ)) = c - I * (x : ℂ) by ring,
      show (n : ℂ) + c + d + a + b - 1 = (n : ℂ) + S - 1 by dsimp [S]; ring,
      show (m : ℂ) + a + b + c + d - 1 = (m : ℂ) + S - 1 by dsimp [S]; ring,
      ← mul_assoc ((-1 : ℂ) ^ n), mul_mul_mul_comm (I ^ m / (m ! : ℂ)),
      mul_assoc ((I ^ m / (m ! : ℂ)) * _)]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ ?_
    dsimp only [K, pmCoeff, pnCoeff, chPch, smul_eq_mul]; rw [← hGa r, ← hGc s]; ring
  have hint_outer : ∀ s ∈ range (n + 1),
      Integrable (fun x : ℝ ↦ ∑ r ∈ range (m + 1), (pnCoeff s * pmCoeff r) • K r s x) volume :=
    fun s _ ↦ integrable_finsetSum _ fun r _ ↦ (hK_int r s).smul (pnCoeff s * pmCoeff r)
  rw [hpre, integral_const_mul, integral_finsetSum (range (n + 1)) hint_outer]
  have hinner (s : ℕ) :
      ∫ x : ℝ, ∑ r ∈ range (m + 1), (pnCoeff s * pmCoeff r) • K r s x = pnCoeff s *
        ((2 * Real.pi : ℂ) * Gamma (a + d + (m : ℂ)) * Gamma (a + c + (s : ℂ)) *
          Gamma (b + c + (s : ℂ)) * Gamma (b + d) *
          (chPch m (1 - (b + d) - (m : ℂ)) * chPch m (-(s : ℂ))) /
          (Gamma (S + (s : ℂ)) * chPch m (1 - (S + (s : ℂ)) - (m : ℂ)))) := by
    have hint_in (r : ℕ) : Integrable (fun x : ℝ ↦ (pnCoeff s * pmCoeff r) • K r s x) volume :=
      (hK_int r s).smul (pnCoeff s * pmCoeff r)
    rw [integral_finsetSum (range (m + 1)) fun r _ ↦ hint_in r]
    dsimp only [K]; simp_rw [integral_smul, smul_eq_mul, mul_assoc (pnCoeff s), ← mul_sum,
      fun r ↦ Complex.integral_barnes_gamma_prod_I_mul (har r) hb (hcs s) hd]
    exact congrArg (pnCoeff s * ·) (inner_sum_pfaffSaalschutz ha hb hc hd)
  simp_rw [hinner]
  by_cases heq : m = n
  · subst heq; simp only [↓reduceIte]; rw [sum_eq_single m]
    · have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hneg_pow_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hneg_m : (ascPochhammer ℂ m).eval (-(m : ℂ)) = (-1 : ℂ) ^ m * (m ! : ℂ) := by
        have h1 := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) m m
        rwa [Nat.choose_self, Nat.cast_one, mul_one, div_eq_iff hmf] at h1
      have h_bd : Gamma (b + d) *
            ((-1 : ℂ) ^ m * ((ascPochhammer ℂ m).eval (b + d) * ((-1 : ℂ) ^ m * (m ! : ℂ)))) =
          Gamma ((m : ℂ) + b + d) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m * (m ! : ℂ)) := by
        rw [show Gamma ((m : ℂ) + b + d) = Gamma (b + d) * chPch m (b + d) by
          rw [← gamma_add_nat_of_re_pos (by simp; linarith) m]; congr 1; ring]
        dsimp only [chPch]; ring
      have h_S : Gamma (S + (m : ℂ)) * ((-1 : ℂ) ^ m * (ascPochhammer ℂ m).eval (S + (m : ℂ))) =
          (-1 : ℂ) ^ m * Gamma (2 * (m : ℂ) + a + b + c + d) := by
        rw [show Gamma (2 * (m : ℂ) + a + b + c + d) = Gamma (S + (m : ℂ)) * chPch m (S + (m : ℂ))
          by rw [← gamma_add_nat_of_re_pos (by simp [S]; linarith [Nat.cast_nonneg (α := ℝ) m]) m]
             congr 1; dsimp [S]; ring]
        dsimp only [chPch]; ring
      have hneg2 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hI_part : I ^ m / (m ! : ℂ) * ((-1 : ℂ) ^ m * (I ^ m / (m ! : ℂ))) =
          (-1 : ℂ) ^ m * (-1 : ℂ) ^ m * (m ! : ℂ)⁻¹ ^ 2 := by
        rw [show I ^ m / (m ! : ℂ) * ((-1 : ℂ) ^ m * (I ^ m / (m ! : ℂ))) =
          (I ^ m * I ^ m) * (-1 : ℂ) ^ m * (m ! : ℂ)⁻¹ ^ 2 by ring, ← mul_pow, Complex.I_mul_I]
      dsimp only [pnCoeff, chPch]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, ascPochhammer_zero, eval_one,
        mul_one, one_mul]
      rw [Hypergeometric.ascPochhammer_eval_one_sub_sub_nat m (b + d), hneg_m,
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat m (S + (m : ℂ)),
        show a + d + (m : ℂ) = (m : ℂ) + a + d by ring,
        show a + c + (m : ℂ) = (m : ℂ) + a + c by ring,
        show b + c + (m : ℂ) = (m : ℂ) + b + c by ring, hI_part]
      simp only [mul_assoc]
      rw [h_bd, h_S]; simp only [div_eq_mul_inv, mul_inv]
      calc _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
              ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ m)⁻¹) * ((m ! : ℂ) * (m ! : ℂ)⁻¹) *
              ((2 * Real.pi : ℂ) * (ascPochhammer ℂ m).eval ((m : ℂ) + S - 1) *
                Gamma ((m : ℂ) + a + c) * Gamma ((m : ℂ) + a + d) *
                Gamma ((m : ℂ) + b + c) * Gamma ((m : ℂ) + b + d) *
                ((m ! : ℂ)⁻¹ * (Gamma (2 * (m : ℂ) + a + b + c + d))⁻¹)) := by dsimp only [S]; ring
        _ = _ := by
            rw [hneg2, mul_inv_cancel₀ hneg_pow_ne, mul_inv_cancel₀ hmf,
              show (m : ℂ) + S - 1 = (m : ℂ) + a + b + c + d - 1 by dsimp [S]; ring]
            ring
    · intro s hs hsm; dsimp only [chPch]
      rw [ascPochhammer_eval_neg_natCast_of_lt
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hs)) hsm),
        mul_zero, mul_zero, zero_div, mul_zero]
    · simp
  · simp only [heq, ↓reduceIte]; rw [sum_eq_zero fun s hs ↦ ?_, mul_zero]; dsimp only [chPch]
    rw [ascPochhammer_eval_neg_natCast_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hs))
      (lt_of_le_of_ne hnm (Ne.symm heq))), mul_zero, mul_zero, zero_div, mul_zero]

/-- **General continuous Hahn orthogonality relation `(9.4.2)`**: for all `a b c d : ℂ` with
`0 < a.re, b.re, c.re, d.re` and all `m, n : ℕ`, proved directly via Barnes's first lemma and
the Pfaff–Saalschütz `₃F₂(1)` summation theorem. -/
theorem integral_chPoly_mul_general {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) (m n : ℕ) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a b c d m).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a b c d n).eval (x : ℂ) *
          (Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
            Complex.Gamma (c - Complex.I * (x : ℂ)) *
            Complex.Gamma (d - Complex.I * (x : ℂ))) =
      if m = n then
        (2 * Real.pi : ℂ) *
          (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
          Complex.Gamma ((n : ℂ) + a + c) * Complex.Gamma ((n : ℂ) + a + d) *
          Complex.Gamma ((n : ℂ) + b + c) * Complex.Gamma ((n : ℂ) + b + d) /
          ((n ! : ℂ) * Complex.Gamma (2 * (n : ℂ) + a + b + c + d))
      else 0 := by
  rcases le_total n m with hnm | hmn
  · exact integral_chPoly_mul_general_le ha hb hc hd hnm
  · have h := integral_chPoly_mul_general_le ha hb hc hd hmn
    simp only [mul_comm ((Polynomial.continuousHahnPoly a b c d n).eval (x := _)) _] at h
    rw [h]; rcases eq_or_ne m n with rfl | hne <;> [simp; simp [hne, hne.symm]]

/-- Off-diagonal continuous Hahn orthogonality under conjugate-pair parameters. -/
theorem integral_chPoly_mul_of_ne {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) m).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval
            (x : ℂ) *
          (chRawWeight a b x : ℂ) = 0 := by
  have h := integral_chPoly_mul_general ha hb (by simpa using ha : 0 < (starRingEnd ℂ a).re)
    (by simpa using hb : 0 < (starRingEnd ℂ b).re) m n
  simp only [hmn, ↓reduceIte, ← chRawWeight_eq_gamma_prod a b] at h; exact h

/-- Diagonal continuous Hahn $L^2$ orthogonality norm in pole-free form. -/
theorem integral_chPoly_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval
            (x : ℂ) *
          (chRawWeight a b x : ℂ) =
      (2 * Real.pi : ℂ) *
        (ascPochhammer ℂ n).eval ((n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
        Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ a) *
        Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ b) *
        Complex.Gamma ((n : ℂ) + b + starRingEnd ℂ a) *
        Complex.Gamma ((n : ℂ) + b + starRingEnd ℂ b) /
        ((n ! : ℂ) * Complex.Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b)) := by
  have h := integral_chPoly_mul_general ha hb (by simpa using ha : 0 < (starRingEnd ℂ a).re)
    (by simpa using hb : 0 < (starRingEnd ℂ b).re) n n
  simp only [↓reduceIte, ← chRawWeight_eq_gamma_prod a b] at h
  rw [h, show (n : ℂ) + a + b + starRingEnd ℂ a + starRingEnd ℂ b - 1 =
      (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 by ring,
    show 2 * (n : ℂ) + a + b + starRingEnd ℂ a + starRingEnd ℂ b =
      2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b by ring]

/-- Koekoek `(9.4.2)` form of the diagonal continuous Hahn $L^2$ orthogonality norm when
`(n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b ≠ 1`. -/
theorem integral_chPoly_sq_koekoek {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {n : ℕ}
    (hne : (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b ≠ 1) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval
            (x : ℂ) *
          (chRawWeight a b x : ℂ) =
      (2 * Real.pi : ℂ) *
        Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ a) *
        Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ b) *
        Complex.Gamma ((n : ℂ) + b + starRingEnd ℂ a) *
        Complex.Gamma ((n : ℂ) + b + starRingEnd ℂ b) /
        ((n ! : ℂ) * (2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1)) := by
  let u := (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1
  have hu : ∀ m : ℕ, u + (m : ℂ) ≠ 0 := fun m hm ↦ match m with
    | 0 => hne (by dsimp [u] at hm; linear_combination hm)
    | k + 1 => by
      have hre := congrArg Complex.re hm
      simp only [u, add_re, sub_re, conj_re, natCast_re, one_re, zero_re] at hre
      push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hG_eq : Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b) =
      Gamma u * chPch n u * (2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) := by
    have h1 := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer (u := u) (n := n + 1)
      fun m _ ↦ hu m
    rw [show u + ((n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b by
        dsimp [u]; push_cast; ring,
      ascPochhammer_succ_eval, show u + (n : ℂ) =
        2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 by dsimp [u]; ring] at h1
    rw [h1]; dsimp only [chPch]; ring
  have hGu_ne : Gamma u ≠ 0 := Gamma_ne_zero fun m hm ↦ hu m (by linear_combination hm)
  have hP_ne : chPch n u ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero fun m _ ↦ hu m
  have h2n_ne : 2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 ≠ 0 := by
    simpa only [show u + (n : ℂ) = 2 * (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 by
      dsimp [u]; ring] using hu n
  rw [integral_chPoly_sq ha hb n, show (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 = u
    from rfl, hG_eq]
  dsimp only [chPch] at hP_ne ⊢
  field_simp [hGu_ne, hP_ne, h2n_ne, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma integral_withDensity_chRawWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) =
      ∫ x : ℝ, chRawWeight a c x • f x := by
  have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) :=
    ENNReal.measurable_ofReal.comp (continuous_chRawWeight ha hc).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (chRawWeight_nonneg a c _)]

/-- Weighted-measure orthogonality of `p_m(x; a, c, ā, c̄)` and `p_n(x; a, c, ā, c̄)` with
respect to `volume.withDensity (fun x ↦ ENNReal.ofReal (chRawWeight a c x))`. -/
theorem integral_withDensity_chPoly_mul {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (m n : ℕ) :
    ∫ x : ℝ,
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) m).eval (x : ℂ) *
          (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval
            (x : ℂ)
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) =
      if m = n then
        (2 * Real.pi : ℂ) *
          (ascPochhammer ℂ n).eval ((n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
          Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ a) *
          Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ c) *
          Complex.Gamma ((n : ℂ) + c + starRingEnd ℂ a) *
          Complex.Gamma ((n : ℂ) + c + starRingEnd ℂ c) /
          ((n ! : ℂ) * Complex.Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c))
      else 0 := by
  rw [integral_withDensity_chRawWeight ha hc]
  simp_rw [Complex.real_smul, mul_comm (chRawWeight a c _ : ℂ)]
  split_ifs with hmn
  · subst hmn; exact integral_chPoly_sq ha hc m
  · exact integral_chPoly_mul_of_ne ha hc hmn

/-- Norm-squared integral of `p_n(x; a, c, ā, c̄)` with respect to
`volume.withDensity (fun x ↦ ENNReal.ofReal (chRawWeight a c x))`. -/
theorem integral_withDensity_norm_chPoly_sq {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) (n : ℕ) :
    ∫ x : ℝ,
        ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval
          (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) =
      2 * Real.pi *
        ‖(ascPochhammer ℂ n).eval ((n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ a) *
            Complex.Gamma ((n : ℂ) + a + starRingEnd ℂ c) *
            Complex.Gamma ((n : ℂ) + c + starRingEnd ℂ a) *
            Complex.Gamma ((n : ℂ) + c + starRingEnd ℂ c) /
            ((n ! : ℂ) *
              Complex.Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c))‖ := by
  let P := Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n
  rw [integral_withDensity_chRawWeight ha hc]
  change ∫ x : ℝ, chRawWeight a c x • ‖P.eval (x : ℂ)‖ ^ 2 = _
  have hnn : 0 ≤ ∫ x : ℝ, chRawWeight a c x • ‖P.eval (x : ℂ)‖ ^ 2 :=
    integral_nonneg fun x ↦ smul_nonneg (chRawWeight_nonneg a c x) (sq_nonneg _)
  have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume)
    (f := fun x : ℝ ↦ chRawWeight a c x • ‖P.eval (x : ℂ)‖ ^ 2)).symm
  simp only [RCLike.ofReal_eq_complex_ofReal] at hof
  have hsq : ((∫ x : ℝ, chRawWeight a c x • ‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) *
        ((ascPochhammer ℂ n).eval ((n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
          Gamma ((n : ℂ) + a + starRingEnd ℂ a) * Gamma ((n : ℂ) + a + starRingEnd ℂ c) *
          Gamma ((n : ℂ) + c + starRingEnd ℂ a) * Gamma ((n : ℂ) + c + starRingEnd ℂ c) /
          ((n ! : ℂ) * Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c))) := by
    rw [hof, show (fun x : ℝ ↦ ((chRawWeight a c x • ‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ ↦ P.eval (x : ℂ) * P.eval (x : ℂ) * (chRawWeight a c x : ℂ) by
      ext x; rw [smul_eq_mul, ofReal_mul, ← normSq_eq_norm_sq, ← Complex.mul_conj,
        conj_eval_chPoly_ofReal a c x n]; ring,
      integral_chPoly_sq ha hc n]; ring
  have hnorm := congrArg norm hsq; rw [norm_real, Real.norm_of_nonneg hnn] at hnorm
  rw [hnorm, norm_mul, Complex.norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-! ### 3. Weighted $L^2$ Growth Bound and Generating-Function $L^2$ Summability -/

/-- Weighted $L^2(\mathbb{R}, w_{\mathrm{CH}})$ factorial-power growth bound for continuous Hahn
polynomials: `∫ ‖p_n(x; a, c, ā, c̄)‖^2 dμ ≤ (K * n! * (1 + n)^σ)^2`. -/
theorem exists_ch_l2_bound {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ n : ℕ,
      ∫ x : ℝ,
          ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval
            (x : ℂ)‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) ≤
        (K * (n ! : ℝ) * (1 + (n : ℝ)) ^ σ) ^ 2 := by
  let S := a + starRingEnd ℂ a + c + starRingEnd ℂ c
  have hS : 0 < S.re := by simp [S]; linarith
  let C₀ := 2 * Real.pi * (‖Gamma S‖⁻¹ * max 1 (S.re⁻¹)) *
    (‖Gamma (a + starRingEnd ℂ a)‖ * ‖Gamma (a + starRingEnd ℂ c)‖ *
      ‖Gamma (c + starRingEnd ℂ a)‖ * ‖Gamma (c + starRingEnd ℂ c)‖)
  let K := Real.sqrt (max C₀ 1)
  let σ := (‖a + starRingEnd ℂ a‖ + ‖a + starRingEnd ℂ c‖ +
    ‖c + starRingEnd ℂ a‖ + ‖c + starRingEnd ℂ c‖ + 2) / 2
  refine ⟨K, σ, Real.sqrt_pos.mpr (by positivity), by positivity, fun n ↦ ?_⟩
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hγ_le (u : ℂ) (hu : 0 < u.re) :
      ‖Gamma ((n : ℂ) + u)‖ ≤ ‖Gamma u‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖u‖ := by
    rw [add_comm (n : ℂ) u, gamma_add_nat_of_re_pos hu n, chPch, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Hypergeometric.norm_ascPochhammer_le u n) (norm_nonneg _)
  have hratio_le :
      ‖(ascPochhammer ℂ n).eval ((n : ℂ) + S - 1) / Gamma (2 * (n : ℂ) + S)‖ ≤
        ‖Gamma S‖⁻¹ * max 1 (S.re⁻¹) * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, one_div,
        norm_inv, add_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact le_mul_of_one_le_right (inv_nonneg.mpr (norm_nonneg _)) (le_max_left 1 _)
    | succ m =>
      have hsp1 := Hypergeometric.ascPochhammer_eval_add m (m + 2) S
      rw [show m + (m + 2) = 2 * (m + 1) by omega] at hsp1
      have hlin : (1 : ℝ) ≤ ‖S + (m : ℂ) + ((m + 1 : ℕ) : ℂ)‖ :=
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) m] :
          (1 : ℝ) ≤ (S + (m : ℂ) + ((m + 1 : ℕ) : ℂ)).re).trans (re_le_norm _)
      have hrew : (ascPochhammer ℂ (m + 1)).eval (((m + 1 : ℕ) : ℂ) + S - 1) /
            Gamma (2 * ((m + 1 : ℕ) : ℂ) + S) =
          (Gamma S)⁻¹ * ((ascPochhammer ℂ m).eval S)⁻¹ *
            (S + (m : ℂ) + ((m + 1 : ℕ) : ℂ))⁻¹ := by
        rw [show 2 * ((m + 1 : ℕ) : ℂ) + S = S + ((2 * (m + 1) : ℕ) : ℂ) by push_cast; ring,
          gamma_add_nat_of_re_pos hS (2 * (m + 1)), chPch, hsp1,
          ascPochhammer_succ_eval (m + 1) (S + (m : ℂ)),
          show ((m + 1 : ℕ) : ℂ) + S - 1 = S + (m : ℂ) by push_cast; ring]
        field_simp [Gamma_ne_zero_of_re_pos hS,
          Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hS m,
          Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hS m (m + 1),
          norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hlin)]
      have hm_le : (1 + (m : ℝ)) / (m ! : ℝ) ≤
          (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 / ((m + 1 : ℕ)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          div_le_div_iff₀ (Nat.cast_pos.mpr m.factorial_pos) (by positivity)]
        have hsq := mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m] :
          (1 + (m : ℝ)) * ((m : ℝ) + 1) ≤ (1 + ((m : ℝ) + 1)) ^ 2)
          (by positivity : (0 : ℝ) ≤ (m ! : ℝ))
        linarith
      rw [hrew, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (Hypergeometric.inv_norm_ascPochhammer_le hS m)
        (inv_nonneg.mpr (norm_nonneg (Gamma S)))) (inv_le_one_of_one_le₀ hlin)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans ?_
      rw [mul_one, show ‖Gamma S‖⁻¹ * (max 1 (S.re⁻¹) * (1 + (m : ℝ)) / (m ! : ℝ)) =
        (‖Gamma S‖⁻¹ * max 1 (S.re⁻¹)) * ((1 + (m : ℝ)) / (m ! : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_eq (by ring)
  rw [integral_withDensity_norm_chPoly_sq ha hc n,
    show (ascPochhammer ℂ n).eval ((n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
        Gamma ((n : ℂ) + a + starRingEnd ℂ a) * Gamma ((n : ℂ) + a + starRingEnd ℂ c) *
        Gamma ((n : ℂ) + c + starRingEnd ℂ a) * Gamma ((n : ℂ) + c + starRingEnd ℂ c) /
        ((n ! : ℂ) * Gamma (2 * (n : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c)) =
      ((ascPochhammer ℂ n).eval ((n : ℂ) + S - 1) / Gamma (2 * (n : ℂ) + S)) * (n ! : ℂ)⁻¹ *
        (Gamma ((n : ℂ) + a + starRingEnd ℂ a) * Gamma ((n : ℂ) + a + starRingEnd ℂ c) *
          Gamma ((n : ℂ) + c + starRingEnd ℂ a) * Gamma ((n : ℂ) + c + starRingEnd ℂ c)) by
      simp only [S, add_assoc]; ring,
    norm_mul, norm_mul, norm_inv, norm_natCast]
  simp only [norm_mul]
  have hnf_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hK2 : C₀ ≤ K ^ 2 := (le_max_left C₀ 1).trans_eq (Real.sq_sqrt (by positivity)).symm
  calc _ ≤ 2 * Real.pi *
          ((‖Gamma S‖⁻¹ * max 1 (S.re⁻¹) * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ)) * (n ! : ℝ)⁻¹ *
            ((‖Gamma (a + starRingEnd ℂ a)‖ * (n ! : ℝ) *
                (1 + (n : ℝ)) ^ ‖a + starRingEnd ℂ a‖) *
              (‖Gamma (a + starRingEnd ℂ c)‖ * (n ! : ℝ) *
                (1 + (n : ℝ)) ^ ‖a + starRingEnd ℂ c‖) *
              (‖Gamma (c + starRingEnd ℂ a)‖ * (n ! : ℝ) *
                (1 + (n : ℝ)) ^ ‖c + starRingEnd ℂ a‖) *
              (‖Gamma (c + starRingEnd ℂ c)‖ * (n ! : ℝ) *
                (1 + (n : ℝ)) ^ ‖c + starRingEnd ℂ c‖))) := by
        gcongr <;> simpa only [add_assoc] using hγ_le _ (by simp; linarith)
    _ = C₀ * (n ! : ℝ) ^ 2 *
          ((1 + (n : ℝ)) ^ (2 : ℝ) * (1 + (n : ℝ)) ^ ‖a + starRingEnd ℂ a‖ *
            (1 + (n : ℝ)) ^ ‖a + starRingEnd ℂ c‖ * (1 + (n : ℝ)) ^ ‖c + starRingEnd ℂ a‖ *
            (1 + (n : ℝ)) ^ ‖c + starRingEnd ℂ c‖) := by
        rw [show (1 + (n : ℝ)) ^ 2 = (1 + (n : ℝ)) ^ (2 : ℝ) by norm_cast]
        dsimp only [C₀]; field_simp [hnf_ne]
    _ = C₀ * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ (2 * σ) := by
        rw [← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n]
        congr 2; dsimp only [σ]; ring
    _ ≤ K ^ 2 * (n ! : ℝ) ^ 2 * (1 + (n : ℝ)) ^ (2 * σ) := by gcongr
    _ = (K * (n ! : ℝ) * (1 + (n : ℝ)) ^ σ) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (n : ℝ)) ^ σ) 2,
          ← Real.rpow_mul h1n.le, mul_comm σ]; norm_num

private lemma norm_poch_shift_ratio_le {u₁ u₂ : ℂ} (hu₂ : 0 < u₂.re) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval ((k : ℂ) + u₁ - 1) /
        (ascPochhammer ℂ k).eval ((k : ℂ) + u₂ - 1)‖ ≤
      max 1 (u₂.re⁻¹) * (1 + (k : ℝ)) ^ (1 + ‖u₁‖) := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 := Hypergeometric.norm_ascPochhammer_add_div_le hu₂ u₁ m (m + 1)
    rw [show (m : ℂ) + u₁ = ((m + 1 : ℕ) : ℂ) + u₁ - 1 by push_cast; ring,
      show (m : ℂ) + u₂ = ((m + 1 : ℕ) : ℂ) + u₂ - 1 by push_cast; ring, max_comm] at h1
    exact h1

private lemma one_add_le_two_mul_factorial : ∀ m : ℕ, 1 + (m : ℝ) ≤ 2 * (m ! : ℝ)
  | 0 => by norm_num
  | k + 1 => by
    have h1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast k.factorial_pos
    have h2 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; nlinarith

private lemma inv_norm_poch_shift_half_le {r : ℝ} (hr : 0 < r) (hne : r ≠ 1 / 2) (k m : ℕ) :
    (‖(ascPochhammer ℂ m).eval ((r : ℂ) + ((k : ℂ) - 1) / 2)‖)⁻¹ ≤
      max (max 1 (r⁻¹) * 2) (max 1 (2 * |r - 1 / 2|⁻¹)) := by
  cases k with
  | zero => cases m with
    | zero =>
      simp only [ascPochhammer_zero, eval_one, norm_one, inv_one]
      exact le_max_of_le_right (le_max_left _ _)
    | succ s =>
      have hw : (0 : ℝ) < ((r + 1 / 2 : ℝ) : ℂ).re := by simp; linarith
      have hs_ge : 1 / 2 ≤ ‖(ascPochhammer ℂ s).eval ((r + 1 / 2 : ℝ) : ℂ)‖ := match s with
        | 0 => by simp; norm_num
        | t + 1 => by
          have hlow := Hypergeometric.le_norm_ascPochhammer hw (Nat.succ_pos t)
          simp only [ofReal_re, Nat.succ_sub_one] at hlow
          have htf : (1 : ℝ) ≤ (t ! : ℝ) := by exact_mod_cast t.factorial_pos
          nlinarith
      have hprod : |r - 1 / 2| * (1 / 2) ≤
          ‖(ascPochhammer ℂ (s + 1)).eval ((r : ℂ) + (((0 : ℕ) : ℂ) - 1) / 2)‖ := by
        rw [show (r : ℂ) + (((0 : ℕ) : ℂ) - 1) / 2 = ((r - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Hypergeometric.ascPochhammer_eval_succ_left, norm_mul,
          show ((r - 1 / 2 : ℝ) : ℂ) + 1 = ((r + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hs_ge (abs_nonneg _)
      have hinv := inv_anti₀ (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)) hprod
      rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_comm] at hinv
      exact hinv.trans ((le_max_right (1 : ℝ) _).trans (le_max_right (max 1 (r⁻¹) * 2) _))
  | succ p =>
    have hre_eq : ((r : ℂ) + (((p + 1 : ℕ) : ℂ) - 1) / 2).re = r + (p : ℝ) / 2 := by
      rw [show (((p + 1 : ℕ) : ℂ) - 1) / 2 = (((p : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_add, ofReal_re]
    have hu : 0 < ((r : ℂ) + (((p + 1 : ℕ) : ℂ) - 1) / 2).re := by
      rw [hre_eq]; linarith [Nat.cast_nonneg (α := ℝ) p]
    have hinv_le : ((r : ℂ) + (((p + 1 : ℕ) : ℂ) - 1) / 2).re⁻¹ ≤ r⁻¹ :=
      inv_anti₀ hr (by rw [hre_eq]; linarith [Nat.cast_nonneg (α := ℝ) p])
    have hm_le : (1 + (m : ℝ)) / (m ! : ℝ) ≤ 2 :=
      (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mpr (one_add_le_two_mul_factorial m)
    refine (Hypergeometric.inv_norm_ascPochhammer_le hu m).trans ?_; rw [mul_div_assoc]
    exact (mul_le_mul (max_le_max_left 1 hinv_le) hm_le (by positivity) (by positivity)).trans
      (le_max_left _ _)

private lemma norm_ch_4F5_le (ρ : ℂ) {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hne : a.re + b.re ≠ 1 / 2) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ k : ℕ,
      ‖Hypergeometric.generalized
        ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2,
          ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
          (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2,
          (b.re : ℂ) - (c.re : ℂ)]
        ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2,
          (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2,
          (b.re : ℂ) + (k : ℂ) / 2,
          (b.re : ℂ) + ((k : ℂ) + 1) / 2,
          (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
        (-(ρ ^ 2) / 4)‖ ≤ M₁ := by
  have hre_half (x y : ℝ) : ((x : ℂ) + (y : ℂ) + 1 / 2).re = x + y + 1 / 2 := by
    rw [add_re, add_re, ofReal_re, ofReal_re]; norm_num
  have hab_r : 0 < a.re + b.re := by linarith
  have hac_r : 0 < ((a.re : ℂ) + (c.re : ℂ) + 1 / 2).re := by rw [hre_half]; linarith
  have hb_r : 0 < ((b.re : ℂ)).re := by simpa using hb
  have hb_half_r : 0 < ((b.re : ℂ) + 1 / 2).re := by rw [add_re, ofReal_re]; norm_num; linarith
  have hb_one_r : 0 < ((b.re : ℂ) + 1).re := by simp; linarith
  let C₀ := max (max 1 ((a.re + b.re)⁻¹) * 2) (max 1 (2 * |a.re + b.re - 1 / 2|⁻¹))
  let C₁ := max 1 ((a.re + b.re)⁻¹)
  let Kb := max (b.re⁻¹) 1
  let Kac_r := max ((a.re + c.re + 1 / 2)⁻¹) 1
  let C₄₅ := Kb * Kb * Kac_r * C₁ * C₀
  let u₀ := (a.re : ℂ) + (b.re : ℂ)
  let τ₄₅ := (1 + (‖u₀ / 2‖ + 1)) + (1 + (‖u₀ / 2‖ + 1)) +
    (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖) + ‖(b.re : ℂ) - (c.re : ℂ)‖ + 1
  let R : ℝ := ‖ρ‖ ^ 2 / 4
  have hmaj : Summable (fun m : ℕ ↦ C₄₅ * ((1 + (m : ℝ)) ^ τ₄₅ * R ^ m / (m ! : ℝ))) := by
    simpa only [mul_div_assoc] using (Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial
      τ₄₅ (by positivity : 0 ≤ R)).mul_left C₄₅
  refine ⟨∑' m : ℕ, C₄₅ * ((1 + (m : ℝ)) ^ τ₄₅ * R ^ m / (m ! : ℝ)),
    tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
  let av : Fin 4 → ℂ :=
    ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2, ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
      (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
  let bv : Fin 5 → ℂ :=
    ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2, (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2,
      (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + ((k : ℂ) + 1) / 2,
      (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
  have hcoeff_bd (m : ℕ) :
      ‖Hypergeometric.generalizedCoeff av bv (-(ρ ^ 2) / 4) m‖ ≤
        C₄₅ * ((1 + (m : ℝ)) ^ τ₄₅ * R ^ m / (m ! : ℝ)) := by
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have h1_le : 1 ≤ 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hexp_half : (1 + (m : ℝ)) ^ (1 + ‖u₀ / 2 + 1 / 2‖) ≤
        (1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)) := Real.rpow_le_rpow_of_exponent_le h1_le
      (by linarith [norm_add_le (u₀ / 2) (1 / 2 : ℂ), (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1)])
    have hKb_half : max (((b.re : ℂ) + 1 / 2).re⁻¹) 1 ≤ Kb := max_le (le_max_of_le_left
      (inv_anti₀ hb (by rw [add_re, ofReal_re]; norm_num))) (le_max_right _ _)
    have hKb_one : max (((b.re : ℂ) + 1).re⁻¹) 1 ≤ Kb :=
      max_le (le_max_of_le_left (inv_anti₀ hb (by simp))) (le_max_right _ _)
    have hpair01 :
        ‖((ascPochhammer ℂ m).eval (av 0) * (ascPochhammer ℂ m).eval (av 1)) /
            ((ascPochhammer ℂ m).eval (bv 2) * (ascPochhammer ℂ m).eval (bv 3))‖ ≤
          (Kb * Kb) * ((1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)) *
            (1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1))) := by
      rcases Nat.even_or_odd k with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hb0 := Hypergeometric.norm_ascPochhammer_add_div_le hb_r (u₀ / 2) p m
        rw [ofReal_re] at hb0
        have hb1 := Hypergeometric.norm_ascPochhammer_add_div_le hb_half_r (u₀ / 2 + 1 / 2) p m
        rw [show av 0 = (p : ℂ) + u₀ / 2 by dsimp [av, u₀]; push_cast; ring,
          show av 1 = (p : ℂ) + (u₀ / 2 + 1 / 2) by dsimp [av, u₀]; push_cast; ring,
          show bv 2 = (p : ℂ) + (b.re : ℂ) by dsimp [bv]; push_cast; ring,
          show bv 3 = (p : ℂ) + ((b.re : ℂ) + 1 / 2) by dsimp [bv]; push_cast; ring,
          ← div_mul_div_comm, norm_mul]
        have hexp1 : (1 + (m : ℝ)) ^ (1 + ‖u₀ / 2‖) ≤ (1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
        exact (mul_le_mul (hb0.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
          (hb1.trans (mul_le_mul hKb_half hexp_half (by positivity) (by positivity)))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · have hb0 := Hypergeometric.norm_ascPochhammer_add_div_le hb_one_r (u₀ / 2 + 1 / 2) p m
        have hb1 := Hypergeometric.norm_ascPochhammer_add_div_le hb_half_r (u₀ / 2 + 1) p m
        have hexp2 : (1 + (m : ℝ)) ^ (1 + ‖u₀ / 2 + 1‖) ≤
            (1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)) := Real.rpow_le_rpow_of_exponent_le h1_le
          (by linarith [norm_add_le (u₀ / 2) (1 : ℂ), (norm_one : ‖(1 : ℂ)‖ = 1)])
        rw [show av 0 = (p : ℂ) + (u₀ / 2 + 1 / 2) by dsimp [av, u₀]; push_cast; ring,
          show av 1 = (p : ℂ) + (u₀ / 2 + 1) by dsimp [av, u₀]; push_cast; ring,
          show bv 2 = (p : ℂ) + ((b.re : ℂ) + 1 / 2) by dsimp [bv]; push_cast; ring,
          show bv 3 = (p : ℂ) + ((b.re : ℂ) + 1) by dsimp [bv]; push_cast; ring,
          mul_comm ((ascPochhammer ℂ m).eval ((p : ℂ) + ((b.re : ℂ) + 1 / 2))),
          ← div_mul_div_comm, norm_mul]
        exact (mul_le_mul
          (hb0.trans (mul_le_mul hKb_one hexp_half (by positivity) (by positivity)))
          (hb1.trans (mul_le_mul hKb_half hexp2 (by positivity) (by positivity)))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hpair24 : ‖(ascPochhammer ℂ m).eval (av 2) / (ascPochhammer ℂ m).eval (bv 4)‖ ≤
        Kac_r * (1 + (m : ℝ)) ^ (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖) := by
      have h0 := Hypergeometric.norm_ascPochhammer_add_div_le hac_r
        ((a.re : ℂ) + (b.re : ℂ) - 1 / 2) k m
      rw [show (k : ℂ) + ((a.re : ℂ) + (b.re : ℂ) - 1 / 2) = av 2 by dsimp [av]; ring,
        show (k : ℂ) + ((a.re : ℂ) + (c.re : ℂ) + 1 / 2) = bv 4 by dsimp [bv]; ring,
        hre_half] at h0; exact h0
    have h3m : ‖(ascPochhammer ℂ m).eval (av 3) / (m ! : ℂ)‖ ≤
        (1 + (m : ℝ)) ^ ‖(b.re : ℂ) - (c.re : ℂ)‖ := by
      rw [norm_div, norm_natCast]; exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
    have hbv1 : (‖(ascPochhammer ℂ m).eval (bv 1)‖)⁻¹ ≤ C₁ * (1 + (m : ℝ)) / (m ! : ℝ) := by
      have hre_eq : (bv 1).re = a.re + b.re + (k : ℝ) / 2 := by
        rw [show bv 1 = ((a.re + b.re + (k : ℝ) / 2 : ℝ) : ℂ) by dsimp [bv]; push_cast; ring,
          ofReal_re]
      have hre1 : 0 < (bv 1).re := by rw [hre_eq]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv1 : (bv 1).re⁻¹ ≤ (a.re + b.re)⁻¹ :=
        inv_anti₀ hab_r (by rw [hre_eq]; linarith [Nat.cast_nonneg (α := ℝ) k])
      refine (Hypergeometric.inv_norm_ascPochhammer_le hre1 m).trans ?_; dsimp only [C₁]; gcongr
    have hbv0 : (‖(ascPochhammer ℂ m).eval (bv 0)‖)⁻¹ ≤ C₀ := by
      simpa only [bv, Matrix.cons_val_zero, ofReal_add] using
        inv_norm_poch_shift_half_le hab_r hne k m
    have hpow_z : ‖(-(ρ ^ 2) / 4) ^ m‖ = R ^ m := by
      rw [norm_pow, norm_div, norm_neg, norm_pow, norm_ofNat]
    rw [Hypergeometric.generalizedCoeff_def,
      show (∏ i : Fin 4, (ascPochhammer ℂ m).eval (av i)) * (-(ρ ^ 2) / 4) ^ m /
          ((m ! : ℂ) * ∏ j : Fin 5, (ascPochhammer ℂ m).eval (bv j)) =
        (((ascPochhammer ℂ m).eval (av 0) * (ascPochhammer ℂ m).eval (av 1)) /
            ((ascPochhammer ℂ m).eval (bv 2) * (ascPochhammer ℂ m).eval (bv 3))) *
          ((ascPochhammer ℂ m).eval (av 2) / (ascPochhammer ℂ m).eval (bv 4)) *
          ((ascPochhammer ℂ m).eval (av 3) / (m ! : ℂ)) *
          (((ascPochhammer ℂ m).eval (bv 1))⁻¹ * ((ascPochhammer ℂ m).eval (bv 0))⁻¹) *
          (-(ρ ^ 2) / 4) ^ m by simp only [Fin.prod_univ_four, Fin.prod_univ_five]; ring,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, hpow_z]
    calc _ ≤ ((Kb * Kb) * ((1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)) *
              (1 + (m : ℝ)) ^ (1 + (‖u₀ / 2‖ + 1)))) *
            (Kac_r * (1 + (m : ℝ)) ^ (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖)) *
            (1 + (m : ℝ)) ^ ‖(b.re : ℂ) - (c.re : ℂ)‖ *
            ((C₁ * (1 + (m : ℝ)) / (m ! : ℝ)) * C₀) * R ^ m := by gcongr
      _ = C₄₅ * ((1 + (m : ℝ)) ^ τ₄₅ * R ^ m / (m ! : ℝ)) := by
          dsimp only [τ₄₅, C₄₅]
          conv_rhs => rw [Real.rpow_add h1m, Real.rpow_add h1m, Real.rpow_add h1m,
            Real.rpow_add h1m, Real.rpow_one]
          ring
  have hsum_norm : Summable (fun m ↦ ‖Hypergeometric.generalizedCoeff av bv (-(ρ ^ 2) / 4) m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff_bd hmaj
  rw [Hypergeometric.generalized_def]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hcoeff_bd hmaj)

/-- Weighted $\ell^1$-$L^2$ summability for the first generalized continuous Hahn generating
function (Corollary 6.6), valid for all `ρ : ℂ` without requiring equal imaginary parts. -/
theorem summable_ch_genFun_one_l2 (ρ : ℂ) {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hne : a.re + b.re ≠ 1 / 2) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ,
          ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ)‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
            ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
              (ascPochhammer ℂ k).eval (b + starRingEnd ℂ b) *
              (ascPochhammer ℂ k).eval
                ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) *
          ρ ^ k *
          Hypergeometric.generalized
            ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2,
              ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2,
              (b.re : ℂ) - (c.re : ℂ)]
            ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2,
              (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2,
              (b.re : ℂ) + (k : ℂ) / 2,
              (b.re : ℂ) + ((k : ℂ) + 1) / 2,
              (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
            (-(ρ ^ 2) / 4)‖ * s k) := by
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp; linarith
  have hbb : 0 < (b + starRingEnd ℂ b).re := by simp; linarith
  have hS_ac : 0 < (a + starRingEnd ℂ a + c + starRingEnd ℂ c).re := by simp; linarith
  obtain ⟨K, σ, _, _, hbd_l2⟩ := exists_ch_l2_bound ha hc
  obtain ⟨M₁, hM₁, h45_bd⟩ := norm_ch_4F5_le ρ ha hb hc hne
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) * (1 + (k : ℝ)) ^ σ
  let Kaa := max 1 ((a + starRingEnd ℂ a).re⁻¹)
  let Kbb := max 1 ((b + starRingEnd ℂ b).re⁻¹)
  let Ksac := max 1 ((a + starRingEnd ℂ a + c + starRingEnd ℂ c).re⁻¹)
  refine ⟨s, fun _ ↦ by positivity, hbd_l2, Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial
      (σ + 3 + ‖a + starRingEnd ℂ a + b + starRingEnd ℂ b‖) (norm_nonneg ρ)).mul_left
      (K * Ksac * Kaa * Kbb * M₁))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hs_bd := norm_poch_shift_ratio_le (u₁ := a + starRingEnd ℂ a + b + starRingEnd ℂ b) hS_ac k
  have haa_inv := Hypergeometric.inv_norm_ascPochhammer_le haa k
  have hbb_inv := Hypergeometric.inv_norm_ascPochhammer_le hbb k
  rw [show (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
        ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
          (ascPochhammer ℂ k).eval (b + starRingEnd ℂ b) *
          (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) =
      ((ascPochhammer ℂ k).eval ((k : ℂ) + (a + starRingEnd ℂ a + b + starRingEnd ℂ b) - 1) /
          (ascPochhammer ℂ k).eval ((k : ℂ) + (a + starRingEnd ℂ a + c + starRingEnd ℂ c) - 1)) *
        (((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a))⁻¹ *
          ((ascPochhammer ℂ k).eval (b + starRingEnd ℂ b))⁻¹) by simp only [add_assoc]; ring,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow]
  calc _ ≤ (Ksac * (1 + (k : ℝ)) ^ (1 + ‖a + starRingEnd ℂ a + b + starRingEnd ℂ b‖)) *
          ((Kaa * (1 + (k : ℝ)) / (k ! : ℝ)) * (Kbb * (1 + (k : ℝ)) / (k ! : ℝ))) *
          ‖ρ‖ ^ k * M₁ * (K * (k ! : ℝ) * (1 + (k : ℝ)) ^ σ) := by gcongr; exact h45_bd k
    _ = (K * Ksac * Kaa * Kbb * M₁) *
          (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 + ‖a + starRingEnd ℂ a + b + starRingEnd ℂ b‖) *
            ((1 + (k : ℝ)) * (1 + (k : ℝ)))) * ‖ρ‖ ^ k / (k ! : ℝ)) := by
        dsimp only [Kaa]; field_simp [hk_ne]
    _ = _ := by
        rw [show (1 + (k : ℝ)) * (1 + (k : ℝ)) = (1 + (k : ℝ)) ^ (2 : ℝ) by rw [← sq]; norm_cast,
          ← Real.rpow_add h1k, ← Real.rpow_add h1k,
          show σ + (1 + ‖a + starRingEnd ℂ a + b + starRingEnd ℂ b‖) + 2 =
            σ + 3 + ‖a + starRingEnd ℂ a + b + starRingEnd ℂ b‖ by ring]

private lemma norm_ch_2F1_le {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ k : ℕ,
      ‖ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
        ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2)‖ ≤ M₂ := by
  have hre_half : ((a.re : ℂ) + (c.re : ℂ) + 1 / 2).re = a.re + c.re + 1 / 2 := by
    rw [add_re, add_re, ofReal_re, ofReal_re]; norm_num
  have hac_r : 0 < ((a.re : ℂ) + (c.re : ℂ) + 1 / 2).re := by rw [hre_half]; linarith
  let Kac_r := max ((a.re + c.re + 1 / 2)⁻¹) 1
  let τ₂₁ := ‖(b.re : ℂ) - (c.re : ℂ)‖ + (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖)
  have hρ2 : ‖ρ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg ρ]
  have hmaj : Summable (fun m : ℕ ↦ Kac_r * ((1 + (m : ℝ)) ^ τ₂₁ * ‖ρ ^ 2‖ ^ m)) :=
    (Hypergeometric.summable_one_add_nat_rpow_mul_pow τ₂₁ hρ2).mul_left Kac_r
  refine ⟨∑' m : ℕ, Kac_r * ((1 + (m : ℝ)) ^ τ₂₁ * ‖ρ ^ 2‖ ^ m),
    tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
  refine (hasSum_ordinaryHypergeometric _ _ _ hρ2).norm_le_of_bounded hmaj.hasSum fun m ↦ ?_
  have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have h1 : ‖(ascPochhammer ℂ m).eval ((b.re : ℂ) - (c.re : ℂ)) / (m ! : ℂ)‖ ≤
      (1 + (m : ℝ)) ^ ‖(b.re : ℂ) - (c.re : ℂ)‖ := by
    rw [norm_div, norm_natCast]; exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
  have h2 : ‖(ascPochhammer ℂ m).eval ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2) /
        (ascPochhammer ℂ m).eval ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2)‖ ≤
      Kac_r * (1 + (m : ℝ)) ^ (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖) := by
    have h0 := Hypergeometric.norm_ascPochhammer_add_div_le
      hac_r ((a.re : ℂ) + (b.re : ℂ) - 1 / 2) k m
    rw [show (k : ℂ) + ((a.re : ℂ) + (b.re : ℂ) - 1 / 2) =
        (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2 by ring,
      show (k : ℂ) + ((a.re : ℂ) + (c.re : ℂ) + 1 / 2) =
        (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2 by ring, hre_half] at h0; exact h0
  rw [ordinaryHypergeometricCoefficient,
    show (((m ! : ℂ))⁻¹ * (ascPochhammer ℂ m).eval ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2) *
        (ascPochhammer ℂ m).eval ((b.re : ℂ) - (c.re : ℂ)) *
        ((ascPochhammer ℂ m).eval ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2))⁻¹) *
      (ρ ^ 2) ^ m =
    ((ascPochhammer ℂ m).eval ((b.re : ℂ) - (c.re : ℂ)) / (m ! : ℂ)) *
      ((ascPochhammer ℂ m).eval ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2) /
        (ascPochhammer ℂ m).eval ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2)) *
      (ρ ^ 2) ^ m by ring,
    norm_mul, norm_mul, norm_pow]
  calc _ ≤ (1 + (m : ℝ)) ^ ‖(b.re : ℂ) - (c.re : ℂ)‖ *
            (Kac_r * (1 + (m : ℝ)) ^ (1 + ‖(a.re : ℂ) + (b.re : ℂ) - 1 / 2‖)) *
            ‖ρ ^ 2‖ ^ m := by gcongr
    _ = Kac_r * ((1 + (m : ℝ)) ^ τ₂₁ * ‖ρ ^ 2‖ ^ m) := by
        dsimp only [τ₂₁]
        conv_rhs => rw [Real.rpow_add h1m]
        ring

/-- Weighted $\ell^1$-$L^2$ summability for the second generalized continuous Hahn generating
function (Corollary 6.7), valid for `‖ρ‖ < 1` without requiring equal imaginary parts. -/
theorem summable_ch_genFun_two_l2 {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : 0 < c.re) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ,
          ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ)‖ ^ 2
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (chRawWeight a c x)) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(ascPochhammer ℂ (2 * k)).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
            ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
              (ascPochhammer ℂ k).eval ((a.re : ℂ) + (b.re : ℂ)) *
              (ascPochhammer ℂ k).eval
                (a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1)) *
          ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
            ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2) *
          (-Complex.I * ρ) ^ k‖ * s k) := by
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp; linarith
  have hab_r : 0 < ((a.re : ℂ) + (b.re : ℂ)).re := by simp; linarith
  have hS_ac : 0 < (a + starRingEnd ℂ a + c + starRingEnd ℂ c).re := by simp; linarith
  obtain ⟨K, σ, _, _, hbd_l2⟩ := exists_ch_l2_bound ha hc
  obtain ⟨M₂, hM₂, h21_bd⟩ := norm_ch_2F1_le hρ ha hc
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) * (1 + (k : ℝ)) ^ σ
  let S_ab := a + starRingEnd ℂ a + b + starRingEnd ℂ b
  let S_ac := a + starRingEnd ℂ a + c + starRingEnd ℂ c
  let Kaa := max 1 ((a + starRingEnd ℂ a).re⁻¹)
  let Kab_r := max 1 (((a.re : ℂ) + (b.re : ℂ)).re⁻¹)
  let Ksac := max 1 (S_ac.re⁻¹)
  refine ⟨s, fun _ ↦ by positivity, hbd_l2, Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_pow
      (σ + 3 + ‖S_ab‖ + ‖S_ab - 1‖) hρ).mul_left (K * Ksac * Kaa * Kab_r * M₂))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne_c : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsp : (ascPochhammer ℂ (2 * k)).eval (S_ab - 1) =
      (ascPochhammer ℂ k).eval (S_ab - 1) * (ascPochhammer ℂ k).eval ((k : ℂ) + S_ab - 1) := by
    rw [show 2 * k = k + k by omega, Hypergeometric.ascPochhammer_eval_add]; congr 2; ring
  have hsh_bd := norm_poch_shift_ratio_le (u₁ := S_ab) hS_ac k
  have hs_bd : ‖(ascPochhammer ℂ k).eval (S_ab - 1) / (k ! : ℂ)‖ ≤
      (1 + (k : ℝ)) ^ ‖S_ab - 1‖ := by
    rw [norm_div, norm_natCast]; exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
  have haa_inv := Hypergeometric.inv_norm_ascPochhammer_le haa k
  have hab_inv := Hypergeometric.inv_norm_ascPochhammer_le hab_r k
  have hIρ : ‖(-I * ρ) ^ k‖ = ‖ρ‖ ^ k := by rw [norm_pow, norm_mul, norm_neg, norm_I, one_mul]
  let F := ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
    ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2)
  rw [show (ascPochhammer ℂ (2 * k)).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) /
        ((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) *
          (ascPochhammer ℂ k).eval ((a.re : ℂ) + (b.re : ℂ)) *
          (ascPochhammer ℂ k).eval (a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1)) *
        F * (-I * ρ) ^ k =
      ((ascPochhammer ℂ k).eval ((k : ℂ) + S_ab - 1) /
          (ascPochhammer ℂ k).eval ((k : ℂ) + S_ac - 1)) *
        ((ascPochhammer ℂ k).eval (S_ab - 1) / (k ! : ℂ)) *
        (((ascPochhammer ℂ k).eval (a + starRingEnd ℂ a))⁻¹ *
          ((ascPochhammer ℂ k).eval ((a.re : ℂ) + (b.re : ℂ)))⁻¹ * (k ! : ℂ)) *
        F * (-I * ρ) ^ k by
      rw [show a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 = S_ab - 1 from rfl, hsp,
        show a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1 = (k : ℂ) + S_ac - 1 by
          dsimp only [S_ac]; ring]
      simp only [div_eq_mul_inv, mul_inv]
      conv_lhs => rw [show (ascPochhammer ℂ k).eval ((k : ℂ) + S_ab - 1) =
        (ascPochhammer ℂ k).eval ((k : ℂ) + S_ab - 1) * ((k ! : ℂ)⁻¹ * (k ! : ℂ)) by
          rw [inv_mul_cancel₀ hk_ne_c, mul_one]]
      ring,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
    norm_natCast, hIρ]
  calc _ ≤ (Ksac * (1 + (k : ℝ)) ^ (1 + ‖S_ab‖)) * (1 + (k : ℝ)) ^ ‖S_ab - 1‖ *
          ((Kaa * (1 + (k : ℝ)) / (k ! : ℝ)) * (Kab_r * (1 + (k : ℝ)) / (k ! : ℝ)) *
            (k ! : ℝ)) * M₂ * ‖ρ‖ ^ k * (K * (k ! : ℝ) * (1 + (k : ℝ)) ^ σ) := by
        gcongr; exact h21_bd k
    _ = (K * Ksac * Kaa * Kab_r * M₂) *
          (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 + ‖S_ab‖) * (1 + (k : ℝ)) ^ ‖S_ab - 1‖ *
            ((1 + (k : ℝ)) * (1 + (k : ℝ)))) * ‖ρ‖ ^ k) := by
        dsimp only [Kaa, Kab_r]; field_simp [hk_ne]
    _ = _ := by
        rw [show (1 + (k : ℝ)) * (1 + (k : ℝ)) = (1 + (k : ℝ)) ^ (2 : ℝ) by rw [← sq]; norm_cast,
          ← Real.rpow_add h1k, ← Real.rpow_add h1k, ← Real.rpow_add h1k,
          show σ + (1 + ‖S_ab‖) + ‖S_ab - 1‖ + 2 = σ + 3 + ‖S_ab‖ + ‖S_ab - 1‖ by ring]

end Papers.arxiv_1405_1918

end
