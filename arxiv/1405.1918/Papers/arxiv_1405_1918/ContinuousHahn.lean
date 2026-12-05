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

public import Papers.arxiv_1405_1918.Wilson
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Continuous Hahn Limit Relation, Connection Formulas, and Bounds (`arXiv:1405.1918`)

Formalizes the first half of Section 4 of `arXiv:1405.1918v1` under standard Lean axioms:
`tendsto_wilsonPolyC_div_eq_continuousHahnPoly` (Eq. (4.1)), `ch_connect_general`
(Eq. (4.3)), `terminating_whipple_sum` (Eq. (4.6)), `chConnCoeff`,
`chConnCoeff_def`, `chConnCoeff_of_lt`, `chConnCoeff_of_odd`, `chConnCoeff_add_two_mul`,
`ch_connect` (Theorem 4.1, Eq. (4.2)), `norm_chConnCoeff_le`,
`eval_chPoly_eq_sum_pochhammer` (Eq. (4.9)), `norm_chPoly_le`, and
`exists_chPoly_bound` (Lemma 4.2, Eq. (4.7)).
-/

public section
noncomputable section
namespace Papers.arxiv_1405_1918

open Complex Filter Finset Polynomial Topology
open scoped Nat

/-! ### 1. Limit Relation and General Connection Formula -/

private abbrev pch (n : ℕ) (z : ℂ) : ℂ := (ascPochhammer ℂ n).eval z
private lemma ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
private lemma ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma choose_eq_fact_div {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℂ) = (n ! : ℂ) / ((k ! : ℂ) * ((n - k)! : ℂ)) := by
  have h : (n.choose k : ℂ) * ((k ! : ℂ) * ((n - k)! : ℂ)) = (n ! : ℂ) := by
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkn :
      n.choose k * (k ! * (n - k)!) = n !)
  exact eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero)) h

private lemma add_natCast_ne_zero_of_pch_ne_zero {n k : ℕ} {u : ℂ} (hkn : k < n)
    (hu : pch n u ≠ 0) : u + (k : ℂ) ≠ 0 := fun h0 ↦ hu <| by
  rw [← Nat.add_sub_of_le hkn.le, pch, Hypergeometric.ascPochhammer_eval_add,
    show n - k = (n - k - 1) + 1 by omega, Hypergeometric.ascPochhammer_eval_succ_left, h0]; simp

private lemma tendsto_pch_sub_two_mul_div (w c : ℂ) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ pch m (w - 2 * c * (t : ℂ)) / (-2 * (t : ℂ)) ^ m)
      atTop (𝓝 (c ^ m)) := by
  induction m with
  | zero => simp [pch]
  | succ k ih =>
    have hinv : Tendsto (fun t : ℝ ↦ ((t : ℂ))⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_inv_atTop_zero.congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hstep : Tendsto (fun t : ℝ ↦ (w - 2 * c * (t : ℂ) + (k : ℂ)) / (-2 * (t : ℂ)))
        atTop (𝓝 c) :=
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv) :
        Tendsto (fun t : ℝ ↦ c + ((w + (k : ℂ)) / (-2 : ℂ)) * ((t : ℂ))⁻¹)
          atTop (𝓝 c)).congr' <| by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [Complex.ofReal_ne_zero.mpr ht.ne']; ring
    rw [pow_succ]; exact (ih.mul hstep).congr' <| Eventually.of_forall fun _ ↦ by
      dsimp only [pch]; rw [ascPochhammer_succ_eval, pow_succ, div_mul_div_comm]

/-- **Wilson-to-continuous-Hahn limit relation** (Eq. (4.1)): for `a b c d x : ℂ` and
`n : ℕ`, `W_n((x + t)^2; a - it, b - it, c + it, d + it) / ((-2t)^n n!) → p_n(x; a, b, c, d)`. -/
theorem tendsto_wilsonPolyC_div_eq_continuousHahnPoly (a b c d x : ℂ) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (wilsonPolyC (a - I * (t : ℂ)) (b - I * (t : ℂ))
        (c + I * (t : ℂ)) (d + I * (t : ℂ)) n).eval ((x + (t : ℂ)) ^ 2) /
        ((-2 * (t : ℂ)) ^ n * (n ! : ℂ)))
      atTop (𝓝 ((Polynomial.continuousHahnPoly a b c d n).eval x)) := by
  let S : ℕ → ℂ := fun j ↦ (n.choose j : ℂ) * (-1 : ℂ) ^ j *
    pch j ((n : ℂ) + a + b + c + d - 1) * pch (n - j) (a + c + (j : ℂ)) *
    pch (n - j) (a + d + (j : ℂ)) * pch j (a + I * x) / (n ! : ℂ)
  have hsum : Tendsto (fun t : ℝ ↦ ∑ j ∈ range (n + 1), S j *
      ((pch (n - j) ((a + b + (j : ℂ)) - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ (n - j)) *
        (pch j ((a - I * x) - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ j)))
      atTop (𝓝 ((Polynomial.continuousHahnPoly a b c d n).eval x)) := by
    rw [show (Polynomial.continuousHahnPoly a b c d n).eval x =
        ∑ j ∈ range (n + 1), S j * (I ^ (n - j) * I ^ j) by
      rw [Polynomial.eval_continuousHahnPoly, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      dsimp only [S]; rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      ring]
    exact tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul
      ((tendsto_pch_sub_two_mul_div _ I _).mul (tendsto_pch_sub_two_mul_div _ I _))
  refine hsum.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [eval_wilsonPolyC_sq, sum_div]; refine sum_congr rfl fun j hj ↦ ?_; dsimp only [S, pch]
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpow : (-2 * (t : ℂ)) ^ n = (-2 * (t : ℂ)) ^ (n - j) * (-2 * (t : ℂ)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have h1 : (n : ℂ) + (a - I * (t : ℂ)) + (b - I * (t : ℂ)) + (c + I * (t : ℂ)) +
      (d + I * (t : ℂ)) - 1 = (n : ℂ) + a + b + c + d - 1 := by ring
  have h2 : a - I * (t : ℂ) + (b - I * (t : ℂ)) + (j : ℂ) = a + b + (j : ℂ) - 2 * I * (t : ℂ) :=
    by ring
  have h3 : a - I * (t : ℂ) + (c + I * (t : ℂ)) + (j : ℂ) = a + c + (j : ℂ) := by ring
  have h4 : a - I * (t : ℂ) + (d + I * (t : ℂ)) + (j : ℂ) = a + d + (j : ℂ) := by ring
  have h5 : a - I * (t : ℂ) + I * (x + (t : ℂ)) = a + I * x := by ring
  have h6 : a - I * (t : ℂ) - I * (x + (t : ℂ)) = a - I * x - 2 * I * (t : ℂ) := by ring
  rw [hpow, h1, h2, h3, h4, h5, h6]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma eventually_pch_sub_two_I_ne_zero (w : ℂ) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, pch n (w - 2 * I * (t : ℂ)) ≠ 0 := by
  filter_upwards [eventually_gt_atTop (|w.im| / 2)] with t ht
  refine Hypergeometric.ascPochhammer_eval_ne_zero fun m _ h0 ↦ ?_
  have him := congrArg Complex.im h0
  rw [add_im, sub_im, natCast_im, zero_im, add_zero, show (2 * I * (t : ℂ)).im = 2 * t by simp]
    at him; linarith [le_abs_self w.im]

private lemma cancel_connect_term
    {nf kf nkf TK Tr Tm M P2m A P2r C D Dk E U0 U1 U2 U4 L0 L3 W : ℂ}
    (hnf : nf ≠ 0) (hM : M ≠ 0) (hP2m : P2m ≠ 0) :
    (nf / (kf * nkf)) * (A * (P2m * P2r) * C * D / Dk) *
        (U0 * U1 * U2 * M * U4 / (E * (L0 * P2m * M * L3)) * W) / ((TK * (Tr * Tm)) * nf) =
      (A * C * D / (nkf * Dk)) * (W / (TK * kf)) *
        ((U0 * U1 * U4 / (E * (L0 * L3))) * ((P2r / Tr) * (U2 / Tm))) := by
  simp only [div_eq_mul_inv, mul_inv]
  calc _ = (nf * nf⁻¹) * (M * M⁻¹) * (P2m * P2m⁻¹) * (kf⁻¹ * nkf⁻¹ * A * P2r * C * D * Dk⁻¹ *
          W * U0 * U1 * U2 * U4 * L3⁻¹ * L0⁻¹ * E⁻¹ * Tm⁻¹ * Tr⁻¹ * TK⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hnf, mul_inv_cancel₀ hM, mul_inv_cancel₀ hP2m]; ring

/-- **General one-free-parameter continuous Hahn connection relation** (Eq. (4.3)):
for `a b c : ℂ` with `0 < a.re`, `0 < b.re`, `0 < c.re`, `x : ℂ`, and `n : ℕ`,
`p_n(x; a, b, ā, b̄)` expands in `p_k(x; a, c, ā, c̄)` with terminating `${}_3F_2(1)` coeffs. -/
theorem ch_connect_general (a b c x : ℂ) (n : ℕ)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval x =
      ∑ k ∈ range (n + 1),
        (ascPochhammer ℂ k).eval ((n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ a) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ b) /
          (((n - k)! : ℂ) *
            (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1)) *
          I ^ (n - k) *
          (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval x *
          Hypergeometric.generalized
            ![(k : ℂ) - (n : ℂ),
              (k : ℂ) + (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1,
              (k : ℂ) + a + starRingEnd ℂ c]
            ![2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c,
              (k : ℂ) + a + starRingEnd ℂ b] 1 := by
  let ac := starRingEnd ℂ a; let bc := starRingEnd ℂ b; let cc := starRingEnd ℂ c
  let sab := a + ac + b + bc; let sac := a + ac + c + cc
  let up : ℕ → Fin 3 → ℂ := fun k ↦ ![(k : ℂ) - n, (k : ℂ) + n + sab - 1, (k : ℂ) + a + cc]
  let lo : ℕ → Fin 2 → ℂ := fun k ↦ ![2 * (k : ℂ) + sac, (k : ℂ) + a + bc]
  let Ck : ℕ → ℂ := fun k ↦ pch k ((n : ℂ) + sab - 1) * pch (n - k) ((k : ℂ) + a + ac) *
    pch (n - k) ((k : ℂ) + a + bc) / (((n - k)! : ℂ) * pch k ((k : ℂ) + sac - 1))
  let Mk : ℕ → ℝ → ℂ := fun k t ↦ ∑ m ∈ range (n - k + 1),
    Hypergeometric.generalizedCoeff (up k) (lo k) 1 m *
      ((pch (n - k - m) ((k + m : ℕ) + a + b - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ (n - k - m)) *
        (pch m ((k : ℂ) + a + c - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ m))
  let R : ℝ → ℂ := fun t ↦ ∑ k ∈ range (n + 1), Ck k *
    ((wilsonPolyC (a - I * (t : ℂ)) (c - I * (t : ℂ)) (ac + I * (t : ℂ)) (cc + I * (t : ℂ))
      k).eval ((x + (t : ℂ)) ^ 2) / ((-2 * (t : ℂ)) ^ k * (k ! : ℂ))) * Mk k t
  have hR_lim : Tendsto R atTop (𝓝 (∑ k ∈ range (n + 1), Ck k *
      (Polynomial.continuousHahnPoly a c ac cc k).eval x *
      (I ^ (n - k) * Hypergeometric.generalized (up k) (lo k) 1))) := by
    refine tendsto_finsetSum _ fun k hk ↦ (tendsto_const_nhds.mul
      (tendsto_wilsonPolyC_div_eq_continuousHahnPoly a c ac cc x k)).mul ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show I ^ (n - k) * Hypergeometric.generalized (up k) (lo k) 1 =
        ∑ m ∈ range (n - k + 1), Hypergeometric.generalizedCoeff (up k) (lo k) 1 m *
          (I ^ (n - k - m) * I ^ m) by
      rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k) (i₀ := (0 : Fin 3))
        (a := up k) (b := lo k) 1 (by simp [up, Nat.cast_sub hkn, sub_eq_neg_add]),
        Hypergeometric.terminatingGeneralized_def, mul_sum]
      exact sum_congr rfl fun m hm ↦ by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hm))]; ring]
    exact tendsto_finsetSum _ fun m _ ↦ tendsto_const_nhds.mul
      ((tendsto_pch_sub_two_mul_div _ I _).mul (tendsto_pch_sub_two_mul_div _ I _))
  have hev : ∀ᶠ t : ℝ in atTop,
      (wilsonPolyC (a - I * (t : ℂ)) (b - I * (t : ℂ)) (ac + I * (t : ℂ)) (bc + I * (t : ℂ))
        n).eval ((x + (t : ℂ)) ^ 2) / ((-2 * (t : ℂ)) ^ n * (n ! : ℂ)) = R t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_pch_sub_two_I_ne_zero (a + b) n] with t _ h_ab_ne
    let a' := a - I * (t : ℂ); let b' := b - I * (t : ℂ); let c' := ac + I * (t : ℂ)
    let d' := bc + I * (t : ℂ); let f' := c - I * (t : ℂ); let h' := cc + I * (t : ℂ)
    have hconn := wilsonPolyC_connect_three a' b' c' d' f' c' h' (x + (t : ℂ)) n
      (by rwa [show a' + b' = a + b - 2 * I * (t : ℂ) by dsimp [a', b']; ring])
      (by rw [show a' + c' = a + ac by dsimp [a', c']; ring]
          exact Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [ac, ha]) n)
      (by rw [show a' + d' = a + bc by dsimp [a', d']; ring]
          exact Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [bc]; linarith) n)
      (by rw [show a' + f' + c' + h' = sac by dsimp [a', f', c', h', sac]; ring]
          exact Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos
            (by simp [sac, ac, cc]; linarith) (2 * n))
    dsimp only [R, Ck, Mk]; rw [hconn, sum_div]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    let u5 := ![(k : ℂ) - n, (k : ℂ) + n + a' + b' + c' + d' - 1,
      (k : ℂ) + a' + f', (k : ℂ) + a' + c', (k : ℂ) + a' + h']
    let l4 := ![2 * (k : ℂ) + a' + f' + c' + h', (k : ℂ) + a' + b',
      (k : ℂ) + a' + c', (k : ℂ) + a' + d']
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k) (i₀ := (0 : Fin 5))
        (a := u5) (b := l4) 1 (by simp [u5, Nat.cast_sub hkn, sub_eq_neg_add]),
      Hypergeometric.terminatingGeneralized_def,
      mul_assoc ((n.choose k : ℂ) * _), Finset.sum_mul, Finset.mul_sum, sum_div, Finset.mul_sum]
    have hab_nk : pch (n - k) ((k : ℂ) + a + b - 2 * I * (t : ℂ)) ≠ 0 := by
      rw [show (k : ℂ) + a + b - 2 * I * (t : ℂ) = (a + b - 2 * I * (t : ℂ)) + (k : ℂ) by ring]
      exact Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le hkn h_ab_ne
    refine sum_congr rfl fun m hm ↦ ?_
    have hmnk : m ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have haa_m := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [ac]; linarith) m
      (u := (k : ℂ) + a + ac)
    have hsp_ab : pch (n - k) ((k : ℂ) + a + b - 2 * I * (t : ℂ)) =
        pch m ((k : ℂ) + a + b - 2 * I * (t : ℂ)) *
          pch (n - k - m) ((k + m : ℕ) + a + b - 2 * I * (t : ℂ)) := by
      have h1 := Hypergeometric.ascPochhammer_eval_add m (n - k - m)
        ((k : ℂ) + a + b - 2 * I * (t : ℂ))
      rw [Nat.add_sub_of_le hmnk] at h1; rw [pch, pch, pch, h1]; congr 2; push_cast; ring
    have hab_m := left_ne_zero_of_mul (hsp_ab ▸ hab_nk)
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_five, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [u5, l4, up, lo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      one_pow, mul_one]; dsimp only [pch] at hsp_ab hab_m haa_m ⊢
    rw [show (n : ℂ) + a' + b' + c' + d' - 1 = (n : ℂ) + sab - 1 by
        dsimp [a', b', c', d', sab]; ring,
      show (k : ℂ) + a' + b' = (k : ℂ) + a + b - 2 * I * (t : ℂ) by dsimp [a', b']; ring,
      show (k : ℂ) + a' + c' = (k : ℂ) + a + ac by dsimp [a', c']; ring,
      show (k : ℂ) + a' + d' = (k : ℂ) + a + bc by dsimp [a', d']; ring,
      show (k : ℂ) + a' + f' + c' + h' - 1 = (k : ℂ) + sac - 1 by
        dsimp [a', f', c', h', sac]; ring,
      show (k : ℂ) + (n : ℂ) + a' + b' + c' + d' - 1 = (k : ℂ) + (n : ℂ) + sab - 1 by
        dsimp [a', b', c', d', sab]; ring,
      show (k : ℂ) + a' + f' = (k : ℂ) + a + c - 2 * I * (t : ℂ) by dsimp [a', f']; ring,
      show (k : ℂ) + a' + h' = (k : ℂ) + a + cc by dsimp [a', h']; ring,
      show 2 * (k : ℂ) + a' + f' + c' + h' = 2 * (k : ℂ) + sac by
        dsimp [a', f', c', h', sac]; ring,
      choose_eq_fact_div hkn, hsp_ab,
      show (-2 * (t : ℂ)) ^ n = (-2 * (t : ℂ)) ^ k * (-2 * (t : ℂ)) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_cancel' hkn],
      show (-2 * (t : ℂ)) ^ (n - k) = (-2 * (t : ℂ)) ^ (n - k - m) * (-2 * (t : ℂ)) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hmnk]]
    exact cancel_connect_term (Nat.cast_ne_zero.mpr n.factorial_ne_zero) haa_m hab_m
  refine (tendsto_nhds_unique ((tendsto_wilsonPolyC_div_eq_continuousHahnPoly
    a b ac bc x n).congr' hev) hR_lim).trans (sum_congr rfl fun k _ ↦ ?_)
  dsimp only [Ck, pch, up, lo, sab, sac, ac, bc, cc]; simp only [add_assoc]; ring

/-! ### 2. Terminating Whipple `${}_3F_2(1)` Sum -/

private lemma terminating_whipple_sum_odd {m : ℕ} (hm : Odd m) {μ γ : ℂ}
    (h2γ : pch m (2 * γ) ≠ 0) (hμ : pch m μ ≠ 0) :
    Hypergeometric.generalized ![-(m : ℂ), (m : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 = 0 := by
  have hsh := Hypergeometric.sheppard_terminating_3F2 m ((m : ℂ) + 2 * μ - 1) γ (2 * γ) μ
    (fun k hk ↦ add_natCast_ne_zero_of_pch_ne_zero hk h2γ)
    (fun k hk ↦ add_natCast_ne_zero_of_pch_ne_zero hk hμ) fun k hk ↦ by
      rw [show 1 + ((m : ℂ) + 2 * μ - 1) - μ - (m : ℂ) + (k : ℂ) = μ + (k : ℂ) by ring]
      exact add_natCast_ne_zero_of_pch_ne_zero hk hμ
  rw [show 2 * γ - γ = γ by ring, show 1 + ((m : ℂ) + 2 * μ - 1) - μ - (m : ℂ) = μ by ring,
    show μ - ((m : ℂ) + 2 * μ - 1) = 1 - μ - (m : ℂ) by ring,
    Hypergeometric.ascPochhammer_eval_one_sub_sub_nat, hm.neg_one_pow,
    Hypergeometric.terminatingGeneralized_eq_generalized
      (a := ![-(m : ℂ), (m : ℂ) + 2 * μ - 1, γ]) (b := ![2 * γ, μ]) (i₀ := 0) 1 rfl,
    mul_comm (-1 : ℂ) ((ascPochhammer ℂ m).eval μ), mul_assoc] at hsh
  exact (mul_eq_zero.mp (show (2 : ℂ) * Hypergeometric.generalized
      ![-(m : ℂ), (m : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 = 0 by
    linear_combination mul_left_cancel₀ hμ hsh)).resolve_left (by norm_num)

private lemma coeff_hypergeom_ode (N : ℕ) (b c : ℂ) (f : ℂ[X]) (j : ℕ) :
    (X * (1 - X) * f.derivative.derivative +
        (C c - C (1 - (N : ℂ) + b) * X) * f.derivative + C ((N : ℂ) * b) * f).coeff j =
      ((j : ℂ) + 1) * (c + (j : ℂ)) * f.coeff (j + 1) -
        ((j : ℂ) - (N : ℂ)) * ((j : ℂ) + b) * f.coeff j := by
  rw [show X * (1 - X) * f.derivative.derivative + (C c - C (1 - (N : ℂ) + b) * X) *
      f.derivative + C ((N : ℂ) * b) * f = X * f.derivative.derivative -
      X * (X * f.derivative.derivative) + C c * f.derivative -
      C (1 - (N : ℂ) + b) * (X * f.derivative) + C ((N : ℂ) * b) * f by ring]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases j with _ | _ | k <;> simp [coeff_X_mul, coeff_derivative] <;> ring

private def hgPoly (N : ℕ) (b c : ℂ) : ℂ[X] :=
  ∑ j ∈ range (N + 1), C (pch j (-(N : ℂ)) * pch j b / (pch j c * (j ! : ℂ))) * X ^ j

private lemma coeff_hgPoly (N : ℕ) (b c : ℂ) (j : ℕ) :
    (hgPoly N b c).coeff j =
      if j ≤ N then pch j (-(N : ℂ)) * pch j b / (pch j c * (j ! : ℂ)) else 0 := by
  dsimp only [hgPoly]; rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hj : j ≤ N
  · rw [sum_ite_eq (range (N + 1)) j, ite_t (mem_range.mpr (by omega)), ite_t hj]
  · rw [ite_f hj]
    exact sum_eq_zero fun k hk ↦ ite_f fun hjk ↦ hj (hjk ▸ Nat.lt_succ_iff.mp (mem_range.mp hk))

private lemma hgPoly_ode (N : ℕ) (b c : ℂ) (hc : pch N c ≠ 0) :
    X * (1 - X) * (hgPoly N b c).derivative.derivative +
      (C c - C (1 - (N : ℂ) + b) * X) * (hgPoly N b c).derivative +
      C ((N : ℂ) * b) * hgPoly N b c = 0 := by
  ext j; rw [coeff_zero, coeff_hypergeom_ode, coeff_hgPoly, coeff_hgPoly]
  by_cases hj1 : j + 1 ≤ N
  · have hcj : c + (j : ℂ) ≠ 0 := add_natCast_ne_zero_of_pch_ne_zero (by omega) hc
    have hjc : pch j c ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) hc
    rw [ite_t hj1, ite_t (by omega : j ≤ N)]; dsimp only [pch]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hcj, hjc, Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      (by exact_mod_cast Nat.succ_ne_zero j : (j : ℂ) + 1 ≠ 0)]; ring
  · rw [ite_f hj1, mul_zero, zero_sub]
    by_cases hj : j ≤ N
    · obtain rfl : j = N := by omega
      simp
    · rw [ite_f hj]; ring

private lemma quad_hypergeom_poly_eq (p : ℕ) {μ : ℂ} (hμ : pch (2 * p) μ ≠ 0) :
    hgPoly (2 * p) (((2 * p : ℕ) : ℂ) + 2 * μ - 1) μ =
      (hgPoly p ((p : ℂ) + μ - 1 / 2) μ).comp (4 * X * (1 - X)) := by
  let P := hgPoly (2 * p) (((2 * p : ℕ) : ℂ) + 2 * μ - 1) μ
  let Q0 := hgPoly p ((p : ℂ) + μ - 1 / 2) μ; let U : ℂ[X] := 4 * X * (1 - X)
  let Q := Q0.comp U; let D := P - Q
  have hpμ : pch p μ ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) hμ
  have hP_ode : X * (1 - X) * P.derivative.derivative + (C μ - C (2 * μ) * X) * P.derivative +
      C (((2 * p : ℕ) : ℂ) * (((2 * p : ℕ) : ℂ) + 2 * μ - 1)) * P = 0 := by
    have h := hgPoly_ode (2 * p) (((2 * p : ℕ) : ℂ) + 2 * μ - 1) μ hμ
    rwa [show 1 - ((2 * p : ℕ) : ℂ) + (((2 * p : ℕ) : ℂ) + 2 * μ - 1) = 2 * μ by ring] at h
  have hQ_ode : X * (1 - X) * Q.derivative.derivative + (C μ - C (2 * μ) * X) * Q.derivative +
      C (((2 * p : ℕ) : ℂ) * (((2 * p : ℕ) : ℂ) + 2 * μ - 1)) * Q = 0 := by
    have hQ0 := hgPoly_ode p ((p : ℂ) + μ - 1 / 2) μ hpμ
    rw [show 1 - (p : ℂ) + ((p : ℂ) + μ - 1 / 2) = μ + 1 / 2 by ring] at hQ0
    have hU1 : U.derivative = C 4 - C 8 * X := by
      rw [show U = C 4 * X - C 4 * X ^ 2 by dsimp [U]; simp only [map_ofNat]; ring]
      simp; simp only [map_ofNat]; ring
    have hQ1 : Q.derivative = U.derivative * Q0.derivative.comp U := derivative_comp Q0 U
    have hQ2 : Q.derivative.derivative = U.derivative ^ 2 * Q0.derivative.derivative.comp U +
        (-C 8) * Q0.derivative.comp U := by
      rw [hQ1, derivative_mul, derivative_comp,
        show U.derivative.derivative = -C 8 by rw [hU1]; simp, sq]; ring
    have hA : X * (1 - X) * U.derivative ^ 2 = C 4 * (U * (1 - U)) := by
      rw [hU1]; dsimp [U]; simp only [map_ofNat]; ring
    have hB : X * (1 - X) * (-C 8) + (C μ - C (2 * μ) * X) * U.derivative =
        C 4 * (C μ - C (μ + 1 / 2) * U) := by
      rw [show C 4 * (C μ - C (μ + 1 / 2) * U) = C 4 * C μ - (C 4 * C (μ + 1 / 2)) * U by ring,
        show C (4 : ℂ) * C (μ + 1 / 2) = C 4 * C μ + C 2 by
          rw [← map_mul, show (4 : ℂ) * (μ + 1 / 2) = 4 * μ + 2 by ring, map_add, map_mul],
        hU1, show C (2 * μ) = C 2 * C μ by rw [map_mul]]; dsimp [U]; simp only [map_ofNat]; ring
    have hC : C (((2 * p : ℕ) : ℂ) * (((2 * p : ℕ) : ℂ) + 2 * μ - 1)) =
        C 4 * C ((p : ℂ) * ((p : ℂ) + μ - 1 / 2)) := by rw [← C_mul]; congr 1; push_cast; ring
    have hcomp0 := congrArg (fun f : ℂ[X] ↦ C 4 * f.comp U) hQ0
    simp only [zero_comp, mul_zero, add_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp]
      at hcomp0
    rw [← hcomp0, hQ2, hQ1]; dsimp only [Q]
    linear_combination Q0.derivative.derivative.comp U * hA + Q0.derivative.comp U * hB +
      Q0.comp U * hC
  have hD_ode : X * (1 - X) * D.derivative.derivative + (C μ - C (2 * μ) * X) * D.derivative +
      C (((2 * p : ℕ) : ℂ) * (((2 * p : ℕ) : ℂ) + 2 * μ - 1)) * D = 0 := by
    rw [show D = P - Q from rfl, derivative_sub, derivative_sub]
    linear_combination hP_ode - hQ_ode
  have hD0 : D.coeff 0 = 0 := by
    rw [show D = P - Q from rfl, coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
      show Q = Q0.comp U from rfl, eval_comp, show U.eval 0 = 0 by simp [U],
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_hgPoly, coeff_hgPoly]
    simp [pch]
  rw [← sub_eq_zero]; by_contra hD0_ne
  have hex : ∃ k, D.coeff k ≠ 0 := by
    by_contra h; push Not at h; exact hD0_ne (by ext k; rw [h k, coeff_zero])
  let m := Nat.find hex; have hm : D.coeff m ≠ 0 := Nat.find_spec hex
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from fun h ↦ hm (h ▸ hD0))
  have hDj : D.coeff j = 0 := not_not.mp (Nat.find_min hex (show j < m by rw [hj]; omega))
  have hdeg : ∀ (N : ℕ) (b c : ℂ), (hgPoly N b c).natDegree ≤ N := fun N b c ↦
    (natDegree_sum_le (range (N + 1)) _).trans (Finset.sup_le fun k hk ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  have hm_deg : m ≤ 2 * p := (Polynomial.le_natDegree_of_ne_zero hm).trans <|
    (natDegree_sub_le P Q).trans <| max_le (hdeg _ _ _) <| natDegree_comp_le.trans <|
      (Nat.mul_le_mul (hdeg p _ μ) <| natDegree_mul_le.trans <| add_le_add
        (natDegree_mul_le.trans <| add_le_add (by simp) natDegree_X_le)
        ((natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le))).trans_eq (mul_comm p 2)
  have hc0 := congrArg (fun f : ℂ[X] ↦ f.coeff j) hD_ode
  rw [coeff_zero, show C (2 * μ) = C (1 - ((2 * p : ℕ) : ℂ) + (((2 * p : ℕ) : ℂ) + 2 * μ - 1))
    by congr 1; ring, coeff_hypergeom_ode, hDj, mul_zero, sub_zero,
    ← Nat.succ_eq_add_one, ← hj] at hc0
  rcases mul_eq_zero.mp hc0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with hj1 | hμj
    · exact (by exact_mod_cast Nat.succ_ne_zero j : (j : ℂ) + 1 ≠ 0) hj1
    · exact add_natCast_ne_zero_of_pch_ne_zero (by omega : j < 2 * p) hμ hμj
  · exact hm h2

private lemma betaMom_four_mul_sub {γ : ℂ} {p r : ℕ} (hrp : r ≤ p)
    (h2γ : pch (2 * p) (2 * γ) ≠ 0) :
    (4 : ℂ) ^ r * ∑ i ∈ range (r + 1), (r.choose i : ℂ) * (-1 : ℂ) ^ i *
        (pch (r + i) γ / pch (r + i) (2 * γ)) = pch r γ / pch r (γ + 1 / 2) := by
  have h2r : pch (2 * r) (2 * γ) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) h2γ
  have hdup : pch (2 * r) (2 * γ) = (4 : ℂ) ^ r * pch r γ * pch r (γ + 1 / 2) := by
    have h := Hypergeometric.ascPochhammer_two_mul_eq r (2 * γ)
    rwa [show 2 * γ / 2 = γ by ring, show (2 * γ + 1) / 2 = γ + 1 / 2 by ring] at h
  have hγ_ne : pch r γ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (hdup ▸ h2r))
  have hγh_ne : pch r (γ + 1 / 2) ≠ 0 := right_ne_zero_of_mul (hdup ▸ h2r)
  have hsp_2r : pch (2 * r) (2 * γ) = pch r (2 * γ) * pch r (2 * γ + (r : ℂ)) := by
    rw [show 2 * r = r + r by omega, pch, Hypergeometric.ascPochhammer_eval_add]
  have hr2γ : pch r (2 * γ) ≠ 0 := left_ne_zero_of_mul (hsp_2r ▸ h2r)
  have hrr2γ : pch r (2 * γ + (r : ℂ)) ≠ 0 := right_ne_zero_of_mul (hsp_2r ▸ h2r)
  have hsum := sum_choose_neg_one_pow_ascPochhammer γ (2 * γ + (r : ℂ)) r
  rw [show 2 * γ + (r : ℂ) - γ = γ + (r : ℂ) by ring] at hsum
  have hinner : (∑ i ∈ range (r + 1), (r.choose i : ℂ) * (-1 : ℂ) ^ i *
        (pch (r + i) γ / pch (r + i) (2 * γ))) * pch r (2 * γ + (r : ℂ)) =
      pch r γ * pch r γ / pch r (2 * γ) := by
    rw [sum_mul, eq_div_iff hr2γ, sum_mul]; dsimp only [pch]; conv_rhs => lhs; rw [← hsum]
    rw [sum_mul];    refine sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsp_r2g : pch r (2 * γ + (r : ℂ)) =
        pch i (2 * γ + (r : ℂ)) * pch (r - i) (2 * γ + (r : ℂ) + (i : ℂ)) := by
      simpa [Nat.add_sub_of_le hir] using
        Hypergeometric.ascPochhammer_eval_add i (r - i) (2 * γ + (r : ℂ))
    have hi2g : pch i (2 * γ + (r : ℂ)) ≠ 0 := left_ne_zero_of_mul (hsp_r2g ▸ hrr2γ)
    dsimp only [pch] at hsp_r2g hr2γ hi2g ⊢
    rw [Hypergeometric.ascPochhammer_eval_add r i γ,
      Hypergeometric.ascPochhammer_eval_add r i (2 * γ), hsp_r2g]
    set pC := (ascPochhammer ℂ r).eval (2 * γ)
    set pD := (ascPochhammer ℂ i).eval (2 * γ + (r : ℂ))
    simp only [div_eq_mul_inv, mul_inv]
    calc _ = (pC * pC⁻¹) * (pD * pD⁻¹) * ((r.choose i : ℂ) * (-1 : ℂ) ^ i *
            (ascPochhammer ℂ r).eval γ * (ascPochhammer ℂ i).eval (γ + (r : ℂ)) *
            (ascPochhammer ℂ (r - i)).eval (2 * γ + (r : ℂ) + (i : ℂ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr2γ, mul_inv_cancel₀ hi2g]; ring
  rw [eq_div_of_mul_eq hrr2γ hinner, div_div, ← hsp_2r, hdup]; field_simp [hγ_ne, hγh_ne]

private lemma terminating_whipple_sum_even (p : ℕ) {μ γ : ℂ}
    (h2γ : pch (2 * p) (2 * γ) ≠ 0) (hμ : pch (2 * p) μ ≠ 0) :
    Hypergeometric.generalized
        ![-((2 * p : ℕ) : ℂ), ((2 * p : ℕ) : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 =
      pch p (μ - γ) * ((2 * p)! : ℂ) /
        (pch p (γ + 1 / 2) * pch p μ * (p ! : ℂ) * (4 : ℂ) ^ p) := by
  have hdup : pch (2 * p) (2 * γ) = (4 : ℂ) ^ p * pch p γ * pch p (γ + 1 / 2) := by
    have h := Hypergeometric.ascPochhammer_two_mul_eq p (2 * γ)
    rwa [show 2 * γ / 2 = γ by ring, show (2 * γ + 1) / 2 = γ + 1 / 2 by ring] at h
  have hγh_ne : pch p (γ + 1 / 2) ≠ 0 := right_ne_zero_of_mul (hdup ▸ h2γ)
  have hpμ : pch p μ ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) hμ
  have hpoly := quad_hypergeom_poly_eq p hμ
  let Q0 := hgPoly p ((p : ℂ) + μ - 1 / 2) μ; let U : ℂ[X] := 4 * X * (1 - X)
  have hU_mom : ∀ r ≤ p,
      ∑ j ∈ range (2 * p + 1), (U ^ r).coeff j * (pch j γ / pch j (2 * γ)) =
        pch r γ / pch r (γ + 1 / 2) := fun r hrp ↦ by
    have hexp : U ^ r = ∑ i ∈ range (r + 1),
        C ((4 : ℂ) ^ r * (r.choose i : ℂ) * (-1 : ℂ) ^ i) * X ^ (r + i) := by
      rw [show U = C 4 * X * (C (-1) * X + 1) by
        dsimp only [U]; simp only [map_neg, map_one, map_ofNat]; ring, mul_pow, mul_pow, add_pow,
        mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, show C 4 ^ r * X ^ r * (C (-1) ^ i * X ^ i *
          (r.choose i : ℂ[X])) = (C 4 ^ r * C (r.choose i : ℂ) * C (-1) ^ i) *
          (X ^ r * X ^ i) by simp only [map_natCast]; ring,
        ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← pow_add]
    rw [← betaMom_four_mul_sub hrp h2γ, hexp]
    simp_rw [finsetSum_coeff, coeff_C_mul_X_pow, sum_mul]
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [sum_eq_single (r + i) (fun j _ hj ↦ by rw [ite_f hj, zero_mul])
      (fun hri ↦ absurd (mem_range.mpr (by omega)) hri), ite_t rfl]; ring
  have hcomp : ∀ j : ℕ, (Q0.comp U).coeff j =
      ∑ r ∈ range (p + 1), Q0.coeff r * (U ^ r).coeff j := fun j ↦ by
    conv_lhs => rw [show Q0 = hgPoly p ((p : ℂ) + μ - 1 / 2) μ from rfl, hgPoly,
      Polynomial.sum_comp, finsetSum_coeff]
    exact sum_congr rfl fun r hr ↦ by
      rw [mul_comp, C_comp, X_pow_comp, coeff_C_mul, coeff_hgPoly,
        ite_t (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  have hsum : Hypergeometric.generalized
        ![-((2 * p : ℕ) : ℂ), ((2 * p : ℕ) : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 =
      Hypergeometric.terminatingGeneralized p ![-(p : ℂ), (p : ℂ) + μ - 1 / 2, γ]
        ![μ, γ + 1 / 2] 1 := by
    rw [← Hypergeometric.terminatingGeneralized_eq_generalized (m := 2 * p) (i₀ := 0) (ha := rfl),
      Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    calc ∑ j ∈ range (2 * p + 1), Hypergeometric.generalizedCoeff
            ![-((2 * p : ℕ) : ℂ), ((2 * p : ℕ) : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 j
        = ∑ j ∈ range (2 * p + 1), (Q0.comp U).coeff j * (pch j γ / pch j (2 * γ)) :=
          sum_congr rfl fun j hj ↦ by
            rw [← hpoly, coeff_hgPoly, ite_t (Nat.lt_succ_iff.mp (mem_range.mp hj)),
              Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]; ring
      _ = ∑ r ∈ range (p + 1), Q0.coeff r *
            ∑ j ∈ range (2 * p + 1), (U ^ r).coeff j * (pch j γ / pch j (2 * γ)) := by
          simp_rw [hcomp, sum_mul]; rw [sum_comm]
          exact sum_congr rfl fun r _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := sum_congr rfl fun r hr ↦ by
          rw [hU_mom r (Nat.lt_succ_iff.mp (mem_range.mp hr)), coeff_hgPoly,
            ite_t (Nat.lt_succ_iff.mp (mem_range.mp hr)), Hypergeometric.generalizedCoeff_def,
            Fin.prod_univ_three, Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]; ring
  have hrefl_EAB : pch p (μ - ((p : ℂ) + μ - 1 / 2) - γ) = (-1 : ℂ) ^ p * pch p (γ + 1 / 2) := by
    rw [show μ - ((p : ℂ) + μ - 1 / 2) - γ = 1 - (γ + 1 / 2) - (p : ℂ) by ring]
    exact Hypergeometric.ascPochhammer_eval_one_sub_sub_nat p (γ + 1 / 2)
  have hps := Hypergeometric.terminatingGeneralized_pfaffSaalschutz
    p ((p : ℂ) + μ - 1 / 2) γ μ hpμ
    (by dsimp only [pch] at hrefl_EAB; rw [hrefl_EAB]
        exact mul_ne_zero (pow_ne_zero p (by norm_num)) hγh_ne)
  rw [show 1 + ((p : ℂ) + μ - 1 / 2) + γ - μ - (p : ℂ) = γ + 1 / 2 by ring] at hps
  have hrefl_half : pch p (μ - ((p : ℂ) + μ - 1 / 2)) = (-1 : ℂ) ^ p * pch p (1 / 2) := by
    rw [show μ - ((p : ℂ) + μ - 1 / 2) = 1 - (1 / 2 : ℂ) - (p : ℂ) by ring]
    exact Hypergeometric.ascPochhammer_eval_one_sub_sub_nat p (1 / 2)
  rw [hsum, hps]; dsimp only [pch] at hrefl_EAB hrefl_half hγh_ne hpμ ⊢
  rw [hrefl_EAB, hrefl_half, Hypergeometric.factorial_two_mul_complex p]
  field_simp [hγh_ne, hpμ, pow_ne_zero p (by norm_num : (-1 : ℂ) ≠ 0),
    pow_ne_zero p (by norm_num : (4 : ℂ) ≠ 0), Nat.cast_ne_zero.mpr p.factorial_ne_zero]

/-- **Whipple's terminating `${}_3F_2(1)` summation formula** (Eq. (4.6)): for `m : ℕ`
and `μ γ : ℂ` with `(2 * γ)_m ≠ 0` and `(μ)_m ≠ 0`, `${}_3F_2(-m, m + 2μ - 1, γ; 2γ, μ; 1)`
vanishes for odd `m` and equals `((μ - γ)_p * (2p)!) / ((γ + 1/2)_p * (μ)_p * p! * 4^p)` for
`m = 2 * p`. -/
theorem terminating_whipple_sum (m : ℕ) (μ γ : ℂ)
    (h2γ : (ascPochhammer ℂ m).eval (2 * γ) ≠ 0) (hμ : (ascPochhammer ℂ m).eval μ ≠ 0) :
    Hypergeometric.generalized ![-(m : ℂ), (m : ℂ) + 2 * μ - 1, γ] ![2 * γ, μ] 1 =
      if Even m then (ascPochhammer ℂ (m / 2)).eval (μ - γ) * (m ! : ℂ) /
          ((ascPochhammer ℂ (m / 2)).eval (γ + 1 / 2) *
            (ascPochhammer ℂ (m / 2)).eval μ * ((m / 2)! : ℂ) * (4 : ℂ) ^ (m / 2))
      else 0 := by
  rcases Nat.even_or_odd m with ⟨p, hp⟩ | hm
  · obtain rfl : m = 2 * p := by omega
    rw [ite_t (even_two_mul p), Nat.mul_div_right p two_pos]
    exact terminating_whipple_sum_even p h2γ hμ
  · rw [ite_f (Nat.not_even_iff_odd.mpr hm)]; exact terminating_whipple_sum_odd hm h2γ hμ

/-! ### 3. Specialized Connection Formula and Coefficient Bound -/

/-- One-parameter connection coefficient $a_{n,k}$ (Theorem 4.1, Eq. (4.2))
expanding $p_n(x; a, b, \bar{a}, \bar{b})$ in $p_k(x; a, c, \bar{a}, \bar{c})$. -/
def chConnCoeff (a b c : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n ∧ Even (n - k) then
    let p := (n - k) / 2
    (-1 : ℂ) ^ p *
      (ascPochhammer ℂ k).eval ((n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
      (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ a) *
      (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ b) *
      (ascPochhammer ℂ p).eval (b - c) /
      ((4 : ℂ) ^ p * (p ! : ℂ) *
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
        (ascPochhammer ℂ p).eval ((k : ℂ) + a + starRingEnd ℂ c + 1 / 2) *
        (ascPochhammer ℂ p).eval (a + starRingEnd ℂ b + (k : ℂ)))
  else 0

theorem chConnCoeff_def (a b c : ℂ) (n k : ℕ) :
    chConnCoeff a b c n k =
      if k ≤ n ∧ Even (n - k) then
        let p := (n - k) / 2
        (-1 : ℂ) ^ p *
          (ascPochhammer ℂ k).eval ((n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ a) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + starRingEnd ℂ b) *
          (ascPochhammer ℂ p).eval (b - c) /
          ((4 : ℂ) ^ p * (p ! : ℂ) *
            (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            (ascPochhammer ℂ p).eval ((k : ℂ) + a + starRingEnd ℂ c + 1 / 2) *
            (ascPochhammer ℂ p).eval (a + starRingEnd ℂ b + (k : ℂ)))
      else 0 := by rfl

@[simp, grind =] theorem chConnCoeff_of_lt {a b c : ℂ} {n k : ℕ} (h : n < k) :
    chConnCoeff a b c n k = 0 := by simp [chConnCoeff, Nat.not_le.mpr h]
@[simp, grind =] theorem chConnCoeff_of_odd {a b c : ℂ} {n k : ℕ} (h : Odd (n - k)) :
    chConnCoeff a b c n k = 0 := by simp [chConnCoeff, Nat.not_even_iff_odd.mpr h]
@[simp, grind =] theorem chConnCoeff_add_two_mul (a b c : ℂ) (k p : ℕ) :
    chConnCoeff a b c (k + 2 * p) k =
      (-1 : ℂ) ^ p *
        (ascPochhammer ℂ k).eval
          (((k + 2 * p : ℕ) : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
        (ascPochhammer ℂ (2 * p)).eval ((k : ℂ) + a + starRingEnd ℂ a) *
        (ascPochhammer ℂ (2 * p)).eval ((k : ℂ) + a + starRingEnd ℂ b) *
        (ascPochhammer ℂ p).eval (b - c) /
        ((4 : ℂ) ^ p * (p ! : ℂ) *
          (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
          (ascPochhammer ℂ p).eval ((k : ℂ) + a + starRingEnd ℂ c + 1 / 2) *
          (ascPochhammer ℂ p).eval (a + starRingEnd ℂ b + (k : ℂ))) := by
  rw [chConnCoeff_def, ite_t ⟨Nat.le_add_right k (2 * p), by
    rw [Nat.add_sub_cancel_left]; exact even_two_mul p⟩]; simp

private lemma cancel_ch_fac {tpf A1 A2 A3 B C D Z M F4 F P : ℂ} (htpf : tpf ≠ 0) :
    (A1 * A2 * A3 / (tpf * B)) * C * P * (D * tpf / (Z * M * F * F4)) =
      (C * A1 * A2 * A3 * D / (F4 * F * B * Z * M)) * P := by
  simp only [div_eq_mul_inv, mul_inv]
  calc _ = (tpf * tpf⁻¹) * (C * A1 * A2 * A3 * D * M⁻¹ * Z⁻¹ * B⁻¹ * F⁻¹ * F4⁻¹ * P) := by ring
    _ = _ := by rw [mul_inv_cancel₀ htpf]; ring

/-- **Specialized one-free-parameter continuous Hahn connection relation** (Theorem 4.1,
Eq. (4.2)): for `a b c : ℂ` with `0 < a.re`, `0 < b.re`, `0 < c.re`, and
`a.im = b.im`, `b.im = c.im`,
`p_n(x; a, b, ā, b̄) = ∑ k ∈ range (n + 1), chConnCoeff a b c n k * p_k(x; a, c, ā, c̄)`. -/
theorem ch_connect (a b c x : ℂ) (n : ℕ)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im) :
    (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval x =
      ∑ k ∈ range (n + 1), chConnCoeff a b c n k *
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval x := by
  rw [ch_connect_general a b c x n ha hb hc]; refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  let μ : ℂ := (k : ℂ) + a + starRingEnd ℂ b; let γ : ℂ := (k : ℂ) + a + starRingEnd ℂ c
  have h2μ_eq : 2 * μ - 1 = 2 * (k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 := by
    dsimp only [μ]; apply Complex.ext <;> simp [hab]; ring
  have h2γ_eq : 2 * γ = 2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c := by
    dsimp only [γ]; apply Complex.ext <;> simp [hab.trans hbc]; ring
  have hsub_eq : μ - γ = b - c := by dsimp only [μ, γ]; apply Complex.ext <;> simp [hbc]
  have hw := terminating_whipple_sum (n - k) μ γ
    (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos
      (by dsimp only [γ]; simp; linarith [Nat.cast_nonneg (α := ℝ) k]) (n - k))
    (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos
      (by dsimp only [μ]; simp; linarith [Nat.cast_nonneg (α := ℝ) k]) (n - k))
  rw [show -((n - k : ℕ) : ℂ) = (k : ℂ) - (n : ℂ) by rw [Nat.cast_sub hkn]; ring,
    show ((n - k : ℕ) : ℂ) + 2 * μ - 1 =
      (k : ℂ) + (n : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1 by
      rw [Nat.cast_sub hkn]; linear_combination h2μ_eq, h2γ_eq] at hw
  change _ * Hypergeometric.generalized _ ![2 * (k : ℂ) + a + starRingEnd ℂ a + c +
      starRingEnd ℂ c, μ] 1 = _
  rw [hw]; rcases Nat.even_or_odd (n - k) with ⟨p, hp⟩ | hodd
  · have hnk : n - k = 2 * p := by omega
    rw [ite_t (by rw [hnk]; exact even_two_mul p), hnk, Nat.mul_div_right p two_pos,
      hsub_eq, show γ + 1 / 2 = (k : ℂ) + a + starRingEnd ℂ c + 1 / 2 from rfl,
      show μ = a + starRingEnd ℂ b + (k : ℂ) by dsimp [μ]; ring,
      chConnCoeff_def, ite_t ⟨hkn, by rw [hnk]; exact even_two_mul p⟩]
    simp only [hnk, Nat.mul_div_right p two_pos]
    rw [show I ^ (2 * p) = (-1 : ℂ) ^ p by rw [pow_mul, Complex.I_sq]]
    exact cancel_ch_fac (Nat.cast_ne_zero.mpr (2 * p).factorial_ne_zero)
  · rw [ite_f (Nat.not_even_iff_odd.mpr hodd), chConnCoeff_of_odd hodd]; ring

private lemma inv_norm_pch_shift_le {u : ℂ} (hu : 0 < u.re) (M r : ℕ) :
    (‖pch r (u + (M : ℂ))‖)⁻¹ ≤
      max 1 (u.re⁻¹) * (1 + ((M + r : ℕ) : ℝ)) * ((M ! : ℝ) / ((M + r)! : ℝ)) := by
  have h1 : (‖pch r (u + (M : ℂ))‖)⁻¹ ≤ max 1 ((u + (M : ℂ)).re⁻¹) * (1 + (r : ℝ)) / (r ! : ℝ) :=
    Hypergeometric.inv_norm_ascPochhammer_le (by simp; linarith [Nat.cast_nonneg (α := ℝ) M]) r
  rcases r with _ | s
  · simp [pch, div_self (by positivity : (M ! : ℝ) ≠ 0)]
    nlinarith [le_max_left 1 (u.re⁻¹), Nat.cast_nonneg (α := ℝ) M]
  · have hpos : 0 < ‖pch (s + 1) (u + (M : ℂ))‖ := norm_pos_iff.mpr <|
      Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) M]) (s + 1)
    have hlow : u.re * ((M + s)! : ℝ) ≤ (M ! : ℝ) * ‖pch (s + 1) (u + (M : ℂ))‖ := by
      clear h1 hpos; induction s with
      | zero =>
        rw [Nat.add_zero, Nat.zero_add, pch, ascPochhammer_one, Polynomial.eval_X,
          mul_comm (M ! : ℝ)]
        exact mul_le_mul_of_nonneg_right
          ((show u.re ≤ (u + (M : ℂ)).re by simp [Nat.cast_nonneg]).trans
            (Complex.re_le_norm (u + (M : ℂ))))
          (by positivity)
      | succ j ih =>
        rw [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul, pch, ascPochhammer_succ_eval,
          norm_mul]
        have hre : ((M + j + 1 : ℕ) : ℝ) ≤ ‖u + (M : ℂ) + ((j + 1 : ℕ) : ℂ)‖ :=
          (show ((M + j + 1 : ℕ) : ℝ) ≤ (u + (M : ℂ) + ((j + 1 : ℕ) : ℂ)).re by
            push_cast; simp only [add_re, natCast_re, one_re]; linarith).trans
            (Complex.re_le_norm _)
        calc u.re * (((M + j + 1 : ℕ) : ℝ) * ((M + j)! : ℝ))
            = (u.re * ((M + j)! : ℝ)) * ((M + j + 1 : ℕ) : ℝ) := by ring
          _ ≤ ((M ! : ℝ) * ‖pch (j + 1) (u + (M : ℂ))‖) *
                ‖u + (M : ℂ) + ((j + 1 : ℕ) : ℂ)‖ := by gcongr
          _ = _ := by ring
    rw [inv_le_iff_one_le_mul₀ hpos, show M + (s + 1) = (M + s) + 1 by omega, Nat.factorial_succ]
    have h2 : 1 ≤ u.re⁻¹ * ((M ! : ℝ) / ((M + s)! : ℝ)) * ‖pch (s + 1) (u + (M : ℂ))‖ := by
      have h' := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hu.le)
      rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul] at h'
      exact ((one_le_div (by positivity : 0 < ((M + s)! : ℝ))).mpr h').trans_eq (by ring)
    refine h2.trans ?_; push_cast
    rw [show u.re⁻¹ * ((M ! : ℝ) / ((M + s)! : ℝ)) * ‖pch (s + 1) (u + (M : ℂ))‖ =
        u.re⁻¹ * ((M : ℝ) + (s : ℝ) + 1) * ((M ! : ℝ) / (((M : ℝ) + (s : ℝ) + 1) *
          ((M + s)! : ℝ))) * ‖pch (s + 1) (u + (M : ℂ))‖ by
      field_simp [hu.ne', (by positivity : ((M : ℝ) + (s : ℝ) + 1) ≠ 0)]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
      (by linarith : (M : ℝ) + (s : ℝ) + 1 ≤ 1 + ((M : ℝ) + (s : ℝ) + 1))
      (by positivity) (by positivity)) (by positivity)) (norm_nonneg _)

/-- Factorial-polynomial upper bound on `chConnCoeff` (Eq. (4.11)): for `a b c : ℂ` with
`0 < a.re`, `0 < b.re`, `0 < c.re`, there exist `K₂, σ₂ > 0` independent of `n, k` such that
`‖chConnCoeff a b c n k‖ ≤ K₂ * (1 + n) ^ σ₂ * (n! * k! * 4^k / (2k)!)` for all `k ≤ n`. -/
theorem norm_chConnCoeff_le {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    ∃ K₂ σ₂ : ℝ, 0 < K₂ ∧ 0 < σ₂ ∧ ∀ n k : ℕ, k ≤ n →
      ‖chConnCoeff a b c n k‖ ≤
        K₂ * (1 + (n : ℝ)) ^ σ₂ * ((n ! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ)) := by
  let ac := starRingEnd ℂ a; let bc := starRingEnd ℂ b; let cc := starRingEnd ℂ c
  let u := a + ac + b + bc - 1; let v := a + ac + c + cc
  let w₁ := a + ac; let w₂ := a + bc; let z := a + cc + 1 / 2
  have hv : 0 < v.re := by simp [v, ac, cc]; linarith
  have hw₂ : 0 < w₂.re := by simp [w₂, bc]; linarith
  have hz : 0 < z.re := by simp [z, cc]; linarith
  let K₂ : ℝ := (2 : ℝ) ^ ‖u‖ * (4 * max 1 (v.re⁻¹)) * max 1 (z.re⁻¹)
  let σ₂ : ℝ := ‖u‖ + ‖w₁‖ + ‖w₂‖ + ‖b - c‖ + 2
  refine ⟨K₂, σ₂, by positivity, by positivity, fun n k hkn ↦ ?_⟩
  by_cases hev : Even (n - k)
  · rcases hev with ⟨p, hp⟩
    have hnk : n - k = 2 * p := by omega
    have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hb_u : ‖pch k ((n : ℂ) + a + ac + b + bc - 1)‖ ≤
        (2 : ℝ) ^ ‖u‖ * (1 + (n : ℝ)) ^ ‖u‖ * (((n + k)! : ℝ) / (n ! : ℝ)) := by
      have h0 := Hypergeometric.norm_ascPochhammer_add_sub_le u (Nat.le_add_right n k)
      rw [Nat.add_sub_cancel_left,
        show (n : ℂ) + u = (n : ℂ) + a + ac + b + bc - 1 by dsimp [u]; ring] at h0
      refine h0.trans <| mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Real.mul_rpow two_pos.le h1n.le]
      exact Real.rpow_le_rpow (by positivity)
        (by have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn; push_cast; linarith) (norm_nonneg u)
    have hb_w₁ : ‖pch (2 * p) ((k : ℂ) + a + ac)‖ ≤
        (1 + (n : ℝ)) ^ ‖w₁‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
      simpa [w₁, add_assoc, hnk] using Hypergeometric.norm_ascPochhammer_add_sub_le w₁ hkn
    have hsp_w₂ : pch (2 * p) ((k : ℂ) + w₂) =
        pch p (w₂ + (k : ℂ)) * pch p (((k + p : ℕ) : ℂ) + w₂) := by
      rw [show 2 * p = p + p by omega, pch, pch, pch, Hypergeometric.ascPochhammer_eval_add]
      congr 1; · rw [add_comm (k : ℂ) w₂]
      · congr 1; push_cast; ring
    have hw₂_ne : pch p (w₂ + (k : ℂ)) ≠ 0 :=
      Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hw₂ k p
    have hb_w₂ : ‖pch p (((k + p : ℕ) : ℂ) + w₂)‖ ≤
        (1 + (n : ℝ)) ^ ‖w₂‖ * ((n ! : ℝ) / ((k + p)! : ℝ)) := by
      simpa [show n - (k + p) = p by omega] using
        Hypergeometric.norm_ascPochhammer_add_sub_le w₂ (by omega : k + p ≤ n)
    have hb_bc : ‖pch p (b - c)‖ / (p ! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖b - c‖ :=
      (Hypergeometric.norm_ascPochhammer_div_factorial_le (b - c) p).trans
        (Real.rpow_le_rpow (by positivity)
          (by linarith [Nat.cast_le (α := ℝ).mpr (by omega : p ≤ n)]) (norm_nonneg _))
    have hden_v : (‖pch k ((k : ℂ) + a + ac + c + cc - 1)‖)⁻¹ ≤
        (4 * max 1 (v.re⁻¹)) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((2 * k)! : ℝ)) := by
      rcases k with _ | m
      · simp [pch]; nlinarith [le_max_left 1 (v.re⁻¹), Nat.cast_nonneg (α := ℝ) n]
      · have h0 := inv_norm_pch_shift_le hv m (m + 1)
        rw [show v + (m : ℂ) = ((m + 1 : ℕ) : ℂ) + a + ac + c + cc - 1 by
          dsimp [v]; push_cast; ring, show m + (m + 1) = 2 * m + 1 by omega] at h0
        have hfac_eq : (m ! : ℝ) / ((2 * m + 1)! : ℝ) =
            2 * (((m + 1)! : ℝ) / ((2 * (m + 1))! : ℝ)) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
            Nat.factorial_succ m]; push_cast
          field_simp [(by positivity : ((m : ℝ) + 1) ≠ 0),
            (by positivity : ((2 * m + 1)! : ℝ) ≠ 0)]; ring
        have h1 : 2 * (1 + ((2 * m + 1 : ℕ) : ℝ)) ≤ 4 * (1 + (n : ℝ)) := by
          have : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          push_cast; linarith
        refine h0.trans ?_; rw [hfac_eq]
        calc max 1 (v.re⁻¹) * (1 + ((2 * m + 1 : ℕ) : ℝ)) *
              (2 * (((m + 1)! : ℝ) / ((2 * (m + 1))! : ℝ)))
            = max 1 (v.re⁻¹) * (2 * (1 + ((2 * m + 1 : ℕ) : ℝ))) *
                (((m + 1)! : ℝ) / ((2 * (m + 1))! : ℝ)) := by ring
          _ ≤ max 1 (v.re⁻¹) * (4 * (1 + (n : ℝ))) *
                (((m + 1)! : ℝ) / ((2 * (m + 1))! : ℝ)) := by gcongr
          _ = _ := by ring
    have hden_z : (‖pch p ((k : ℂ) + a + cc + 1 / 2)‖)⁻¹ ≤
        max 1 (z.re⁻¹) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((k + p)! : ℝ)) := by
      have h0 := inv_norm_pch_shift_le hz k p
      rw [show z + (k : ℂ) = (k : ℂ) + a + cc + 1 / 2 by dsimp [z]; ring] at h0
      exact h0.trans (by gcongr; exact_mod_cast (by omega : k + p ≤ n))
    have hcb_fac : ((n + k)! : ℝ) / (((k + p)! : ℝ) * ((k + p)! : ℝ)) ≤ (4 : ℝ) ^ (k + p) := by
      have h1 : (n + k).choose (k + p) ≤ 4 ^ (k + p) := by
        have := Finset.single_le_sum (f := fun i ↦ (2 * (k + p)).choose i)
          (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega : k + p < 2 * (k + p) + 1))
        rw [Nat.sum_range_choose, show 2 ^ (2 * (k + p)) = 4 ^ (k + p) by
          rw [pow_mul]; norm_num, show 2 * (k + p) = n + k by omega] at this; exact this
      have hnat : (((n + k).choose (k + p) : ℝ) * ((k + p)! : ℝ) ^ 2) = ((n + k)! : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (show k + p ≤ n + k by omega)
        rw [show n + k - (k + p) = k + p by omega] at this
        exact_mod_cast (by linear_combination this :
          (n + k).choose (k + p) * ((k + p)!) ^ 2 = (n + k)!)
      rw [← sq, ← hnat, mul_div_cancel_right₀ _ (by positivity)]
      simpa using (by exact_mod_cast h1 :
        (((n + k).choose (k + p) : ℕ) : ℝ) ≤ ((4 ^ (k + p) : ℕ) : ℝ))
    have hrew : ‖chConnCoeff a b c n k‖ =
        ‖pch k ((n : ℂ) + a + ac + b + bc - 1)‖ * ‖pch (2 * p) ((k : ℂ) + a + ac)‖ *
          ‖pch p (((k + p : ℕ) : ℂ) + w₂)‖ * (‖pch p (b - c)‖ / (p ! : ℝ)) * ((4 : ℝ) ^ p)⁻¹ *
          (‖pch k ((k : ℂ) + a + ac + c + cc - 1)‖)⁻¹ *
          (‖pch p ((k : ℂ) + a + cc + 1 / 2)‖)⁻¹ := by
      rw [chConnCoeff_def, ite_t ⟨hkn, by rw [hnk]; exact even_two_mul p⟩]
      simp only [hnk, Nat.mul_div_right p two_pos]
      rw [show (k : ℂ) + a + bc = (k : ℂ) + w₂ by dsimp [w₂]; ring,
        show a + bc + (k : ℂ) = w₂ + (k : ℂ) from rfl]
      dsimp only [pch] at hsp_w₂ hw₂_ne ⊢; rw [hsp_w₂]
      have harg_cc : (k : ℂ) + a + starRingEnd ℂ c + 1 / 2 = (k : ℂ) + a + cc + 1 / 2 := rfl
      rw [harg_cc]
      dsimp only [ac, bc, cc]
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_ofNat]
      field_simp [norm_ne_zero_iff.mpr hw₂_ne, (by positivity : (4 : ℝ) ^ p ≠ 0),
        (by positivity : (p ! : ℝ) ≠ 0)]
    have hrp : (1 + (n : ℝ)) ^ ‖u‖ * (1 + (n : ℝ)) ^ ‖w₁‖ * (1 + (n : ℝ)) ^ ‖w₂‖ *
        (1 + (n : ℝ)) ^ ‖b - c‖ * ((1 + (n : ℝ)) * (1 + (n : ℝ))) = (1 + (n : ℝ)) ^ σ₂ := by
      rw [show (1 + (n : ℝ)) * (1 + (n : ℝ)) = (1 + (n : ℝ)) ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
        ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n]
    calc ‖chConnCoeff a b c n k‖ = _ := hrew
      _ ≤ ((2 : ℝ) ^ ‖u‖ * (1 + (n : ℝ)) ^ ‖u‖ * (((n + k)! : ℝ) / (n ! : ℝ))) *
            ((1 + (n : ℝ)) ^ ‖w₁‖ * ((n ! : ℝ) / (k ! : ℝ))) *
            ((1 + (n : ℝ)) ^ ‖w₂‖ * ((n ! : ℝ) / ((k + p)! : ℝ))) *
            ((1 + (n : ℝ)) ^ ‖b - c‖) * ((4 : ℝ) ^ p)⁻¹ *
            ((4 * max 1 (v.re⁻¹)) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((2 * k)! : ℝ))) *
            (max 1 (z.re⁻¹) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((k + p)! : ℝ))) := by gcongr
      _ = K₂ * (1 + (n : ℝ)) ^ σ₂ * (((n + k)! : ℝ) / (((k + p)! : ℝ) * ((k + p)! : ℝ))) *
            ((4 : ℝ) ^ p)⁻¹ * ((n ! : ℝ) * (k ! : ℝ) / ((2 * k)! : ℝ)) := by
          rw [← hrp]; dsimp [K₂]
          field_simp [(by positivity : (n ! : ℝ) ≠ 0), (by positivity : (k ! : ℝ) ≠ 0),
            (by positivity : ((2 * k)! : ℝ) ≠ 0), (by positivity : ((k + p)! : ℝ) ≠ 0),
            (by positivity : (4 : ℝ) ^ p ≠ 0)]
      _ ≤ K₂ * (1 + (n : ℝ)) ^ σ₂ * (4 : ℝ) ^ (k + p) *
            ((4 : ℝ) ^ p)⁻¹ * ((n ! : ℝ) * (k ! : ℝ) / ((2 * k)! : ℝ)) := by gcongr
      _ = K₂ * (1 + (n : ℝ)) ^ σ₂ * ((n ! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ)) := by
          rw [pow_add]; field_simp [(by positivity : (4 : ℝ) ^ p ≠ 0)]
  · rw [chConnCoeff_of_odd (Nat.not_even_iff_odd.mp hev), norm_zero]; positivity

/-! ### 4. Cauchy-Type Representation and Factorial-Power Bound -/

/-- **Cauchy-type Pochhammer representation** (Eq. (4.9)): for `a b c d x : ℂ` and
`n : ℕ`, `p_n(x; a, b, c, d) = i^n ∑ k ≤ n, (-1)^k (a + i x)_k (b + i x)_k (c - i x)_{n - k}
(d - i x)_{n - k} / (k! (n - k)!)`. -/
theorem eval_chPoly_eq_sum_pochhammer (a b c d x : ℂ) (n : ℕ) :
    (Polynomial.continuousHahnPoly a b c d n).eval x =
      I ^ n * ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k *
        ((ascPochhammer ℂ k).eval (a + I * x) * (ascPochhammer ℂ k).eval (b + I * x) *
          (ascPochhammer ℂ (n - k)).eval (c - I * x) *
          (ascPochhammer ℂ (n - k)).eval (d - I * x)) /
        ((k ! : ℂ) * ((n - k)! : ℂ)) := by
  let Cj : ℕ → ℂ := fun j ↦ (pch j (a + I * x) * pch j (b + I * x) * pch (n - j) (c - I * x) *
    pch (n - j) (d - I * x)) / ((j ! : ℂ) * ((n - j)! : ℂ))
  have hR : Tendsto (fun t : ℝ ↦ ∑ j ∈ range (n + 1), Cj j *
      ((pch (n - j) ((a + b + (j : ℂ)) - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ (n - j)) *
        (pch j ((c + d + ((n - j : ℕ) : ℂ)) - 2 * (-I) * (t : ℂ)) / (-2 * (t : ℂ)) ^ j)))
      atTop (𝓝 (∑ j ∈ range (n + 1), Cj j * (I ^ (n - j) * (-I) ^ j))) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul
      ((tendsto_pch_sub_two_mul_div _ I _).mul (tendsto_pch_sub_two_mul_div _ (-I) _))
  have hev : ∀ᶠ t : ℝ in atTop,
      (wilsonPolyC (a - I * (t : ℂ)) (b - I * (t : ℂ))
        (c + I * (t : ℂ)) (d + I * (t : ℂ)) n).eval ((x + (t : ℂ)) ^ 2) /
        ((-2 * (t : ℂ)) ^ n * (n ! : ℂ)) = ∑ j ∈ range (n + 1), Cj j *
          ((pch (n - j) ((a + b + (j : ℂ)) - 2 * I * (t : ℂ)) / (-2 * (t : ℂ)) ^ (n - j)) *
            (pch j ((c + d + ((n - j : ℕ) : ℂ)) - 2 * (-I) * (t : ℂ)) /
              (-2 * (t : ℂ)) ^ j)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← wilsonPolyC_swap_bc (a - I * (t : ℂ)) (b - I * (t : ℂ))
      (c + I * (t : ℂ)) (d + I * (t : ℂ)) n, eval_wilsonPolyC_sq_eq_cauchy_poly, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj); dsimp only [Cj, pch]
    rw [choose_eq_fact_div hjn,
      show (-2 * (t : ℂ)) ^ n = (-2 * (t : ℂ)) ^ (n - j) * (-2 * (t : ℂ)) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjn],
      show (a - I * (t : ℂ)) + I * (x + (t : ℂ)) = a + I * x by ring,
      show (b - I * (t : ℂ)) + I * (x + (t : ℂ)) = b + I * x by ring,
      show (c + I * (t : ℂ)) - I * (x + (t : ℂ)) = c - I * x by ring,
      show (d + I * (t : ℂ)) - I * (x + (t : ℂ)) = d - I * x by ring,
      show (a - I * (t : ℂ)) + (b - I * (t : ℂ)) + (j : ℂ) =
        (a + b + (j : ℂ)) - 2 * I * (t : ℂ) by ring,
      show (c + I * (t : ℂ)) + (d + I * (t : ℂ)) + ((n - j : ℕ) : ℂ) =
        (c + d + ((n - j : ℕ) : ℂ)) - 2 * (-I) * (t : ℂ) by ring]
    simp only [div_eq_mul_inv, mul_inv]
    calc _ = ((n ! : ℂ) * ((n ! : ℂ))⁻¹) * (Cj j * (
            (eval (a + b + (j : ℂ) - 2 * I * (t : ℂ)) (ascPochhammer ℂ (n - j)) *
              ((-2 * (t : ℂ)) ^ (n - j))⁻¹) *
            (eval (c + d + ((n - j : ℕ) : ℂ) - 2 * (-I) * (t : ℂ)) (ascPochhammer ℂ j) *
              ((-2 * (t : ℂ)) ^ j)⁻¹))) := by dsimp only [Cj]; ring
      _ = _ := by rw [mul_inv_cancel₀ hnf]; ring
  rw [tendsto_nhds_unique ((tendsto_wilsonPolyC_div_eq_continuousHahnPoly
    a b c d x n).congr' hev) hR, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hI : I ^ (n - k) * (-I) ^ k = I ^ n * (-1 : ℂ) ^ k := by
    rw [neg_eq_neg_one_mul I, mul_pow, mul_left_comm, ← pow_add, Nat.sub_add_cancel hkn, mul_comm]
  dsimp only [Cj, pch]; rw [hI]; ring

/-- Explicit factorial-power growth bound (Lemma 4.2, Eq. (4.7)): for `a b : ℂ`,
`x : ℝ`, and `n : ℕ`,
`‖p_n(x; a, b, ā, b̄)‖ ≤ n! * (1 + n) ^ (2 * (‖a + i x‖ + ‖b + i x‖) + 1)`. -/
theorem norm_chPoly_le (a b : ℂ) (x : ℝ) (n : ℕ) :
    ‖(Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ)‖ ≤
      (n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * (‖a + I * (x : ℂ)‖ + ‖b + I * (x : ℂ)‖) + 1) := by
  let u := a + I * (x : ℂ); let v := b + I * (x : ℂ)
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hnc : ∀ z : ℂ, ‖starRingEnd ℂ z - I * (x : ℂ)‖ = ‖z + I * (x : ℂ)‖ := fun z ↦ by
    rw [show starRingEnd ℂ z - I * (x : ℂ) = starRingEnd ℂ (z + I * (x : ℂ)) by
      simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, sub_eq_add_neg],
      Complex.norm_conj]
  have hbd : ∀ (w : ℂ) {m : ℕ}, m ≤ n →
      ‖pch m w‖ / (m ! : ℝ) ≤ (1 + (n : ℝ)) ^ ‖w‖ := fun w m hm ↦
    (Hypergeometric.norm_ascPochhammer_div_factorial_le w m).trans
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hm 1) (norm_nonneg w))
  rw [eval_chPoly_eq_sum_pochhammer, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ range (n + 1),
      ‖(-1 : ℂ) ^ k * (pch k u * pch k v * pch (n - k) (starRingEnd ℂ a - I * (x : ℂ)) *
          pch (n - k) (starRingEnd ℂ b - I * (x : ℂ))) / ((k ! : ℂ) * ((n - k)! : ℂ))‖ ≤
        (n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * (‖u‖ + ‖v‖)) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hb1 := hbd u hkn; have hb2 := hbd v hkn
    have hb3 := (hbd (starRingEnd ℂ a - I * (x : ℂ)) (Nat.sub_le n k)).trans_eq (by rw [hnc a])
    have hb4 := (hbd (starRingEnd ℂ b - I * (x : ℂ)) (Nat.sub_le n k)).trans_eq (by rw [hnc b])
    have hfac_le : (k ! : ℝ) * ((n - k)! : ℝ) ≤ (n ! : ℝ) := by
      exact_mod_cast (by calc k ! * (n - k)! ≤ n.choose k * (k ! * (n - k)!) :=
            Nat.le_mul_of_pos_left _ (Nat.choose_pos hkn)
        _ = n ! := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkn])
    rw [show ‖(-1 : ℂ) ^ k * (pch k u * pch k v * pch (n - k) (starRingEnd ℂ a - I * (x : ℂ)) *
          pch (n - k) (starRingEnd ℂ b - I * (x : ℂ))) / ((k ! : ℂ) * ((n - k)! : ℂ))‖ =
        ((k ! : ℝ) * ((n - k)! : ℝ)) * (‖pch k u‖ / (k ! : ℝ)) * (‖pch k v‖ / (k ! : ℝ)) *
          (‖pch (n - k) (starRingEnd ℂ a - I * (x : ℂ))‖ / ((n - k)! : ℝ)) *
          (‖pch (n - k) (starRingEnd ℂ b - I * (x : ℂ))‖ / ((n - k)! : ℝ)) by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : ((n - k)! : ℝ) ≠ 0)]]
    calc _ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖u‖ * (1 + (n : ℝ)) ^ ‖v‖ *
            (1 + (n : ℝ)) ^ ‖u‖ * (1 + (n : ℝ)) ^ ‖v‖ := by gcongr
      _ = (n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * (‖u‖ + ‖v‖)) := by
          rw [mul_assoc (n ! : ℝ), mul_assoc (n ! : ℝ), mul_assoc (n ! : ℝ),
            ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n]; congr 2; ring
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul,
    show ((n + 1 : ℕ) : ℝ) = (1 + (n : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; push_cast; ring,
    ← mul_assoc, mul_comm ((1 + (n : ℝ)) ^ (1 : ℝ)) (n ! : ℝ), mul_assoc, ← Real.rpow_add h1n]
  congr 2; ring

/-- Existential degree-independent exponent bound (Lemma 4.2, Eq. (4.7)): for
`a b : ℂ` and `x : ℝ`, there is `σ > 0` independent of `n` such that
`‖p_n(x; a, b, ā, b̄)‖ ≤ n! * (1 + n) ^ σ` for all `n : ℕ`. -/
theorem exists_chPoly_bound (a b : ℂ) (x : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ n : ℕ,
      ‖(Polynomial.continuousHahnPoly a b (starRingEnd ℂ a) (starRingEnd ℂ b) n).eval (x : ℂ)‖ ≤
        (n ! : ℝ) * (1 + (n : ℝ)) ^ σ :=
  ⟨2 * (‖a + I * (x : ℂ)‖ + ‖b + I * (x : ℂ)‖) + 1, by positivity, norm_chPoly_le a b x⟩

end Papers.arxiv_1405_1918

end
