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

public import Papers.arxiv_1405_1918.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Wilson Polynomial Symmetry, Connection Relations, and Bounds (`arXiv:1405.1918`)

Formalizes the first part of Section 2 of Baeder–Cohl–Volkmer (`arXiv:1405.1918`): parameter
permutation symmetry, conjugate-pair reality on `ℝ`, the three-parameter `${}_5F_4(1)` and
one-parameter connection relations, and the connection-sum factorial-polynomial growth bounds for
the complex-parameter Wilson polynomials `wilsonPolyC`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».eval_wilsonPolyC_sq_eq_cauchy`: Cauchy-product representation of
  `wilsonPolyC` when `(a + c)_n ≠ 0` and `(b + d)_n ≠ 0`.
* `Papers.«arxiv-1405.1918».wilsonPolyC_swap_bc`, `wilsonPolyC_swap_cd`, `wilsonPolyC_swap_ab`,
  `wilsonPolyC_of_multiset_eq`, `conj_eval_wilsonPolyC_ofReal`: full permutation symmetry in
  `a, b, c, d` and real-valuedness on `ℝ` for conjugate-pair parameter multisets.
* `Papers.«arxiv-1405.1918».wilsonPolyC_connect_three`, `wilsonConnCoeff`,
  `wilsonPolyC_connect_one`: three-parameter `${}_5F_4(1)` and one-parameter connection identities.
* `Papers.«arxiv-1405.1918».norm_wilsonConnCoeff_le`, `exists_wilsonPolyC_bound`,
  `exists_sum_wilsonConnCoeff_mul_wilsonPolyC_bound`: factorial-polynomial growth bounds on
  connection coefficients, `wilsonPolyC`, and their connection sum.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v1`):
  * Section 2 (L305): parameter symmetry of $W_n(x^2; a, b, c, d)$ (`wilsonPolyC_swap_ab`,
    `wilsonPolyC_swap_bc`, `wilsonPolyC_swap_cd`, `wilsonPolyC_of_multiset_eq`).
  * Eq. (2.1) (L313–318), Eq. (2.10) (L380–383): `wilsonConnCoeff`,
    `wilsonPolyC_connect_one`.
  * Eq. (2.2) (L322–328): `wilsonPolyC_connect_three`.
  * Eq. (2.12) (L395–398): `norm_wilsonConnCoeff_le`, `exists_wilsonPolyC_bound`,
    `exists_sum_wilsonConnCoeff_mul_wilsonPolyC_bound`.

## Formalization notes

See `Papers/arxiv-1405.1918/WilsonGenFun.lean` and `Papers/arxiv-1405.1918/README.md` for the
`a + b + c + d ≠ 1` non-pole guard in Theorem 2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Parameter Symmetry and Conjugate-Pair Reality -/

private abbrev pch (n : ℕ) (z : ℂ) : ℂ := (ascPochhammer ℂ n).eval z

private lemma pch_add (m n : ℕ) (w : ℂ) :
    pch (m + n) w = pch m w * pch n (w + (m : ℂ)) :=
  Hypergeometric.ascPochhammer_eval_add m n w

private lemma choose_eq_fact_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n ! : K) / ((k ! : K) * ((n - k)! : K)) := by
  have hc : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hc
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero))]
  linear_combination hc

private lemma eventually_pch_add_mul_I_ne_zero (w : ℂ) {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, pch n (w + (c : ℂ) * I * (ε : ℂ)) ≠ 0 := by
  let δ : ℝ := if w.im = 0 then 1 else |w.im| / (2 * |c|)
  have hδ : 0 < δ := by
    by_cases hw : w.im = 0
    · simp [δ, hw]
    · simpa [δ, hw] using div_pos (abs_pos.mpr hw) (mul_pos two_pos (abs_pos.mpr hc))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  refine Hypergeometric.ascPochhammer_eval_ne_zero fun m _ hm ↦ ?_
  have him := congrArg Complex.im hm
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, natCast_im, zero_im] at him
  have him' : w.im + c * ε = 0 := by linarith
  by_cases hw : w.im = 0
  · rw [hw, zero_add] at him'; exact mul_ne_zero hc hε.1.ne' him'
  · have hlt : ε < |w.im| / (2 * |c|) := by simpa [δ, hw] using hε.2
    have hmul : |c| * ε < |w.im| / 2 := by
      have h1 := mul_lt_mul_of_pos_left hlt (abs_pos.mpr hc)
      have h2 : |c| * (|w.im| / (2 * |c|)) = |w.im| / 2 := by
        field_simp [(abs_pos.mpr hc).ne']
      linarith
    have habs : |c * ε| < |w.im| := by rw [abs_mul, abs_of_pos hε.1]; linarith [abs_pos.mpr hw]
    have htri : |w.im| - |c * ε| ≤ |w.im + c * ε| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub w.im (-c * ε)
    rw [him', abs_zero] at htri; linarith

private lemma continuous_pch (n : ℕ) : Continuous (fun z : ℂ ↦ pch n z) := by
  induction n with
  | zero => simp [pch, continuous_const]
  | succ k ih => simp only [pch, ascPochhammer_succ_eval]; fun_prop

private lemma continuous_eval_wilsonPolyC_sq (n : ℕ) :
    Continuous (fun p : ℂ × ℂ × ℂ × ℂ × ℂ ↦
      (wilsonPolyC p.1 p.2.1 p.2.2.1 p.2.2.2.1 n).eval (p.2.2.2.2 ^ 2)) := by
  have heq : (fun p : ℂ × ℂ × ℂ × ℂ × ℂ ↦
      (wilsonPolyC p.1 p.2.1 p.2.2.1 p.2.2.2.1 n).eval (p.2.2.2.2 ^ 2)) =
      fun p ↦ ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (-1 : ℂ) ^ j *
        pch j ((n : ℂ) + p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 - 1) *
        pch (n - j) (p.1 + p.2.1 + (j : ℂ)) * pch (n - j) (p.1 + p.2.2.1 + (j : ℂ)) *
        pch (n - j) (p.1 + p.2.2.2.1 + (j : ℂ)) *
        (pch j (p.1 + I * p.2.2.2.2) * pch j (p.1 - I * p.2.2.2.2)) := by
    ext p; exact eval_wilsonPolyC_sq _ _ _ _ _ n
  rw [heq]; have hc := continuous_pch; fun_prop

/-- Polynomial Cauchy-product representation of `wilsonPolyC a b c d n` at `x ^ 2` for arbitrary
complex parameters `a, b, c, d, x`. -/
theorem eval_wilsonPolyC_sq_eq_cauchy_poly (a b c d x : ℂ) (n : ℕ) :
    (wilsonPolyC a b c d n).eval (x ^ 2) =
      ∑ j ∈ range (n + 1), (n.choose j : ℂ) *
        (ascPochhammer ℂ j).eval (a + I * x) * (ascPochhammer ℂ j).eval (c + I * x) *
        (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
        (ascPochhammer ℂ (n - j)).eval (b - I * x) *
        (ascPochhammer ℂ (n - j)).eval (d - I * x) *
        (ascPochhammer ℂ j).eval (b + d + ((n - j : ℕ) : ℂ)) := by
  have hgen : ∀ {a b c d x : ℂ}, pch n (a + b) ≠ 0 → pch n (a + c) ≠ 0 → pch n (a + d) ≠ 0 →
      pch n (1 - a - c - (n : ℂ)) ≠ 0 → pch n (1 - c - (n : ℂ) - I * x) ≠ 0 →
      pch n (b + d) ≠ 0 → pch n (a + I * x) ≠ 0 →
      (wilsonPolyC a b c d n).eval (x ^ 2) =
        ∑ j ∈ range (n + 1), (n.choose j : ℂ) * pch j (a + I * x) * pch j (c + I * x) *
          pch (n - j) (a + c + (j : ℂ)) * pch (n - j) (b - I * x) *
          pch (n - j) (d - I * x) * pch j (b + d + ((n - j : ℕ) : ℂ)) := by
    intro a b c d x hab hac had h1ac h1cx hbd haix
    rw [eval_wilsonPolyC_sq_eq_terminating4F3One a b c d x n hab hac had,
      Hypergeometric.terminating4F3One_def]
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := ![3, 1, 0, 2], invFun := ![2, 1, 3, 0],
        left_inv := fun i ↦ by fin_cases i <;> rfl,
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hpu : (![-(n : ℂ), (n : ℂ) + a + b + c + d - 1, a + I * x, a - I * x] : Fin 4 → ℂ) =
        ![a + I * x, (n : ℂ) + a + b + c + d - 1, a - I * x, -(n : ℂ)] ∘ σ := by
      funext i; fin_cases i <;> rfl
    have hpl : (![a + b, a + c, a + d] : Fin 3 → ℂ) =
        ![a + b, a + d, a + c] ∘ Equiv.swap 1 2 := by funext i; fin_cases i <;> rfl
    rw [hpu, Hypergeometric.terminatingGeneralized_comp_perm_upper,
      hpl, Hypergeometric.terminatingGeneralized_comp_perm_lower]
    let A := a + I * x; let B := (n : ℂ) + a + b + c + d - 1; let C₀ := a - I * x
    have hlow3 : a + c = 1 + A + B + C₀ - (a + b) - (a + d) - (n : ℂ) := by
      dsimp [A, B, C₀]; ring
    have hw := Hypergeometric.terminatingGeneralized_whipple_balanced n A B C₀ (a + b) (a + d)
      hab had (by convert h1ac using 2; dsimp [A, B, C₀]; ring)
      (by convert h1cx using 2; dsimp [A, B]; ring)
      (by convert hbd using 2; dsimp [A, C₀]; ring) haix
    rw [show ![a + b, a + d, a + c] = ![a + b, a + d,
        1 + A + B + C₀ - (a + b) - (a + d) - (n : ℂ)] by rw [← hlow3], hw,
      show (a + b) + (a + d) - A - B - C₀ = 1 - a - c - (n : ℂ) by dsimp [A, B, C₀]; ring,
      show (a + b) + (a + d) - A - B = 1 - c - (n : ℂ) - I * x by dsimp [A, B]; ring,
      show (a + b) + (a + d) - A - C₀ = b + d by dsimp [A, C₀]; ring,
      show a + b - A = b - I * x by dsimp [A]; ring,
      show a + d - A = d - I * x by dsimp [A]; ring,
      show 1 - A - (n : ℂ) = 1 - a - (n : ℂ) - I * x by dsimp [A]; ring,
      Hypergeometric.terminatingGeneralized_def, mul_sum, mul_sum]
    have hrefl := Finset.sum_range_reflect
      (fun m ↦ (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
        (ascPochhammer ℂ n).eval (a + d) *
        ((ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval (1 - c - (n : ℂ) - I * x) *
          (ascPochhammer ℂ n).eval (b + d) /
          ((ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + d) *
            (ascPochhammer ℂ n).eval (1 - a - c - (n : ℂ))) *
          Hypergeometric.generalizedCoeff ![-(n : ℂ), b - I * x, d - I * x, 1 - a - c - (n : ℂ)]
            ![1 - c - (n : ℂ) - I * x, b + d, 1 - a - (n : ℂ) - I * x] 1 m)) (n + 1)
    rw [← hrefl]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj); let k := n - j
    have hkn : k ≤ n := Nat.sub_le n j
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg : pch k (-(n : ℂ)) = (-1 : ℂ) ^ k * (n.choose k : ℂ) * (k ! : ℂ) :=
      (div_eq_iff hkf).mp (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial n k)
    have hrefl_mul : ∀ u : ℂ, pch n u ≠ 0 → pch k (1 - u - (n : ℂ)) ≠ 0 ∧
        pch n u = (-1 : ℂ) ^ k * pch k (1 - u - (n : ℂ)) * pch j u := by
      intro u hu
      have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat k (u + (j : ℂ))
      rw [show 1 - (u + (j : ℂ)) - (k : ℂ) = 1 - u - (n : ℂ) by
        dsimp [k]; rw [Nat.cast_sub hjn]; ring] at h1
      have hsp := Hypergeometric.ascPochhammer_eval_add j k u
      rw [show j + k = n by omega] at hsp
      have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have heq : pch n u = (-1 : ℂ) ^ k * pch k (1 - u - (n : ℂ)) * pch j u := by
        simp only [pch]; rw [h1, hsp]
        linear_combination (ascPochhammer ℂ j).eval u * (ascPochhammer ℂ k).eval (u + (j : ℂ)) *
          (-hm1)
      exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul (heq ▸ hu)), heq⟩
    have hcix_ne : pch n (c + I * x) ≠ 0 := by
      have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat n (c + I * x)
      rw [show 1 - (c + I * x) - (n : ℂ) = 1 - c - (n : ℂ) - I * x by ring] at h1
      have h1cx' : (ascPochhammer ℂ n).eval (1 - c - (n : ℂ) - I * x) ≠ 0 := h1cx
      exact right_ne_zero_of_mul (h1 ▸ h1cx')
    obtain ⟨h1ax_k, h1ax_eq⟩ := hrefl_mul (a + I * x) haix
    obtain ⟨h1cx_k, h1cx_eq⟩ := hrefl_mul (c + I * x) hcix_ne
    have h1ac_n : pch n (1 - a - c - (n : ℂ)) = (-1 : ℂ) ^ n * pch n (a + c) := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat n (a + c)
    have h1ac_k : pch k (1 - a - c - (n : ℂ)) = (-1 : ℂ) ^ k * pch k (a + c + (j : ℂ)) := by
      have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat k (a + c + (j : ℂ))
      rwa [show 1 - (a + c + (j : ℂ)) - (k : ℂ) = 1 - a - c - (n : ℂ) by
        dsimp [k]; rw [Nat.cast_sub hjn]; ring] at h1
    have hbdk_ne : pch k (b + d) ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hbd
    have hbd_sp : pch n (b + d) = pch k (b + d) * pch j (b + d + (k : ℂ)) := by
      have := Hypergeometric.ascPochhammer_eval_add k j (b + d)
      rwa [show k + j = n by omega] at this
    have hch_sym : (n.choose k : ℂ) = (n.choose j : ℂ) := by
      dsimp [k]; exact_mod_cast Nat.choose_symm hjn
    have hm1_n : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hm1_3 : ((-1 : ℂ) ^ k) ^ 3 * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_succ, ← pow_mul, mul_comm, pow_mul]; norm_num
    change _ * (_ * Hypergeometric.generalizedCoeff _ _ 1 (n + 1 - 1 - j)) = _
    rw [show n + 1 - 1 - j = k from rfl,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    dsimp only [A]
    rw [show 1 - c - (n : ℂ) - I * x = 1 - (c + I * x) - (n : ℂ) by ring,
      show 1 - a - (n : ℂ) - I * x = 1 - (a + I * x) - (n : ℂ) by ring,
      Hypergeometric.ascPochhammer_eval_one_sub_sub_nat n (c + I * x)]
    change pch n (a + b) * pch n (a + c) * pch n (a + d) *
      (pch n (a + I * x) * ((-1 : ℂ) ^ n * pch n (c + I * x)) * pch n (b + d) /
        (pch n (a + b) * pch n (a + d) * pch n (1 - a - c - (n : ℂ))) *
      (pch k (-(n : ℂ)) * pch k (b - I * x) * pch k (d - I * x) * pch k (1 - a - c - (n : ℂ)) /
        ((k ! : ℂ) *
          (pch k (1 - (c + I * x) - (n : ℂ)) * pch k (b + d) *
            pch k (1 - (a + I * x) - (n : ℂ)))))) = _
    rw [hneg, h1ac_n, h1ax_eq, h1cx_eq, h1ac_k, hbd_sp, hch_sym]
    field_simp [hab, hac, had, hm1_n, hkf, h1ax_k, h1cx_k, hbdk_ne]
    linear_combination (pch j (a + I * x) * pch j (c + I * x) * pch j (b + d + (k : ℂ)) *
      (n.choose j : ℂ) * pch k (b - I * x) * pch k (d - I * x) *
      pch k (a + c + (j : ℂ))) * hm1_3
  let a' : ℝ → ℂ := fun ε ↦ a + I * (ε : ℂ); let b' : ℝ → ℂ := fun ε ↦ b + 2 * I * (ε : ℂ)
  let c' : ℝ → ℂ := fun ε ↦ c + 3 * I * (ε : ℂ); let d' : ℝ → ℂ := fun ε ↦ d + 4 * I * (ε : ℂ)
  let x' : ℝ → ℂ := fun ε ↦ x + 8 * (ε : ℂ)
  have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (wilsonPolyC (a' ε) (b' ε) (c' ε) (d' ε) n).eval (x' ε ^ 2) =
      ∑ j ∈ range (n + 1), (n.choose j : ℂ) * pch j (a' ε + I * x' ε) * pch j (c' ε + I * x' ε) *
        pch (n - j) (a' ε + c' ε + (j : ℂ)) * pch (n - j) (b' ε - I * x' ε) *
        pch (n - j) (d' ε - I * x' ε) * pch j (b' ε + d' ε + ((n - j : ℕ) : ℂ)) := by
    filter_upwards [
      eventually_pch_add_mul_I_ne_zero (a + b) (c := 3) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (a + c) (c := 4) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (a + d) (c := 5) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (1 - a - c - (n : ℂ)) (c := -4) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (1 - c - (n : ℂ) - I * x) (c := -11) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (b + d) (c := 6) (by norm_num) n,
      eventually_pch_add_mul_I_ne_zero (a + I * x) (c := 9) (by norm_num) n]
      with ε h1 h2 h3 h4 h5 h6 h7
    exact hgen
      (by rwa [show a' ε + b' ε = a + b + (3 : ℝ) * I * ε by dsimp [a', b']; ring])
      (by rwa [show a' ε + c' ε = a + c + (4 : ℝ) * I * ε by dsimp [a', c']; ring])
      (by rwa [show a' ε + d' ε = a + d + (5 : ℝ) * I * ε by dsimp [a', d']; ring])
      (by rwa [show 1 - a' ε - c' ε - (n : ℂ) = 1 - a - c - (n : ℂ) + (-4 : ℝ) * I * ε by
        dsimp [a', c']; push_cast; ring])
      (by rwa [show 1 - c' ε - (n : ℂ) - I * x' ε =
        1 - c - (n : ℂ) - I * x + (-11 : ℝ) * I * ε by dsimp [c', x']; push_cast; ring])
      (by rwa [show b' ε + d' ε = b + d + (6 : ℝ) * I * ε by dsimp [b', d']; ring])
      (by rwa [show a' ε + I * x' ε = a + I * x + (9 : ℝ) * I * ε by
        dsimp [a', x']; ring])
  have hcL := (continuous_eval_wilsonPolyC_sq n).comp
    (f := fun ε : ℝ ↦ (a' ε, b' ε, c' ε, d' ε, x' ε))
    (by dsimp only [a', b', c', d', x']; fun_prop)
  have hcR : Continuous (fun ε : ℝ ↦ ∑ j ∈ range (n + 1), (n.choose j : ℂ) *
      pch j (a' ε + I * x' ε) * pch j (c' ε + I * x' ε) * pch (n - j) (a' ε + c' ε + (j : ℂ)) *
      pch (n - j) (b' ε - I * x' ε) * pch (n - j) (d' ε - I * x' ε) *
      pch j (b' ε + d' ε + ((n - j : ℕ) : ℂ))) := by
    have hc := continuous_pch; dsimp only [a', b', c', d', x']; fun_prop
  simpa [a', b', c', d', x'] using tendsto_nhds_unique
    (((hcL.tendsto 0).mono_left nhdsWithin_le_nhds).congr' h_ev)
    ((hcR.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Normalized Cauchy-product formula for `wilsonPolyC a b c d n / ((a + c)_n (b + d)_n n!)`
matching the `n`-th coefficient of `${}_2F_1(a + i x, c + i x; a + c; \rho)
{}_2F_1(b - i x, d - i x; b + d; \rho)` when `(a + c)_n ≠ 0` and `(b + d)_n ≠ 0`. -/
theorem eval_wilsonPolyC_sq_eq_cauchy (a b c d x : ℂ) (n : ℕ)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (hbd : (ascPochhammer ℂ n).eval (b + d) ≠ 0) :
    (wilsonPolyC a b c d n).eval (x ^ 2) =
      (ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ) *
        ∑ j ∈ range (n + 1),
          ((ascPochhammer ℂ j).eval (a + I * x) * (ascPochhammer ℂ j).eval (c + I * x) /
            ((ascPochhammer ℂ j).eval (a + c) * (j ! : ℂ))) *
          ((ascPochhammer ℂ (n - j)).eval (b - I * x) *
            (ascPochhammer ℂ (n - j)).eval (d - I * x) /
            ((ascPochhammer ℂ (n - j)).eval (b + d) * (((n - j)! : ℂ)))) := by
  rw [eval_wilsonPolyC_sq_eq_cauchy_poly a b c d x n, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsp_ac : pch n (a + c) = pch j (a + c) * pch (n - j) (a + c + (j : ℂ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjn, pch, Hypergeometric.ascPochhammer_eval_add]
  have hsp_bd : pch n (b + d) = pch (n - j) (b + d) * pch j (b + d + ((n - j : ℕ) : ℂ)) := by
    have := Hypergeometric.ascPochhammer_eval_add (n - j) j (b + d)
    rwa [Nat.sub_add_cancel hjn] at this
  have hjf : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hnjf : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hch : (n.choose j : ℂ) * (j ! : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  simp only [pch] at hsp_ac hsp_bd
  have hac_j : (ascPochhammer ℂ j).eval (a + c) ≠ 0 := left_ne_zero_of_mul (hsp_ac ▸ hac)
  have hbd_nj : (ascPochhammer ℂ (n - j)).eval (b + d) ≠ 0 := left_ne_zero_of_mul (hsp_bd ▸ hbd)
  rw [hsp_ac, hsp_bd, ← hch]
  field_simp [hac_j, hbd_nj, hjf, hnjf]

/-- Swapping `b` and `c` leaves `wilsonPolyC a b c d n` invariant. -/
theorem wilsonPolyC_swap_bc (a b c d : ℂ) (n : ℕ) :
    wilsonPolyC a c b d n = wilsonPolyC a b c d n := by
  rw [wilsonPolyC_def, wilsonPolyC_def]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 2; rw [show (n : ℂ) + a + c + b + d - 1 = (n : ℂ) + a + b + c + d - 1 by ring]; ring

/-- Swapping `c` and `d` leaves `wilsonPolyC a b c d n` invariant. -/
theorem wilsonPolyC_swap_cd (a b c d : ℂ) (n : ℕ) :
    wilsonPolyC a b d c n = wilsonPolyC a b c d n := by
  rw [wilsonPolyC_def, wilsonPolyC_def]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 2; rw [show (n : ℂ) + a + b + d + c - 1 = (n : ℂ) + a + b + c + d - 1 by ring]; ring

/-- Swapping `a` and `b` leaves `wilsonPolyC a b c d n` invariant. -/
theorem wilsonPolyC_swap_ab (a b c d : ℂ) (n : ℕ) :
    wilsonPolyC b a c d n = wilsonPolyC a b c d n := by
  have hswap_ac : ∀ p q r s : ℂ, wilsonPolyC r q p s n = wilsonPolyC p q r s n := fun p q r s ↦ by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : (Set.range (fun k : ℕ ↦ (k : ℂ) ^ 2)).Infinite := by
      refine Set.infinite_range_of_injective fun k₁ k₂ hk ↦ ?_
      have hre : (k₁ : ℝ) ^ 2 = (k₂ : ℝ) ^ 2 := by simpa [sq] using congrArg Complex.re hk
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by exact_mod_cast hre)
    refine hinf.mono ?_
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, eval_wilsonPolyC_sq_eq_cauchy_poly, eval_wilsonPolyC_sq_eq_cauchy_poly]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show r + p + (j : ℂ) = p + r + (j : ℂ) by ring]; ring
  rw [← wilsonPolyC_swap_bc b a c d n, hswap_ac a c b d, wilsonPolyC_swap_bc a c b d n]

private lemma eq_of_symm_quad {α : Type*} (Φ : ℂ → ℂ → ℂ → ℂ → α)
    (h12 : ∀ a b c d, Φ b a c d = Φ a b c d) (h23 : ∀ a b c d, Φ a c b d = Φ a b c d)
    (h34 : ∀ a b c d, Φ a b d c = Φ a b c d)
    {a b c d p q r s : ℂ} (hm : ({a, b, c, d} : Multiset ℂ) = {p, q, r, s}) :
    Φ a b c d = Φ p q r s := by
  have h2 : ∀ {c d r s : ℂ}, ({c, d} : Multiset ℂ) = {r, s} → ∀ x y, Φ x y c d = Φ x y r s := by
    intro c d r s hm2 x y
    have hc : c ∈ ({r, s} : Multiset ℂ) := hm2 ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc hm2
    rcases hc with rfl | rfl
    · rw [Multiset.singleton_inj.mp ((Multiset.cons_inj_right c).mp hm2)]
    · rw [Multiset.singleton_inj.mp
        ((Multiset.cons_inj_right c).mp (hm2.trans (Multiset.cons_swap r c 0))), h34]
  have h3 : ∀ {b c d q r s : ℂ},
      ({b, c, d} : Multiset ℂ) = {q, r, s} → ∀ x, Φ x b c d = Φ x q r s := by
    intro b c d q r s hm3 x
    have hb : b ∈ ({q, r, s} : Multiset ℂ) := hm3 ▸ by simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact h2 ((Multiset.cons_inj_right b).mp (by simpa [Multiset.insert_eq_cons] using hm3)) x b
    · have hm' : b ::ₘ {c, d} = b ::ₘ {q, s} := by
        simpa [Multiset.insert_eq_cons] using hm3.trans (Multiset.cons_swap q b {s})
      rw [h2 ((Multiset.cons_inj_right b).mp hm') x b, h23]
    · have hm' : b ::ₘ {c, d} = b ::ₘ {q, r} := by
        calc b ::ₘ {c, d} = q ::ₘ r ::ₘ {b} := by simpa [Multiset.insert_eq_cons] using hm3
          _ = q ::ₘ b ::ₘ {r} := by congr 1; exact Multiset.pair_comm r b
          _ = b ::ₘ {q, r} := by simpa [Multiset.insert_eq_cons] using Multiset.cons_swap q b {r}
      rw [h2 ((Multiset.cons_inj_right b).mp hm') x b, h23, h34]
  have ha : a ∈ ({p, q, r, s} : Multiset ℂ) := hm ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact h3 ((Multiset.cons_inj_right a).mp (by simpa [Multiset.insert_eq_cons] using hm)) a
  · have hm' : a ::ₘ {b, c, d} = a ::ₘ {p, r, s} := by
      simpa [Multiset.insert_eq_cons] using hm.trans (Multiset.cons_swap p a {r, s})
    rw [h3 ((Multiset.cons_inj_right a).mp hm') a, h12]
  · have hm' : a ::ₘ {b, c, d} = a ::ₘ {p, q, s} := by
      calc a ::ₘ {b, c, d} = p ::ₘ q ::ₘ a ::ₘ {s} := by
            simpa [Multiset.insert_eq_cons] using hm
        _ = p ::ₘ a ::ₘ q ::ₘ {s} := by rw [Multiset.cons_swap q a {s}]
        _ = a ::ₘ {p, q, s} := by
            simpa [Multiset.insert_eq_cons] using Multiset.cons_swap p a {q, s}
    rw [h3 ((Multiset.cons_inj_right a).mp hm') a, h12, h23]
  · have hm' : a ::ₘ {b, c, d} = a ::ₘ {p, q, r} := by
      calc a ::ₘ {b, c, d} = p ::ₘ q ::ₘ r ::ₘ {a} := by
            simpa [Multiset.insert_eq_cons] using hm
        _ = p ::ₘ q ::ₘ a ::ₘ {r} := by congr 2; exact Multiset.pair_comm r a
        _ = p ::ₘ a ::ₘ q ::ₘ {r} := by rw [Multiset.cons_swap q a {r}]
        _ = a ::ₘ {p, q, r} := by
            simpa [Multiset.insert_eq_cons] using Multiset.cons_swap p a {q, r}
    rw [h3 ((Multiset.cons_inj_right a).mp hm') a, h12, h23, h34]

/-- `wilsonPolyC a b c d n` depends only on the unordered 4-element multiset `{a, b, c, d}`. -/
theorem wilsonPolyC_of_multiset_eq {a b c d a' b' c' d' : ℂ}
    (h : ({a, b, c, d} : Multiset ℂ) = {a', b', c', d'}) (n : ℕ) :
    wilsonPolyC a b c d n = wilsonPolyC a' b' c' d' n :=
  eq_of_symm_quad (fun p q r s ↦ wilsonPolyC p q r s n)
    (fun _ _ _ _ ↦ wilsonPolyC_swap_ab _ _ _ _ n)
    (fun _ _ _ _ ↦ wilsonPolyC_swap_bc _ _ _ _ n)
    (fun _ _ _ _ ↦ wilsonPolyC_swap_cd _ _ _ _ n) h

private lemma map_conj_pch (z : ℂ) (k : ℕ) :
    starRingEnd ℂ ((ascPochhammer ℂ k).eval z) = (ascPochhammer ℂ k).eval (starRingEnd ℂ z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, map_mul, ih, map_add, map_natCast, ascPochhammer_succ_eval]

/-- When `{a, b, c, d}` is invariant under complex conjugation, `wilsonPolyC a b c d n` takes real
values at every real argument `y : ℝ`. -/
theorem conj_eval_wilsonPolyC_ofReal {a b c d : ℂ}
    (h : IsConjPairMultiset {a, b, c, d}) (y : ℝ) (n : ℕ) :
    starRingEnd ℂ ((wilsonPolyC a b c d n).eval (y : ℂ)) =
      (wilsonPolyC a b c d n).eval (y : ℂ) := by
  have hmap : (wilsonPolyC a b c d n).map (starRingEnd ℂ) =
      wilsonPolyC (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (starRingEnd ℂ d) n := by
    rw [wilsonPolyC_def, wilsonPolyC_def, Polynomial.map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, wilsonBasisPolyC_def, wilsonBasisPolyC_def,
      Polynomial.map_prod]
    congr 1
    · congr 1
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_sub, map_natCast, map_conj_pch]
    · exact prod_congr rfl fun m _ ↦ by simp
  have hpoly : (wilsonPolyC a b c d n).map (starRingEnd ℂ) = wilsonPolyC a b c d n := by
    rw [hmap]
    have hms := ((isConjPairMultiset_iff _).mp h).2.symm
    exact (wilsonPolyC_of_multiset_eq (by simpa [Multiset.insert_eq_cons] using hms) n).symm
  have hev := Polynomial.eval₂_at_apply (starRingEnd ℂ) (y : ℂ) (p := wilsonPolyC a b c d n)
  rw [← Polynomial.eval_map, hpoly, conj_ofReal] at hev; exact hev.symm

/-! ### 2. Connection Relations and Factorial-Polynomial Bounds -/

private lemma fields_wimp_inversion {s : ℂ} {r j : ℕ} (hrj : r ≤ j) (hs : pch (2 * j) s ≠ 0) :
    (∑ k ∈ Icc r j, (j.choose k : ℂ) * (-1 : ℂ) ^ (k + r) * (k.choose r : ℂ) *
      pch r ((k : ℂ) + s - 1) / (pch k ((k : ℂ) + s - 1) * pch (j - k) (2 * (k : ℂ) + s))) =
      if r = j then 1 else 0 := by
  have hs_shift : ∀ m : ℕ, m < 2 * j → s + (m : ℂ) ≠ 0 := fun m hm h0 ↦ by
    have hsp := Hypergeometric.ascPochhammer_eval_add m (2 * j - m) s
    rw [Nat.add_sub_of_le hm.le, show 2 * j - m = (2 * j - m - 1) + 1 by omega,
      Hypergeometric.ascPochhammer_eval_succ_left, h0, zero_mul, mul_zero] at hsp
    exact hs hsp
  by_cases heq : r = j
  · subst heq; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Icc_self, sum_singleton]
    have hne : pch r ((r : ℂ) + s - 1) ≠ 0 := by
      rcases r.eq_zero_or_pos with rfl | hrpos
      · simp [pch]
      · refine Hypergeometric.ascPochhammer_eval_ne_zero fun m hm ↦ ?_
        have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by rw [Nat.cast_sub hrpos]; simp
        convert hs_shift (r - 1 + m) (by omega) using 1
        rw [Nat.cast_add, hr1]; ring
    have hm1 : (-1 : ℂ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp only [Nat.choose_self, Nat.cast_one, hm1, mul_one, one_mul, Nat.sub_self, pch,
      ascPochhammer_zero, eval_one]
    exact div_self hne
  · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j - r ≠ 0 by omega)
    let s' : ℂ := 2 * (r : ℂ) + s - 1
    have hbij : (∑ k ∈ Icc r j, (j.choose k : ℂ) * (-1 : ℂ) ^ (k + r) * (k.choose r : ℂ) *
          pch r ((k : ℂ) + s - 1) /
          (pch k ((k : ℂ) + s - 1) * pch (j - k) (2 * (k : ℂ) + s))) =
        (j.choose r : ℂ) * ∑ t ∈ range (m + 2), (-1 : ℂ) ^ t * (((m + 1).choose t : ℂ)) /
          (pch t ((t : ℂ) + s') * pch (m + 1 - t) (2 * (t : ℂ) + s' + 1)) := by
      have hIcc : Icc r j = (range (m + 2)).image (r + ·) := by
        ext k; simp only [mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - r, by omega, by omega⟩, fun ⟨t, ht1, ht2⟩ ↦ by omega⟩
      rw [hIcc, sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h), mul_sum]
      refine sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hcomb : (j.choose (r + t) : ℂ) * ((r + t).choose r : ℂ) =
          (j.choose r : ℂ) * ((m + 1).choose t : ℂ) := by
        have h := Nat.choose_mul (n := j) (k := r + t) (s := r) (Nat.le_add_right r t)
        rw [Nat.add_sub_cancel_left, hm] at h; exact_mod_cast h
      have hp_sp : pch (r + t) (((r + t : ℕ) : ℂ) + s - 1) =
          pch r (((r + t : ℕ) : ℂ) + s - 1) * pch t ((t : ℂ) + s') := by
        rw [pch, Hypergeometric.ascPochhammer_eval_add]; congr 2; dsimp [s']; push_cast; ring
      have hpr_ne : pch r (((r + t : ℕ) : ℂ) + s - 1) ≠ 0 := by
        rcases r.eq_zero_or_pos with rfl | hrpos
        · simp [pch]
        · refine Hypergeometric.ascPochhammer_eval_ne_zero fun q hq ↦ ?_
          have h1 : 1 ≤ r + t := by omega
          convert hs_shift (r + t - 1 + q) (by omega) using 1
          conv_rhs => rw [Nat.cast_add, Nat.cast_sub h1]
          push_cast; ring
      have hsign : (-1 : ℂ) ^ (r + t + r) = (-1 : ℂ) ^ t := by
        rw [show r + t + r = 2 * r + t by omega, pow_add, pow_mul]; norm_num
      rw [hsign, hp_sp, show j - (r + t) = m + 1 - t by omega,
        show 2 * ((r + t : ℕ) : ℂ) + s = 2 * (t : ℂ) + s' + 1 by dsimp [s']; push_cast; ring]
      calc _ = (((j.choose (r + t) : ℂ) * ((r + t).choose r : ℂ)) * (-1 : ℂ) ^ t) *
              pch r (((r + t : ℕ) : ℂ) + s - 1) /
              ((pch t ((t : ℂ) + s') * pch (m + 1 - t) (2 * (t : ℂ) + s' + 1)) *
                pch r (((r + t : ℕ) : ℂ) + s - 1)) := by ring
        _ = _ := by rw [mul_div_mul_right _ _ hpr_ne, hcomb]; ring
    rw [hbij]
    suffices hzero : (∑ t ∈ range (m + 2), (-1 : ℂ) ^ t * (((m + 1).choose t : ℂ)) /
        (pch t ((t : ℂ) + s') * pch (m + 1 - t) (2 * (t : ℂ) + s' + 1))) = 0 by
      rw [hzero, mul_zero]
    let g : ℕ → ℂ := fun t ↦ (-1 : ℂ) ^ t * (m.choose t : ℂ) / pch (m + 1) ((t : ℂ) + s' + 1)
    have hstep : ∀ t : ℕ, t ≤ m → (-1 : ℂ) ^ (t + 1) * (((m + 1).choose (t + 1) : ℂ)) /
        (pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') *
          pch (m + 1 - (t + 1)) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1)) = g (t + 1) - g t := by
      intro t htm
      have hden_eq : pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') * (2 * ((t + 1 : ℕ) : ℂ) + s') *
          pch (m - t) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1) =
          pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') := by
        have h1 := Hypergeometric.ascPochhammer_eval_add (t + 1) 1 (((t + 1 : ℕ) : ℂ) + s')
        have h2 := Hypergeometric.ascPochhammer_eval_add (t + 2) (m - t) (((t + 1 : ℕ) : ℂ) + s')
        rw [show t + 2 + (m - t) = m + 2 by omega] at h2
        have h1_eq : (ascPochhammer ℂ 1).eval (((t + 1 : ℕ) : ℂ) + s' + ((t + 1 : ℕ) : ℂ)) =
            2 * ((t + 1 : ℕ) : ℂ) + s' := by simp only [ascPochhammer_one, eval_X]; push_cast; ring
        have hmt_eq : ((t + 1 : ℕ) : ℂ) + s' + ((t + 2 : ℕ) : ℂ) =
            2 * ((t + 1 : ℕ) : ℂ) + s' + 1 := by push_cast; ring
        rw [pch, pch, pch, h2, ← show t + 1 + 1 = t + 2 from rfl, h1, h1_eq, hmt_eq]
      have h2t_ne : 2 * ((t + 1 : ℕ) : ℂ) + s' ≠ 0 := by
        convert hs_shift (2 * r + 2 * t + 1) (by omega) using 1; dsimp [s']; push_cast; ring
      have hbig_ne : pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') ≠ 0 :=
        Hypergeometric.ascPochhammer_eval_ne_zero fun q hq ↦ by
          convert hs_shift (2 * r + t + q) (by omega) using 1; dsimp [s']; push_cast; ring
      have hleft_sp :=
        Hypergeometric.ascPochhammer_eval_succ_left (m + 1) (((t + 1 : ℕ) : ℂ) + s')
      have hright_sp : pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') =
          pch (m + 1) ((t : ℂ) + s' + 1) * (((t + 1 : ℕ) : ℂ) + s' + (m + 1 : ℂ)) := by
        rw [pch, show ((t + 1 : ℕ) : ℂ) + s' = (t : ℂ) + s' + 1 by push_cast; ring,
          ascPochhammer_succ_eval]; push_cast; ring
      have hprod_ne : pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') *
          pch (m - t) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1) ≠ 0 := fun h0 ↦
        hbig_ne (by rw [← hden_eq]; linear_combination (2 * ((t + 1 : ℕ) : ℂ) + s') * h0)
      have hchoose_id : (((m + 1).choose (t + 1) : ℂ)) * (2 * ((t + 1 : ℕ) : ℂ) + s') =
          ((m.choose (t + 1) : ℂ)) * (((t + 1 : ℕ) : ℂ) + s') +
            ((m.choose t : ℂ)) * (((t + 1 : ℕ) : ℂ) + s' + (m + 1 : ℂ)) := by
        have hc1 : ((m + 1).choose (t + 1) : ℂ) = (m.choose t : ℂ) + (m.choose (t + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ m t
        have hc2 : ((m + 1 : ℕ) : ℂ) * (m.choose t : ℂ) =
            ((m + 1).choose (t + 1) : ℂ) * ((t + 1 : ℕ) : ℂ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq m t
        push_cast at hc2 ⊢
        linear_combination ((((t : ℂ) + 1 + s') * hc1) - hc2)
      rw [Nat.succ_sub_succ_eq_sub]; dsimp only [g]
      have hrew1 : (-1 : ℂ) ^ (t + 1) * (((m + 1).choose (t + 1) : ℂ)) /
          (pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') * pch (m - t) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1)) =
          (-1 : ℂ) ^ (t + 1) * ((((m + 1).choose (t + 1) : ℂ)) * (2 * ((t + 1 : ℕ) : ℂ) + s')) /
            pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') := by
        rw [← hden_eq,
          show pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') * (2 * ((t + 1 : ℕ) : ℂ) + s') *
              pch (m - t) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1) =
            (pch (t + 1) (((t + 1 : ℕ) : ℂ) + s') *
              pch (m - t) (2 * ((t + 1 : ℕ) : ℂ) + s' + 1)) *
              (2 * ((t + 1 : ℕ) : ℂ) + s') by ring,
          ← mul_assoc, mul_div_mul_right _ _ h2t_ne]
      rw [hrew1, hchoose_id, mul_add, add_div]
      have h1 : (-1 : ℂ) ^ (t + 1) * ((m.choose (t + 1) : ℂ) * (((t + 1 : ℕ) : ℂ) + s')) /
          pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') =
          (-1 : ℂ) ^ (t + 1) * (m.choose (t + 1) : ℂ) /
            pch (m + 1) (((t + 1 : ℕ) : ℂ) + s' + 1) := by
        have hbig' : (ascPochhammer ℂ (m + 2)).eval (((t + 1 : ℕ) : ℂ) + s') ≠ 0 := hbig_ne
        have hl1 : ((t + 1 : ℕ) : ℂ) + s' ≠ 0 := left_ne_zero_of_mul (hleft_sp ▸ hbig')
        have hl2 : (ascPochhammer ℂ (m + 1)).eval (((t + 1 : ℕ) : ℂ) + s' + 1) ≠ 0 :=
          right_ne_zero_of_mul (hleft_sp ▸ hbig')
        rw [pch, pch, hleft_sp]; field_simp [hl1, hl2]
      have h2 : (-1 : ℂ) ^ (t + 1) * ((m.choose t : ℂ) * (((t + 1 : ℕ) : ℂ) + s' + (m + 1 : ℂ))) /
          pch (m + 2) (((t + 1 : ℕ) : ℂ) + s') =
          -((-1 : ℂ) ^ t * (m.choose t : ℂ) / pch (m + 1) ((t : ℂ) + s' + 1)) := by
        rw [hright_sp, pow_succ]
        have hfac_ne := right_ne_zero_of_mul (hright_sp ▸ hbig_ne)
        field_simp [hfac_ne]
      rw [h1, h2, sub_eq_add_neg]
    rw [sum_range_succ', sum_congr rfl fun t ht ↦ hstep t (Nat.lt_succ_iff.mp (mem_range.mp ht)),
      sum_range_sub g (m + 1)]
    have h0 : (-1 : ℂ) ^ 0 * (((m + 1).choose 0 : ℂ)) /
        (pch 0 (((0 : ℕ) : ℂ) + s') * pch (m + 1 - 0) (2 * ((0 : ℕ) : ℂ) + s' + 1)) = g 0 := by
      simp [g, pch]
    have hgm1 : g (m + 1) = 0 := by simp [g]
    rw [h0, hgm1]; ring

private lemma sum_triangular_rearrange (n : ℕ) (cF wC : ℕ → ℕ → ℂ) (bF : ℕ → ℂ) :
    (∑ k ∈ range (n + 1), (∑ m ∈ range (n - k + 1), cF k m) *
        (∑ r ∈ range (k + 1), wC k r * bF r)) =
      ∑ r ∈ range (n + 1), (∑ j ∈ Icc r n, ∑ k ∈ Icc r j, cF k (j - k) * wC k r) * bF r := by
  have hL : ∀ k ∈ range (n + 1),
      (∑ m ∈ range (n - k + 1), cF k m) * (∑ r ∈ range (k + 1), wC k r * bF r) =
        ∑ r ∈ range (n + 1), ∑ j ∈ range (n + 1),
          if r ≤ k ∧ k ≤ j then cF k (j - k) * wC k r * bF r else 0 := by
    intro k hk; have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (∑ m ∈ range (n - k + 1), cF k m) =
        ∑ j ∈ range (n + 1), if k ≤ j then cF k (j - k) else 0 := by
      rw [← sum_filter]
      refine sum_bij (fun m _ ↦ k + m)
        (fun m hm ↦ mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hm; omega), Nat.le_add_right k m⟩)
        (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
        (fun j hj ↦ by
          rcases mem_filter.mp hj with ⟨hj1, hj2⟩
          exact ⟨j - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj1; omega),
            Nat.add_sub_cancel' hj2⟩)
        (fun m _ ↦ by simp)
    have h2 : (∑ r ∈ range (k + 1), wC k r * bF r) =
        ∑ r ∈ range (n + 1), if r ≤ k then wC k r * bF r else 0 := by
      rw [← sum_filter]; congr 1; ext r; simp only [Finset.mem_range, mem_filter]; omega
    rw [h1, h2, sum_mul]
    calc _ = ∑ j ∈ range (n + 1), ∑ r ∈ range (n + 1),
            if r ≤ k ∧ k ≤ j then cF k (j - k) * wC k r * bF r else 0 :=
          sum_congr rfl fun j _ ↦ by
            rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
            by_cases hkj : k ≤ j <;> by_cases hrk : r ≤ k <;> simp [hkj, hrk, mul_assoc]
      _ = _ := sum_comm
  rw [sum_congr rfl hL, sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [sum_comm, sum_mul, show Icc r n = filter (fun j ↦ r ≤ j) (range (n + 1)) by
      ext j; simp only [mem_Icc, mem_filter, Finset.mem_range]; omega, sum_filter]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hrj : r ≤ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrj).elim), sum_mul,
      show Icc r j = filter (fun k ↦ r ≤ k ∧ k ≤ j) (range (n + 1)) by
        ext k; simp only [mem_Icc, mem_filter, Finset.mem_range]; omega, sum_filter]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hrj h).elim)]
    exact sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hrj (h1.trans h2)).elim

/-- Three-parameter connection relation for complex Wilson polynomials: when `(a + b)_n`,
`(a + c)_n`, `(a + d)_n`, and `(a + f + g + h)_{2n}` are nonzero, `W_n(z^2; a, b, c, d)` expands
in the basis `W_k(z^2; a, f, g, h)` (`0 ≤ k ≤ n`) with terminating `${}_5F_4(1)` connection
coefficients. -/
theorem wilsonPolyC_connect_three (a b c d f g h z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (had : (ascPochhammer ℂ n).eval (a + d) ≠ 0)
    (hs : (ascPochhammer ℂ (2 * n)).eval (a + f + g + h) ≠ 0) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) *
          ((ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
            (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
            (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + d) /
            (ascPochhammer ℂ k).eval ((k : ℂ) + a + f + g + h - 1)) *
          Hypergeometric.generalized
            ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + a + b + c + d - 1,
              (k : ℂ) + a + f, (k : ℂ) + a + g, (k : ℂ) + a + h]
            ![2 * (k : ℂ) + a + f + g + h, (k : ℂ) + a + b, (k : ℂ) + a + c,
              (k : ℂ) + a + d] 1 *
          (wilsonPolyC a f g h k).eval (z ^ 2) := by
  let s_fgh := a + f + g + h; let s_abcd := a + b + c + d
  let bF : ℕ → ℂ := fun r ↦ pch r (a + I * z) * pch r (a - I * z)
  let cF : ℕ → ℕ → ℂ := fun k m ↦ (n.choose k : ℂ) *
    (pch k ((n : ℂ) + s_abcd - 1) * pch (n - k) ((k : ℂ) + a + b) *
      pch (n - k) ((k : ℂ) + a + c) * pch (n - k) ((k : ℂ) + a + d) /
      pch k ((k : ℂ) + s_fgh - 1)) *
    Hypergeometric.generalizedCoeff ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + s_abcd - 1,
      (k : ℂ) + a + f, (k : ℂ) + a + g, (k : ℂ) + a + h]
      ![2 * (k : ℂ) + s_fgh, (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + d] 1 m
  let wC : ℕ → ℕ → ℂ := fun k r ↦ (k.choose r : ℂ) * (-1 : ℂ) ^ r * pch r ((k : ℂ) + s_fgh - 1) *
    pch (k - r) (a + f + (r : ℂ)) * pch (k - r) (a + g + (r : ℂ)) * pch (k - r) (a + h + (r : ℂ))
  have hrhs_eq : (∑ k ∈ range (n + 1), (n.choose k : ℂ) *
        (pch k ((n : ℂ) + a + b + c + d - 1) * pch (n - k) ((k : ℂ) + a + b) *
          pch (n - k) ((k : ℂ) + a + c) * pch (n - k) ((k : ℂ) + a + d) /
          pch k ((k : ℂ) + a + f + g + h - 1)) *
        Hypergeometric.generalized ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + a + b + c + d - 1,
          (k : ℂ) + a + f, (k : ℂ) + a + g, (k : ℂ) + a + h]
          ![2 * (k : ℂ) + a + f + g + h, (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + d] 1 *
        (wilsonPolyC a f g h k).eval (z ^ 2)) =
      ∑ r ∈ range (n + 1), (∑ j ∈ Icc r n, ∑ k ∈ Icc r j, cF k (j - k) * wC k r) * bF r := by
    rw [← sum_triangular_rearrange]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hterm := (Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k)
      (i₀ := (0 : Fin 5)) (a := ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + a + b + c + d - 1,
        (k : ℂ) + a + f, (k : ℂ) + a + g, (k : ℂ) + a + h])
      ![2 * (k : ℂ) + a + f + g + h, (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + d] 1
      (by simp [Nat.cast_sub hkn, sub_eq_neg_add])).symm
    rw [hterm, Hypergeometric.terminatingGeneralized_def, mul_sum, eval_wilsonPolyC_sq]
    congr 1
    · refine sum_congr rfl fun m _ ↦ ?_
      dsimp only [cF, s_fgh, s_abcd]
      simp only [show (n : ℂ) + (a + b + c + d) - 1 = (n : ℂ) + a + b + c + d - 1 by ring,
        show (k : ℂ) + (a + f + g + h) - 1 = (k : ℂ) + a + f + g + h - 1 by ring,
        show (k : ℂ) + (n : ℂ) + (a + b + c + d) - 1 =
          (k : ℂ) + (n : ℂ) + a + b + c + d - 1 by ring,
        show 2 * (k : ℂ) + (a + f + g + h) = 2 * (k : ℂ) + a + f + g + h by ring]
    · refine sum_congr rfl fun r _ ↦ ?_
      dsimp only [wC, bF, s_fgh]
      rw [show (k : ℂ) + (a + f + g + h) - 1 = (k : ℂ) + a + f + g + h - 1 by ring]
  rw [hrhs_eq, eval_wilsonPolyC_sq]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  congr 1
  have hinner : ∀ j ∈ Icc r n, (∑ k ∈ Icc r j, cF k (j - k) * wC k r) =
      if r = j then (n.choose r : ℂ) * (-1 : ℂ) ^ r * pch r ((n : ℂ) + a + b + c + d - 1) *
        pch (n - r) (a + b + (r : ℂ)) * pch (n - r) (a + c + (r : ℂ)) *
        pch (n - r) (a + d + (r : ℂ)) else 0 := by
    intro j hj; rcases mem_Icc.mp hj with ⟨hrj, hjn⟩
    let Pj : ℂ := (n.choose j : ℂ) * (-1 : ℂ) ^ j * pch j ((n : ℂ) + s_abcd - 1) *
      pch (n - j) ((j : ℂ) + a + b) * pch (n - j) ((j : ℂ) + a + c) *
      pch (n - j) ((j : ℂ) + a + d) * pch (j - r) (a + f + (r : ℂ)) *
      pch (j - r) (a + g + (r : ℂ)) * pch (j - r) (a + h + (r : ℂ))
    have hterm_eq' : ∀ k ∈ Icc r j, cF k (j - k) * wC k r =
        Pj * ((j.choose k : ℂ) * (-1 : ℂ) ^ (k + r) * (k.choose r : ℂ) *
          pch r ((k : ℂ) + s_fgh - 1) /
          (pch k ((k : ℂ) + s_fgh - 1) * pch (j - k) (2 * (k : ℂ) + s_fgh))) := by
      intro k hk; rcases mem_Icc.mp hk with ⟨hrk, hkj⟩; have hkn : k ≤ n := hkj.trans hjn
      have hjkf : ((j - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j - k).factorial_ne_zero
      have hneg' : pch (j - k) ((k : ℂ) - (n : ℂ)) =
          (-1 : ℂ) ^ (j - k) * ((n - k).choose (j - k) : ℂ) * ((j - k)! : ℂ) := by
        apply (div_eq_iff hjkf).mp
        rw [show (k : ℂ) - (n : ℂ) = -(((n - k : ℕ) : ℂ)) by rw [Nat.cast_sub hkn]; ring]
        exact Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (n - k) (j - k)
      have hcomb : (n.choose k : ℂ) * ((n - k).choose (j - k) : ℂ) =
          (n.choose j : ℂ) * (j.choose k : ℂ) := by
        have hch1 := Nat.choose_mul_factorial_mul_factorial hkn
        have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : j - k ≤ n - k)
        rw [show n - k - (j - k) = n - j by omega] at hch2
        have hch3 := Nat.choose_mul_factorial_mul_factorial hjn
        have hch4 := Nat.choose_mul_factorial_mul_factorial hkj
        exact_mod_cast (Nat.mul_right_cancel (m := k ! * (j - k)! * (n - j)!) (by positivity) (by
          calc (n.choose k * (n - k).choose (j - k)) * (k ! * (j - k)! * (n - j)!)
              = (n.choose k * k !) * ((n - k).choose (j - k) * (j - k)! * (n - j)!) := by ring
            _ = n.choose k * k ! * (n - k)! := by rw [hch2]
            _ = n ! := hch1
            _ = n.choose j * j ! * (n - j)! := hch3.symm
            _ = n.choose j * (j.choose k * k ! * (j - k)!) * (n - j)! := by rw [hch4]
            _ = (n.choose j * j.choose k) * (k ! * (j - k)! * (n - j)!) := by ring))
      have hsign : (-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ r = (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k + r) := by
        have hm1 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
        calc (-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ r
            = (-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ r := by rw [hm1, mul_one]
          _ = ((-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ r) := by
              rw [two_mul, pow_add]; ring
          _ = (-1 : ℂ) ^ j * (-1 : ℂ) ^ (k + r) := by
              rw [← pow_add, ← pow_add, Nat.sub_add_cancel hkj]
      have hs_sp : pch k ((n : ℂ) + s_abcd - 1) * pch (j - k) ((k : ℂ) + (n : ℂ) + s_abcd - 1) =
          pch j ((n : ℂ) + s_abcd - 1) := by
        have := Hypergeometric.ascPochhammer_eval_add k (j - k) ((n : ℂ) + s_abcd - 1)
        rw [Nat.add_sub_of_le hkj] at this; rw [pch, pch, pch, this]; congr 2; ring
      have hsp_t : ∀ u : ℂ, pch n u ≠ 0 → pch (j - k) ((k : ℂ) + u) ≠ 0 ∧
          pch (n - k) ((k : ℂ) + u) =
            pch (j - k) ((k : ℂ) + u) * pch (n - j) ((j : ℂ) + u) := by
        intro u hu
        have hsp := Hypergeometric.ascPochhammer_eval_add (j - k) (n - j) ((k : ℂ) + u)
        rw [show j - k + (n - j) = n - k by omega,
          show (k : ℂ) + u + ((j - k : ℕ) : ℂ) = (j : ℂ) + u by
            rw [Nat.cast_sub hkj]; ring] at hsp
        have hnku : (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + u) ≠ 0 := by
          rw [add_comm (k : ℂ) u]
          exact Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le hkn hu
        exact ⟨left_ne_zero_of_mul (hsp ▸ hnku), hsp⟩
      obtain ⟨hab_jk, hab_sp⟩ := hsp_t (a + b) hab
      obtain ⟨hac_jk, hac_sp⟩ := hsp_t (a + c) hac
      obtain ⟨had_jk, had_sp⟩ := hsp_t (a + d) had
      have hmerge : ∀ u : ℂ, pch (k - r) (a + u + (r : ℂ)) * pch (j - k) ((k : ℂ) + a + u) =
          pch (j - r) (a + u + (r : ℂ)) := fun u ↦ by
        have hsp := Hypergeometric.ascPochhammer_eval_add (k - r) (j - k) (a + u + (r : ℂ))
        rw [show k - r + (j - k) = j - r by omega,
          show a + u + (r : ℂ) + ((k - r : ℕ) : ℂ) = (k : ℂ) + a + u by
            rw [Nat.cast_sub hrk]; ring] at hsp
        exact hsp.symm
      have hks : pch k ((k : ℂ) + s_fgh - 1) ≠ 0 := by
        have h1 : pch (2 * k) s_fgh ≠ 0 :=
          Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : 2 * k ≤ 2 * n) hs
        rcases k.eq_zero_or_pos with rfl | hkpos
        · simp [pch]
        · have hsp := Hypergeometric.ascPochhammer_eval_add (k - 1) (k + 1) s_fgh
          rw [show (k - 1) + (k + 1) = 2 * k by omega,
            Hypergeometric.ascPochhammer_eval_add k 1 (s_fgh + ((k - 1 : ℕ) : ℂ))] at hsp
          rw [pch] at h1
          have hk0 : pch k (s_fgh + ((k - 1 : ℕ) : ℂ)) ≠ 0 :=
            left_ne_zero_of_mul (right_ne_zero_of_mul (hsp ▸ h1))
          rwa [show (k : ℂ) + s_fgh - 1 = s_fgh + ((k - 1 : ℕ) : ℂ) by
            rw [Nat.cast_sub hkpos]; push_cast; ring]
      have hjks : pch (j - k) (2 * (k : ℂ) + s_fgh) ≠ 0 := by
        have hsp := Hypergeometric.ascPochhammer_eval_add (2 * k) (2 * n - 2 * k) s_fgh
        rw [Nat.add_sub_of_le (by omega : 2 * k ≤ 2 * n)] at hsp
        have h2 := right_ne_zero_of_mul (hsp ▸ hs)
        rw [show s_fgh + ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) + s_fgh by push_cast; ring] at h2
        exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : j - k ≤ 2 * n - 2 * k) h2
      dsimp only [cF, wC, Pj]
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_five, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        one_pow, mul_one]
      change ((n.choose k : ℂ) *
          (pch k ((n : ℂ) + s_abcd - 1) * pch (n - k) ((k : ℂ) + a + b) *
            pch (n - k) ((k : ℂ) + a + c) * pch (n - k) ((k : ℂ) + a + d) /
            pch k ((k : ℂ) + s_fgh - 1)) *
          (pch (j - k) ((k : ℂ) - (n : ℂ)) *
            pch (j - k) ((k : ℂ) + (n : ℂ) + s_abcd - 1) *
            pch (j - k) ((k : ℂ) + a + f) *
            pch (j - k) ((k : ℂ) + a + g) * pch (j - k) ((k : ℂ) + a + h) /
            ((((j - k)! : ℂ)) *
              (pch (j - k) (2 * (k : ℂ) + s_fgh) *
                pch (j - k) ((k : ℂ) + a + b) *
                pch (j - k) ((k : ℂ) + a + c) * pch (j - k) ((k : ℂ) + a + d))))) *
        ((k.choose r : ℂ) * (-1 : ℂ) ^ r * pch r ((k : ℂ) + s_fgh - 1) *
          pch (k - r) (a + f + (r : ℂ)) * pch (k - r) (a + g + (r : ℂ)) *
          pch (k - r) (a + h + (r : ℂ))) = _
      rw [show (k : ℂ) + a + b = (k : ℂ) + (a + b) by ring,
        show (k : ℂ) + a + c = (k : ℂ) + (a + c) by ring,
        show (k : ℂ) + a + d = (k : ℂ) + (a + d) by ring,
        show (j : ℂ) + a + b = (j : ℂ) + (a + b) by ring,
        show (j : ℂ) + a + c = (j : ℂ) + (a + c) by ring,
        show (j : ℂ) + a + d = (j : ℂ) + (a + d) by ring,
        hneg', hab_sp, hac_sp, had_sp]
      have hden_ne : pch k ((k : ℂ) + s_fgh - 1) * pch (j - k) (2 * (k : ℂ) + s_fgh) ≠ 0 :=
        mul_ne_zero hks hjks
      have hden1_ne : pch k ((k : ℂ) + s_fgh - 1) *
          ((((j - k)! : ℂ)) *
            (pch (j - k) (2 * (k : ℂ) + s_fgh) * pch (j - k) ((k : ℂ) + (a + b)) *
              pch (j - k) ((k : ℂ) + (a + c)) * pch (j - k) ((k : ℂ) + (a + d)))) ≠ 0 :=
        mul_ne_zero hks (mul_ne_zero hjkf
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hjks hab_jk) hac_jk) had_jk))
      rw [mul_assoc (n.choose k : ℂ), div_mul_div_comm, ← mul_div_assoc, div_mul_eq_mul_div,
        ← mul_div_assoc, div_eq_div_iff hden1_ne hden_ne, ← hs_sp, ← hmerge f, ← hmerge g,
        ← hmerge h]
      linear_combination
        (pch k ((n : ℂ) + s_abcd - 1) * pch (j - k) ((k : ℂ) + (n : ℂ) + s_abcd - 1) *
          pch (n - j) ((j : ℂ) + (a + b)) * pch (n - j) ((j : ℂ) + (a + c)) *
          pch (n - j) ((j : ℂ) + (a + d)) * pch (k - r) (a + f + (r : ℂ)) *
          pch (j - k) ((k : ℂ) + a + f) * pch (k - r) (a + g + (r : ℂ)) *
          pch (j - k) ((k : ℂ) + a + g) * pch (k - r) (a + h + (r : ℂ)) *
          pch (j - k) ((k : ℂ) + a + h) * (k.choose r : ℂ) *
          pch r ((k : ℂ) + s_fgh - 1) * pch k ((k : ℂ) + s_fgh - 1) *
          pch (j - k) (2 * (k : ℂ) + s_fgh) * pch (j - k) ((k : ℂ) + (a + b)) *
          pch (j - k) ((k : ℂ) + (a + c)) * pch (j - k) ((k : ℂ) + (a + d)) *
          ((j - k)! : ℂ)) *
        ((-1 : ℂ) ^ (j - k) * (-1 : ℂ) ^ r * hcomb + (n.choose j : ℂ) * (j.choose k : ℂ) * hsign)
    have hs_2j := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : 2 * j ≤ 2 * n) hs
    rw [sum_congr rfl hterm_eq', ← mul_sum, fields_wimp_inversion hrj hs_2j]
    split_ifs with heq
    · subst heq; dsimp only [Pj, s_abcd]
      simp only [Nat.sub_self, pch, ascPochhammer_zero, eval_one, mul_one]
      rw [show (r : ℂ) + a + b = a + b + (r : ℂ) by ring,
        show (r : ℂ) + a + c = a + c + (r : ℂ) by ring,
        show (r : ℂ) + a + d = a + d + (r : ℂ) by ring,
        show (n : ℂ) + (a + b + c + d) - 1 = (n : ℂ) + a + b + c + d - 1 by ring]
    · simp
  rw [sum_congr rfl hinner, sum_ite_eq (Icc r n) r]; simp [hrn]

/-- One-parameter connection coefficient $a_{n,k}$ expanding $W_n(x^2; a, b, c, d)$ in the basis
$W_k(x^2; a, b, c, h)$. -/
def wilsonConnCoeff (a b c d h : ℂ) (n k : ℕ) : ℂ :=
  (n.choose k : ℂ) *
    ((ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
      (ascPochhammer ℂ (n - k)).eval (d - h) *
      (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
      (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
      (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + b + c)) /
    ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
      (ascPochhammer ℂ (n - k)).eval (2 * (k : ℂ) + a + b + c + h))

theorem wilsonConnCoeff_def (a b c d h : ℂ) :
    wilsonConnCoeff a b c d h = fun (n k : ℕ) ↦
      (n.choose k : ℂ) *
        ((ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ (n - k)).eval (d - h) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + b + c)) /
        ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
          (ascPochhammer ℂ (n - k)).eval (2 * (k : ℂ) + a + b + c + h)) := by rfl

@[simp, grind =]
theorem wilsonConnCoeff_apply (a b c d h : ℂ) (n k : ℕ) :
    wilsonConnCoeff a b c d h n k =
      (n.choose k : ℂ) *
        ((ascPochhammer ℂ k).eval ((n : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ (n - k)).eval (d - h) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + a + c) *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + b + c)) /
        ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
          (ascPochhammer ℂ (n - k)).eval (2 * (k : ℂ) + a + b + c + h)) := by rfl

private lemma wilsonPolyC_connect_one_of_ne_zero {a b c d h z : ℂ} {n : ℕ}
    (hab : pch n (a + b) ≠ 0) (hac : pch n (a + c) ≠ 0) (had : pch n (a + d) ≠ 0)
    (hs : pch (2 * n) (a + b + c + h) ≠ 0) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1),
        wilsonConnCoeff a b c d h n k * (wilsonPolyC a b c h k).eval (z ^ 2) := by
  rw [wilsonPolyC_connect_three a b c d b c h z n hab hac had hs]
  refine sum_congr rfl fun k hk ↦ ?_; congr 1
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm := (Hypergeometric.terminatingGeneralized_eq_generalized (m := n - k)
    (i₀ := (0 : Fin 5)) (a := ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + a + b + c + d - 1,
      (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + h])
    ![2 * (k : ℂ) + a + b + c + h, (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + d] 1
    (by simp [Nat.cast_sub hkn, sub_eq_neg_add])).symm
  have h54 : Hypergeometric.terminatingGeneralized (n - k)
      ![(k : ℂ) - (n : ℂ), (k : ℂ) + (n : ℂ) + a + b + c + d - 1,
        (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + h]
      ![2 * (k : ℂ) + a + b + c + h, (k : ℂ) + a + b, (k : ℂ) + a + c, (k : ℂ) + a + d] 1 =
      Hypergeometric.terminatingGeneralized (n - k)
        ![-(((n - k : ℕ) : ℂ)), (k : ℂ) + (n : ℂ) + a + b + c + d - 1, (k : ℂ) + a + h]
        ![2 * (k : ℂ) + a + b + c + h, (k : ℂ) + a + d] 1 := by
    rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmnk : m ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hab_m : pch m ((k : ℂ) + a + b) ≠ 0 := by
      refine Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmnk ?_
      rw [show (k : ℂ) + a + b = a + b + (k : ℂ) by ring]
      exact Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le hkn hab
    have hac_m : pch m ((k : ℂ) + a + c) ≠ 0 := by
      refine Hypergeometric.ascPochhammer_eval_ne_zero_of_le hmnk ?_
      rw [show (k : ℂ) + a + c = a + c + (k : ℂ) by ring]
      exact Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le hkn hac
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_five, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      one_pow, mul_one, Nat.cast_sub hkn]
    simp only [pch] at hab_m hac_m
    rw [show (k : ℂ) - (n : ℂ) = -((n : ℂ) - (k : ℂ)) by ring]; field_simp [hab_m, hac_m]
  rw [hterm, h54]
  let A := (k : ℂ) + (n : ℂ) + a + b + c + d - 1
  let B := (k : ℂ) + a + h; let E := 2 * (k : ℂ) + a + b + c + h
  have hE : pch (n - k) E ≠ 0 := by
    have hsp := Hypergeometric.ascPochhammer_eval_add (2 * k) (2 * n - 2 * k) (a + b + c + h)
    rw [Nat.add_sub_of_le (by omega : 2 * k ≤ 2 * n)] at hsp
    have hs' : (ascPochhammer ℂ (2 * n)).eval (a + b + c + h) ≠ 0 := hs
    have hE2 := right_ne_zero_of_mul (hsp ▸ hs')
    rw [show a + b + c + h + ((2 * k : ℕ) : ℂ) = E by dsimp [E]; push_cast; ring] at hE2
    exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega : n - k ≤ 2 * n - 2 * k) hE2
  have had_nk : pch (n - k) ((k : ℂ) + a + d) ≠ 0 := by
    rw [show (k : ℂ) + a + d = a + d + (k : ℂ) by ring]
    exact Hypergeometric.ascPochhammer_eval_shift_ne_zero_of_le hkn had
  have hrefl_EAB : pch (n - k) (E - A - B) =
      (-1 : ℂ) ^ (n - k) * pch (n - k) ((k : ℂ) + a + d) := by
    rw [show E - A - B = 1 - ((k : ℂ) + a + d) - (((n - k : ℕ) : ℂ)) by
      dsimp [A, B, E]; rw [Nat.cast_sub hkn]; ring]
    exact Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (n - k) ((k : ℂ) + a + d)
  have hEAB : pch (n - k) (E - A - B) ≠ 0 :=
    hrefl_EAB ▸ mul_ne_zero (pow_ne_zero _ (by norm_num)) had_nk
  have hlow2 : (k : ℂ) + a + d = 1 + A + B - E - (((n - k : ℕ) : ℂ)) := by
    dsimp [A, B, E]; rw [Nat.cast_sub hkn]; ring
  rw [show ![2 * (k : ℂ) + a + b + c + h, (k : ℂ) + a + d] =
      ![E, 1 + A + B - E - (((n - k : ℕ) : ℂ))] by rw [← hlow2],
    Hypergeometric.terminatingGeneralized_pfaffSaalschutz (n - k) A B E hE hEAB]
  have hrefl_EA : pch (n - k) (E - A) = (-1 : ℂ) ^ (n - k) * pch (n - k) (d - h) := by
    rw [show E - A = 1 - (d - h) - (((n - k : ℕ) : ℂ)) by
      dsimp [A, E]; rw [Nat.cast_sub hkn]; ring]
    exact Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (n - k) (d - h)
  simp only [pch] at hrefl_EA hrefl_EAB had_nk hE hs ⊢
  rw [hrefl_EA, show E - B = (k : ℂ) + b + c by dsimp [B, E]; ring, hrefl_EAB,
    wilsonConnCoeff_apply]; dsimp only [E]
  have hm1_ne : (-1 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hks : (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) ≠ 0 := by
    rcases k.eq_zero_or_pos with rfl | hkpos
    · simp
    · have hsp := Hypergeometric.ascPochhammer_eval_add (k - 1) (2 * n - (k - 1)) (a + b + c + h)
      rw [Nat.add_sub_of_le (by omega : k - 1 ≤ 2 * n)] at hsp
      have hsp2 := Hypergeometric.ascPochhammer_eval_add k (2 * n - (2 * k - 1))
        (a + b + c + h + ((k - 1 : ℕ) : ℂ))
      rw [show k + (2 * n - (2 * k - 1)) = 2 * n - (k - 1) by omega] at hsp2
      rw [hsp2] at hsp
      have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul (hsp ▸ hs))
      rwa [show a + b + c + h + ((k - 1 : ℕ) : ℂ) = (k : ℂ) + a + b + c + h - 1 by
        rw [Nat.cast_sub hkpos]; push_cast; ring] at h1
  field_simp [hm1_ne, had_nk, hE, hks]

/-- One-parameter connection relation for complex Wilson polynomials: whenever
`(a + b + c + h)_{2n} ≠ 0`, `W_n(z^2; a, b, c, d)` expands in `W_k(z^2; a, b, c, h)` with
coefficients `wilsonConnCoeff a b c d h n k`. -/
theorem wilsonPolyC_connect_one (a b c d h z : ℂ) (n : ℕ)
    (hs : (ascPochhammer ℂ (2 * n)).eval (a + b + c + h) ≠ 0) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1),
        wilsonConnCoeff a b c d h n k * (wilsonPolyC a b c h k).eval (z ^ 2) := by
  let a' : ℝ → ℂ := fun ε ↦ a + I * (ε : ℂ)
  let d' : ℝ → ℂ := fun ε ↦ d + 2 * I * (ε : ℂ)
  let h' : ℝ → ℂ := fun ε ↦ h - I * (ε : ℂ)
  have h_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (wilsonPolyC (a' ε) b c (d' ε) n).eval (z ^ 2) =
      ∑ k ∈ range (n + 1), wilsonConnCoeff (a' ε) b c (d' ε) (h' ε) n k *
        (wilsonPolyC (a' ε) b c (h' ε) k).eval (z ^ 2) := by
    filter_upwards [
      eventually_pch_add_mul_I_ne_zero (a + b) (c := 1) one_ne_zero n,
      eventually_pch_add_mul_I_ne_zero (a + c) (c := 1) one_ne_zero n,
      eventually_pch_add_mul_I_ne_zero (a + d) (c := 3) (by norm_num) n] with ε h1 h2 h3
    exact wilsonPolyC_connect_one_of_ne_zero
      (by rwa [show a' ε + b = a + b + (1 : ℂ) * I * (ε : ℂ) by dsimp [a']; ring])
      (by rwa [show a' ε + c = a + c + (1 : ℂ) * I * (ε : ℂ) by dsimp [a']; ring])
      (by rwa [show a' ε + d' ε = a + d + (3 : ℂ) * I * (ε : ℂ) by dsimp [a', d']; ring])
      (by rwa [show a' ε + b + c + h' ε = a + b + c + h by dsimp [a', h']; ring])
  have hcL := (continuous_eval_wilsonPolyC_sq n).comp
    (f := fun ε : ℝ ↦ (a' ε, b, c, d' ε, z)) (by dsimp only [a', d']; fun_prop)
  have hcR : Continuous (fun ε : ℝ ↦ ∑ k ∈ range (n + 1),
      wilsonConnCoeff (a' ε) b c (d' ε) (h' ε) n k *
        (wilsonPolyC (a' ε) b c (h' ε) k).eval (z ^ 2)) := by
    have hterm : ∀ k : ℕ, Continuous (fun ε : ℝ ↦
        wilsonConnCoeff (a' ε) b c (d' ε) (h' ε) n k *
          (wilsonPolyC (a' ε) b c (h' ε) k).eval (z ^ 2)) := fun k ↦ by
      have hcoeff : Continuous (fun ε : ℝ ↦ wilsonConnCoeff (a' ε) b c (d' ε) (h' ε) n k) := by
        have heq : (fun ε : ℝ ↦ wilsonConnCoeff (a' ε) b c (d' ε) (h' ε) n k) = fun ε ↦
            (n.choose k : ℂ) * (pch k ((n : ℂ) + a' ε + b + c + d' ε - 1) *
              pch (n - k) (d' ε - h' ε) * pch (n - k) ((k : ℂ) + a' ε + b) *
              pch (n - k) ((k : ℂ) + a' ε + c) * pch (n - k) ((k : ℂ) + b + c)) /
            (pch k ((k : ℂ) + a + b + c + h - 1) *
              pch (n - k) (2 * (k : ℂ) + a + b + c + h)) := by
          ext ε; rw [wilsonConnCoeff_apply,
            show (k : ℂ) + a' ε + b + c + h' ε - 1 = (k : ℂ) + a + b + c + h - 1 by
              dsimp [a', h']; ring,
            show 2 * (k : ℂ) + a' ε + b + c + h' ε = 2 * (k : ℂ) + a + b + c + h by
              dsimp [a', h']; ring]
        rw [heq]; have hc := @continuous_pch
        exact Continuous.div_const (by dsimp [a', d', h']; fun_prop) _
      exact hcoeff.mul ((continuous_eval_wilsonPolyC_sq k).comp
        (f := fun ε : ℝ ↦ (a' ε, b, c, h' ε, z)) (by dsimp only [a', h']; fun_prop))
    fun_prop
  simpa [a', d', h'] using tendsto_nhds_unique
    (((hcL.tendsto 0).mono_left nhdsWithin_le_nhds).congr' h_ev)
    ((hcR.tendsto 0).mono_left nhdsWithin_le_nhds)

private lemma factorial_add_le_factorial_mul_norm_pch {u : ℂ} (hu : 0 ≤ u.re) (M j : ℕ) :
    ((M + j)! : ℝ) ≤ (M ! : ℝ) * ‖pch j (u + (M : ℂ) + 1)‖ := by
  induction j with
  | zero => simp [pch]
  | succ j ih =>
    rw [Nat.add_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((M + j + 1 : ℕ) : ℝ),
      pch, ascPochhammer_succ_eval, norm_mul, ← mul_assoc]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    exact (show ((M + j + 1 : ℕ) : ℝ) ≤ (u + (M : ℂ) + 1 + (j : ℂ)).re by
      push_cast; simp only [add_re, natCast_re, one_re]; linarith).trans (Complex.re_le_norm _)

private lemma inv_norm_pch_shift_le {u : ℂ} (hu : 0 < u.re) (M r : ℕ) :
    (‖pch (r + 1) (u + (M : ℂ))‖)⁻¹ ≤ (u.re)⁻¹ * ((M ! : ℝ) / ((M + r)! : ℝ)) := by
  have hpos : 0 < ‖pch (r + 1) (u + (M : ℂ))‖ :=
    norm_pos_iff.mpr <| Hypergeometric.ascPochhammer_eval_ne_zero fun j _ h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre; linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) j]
  have hsp := Hypergeometric.ascPochhammer_eval_succ_left r (u + (M : ℂ))
  have hre : u.re ≤ ‖u + (M : ℂ)‖ :=
    (show u.re ≤ (u + (M : ℂ)).re by simp [Nat.cast_nonneg]).trans (Complex.re_le_norm _)
  have hfac := factorial_add_le_factorial_mul_norm_pch hu.le M r
  have hprod : u.re * ((M + r)! : ℝ) ≤ (M ! : ℝ) * ‖pch (r + 1) (u + (M : ℂ))‖ := by
    rw [pch, hsp, norm_mul]
    calc u.re * ((M + r)! : ℝ) ≤ u.re * ((M ! : ℝ) * ‖pch r (u + (M : ℂ) + 1)‖) :=
          mul_le_mul_of_nonneg_left hfac hu.le
      _ = (M ! : ℝ) * (u.re * ‖pch r (u + (M : ℂ) + 1)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hre (norm_nonneg _)) (by positivity)
  rw [inv_le_iff_one_le_mul₀ hpos]
  have h1 : ((M + r)! : ℝ) ≤ u.re⁻¹ * (M ! : ℝ) * ‖pch (r + 1) (u + (M : ℂ))‖ := by
    have := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hu.le)
    rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul] at this; linarith
  exact ((one_le_div (by positivity : 0 < ((M + r)! : ℝ))).mpr h1).trans_eq (by ring)

/-- Factorial-polynomial upper bound on `wilsonConnCoeff a b c d h n k`: whenever
`0 < (a + b + c + h).re`, there exist `C, σ > 0` such that for all `k ≤ n`,
`‖wilsonConnCoeff a b c d h n k‖ ≤ C * (1 + n) ^ σ * (n! / k!) ^ 3`. -/
theorem norm_wilsonConnCoeff_le {a b c d h : ℂ} (hs : 0 < (a + b + c + h).re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ n k : ℕ, k ≤ n →
      ‖wilsonConnCoeff a b c d h n k‖ ≤ C * (1 + (n : ℝ)) ^ σ * ((n ! : ℝ) / (k ! : ℝ)) ^ 3 := by
  let sd : ℂ := a + b + c + d - 1; let sh : ℂ := a + b + c + h
  let C : ℝ := (2 : ℝ) ^ ‖sd‖ * max 1 (4 / sh.re) * max 1 (2 / sh.re)
  let σ : ℝ := ‖sd‖ + ‖d - h‖ + ‖a + b‖ + ‖a + c‖ + ‖b + c‖ + 2
  refine ⟨C, σ, by positivity, by positivity, fun n k hkn ↦ ?_⟩
  rw [wilsonConnCoeff_apply, norm_div]
  simp only [norm_mul, Complex.norm_natCast]
  have h1n : 0 < 1 + (n : ℝ) := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hnkf : ((n - k)! : ℝ) ≠ 0 := by positivity
  have hchoose := choose_eq_fact_div (K := ℝ) hkn
  have hb_sd : ‖pch k ((n : ℂ) + a + b + c + d - 1)‖ ≤
      (2 : ℝ) ^ ‖sd‖ * (1 + (n : ℝ)) ^ ‖sd‖ * (((n + k)! : ℝ) / (n ! : ℝ)) := by
    have h0 := Hypergeometric.norm_ascPochhammer_add_sub_le sd (Nat.le_add_right n k)
    rw [Nat.add_sub_cancel_left,
      show (n : ℂ) + sd = (n : ℂ) + a + b + c + d - 1 by dsimp [sd]; ring] at h0
    refine h0.trans <| mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.mul_rpow two_pos.le h1n.le]
    exact Real.rpow_le_rpow (by positivity)
      (by have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn; push_cast; linarith) (norm_nonneg sd)
  have hb_dh : ‖pch (n - k) (d - h)‖ ≤ ((n - k)! : ℝ) * (1 + (n : ℝ)) ^ ‖d - h‖ :=
    (Hypergeometric.norm_ascPochhammer_le (d - h) (n - k)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n k)]) (norm_nonneg _)) (by positivity)
  have hb_ab : ‖pch (n - k) ((k : ℂ) + a + b)‖ ≤
      (1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
    simpa [add_assoc] using Hypergeometric.norm_ascPochhammer_add_sub_le (a + b) hkn
  have hb_ac : ‖pch (n - k) ((k : ℂ) + a + c)‖ ≤
      (1 + (n : ℝ)) ^ ‖a + c‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
    simpa [add_assoc] using Hypergeometric.norm_ascPochhammer_add_sub_le (a + c) hkn
  have hb_bc : ‖pch (n - k) ((k : ℂ) + b + c)‖ ≤
      (1 + (n : ℝ)) ^ ‖b + c‖ * ((n ! : ℝ) / (k ! : ℝ)) := by
    simpa [add_assoc] using Hypergeometric.norm_ascPochhammer_add_sub_le (b + c) hkn
  have hden1 : (‖pch k ((k : ℂ) + a + b + c + h - 1)‖)⁻¹ ≤
      max 1 (4 / sh.re) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((2 * k)! : ℝ)) := by
    rcases k with _ | m
    · simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pch,
        ascPochhammer_zero, eval_one, norm_one, inv_one]
      nlinarith [le_max_left 1 (4 / sh.re), Nat.cast_nonneg (α := ℝ) n]
    · have h0 := inv_norm_pch_shift_le (u := sh) hs m m
      rw [show sh + (m : ℂ) = ((m + 1 : ℕ) : ℂ) + a + b + c + h - 1 by
          dsimp [sh]; push_cast; ring, ← two_mul] at h0
      have h2m2 : ((2 * (m + 1))! : ℝ) =
          (2 * (m + 1 : ℝ)) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hm1 : ((m + 1)! : ℝ) = (m + 1 : ℝ) * (m ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      refine h0.trans ?_; rw [h2m2, hm1]
      have hmn : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hlin : (2 * (m + 1 : ℝ)) * (2 * (m : ℝ) + 1) ≤ 4 * (1 + (n : ℝ)) * (m + 1 : ℝ) := by
        nlinarith
      have hmax : 4 / sh.re ≤ max 1 (4 / sh.re) := le_max_right _ _
      calc sh.re⁻¹ * ((m ! : ℝ) / ((2 * m)! : ℝ))
          = (4 / sh.re) * (1 + (n : ℝ)) * (((m + 1 : ℝ) * (m ! : ℝ)) /
              ((4 * (1 + (n : ℝ)) * (m + 1 : ℝ)) * ((2 * m)! : ℝ))) := by
            field_simp [hs.ne', h1n.ne', (show (m + 1 : ℝ) ≠ 0 by positivity)]
        _ ≤ (4 / sh.re) * (1 + (n : ℝ)) * (((m + 1 : ℝ) * (m ! : ℝ)) /
              ((2 * (m + 1 : ℝ)) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ))) := by gcongr
        _ ≤ _ := by gcongr
  have hden2 : (‖pch (n - k) (2 * (k : ℂ) + a + b + c + h)‖)⁻¹ ≤
      max 1 (2 / sh.re) * (1 + (n : ℝ)) * (((2 * k)! : ℝ) / ((n + k)! : ℝ)) := by
    rcases Nat.eq_zero_or_pos (n - k) with h0 | hpos
    · have : n = k := by omega
      subst this; simp only [Nat.sub_self, pch, ascPochhammer_zero, eval_one, norm_one, inv_one,
        ← two_mul, div_self (by positivity : ((2 * n)! : ℝ) ≠ 0), mul_one]
      nlinarith [le_max_left 1 (2 / sh.re), Nat.cast_nonneg (α := ℝ) n]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have h0 := inv_norm_pch_shift_le (u := sh) hs (2 * k) r
      rw [show sh + ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) + a + b + c + h by
          dsimp [sh]; push_cast; ring] at h0
      rw [hr]
      have hnk : ((n + k)! : ℝ) = ((n + k : ℕ) : ℝ) * ((2 * k + r)! : ℝ) := by
        rw [show n + k = (2 * k + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      refine h0.trans ?_; rw [hnk]
      have hlin : ((n + k : ℕ) : ℝ) ≤ 2 * (1 + (n : ℝ)) := by
        have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn; push_cast; linarith
      have hnk_pos : 0 < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
      have hmax : 2 / sh.re ≤ max 1 (2 / sh.re) := le_max_right _ _
      calc sh.re⁻¹ * (((2 * k)! : ℝ) / ((2 * k + r)! : ℝ))
          = (2 / sh.re) * (1 + (n : ℝ)) * (((2 * k)! : ℝ) /
              (2 * (1 + (n : ℝ)) * ((2 * k + r)! : ℝ))) := by field_simp [hs.ne', h1n.ne']
        _ ≤ (2 / sh.re) * (1 + (n : ℝ)) * (((2 * k)! : ℝ) /
              (((n + k : ℕ) : ℝ) * ((2 * k + r)! : ℝ))) := by gcongr
        _ ≤ _ := by gcongr
  rw [div_eq_mul_inv, mul_inv]
  have hnum_le : (n.choose k : ℝ) * (‖pch k ((n : ℂ) + a + b + c + d - 1)‖ *
        ‖pch (n - k) (d - h)‖ * ‖pch (n - k) ((k : ℂ) + a + b)‖ *
        ‖pch (n - k) ((k : ℂ) + a + c)‖ * ‖pch (n - k) ((k : ℂ) + b + c)‖) ≤
      ((n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ))) *
        (((2 : ℝ) ^ ‖sd‖ * (1 + (n : ℝ)) ^ ‖sd‖ * (((n + k)! : ℝ) / (n ! : ℝ))) *
          (((n - k)! : ℝ) * (1 + (n : ℝ)) ^ ‖d - h‖) *
          ((1 + (n : ℝ)) ^ ‖a + b‖ * ((n ! : ℝ) / (k ! : ℝ))) *
          ((1 + (n : ℝ)) ^ ‖a + c‖ * ((n ! : ℝ) / (k ! : ℝ))) *
          ((1 + (n : ℝ)) ^ ‖b + c‖ * ((n ! : ℝ) / (k ! : ℝ)))) := by rw [hchoose]; gcongr
  have hden_le : (‖pch k ((k : ℂ) + a + b + c + h - 1)‖)⁻¹ *
        (‖pch (n - k) (2 * (k : ℂ) + a + b + c + h)‖)⁻¹ ≤
      (max 1 (4 / sh.re) * (1 + (n : ℝ)) * ((k ! : ℝ) / ((2 * k)! : ℝ))) *
        (max 1 (2 / sh.re) * (1 + (n : ℝ)) * (((2 * k)! : ℝ) / ((n + k)! : ℝ))) := by gcongr
  refine (mul_le_mul hnum_le hden_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  have hrp : (1 + (n : ℝ)) ^ ‖sd‖ * (1 + (n : ℝ)) ^ ‖d - h‖ * (1 + (n : ℝ)) ^ ‖a + b‖ *
      (1 + (n : ℝ)) ^ ‖a + c‖ * (1 + (n : ℝ)) ^ ‖b + c‖ * ((1 + (n : ℝ)) * (1 + (n : ℝ))) =
      (1 + (n : ℝ)) ^ σ := by
    have hsq : (1 + (n : ℝ)) * (1 + (n : ℝ)) = (1 + (n : ℝ)) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hsq, ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n,
      ← Real.rpow_add h1n]
  have hnf : (n ! : ℝ) ≠ 0 := by positivity
  have h2kf : ((2 * k)! : ℝ) ≠ 0 := by positivity
  have hnpkf : ((n + k)! : ℝ) ≠ 0 := by positivity
  calc _ = C * ((1 + (n : ℝ)) ^ ‖sd‖ * (1 + (n : ℝ)) ^ ‖d - h‖ * (1 + (n : ℝ)) ^ ‖a + b‖ *
            (1 + (n : ℝ)) ^ ‖a + c‖ * (1 + (n : ℝ)) ^ ‖b + c‖ * ((1 + (n : ℝ)) * (1 + (n : ℝ)))) *
          (((n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ))) * (((n + k)! : ℝ) / (n ! : ℝ)) *
            ((n - k)! : ℝ) * ((n ! : ℝ) / (k ! : ℝ)) * ((n ! : ℝ) / (k ! : ℝ)) *
            ((n ! : ℝ) / (k ! : ℝ)) * ((k ! : ℝ) / ((2 * k)! : ℝ)) *
            (((2 * k)! : ℝ) / ((n + k)! : ℝ))) := by dsimp [C]; ring
    _ = _ := by rw [hrp]; congr 1; field_simp [hnf, hkf, hnkf, h2kf, hnpkf]

/-- Factorial-polynomial upper bound on `wilsonPolyC a b c h k`: whenever `0 < (a + c).re` and
`0 < (b + h).re`, there exist `K, σ > 0` such that
`‖(wilsonPolyC a b c h k).eval (z ^ 2)‖ ≤ K * (k!) ^ 3 * (1 + k) ^ σ` for all `k : ℕ`. -/
theorem exists_wilsonPolyC_bound {a b c h : ℂ} (z : ℂ)
    (hac : 0 < (a + c).re) (hbh : 0 < (b + h).re) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ k : ℕ,
      ‖(wilsonPolyC a b c h k).eval (z ^ 2)‖ ≤ K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ := by
  let K : ℝ := max ((a + c).re⁻¹) 1 * max ((b + h).re⁻¹) 1
  let σ : ℝ := ‖a + c‖ + ‖b + h‖ + ‖a + I * z‖ + ‖c + I * z‖ + ‖b - I * z‖ + ‖h - I * z‖ + 3
  refine ⟨K, σ, by positivity, by positivity, fun k ↦ ?_⟩
  have hac_k : pch k (a + c) ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have hbh_k : pch k (b + h) ≠ 0 := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hbh k
  have hrew : (wilsonPolyC a b c h k).eval (z ^ 2) =
      pch k (a + c) * pch k (b + h) * (k ! : ℂ) * ∑ j ∈ range (k + 1),
        (pch j (a + I * z) / (j ! : ℂ)) * (pch j (c + I * z) / pch j (a + c)) *
          (pch (k - j) (b - I * z) / (((k - j)! : ℂ))) *
          (pch (k - j) (h - I * z) / pch (k - j) (b + h)) := by
    rw [eval_wilsonPolyC_sq_eq_cauchy_poly a b c h z k, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsp_ac : pch k (a + c) = pch j (a + c) * pch (k - j) (a + c + (j : ℂ)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, pch, Hypergeometric.ascPochhammer_eval_add]
    have hsp_bh : pch k (b + h) = pch (k - j) (b + h) * pch j (b + h + ((k - j : ℕ) : ℂ)) := by
      have := Hypergeometric.ascPochhammer_eval_add (k - j) j (b + h)
      rwa [Nat.sub_add_cancel hjk] at this
    have hjf : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hkjf : ((k - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
    have hch : (k.choose j : ℂ) * (j ! : ℂ) * ((k - j)! : ℂ) = (k ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hac_j : pch j (a + c) ≠ 0 := left_ne_zero_of_mul (hsp_ac ▸ hac_k)
    have hbh_kj : pch (k - j) (b + h) ≠ 0 := left_ne_zero_of_mul (hsp_bh ▸ hbh_k)
    rw [hsp_ac, hsp_bh, ← hch]; field_simp [hac_j, hbh_kj, hjf, hkjf]
  rw [hrew, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
  have h1k : 0 < 1 + (k : ℝ) := by positivity
  have hpref : ‖pch k (a + c)‖ * ‖pch k (b + h)‖ * (k ! : ℝ) ≤
      (k ! : ℝ) ^ 3 * ((1 + (k : ℝ)) ^ ‖a + c‖ * (1 + (k : ℝ)) ^ ‖b + h‖) := by
    have b1 := Hypergeometric.norm_ascPochhammer_le (a + c) k
    have b2 := Hypergeometric.norm_ascPochhammer_le (b + h) k
    calc _ ≤ ((k ! : ℝ) * (1 + (k : ℝ)) ^ ‖a + c‖) * ((k ! : ℝ) * (1 + (k : ℝ)) ^ ‖b + h‖) *
            (k ! : ℝ) := by gcongr
      _ = _ := by ring
  let σ_in : ℝ := ‖a + I * z‖ + (1 + ‖c + I * z‖) + ‖b - I * z‖ + (1 + ‖h - I * z‖)
  have hterm_le : ∀ j ∈ range (k + 1),
      ‖(pch j (a + I * z) / (j ! : ℂ)) * (pch j (c + I * z) / pch j (a + c)) *
          (pch (k - j) (b - I * z) / (((k - j)! : ℂ))) *
          (pch (k - j) (h - I * z) / pch (k - j) (b + h))‖ ≤
        K * (1 + (k : ℝ)) ^ σ_in := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le : 1 + (j : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_le (α := ℝ).mpr hjk]
    have hkj_le : 1 + ((k - j : ℕ) : ℝ) ≤ 1 + (k : ℝ) := by
      linarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le k j)]
    simp only [norm_mul, norm_div, Complex.norm_natCast]
    have t1 := (Hypergeometric.norm_ascPochhammer_div_factorial_le (a + I * z) j).trans
      (Real.rpow_le_rpow (by positivity) hj_le (norm_nonneg _))
    have t2 : ‖pch j (c + I * z)‖ / ‖pch j (a + c)‖ ≤
        max ((a + c).re⁻¹) 1 * (1 + (k : ℝ)) ^ (1 + ‖c + I * z‖) := by
      have h0 := Hypergeometric.norm_ascPochhammer_add_div_le hac (c + I * z) 0 j
      simp only [Nat.cast_zero, zero_add, norm_div] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hj_le (by positivity)) (by positivity))
    have t3 := (Hypergeometric.norm_ascPochhammer_div_factorial_le (b - I * z) (k - j)).trans
      (Real.rpow_le_rpow (by positivity) hkj_le (norm_nonneg _))
    have t4 : ‖pch (k - j) (h - I * z)‖ / ‖pch (k - j) (b + h)‖ ≤
        max ((b + h).re⁻¹) 1 * (1 + (k : ℝ)) ^ (1 + ‖h - I * z‖) := by
      have h0 := Hypergeometric.norm_ascPochhammer_add_div_le hbh (h - I * z) 0 (k - j)
      simp only [Nat.cast_zero, zero_add, norm_div] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hkj_le (by positivity)) (by positivity))
    calc _ ≤ (1 + (k : ℝ)) ^ ‖a + I * z‖ *
            (max ((a + c).re⁻¹) 1 * (1 + (k : ℝ)) ^ (1 + ‖c + I * z‖)) *
            (1 + (k : ℝ)) ^ ‖b - I * z‖ *
            (max ((b + h).re⁻¹) 1 * (1 + (k : ℝ)) ^ (1 + ‖h - I * z‖)) := by gcongr
      _ = K * ((1 + (k : ℝ)) ^ ‖a + I * z‖ * (1 + (k : ℝ)) ^ (1 + ‖c + I * z‖) *
            (1 + (k : ℝ)) ^ ‖b - I * z‖ * (1 + (k : ℝ)) ^ (1 + ‖h - I * z‖)) := by dsimp [K]; ring
      _ = K * (1 + (k : ℝ)) ^ σ_in := by
          congr 1; rw [← Real.rpow_add h1k, ← Real.rpow_add h1k, ← Real.rpow_add h1k]
  have hsum_le : ‖∑ j ∈ range (k + 1), (pch j (a + I * z) / (j ! : ℂ)) *
        (pch j (c + I * z) / pch j (a + c)) * (pch (k - j) (b - I * z) / (((k - j)! : ℂ))) *
        (pch (k - j) (h - I * z) / pch (k - j) (b + h))‖ ≤
      (1 + (k : ℝ)) * (K * (1 + (k : ℝ)) ^ σ_in) := by
    refine (norm_sum_le _ _).trans <| (sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine (mul_le_mul hpref hsum_le (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hrp : (1 + (k : ℝ)) ^ ‖a + c‖ * (1 + (k : ℝ)) ^ ‖b + h‖ * (1 + (k : ℝ)) ^ (1 : ℝ) *
      (1 + (k : ℝ)) ^ σ_in = (1 + (k : ℝ)) ^ σ := by
    rw [← Real.rpow_add h1k, ← Real.rpow_add h1k, ← Real.rpow_add h1k]
    dsimp [σ, σ_in]; congr 1; ring
  calc _ = K * (k ! : ℝ) ^ 3 * ((1 + (k : ℝ)) ^ ‖a + c‖ * (1 + (k : ℝ)) ^ ‖b + h‖ *
          (1 + (k : ℝ)) ^ (1 : ℝ) * (1 + (k : ℝ)) ^ σ_in) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [hrp]

/-- Connection-sum bound: whenever `0 < (a + c).re`, `0 < (b + h).re`, and
`0 < (a + b + c + h).re`, there exist `K₂, σ₂ > 0` independent of `n` such that
`∑ k ∈ range (n + 1), ‖wilsonConnCoeff a b c d h n k‖ * ‖(wilsonPolyC a b c h k).eval (z ^ 2)‖ ≤
  K₂ * (n!) ^ 3 * (1 + n) ^ σ₂`. -/
theorem exists_sum_wilsonConnCoeff_mul_wilsonPolyC_bound {a b c d h : ℂ} (z : ℂ)
    (hac : 0 < (a + c).re) (hbh : 0 < (b + h).re) (hs : 0 < (a + b + c + h).re) :
    ∃ K₂ σ₂ : ℝ, 0 < K₂ ∧ 0 < σ₂ ∧ ∀ n : ℕ,
      ∑ k ∈ range (n + 1),
        ‖wilsonConnCoeff a b c d h n k‖ * ‖(wilsonPolyC a b c h k).eval (z ^ 2)‖ ≤
        K₂ * (n ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ σ₂ := by
  obtain ⟨Ca, σa, hCa, hσa, ha_bd⟩ := norm_wilsonConnCoeff_le (d := d) hs
  obtain ⟨KW, σW, hKW, hσW, hW_bd⟩ := exists_wilsonPolyC_bound z hac hbh
  refine ⟨Ca * KW, σa + σW + 1, mul_pos hCa hKW, by positivity, fun n ↦ ?_⟩
  have h1n : 0 < 1 + (n : ℝ) := by positivity
  calc _ ≤ ∑ _k ∈ range (n + 1), Ca * KW * (n ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ (σa + σW) :=
        sum_le_sum fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hkf : (k ! : ℝ) ≠ 0 := by positivity
          have hk_le := Real.rpow_le_rpow (by positivity)
            (by linarith [Nat.cast_le (α := ℝ).mpr hkn] : 1 + (k : ℝ) ≤ 1 + (n : ℝ)) hσW.le
          calc _ ≤ (Ca * (1 + (n : ℝ)) ^ σa * ((n ! : ℝ) / (k ! : ℝ)) ^ 3) *
                (KW * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σW) :=
                mul_le_mul (ha_bd n k hkn) (hW_bd k) (norm_nonneg _) (by positivity)
            _ ≤ (Ca * (1 + (n : ℝ)) ^ σa * ((n ! : ℝ) / (k ! : ℝ)) ^ 3) *
                (KW * (k ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ σW) := by gcongr
            _ = Ca * KW * (n ! : ℝ) ^ 3 * ((1 + (n : ℝ)) ^ σa * (1 + (n : ℝ)) ^ σW) := by
                field_simp [hkf]
            _ = _ := by rw [← Real.rpow_add h1n]
    _ = Ca * KW * (n ! : ℝ) ^ 3 * ((1 + (n : ℝ)) ^ (σa + σW) * (1 + (n : ℝ)) ^ (1 : ℝ)) := by
        rw [Real.rpow_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = _ := by rw [← Real.rpow_add h1n]

end Papers.arxiv_1405_1918

end
