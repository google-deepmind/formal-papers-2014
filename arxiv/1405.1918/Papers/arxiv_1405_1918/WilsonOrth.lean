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

public import Papers.arxiv_1405_1918.ContinuousDualHahnOrth
public import Papers.arxiv_1405_1918.WilsonGenFun

import PaperLib.Analysis.OrthogonalPolynomials.Wilson.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Wilson Orthogonality and $L^2$ Summability (`arXiv:1405.1918`)

Formalizes $S_4$ parameter symmetry and conjugation invariance for `wilsonRawWeight`, moment
integrability and weighted $L^2$ membership for `wilsonPolyC`, two-step analytic continuation
of conjugate-pair Wilson orthogonality `(9.1.2)` (pole-free and Koekoek forms), weighted $L^2$
factorial-power growth, and $L^2$ coefficient summability for both generalized Wilson
generating functions of Baeder–Cohl–Volkmer (`arXiv:1405.1918`).

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v1`), Section 6 (L1215–1312):
  Wilson orthogonality `(9.1.2)` and $L^2$ prerequisites for Corollaries 6.1 and 6.2.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Symmetry, Conjugation Identity, and Weighted $L^2$ Membership -/

private lemma eq_of_symm_quad {α : Type*} (Φ : ℂ → ℂ → ℂ → ℂ → α)
    (h12 : ∀ a b c d, Φ b a c d = Φ a b c d) (h23 : ∀ a b c d, Φ a c b d = Φ a b c d)
    (h34 : ∀ a b c d, Φ a b d c = Φ a b c d)
    {a b c d p q r s : ℂ} (hm : ({a, b, c, d} : Multiset ℂ) = {p, q, r, s}) :
    Φ a b c d = Φ p q r s := by
  have hs1 (z : ℂ) : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  have h2 {c d r s : ℂ} (hm2 : c ::ₘ d ::ₘ 0 = r ::ₘ s ::ₘ 0) (x y : ℂ) :
      Φ x y c d = Φ x y r s := by
    have hc : c ∈ r ::ₘ s ::ₘ (0 : Multiset ℂ) := hm2 ▸ Multiset.mem_cons_self c _
    rcases (by simpa using hc : c = r ∨ c = s) with rfl | rfl
    · rw [Multiset.singleton_inj.mp ((Multiset.cons_inj_right c).mp hm2)]
    · rw [Multiset.singleton_inj.mp
        ((Multiset.cons_inj_right c).mp (hm2.trans (Multiset.cons_swap r c 0))), h34]
  have h3 {b c d q r s : ℂ} (hm3 : b ::ₘ c ::ₘ d ::ₘ 0 = q ::ₘ r ::ₘ s ::ₘ 0) (x : ℂ) :
      Φ x b c d = Φ x q r s := by
    have hb : b ∈ q ::ₘ r ::ₘ s ::ₘ (0 : Multiset ℂ) := hm3 ▸ Multiset.mem_cons_self b _
    rcases (by simpa using hb : b = q ∨ b = r ∨ b = s) with rfl | rfl | rfl
    · exact h2 ((Multiset.cons_inj_right b).mp hm3) x b
    · rw [h2 ((Multiset.cons_inj_right b).mp (hm3.trans (Multiset.cons_swap q b _))) x b, h23]
    · rw [h2 ((Multiset.cons_inj_right b).mp (hm3.trans (by
        calc q ::ₘ r ::ₘ b ::ₘ (0 : Multiset ℂ)
            = q ::ₘ b ::ₘ r ::ₘ 0 := congrArg (q ::ₘ ·) (Multiset.cons_swap r b 0)
          _ = b ::ₘ q ::ₘ r ::ₘ 0 := Multiset.cons_swap q b _))) x b, h23, h34]
  simp only [Multiset.insert_eq_cons, hs1] at hm
  have ha : a ∈ p ::ₘ q ::ₘ r ::ₘ s ::ₘ (0 : Multiset ℂ) := hm ▸ Multiset.mem_cons_self a _
  rcases (by simpa using ha : a = p ∨ a = q ∨ a = r ∨ a = s) with rfl | rfl | rfl | rfl
  · exact h3 ((Multiset.cons_inj_right a).mp hm) a
  · rw [h3 ((Multiset.cons_inj_right a).mp (hm.trans (Multiset.cons_swap p a _))) a, h12]
  · rw [h3 ((Multiset.cons_inj_right a).mp (hm.trans (by
      calc p ::ₘ q ::ₘ a ::ₘ s ::ₘ (0 : Multiset ℂ)
          = p ::ₘ a ::ₘ q ::ₘ s ::ₘ 0 := congrArg (p ::ₘ ·) (Multiset.cons_swap q a _)
        _ = a ::ₘ p ::ₘ q ::ₘ s ::ₘ 0 := Multiset.cons_swap p a _))) a, h12, h23]
  · rw [h3 ((Multiset.cons_inj_right a).mp (hm.trans (by
      calc p ::ₘ q ::ₘ r ::ₘ a ::ₘ (0 : Multiset ℂ)
          = p ::ₘ q ::ₘ a ::ₘ r ::ₘ 0 :=
            congrArg (p ::ₘ q ::ₘ ·) (Multiset.cons_swap r a 0)
        _ = p ::ₘ a ::ₘ q ::ₘ r ::ₘ 0 := congrArg (p ::ₘ ·) (Multiset.cons_swap q a _)
        _ = a ::ₘ p ::ₘ q ::ₘ r ::ₘ 0 := Multiset.cons_swap p a _))) a, h12, h23, h34]

/-- Full `S₄` parameter invariance of `wilsonRawWeight` under multiset equality. -/
theorem wilsonRawWeight_of_multiset_eq {a b c d a' b' c' d' : ℂ}
    (h : ({a, b, c, d} : Multiset ℂ) = {a', b', c', d'}) (x : ℝ) :
    wilsonRawWeight a b c d x = wilsonRawWeight a' b' c' d' x :=
  eq_of_symm_quad (fun p q r s ↦ wilsonRawWeight p q r s x)
    (fun _ _ _ _ ↦ by simp only [wilsonRawWeight_apply]; congr 3; ring)
    (fun _ _ _ _ ↦ by simp only [wilsonRawWeight_apply]; congr 3; ring)
    (fun _ _ _ _ ↦ by simp only [wilsonRawWeight_apply]; congr 3; ring) h

private lemma gamma_two_I_mul_neg (x : ℝ) :
    Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)) =
      ((‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  have hc : -2 * Complex.I * (x : ℂ) = starRingEnd ℂ (2 * Complex.I * (x : ℂ)) := by
    apply Complex.ext <;> simp
  rw [hc, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Holomorphic Gamma-pair expression for `wilsonRawWeight` when `IsConjPairMultiset {a, b, c, d}`
and `0 < x`. -/
theorem wilsonRawWeight_eq_holomorphic_of_conj {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) {x : ℝ} (hx : 0 < x) :
    (wilsonRawWeight a b c d x : ℂ) =
      (Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (a - Complex.I * (x : ℂ)) *
        Complex.Gamma (b + Complex.I * (x : ℂ)) * Complex.Gamma (b - Complex.I * (x : ℂ)) *
        Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (c - Complex.I * (x : ℂ)) *
        Complex.Gamma (d + Complex.I * (x : ℂ)) * Complex.Gamma (d - Complex.I * (x : ℂ))) /
        (Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ))) := by
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (by linarith)
  have h2ne_neg : Complex.Gamma (-2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show -2 * Complex.I * (x : ℂ) = 0 + ((-2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (by linarith)
  have hden_ne := mul_ne_zero h2ne h2ne_neg
  have hnum := Hypergeometric.normSq_prod_Gamma_add_mul_I_eq_of_conj
    ((isConjPairMultiset_iff _).mp hconj).2 x
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hnum
  refine (eq_div_iff hden_ne).mpr ?_
  rw [wilsonRawWeight_apply, show Complex.Gamma (a + Complex.I * (x : ℂ)) *
      Complex.Gamma (b + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ)) *
      Complex.Gamma (d + Complex.I * (x : ℂ)) = Complex.Gamma (a + Complex.I * (x : ℂ)) *
      (Complex.Gamma (b + Complex.I * (x : ℂ)) * (Complex.Gamma (c + Complex.I * (x : ℂ)) *
      Complex.Gamma (d + Complex.I * (x : ℂ)))) by ring,
    norm_div, div_pow, Complex.ofReal_div, ← gamma_two_I_mul_neg x,
    div_mul_cancel₀ _ hden_ne, hnum]
  ring

private lemma wilsonRawWeight_nonneg (a b c d : ℂ) (x : ℝ) : 0 ≤ wilsonRawWeight a b c d x := by
  rw [wilsonRawWeight_apply]; positivity

private lemma wilsonRawWeight_eq_gamma_pair_norm (a b c d : ℂ) (x : ℝ) :
    wilsonRawWeight a b c d x =
      ‖(∏ i : Fin 4, Complex.Gamma (![a, b, c, d] i + Complex.I * (x : ℂ)) *
          Complex.Gamma (![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c,
            starRingEnd ℂ d] i - Complex.I * (x : ℂ))) /
        (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
          Complex.Gamma (-2 * Complex.I * (x : ℂ)))‖ := by
  have hc (u : ℂ) : ‖Complex.Gamma (u + Complex.I * (x : ℂ))‖ ^ 2 =
      ‖Complex.Gamma (u + Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ u - Complex.I * (x : ℂ))‖ := by
    have h : starRingEnd ℂ u - Complex.I * (x : ℂ) =
        starRingEnd ℂ (u + Complex.I * (x : ℂ)) := by apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [norm_mul, h, Complex.Gamma_conj, Complex.norm_conj, sq]
  have h2 : ‖Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 =
      ‖Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ))‖ := by
    rw [gamma_two_I_mul_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [wilsonRawWeight_apply, norm_div, div_pow, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow,
    mul_pow, hc a, hc b, hc c, hc d, h2, ← norm_mul, ← norm_mul, ← norm_mul, ← norm_div]
  simp [Fin.prod_univ_four]

private lemma continuousAt_gamma_add_mul_I {w : ℂ} (hw : 0 < w.re) (s x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + (s : ℂ) * Complex.I * (t : ℂ))) x :=
  (Complex.analyticAt_Gamma fun m hm ↦ by
    have hre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)

private lemma continuousAt_gamma_two_I_mul {s x : ℝ} (hs : s ≠ 0) (hx : x ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma ((s : ℂ) * Complex.I * (t : ℂ))) x :=
  (Complex.analyticAt_Gamma fun m hm ↦ by
    have him : s * x = 0 := by simpa using congrArg Complex.im hm
    rcases mul_eq_zero.mp him with rfl | rfl <;> contradiction).continuousAt.comp (by fun_prop)

private lemma measurable_wilsonRawWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    Measurable (wilsonRawWeight a b c d) := by
  refine ContinuousOn.measurable_of_countable_compl (s := ({(0 : ℝ)}ᶜ)) (fun x hx ↦ ?_)
    (by simp)
  have hx0 : x ≠ 0 := by simpa using hx
  have hγ (u : ℂ) (hu : 0 < u.re) :
      ContinuousAt (fun t : ℝ ↦ Complex.Gamma (u + Complex.I * (t : ℂ))) x := by
    simpa using continuousAt_gamma_add_mul_I hu 1 x
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  rw [wilsonRawWeight_def]
  exact (((((hγ a ha).mul (hγ b hb)).mul (hγ c hc)).mul (hγ d hd)).div
    (by simpa using continuousAt_gamma_two_I_mul two_ne_zero hx0)
    h2ne).norm.pow 2 |>.continuousWithinAt

/-- Polynomial-moment integrability of `wilsonRawWeight a b c d` on `(0, ∞)` whenever
`0 < a.re, b.re, c.re, d.re`. -/
theorem integrableOn_Ioi_pow_mul_wilsonRawWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (N : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ N * wilsonRawWeight a b c d x) (Set.Ioi 0) volume := by
  let δ := min a.re (min b.re (min c.re d.re))
  let M := max ‖a‖ (max ‖b‖ (max ‖c‖ ‖d‖))
  obtain ⟨C, _, P, hbd⟩ := exists_gamma_pair_weight_bound (k := 4) (by decide : 3 ≤ 4)
    (lt_min ha (lt_min hb (lt_min hc hd)) : 0 < δ) (M := M)
  refine ((integrableOn_Ioi_one_add_pow_mul_exp_neg Real.pi_pos (N + P)).const_mul C).mono'
    (((continuous_id.pow N).measurable.mul
      (measurable_wilsonRawWeight ha hb hc hd)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hw₁ : ∀ i : Fin 4, δ ≤ (![a, b, c, d] i).re ∧ ‖![a, b, c, d] i‖ ≤ M := fun i ↦ by
    fin_cases i <;> simp [δ, M, min_le_iff, le_max_iff]
  have hw₂ : ∀ i : Fin 4,
      δ ≤ (![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c, starRingEnd ℂ d] i).re ∧
        ‖![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c, starRingEnd ℂ d] i‖ ≤ M :=
    fun i ↦ by fin_cases i <;> simp [δ, M, min_le_iff, le_max_iff]
  have hwt := hbd ![a, b, c, d]
    ![starRingEnd ℂ a, starRingEnd ℂ b, starRingEnd ℂ c, starRingEnd ℂ d] hw₁ hw₂ x hx
  rw [← wilsonRawWeight_eq_gamma_pair_norm a b c d x] at hwt
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le N) (wilsonRawWeight_nonneg _ _ _ _ _))]
  calc x ^ N * wilsonRawWeight a b c d x
      ≤ (1 + x) ^ N * (C * (1 + x) ^ P * Real.exp (-Real.pi * x)) :=
        mul_le_mul (pow_le_pow_left₀ hx.le (by linarith) N) hwt
          (wilsonRawWeight_nonneg _ _ _ _ _) (by positivity)
    _ = C * ((1 + x) ^ (N + P) * Real.exp (-Real.pi * x)) := by rw [pow_add]; ring

/-- Integrability of `wilsonRawWeight a b c d` on `(0, ∞)` when `0 < a.re, b.re, c.re, d.re`. -/
theorem integrableOn_Ioi_wilsonRawWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    IntegrableOn (wilsonRawWeight a b c d) (Set.Ioi 0) volume := by
  simpa only [pow_zero, one_mul] using integrableOn_Ioi_pow_mul_wilsonRawWeight ha hb hc hd 0

private lemma exists_wilsonPolyC_uniform_bound {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    ∃ C > 0, ∀ a b c d : ℂ, ‖a‖ ≤ M → ‖b‖ ≤ M → ‖c‖ ≤ M → ‖d‖ ≤ M → ∀ x : ℝ, 0 ≤ x →
      ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ≤ C * (1 + x) ^ (2 * n) := by
  let B : ℝ := 2 ^ n * ((n ! : ℝ) * (1 + (n : ℝ)) ^ (4 * M + n + 1)) *
    ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) ^ 3 * ((1 + M + n) ^ 2) ^ n
  refine ⟨(n + 1 : ℝ) * B, by positivity, fun a b c d ha hb hc hd x hx ↦ ?_⟩
  rw [eval_wilsonPolyC]; refine (norm_sum_le _ _).trans ?_
  have hpb (w : ℂ) {r : ℕ} (hr : r ≤ n) {K : ℝ} (hKw : ‖w‖ ≤ K) (hKM : 0 ≤ K) :
      ‖(ascPochhammer ℂ r).eval w‖ ≤ (n ! : ℝ) * (1 + (n : ℝ)) ^ K :=
    (Hypergeometric.norm_ascPochhammer_le w r).trans (mul_le_mul
      (Nat.cast_le.mpr (Nat.factorial_le hr))
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hKw).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hr 1) hKM))
      (by positivity) (by positivity))
  refine (sum_le_sum fun j hj ↦ (?_ : _ ≤ B * (1 + x) ^ (2 * n))).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have htop := hpb ((n : ℂ) + a + b + c + d - 1) hjn (K := 4 * M + n + 1)
    ((norm_sub_le _ _).trans (by
      have := norm_add_le ((n : ℂ) + a + b + c) d; have := norm_add_le ((n : ℂ) + a + b) c
      have := norm_add_le ((n : ℂ) + a) b; have := norm_add_le (n : ℂ) a
      rw [norm_one, Complex.norm_natCast] at *; linarith)) (by positivity)
  have hpoch (u v : ℂ) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
      ‖(ascPochhammer ℂ (n - j)).eval (u + v + (j : ℂ))‖ ≤
        (n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n) :=
    hpb (u + v + (j : ℂ)) (Nat.sub_le n j) (K := 2 * M + n)
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le u v).trans (by linarith)) (by rw [Complex.norm_natCast]; exact_mod_cast hjn)))
      (by positivity)
  have hprod : ‖(wilsonBasisPolyC a j).eval ((x : ℂ) ^ 2)‖ ≤
      ((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n) := by
    rw [eval_wilsonBasisPolyC, norm_prod]
    have hfac : ∀ m ∈ range j,
        ‖(x : ℂ) ^ 2 + (a + (m : ℂ)) ^ 2‖ ≤ (1 + M + n) ^ 2 * (1 + x) ^ 2 := fun m hm ↦ by
      have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr ((mem_range.mp hm).trans_le hjn).le
      have ha_m : ‖a + (m : ℂ)‖ ≤ M + n :=
        (norm_add_le _ _).trans (by rw [Complex.norm_natCast]; linarith)
      have htri : ‖(x : ℂ) ^ 2 + (a + (m : ℂ)) ^ 2‖ ≤ x ^ 2 + (M + n) ^ 2 :=
        (norm_add_le _ _).trans (by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]; gcongr)
      nlinarith [sq_nonneg x, sq_nonneg (M + n)]
    calc ∏ m ∈ range j, ‖(x : ℂ) ^ 2 + (a + (m : ℂ)) ^ 2‖
        ≤ ((1 + M + n) ^ 2 * (1 + x) ^ 2) ^ j :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac).trans_eq
            (by rw [prod_const, card_range])
      _ ≤ ((1 + M + n) ^ 2 * (1 + x) ^ 2) ^ n := pow_le_pow_right₀
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (one_le_pow₀ (by linarith))) hjn
      _ = ((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hch : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
  calc _ ≤ 2 ^ n * ((n ! : ℝ) * (1 + (n : ℝ)) ^ (4 * M + n + 1)) *
          ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) * ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) *
          ((n ! : ℝ) * (1 + (n : ℝ)) ^ (2 * M + n)) *
          (((1 + M + n) ^ 2) ^ n * (1 + x) ^ (2 * n)) := by
        gcongr <;> [exact hpoch a b ha hb; exact hpoch a c ha hc; exact hpoch a d ha hd]
    _ = B * (1 + x) ^ (2 * n) := by dsimp only [B]; ring

private lemma continuous_eval_sq_ofReal (P : ℂ[X]) :
    Continuous (fun x : ℝ ↦ P.eval ((x : ℂ) ^ 2)) :=
  P.continuous.comp (Complex.continuous_ofReal.pow 2)

/-- Weighted $L^2$ membership of `x ↦ W_n(x^2; a, b, c, d)` for `0 < a.re, b.re, c.re, d.re`. -/
theorem memLp_wilsonPolyC_wilsonRawWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)) 2
      ((volume.restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c d x))) := by
  have hcont_p := continuous_eval_sq_ofReal (wilsonPolyC a b c d n)
  refine (memLp_two_iff_integrable_sq_norm hcont_p.aestronglyMeasurable).2 ?_
  have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (wilsonRawWeight a b c d x)) :=
    ENNReal.measurable_ofReal.comp (measurable_wilsonRawWeight ha hb hc hd)
  rw [MeasureTheory.integrable_withDensity_iff hw_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  obtain ⟨C, _, hpoly⟩ := exists_wilsonPolyC_uniform_bound
    ((norm_nonneg a).trans (le_max_left _ _)) n (M := max ‖a‖ (max ‖b‖ (max ‖c‖ ‖d‖)))
  have hpoly' := hpoly a b c d (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hint_sum : ∀ s : Finset ℕ, IntegrableOn
      (fun x : ℝ ↦ ∑ k ∈ s, ((4 * n).choose k : ℝ) * (x ^ k * wilsonRawWeight a b c d x))
      (Set.Ioi 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha_s ih =>
      simp_rw [Finset.sum_insert ha_s]
      exact ((integrableOn_Ioi_pow_mul_wilsonRawWeight ha hb hc hd a).const_mul _).add ih
  have hint1 : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ (4 * n) * wilsonRawWeight a b c d x)
      (Set.Ioi 0) := by
    rw [show (fun x : ℝ ↦ (1 + x) ^ (4 * n) * wilsonRawWeight a b c d x) =
        fun x ↦ ∑ k ∈ range (4 * n + 1),
          ((4 * n).choose k : ℝ) * (x ^ k * wilsonRawWeight a b c d x) by
      ext x; rw [add_comm 1 x, add_pow, sum_mul]; exact sum_congr rfl fun k _ ↦ by simp; ring]
    exact hint_sum _
  refine (hint1.const_mul (C ^ 2)).mono' ((hcont_p.norm.pow 2).measurable.mul
    (ENNReal.measurable_toReal.comp hw_meas) |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [ENNReal.toReal_ofReal (wilsonRawWeight_nonneg _ _ _ _ _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (wilsonRawWeight_nonneg _ _ _ _ _))]
  have hp2 := (pow_le_pow_left₀ (norm_nonneg _) (hpoly' x hx.le) 2).trans_eq
    (by rw [mul_pow, ← pow_mul, show 2 * n * 2 = 4 * n by ring])
  calc ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 * wilsonRawWeight a b c d x
      ≤ (C ^ 2 * (1 + x) ^ (4 * n)) * wilsonRawWeight a b c d x :=
        mul_le_mul_of_nonneg_right hp2 (wilsonRawWeight_nonneg _ _ _ _ _)
    _ = C ^ 2 * ((1 + x) ^ (4 * n) * wilsonRawWeight a b c d x) := by ring

/-! ### 2. Two-Step Analytic Continuation and Conjugate-Pair Wilson Orthogonality `(9.1.2)` -/

private abbrev wHol (a b c d : ℂ) (x : ℝ) : ℂ :=
  (Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (a - Complex.I * (x : ℂ)) *
    Complex.Gamma (b + Complex.I * (x : ℂ)) * Complex.Gamma (b - Complex.I * (x : ℂ)) *
    Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (c - Complex.I * (x : ℂ)) *
    Complex.Gamma (d + Complex.I * (x : ℂ)) * Complex.Gamma (d - Complex.I * (x : ℂ))) /
    (Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)))

private abbrev wNorm (a b c d : ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi : ℂ) * (n ! : ℂ) * (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
    Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
    Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
    Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
    Complex.Gamma (2 * (n : ℂ) + a + b + c + d)

private lemma analyticOnNhd_gamma_comp {U : Set ℂ} (s : ℂ → ℂ)
    (hsre : ∀ z ∈ U, 0 < (s z).re) (hs_ana : AnalyticOnNhd ℂ s U) :
    AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (s z)) U := fun z hz ↦
  (Complex.analyticAt_Gamma fun k h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
    linarith [hsre z hz, Nat.cast_nonneg (α := ℝ) k]).comp (hs_ana z hz)

private lemma wilson_orth_pair_analytic {a₀ b₀ : ℂ} (ha₀ : 0 < a₀.re) (hb₀ : 0 < b₀.re)
    {u : ℝ} (hu : 0 < u) (z₀ : ℂ) (hz₀ : |z₀.re| < u) (m n : ℕ)
    (hreal : ∀ t : ℝ, |t| < u →
      ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC a₀ b₀ ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a₀ b₀ ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) n).eval ((x : ℂ) ^ 2) *
          wHol a₀ b₀ ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) x =
        if m = n then wNorm a₀ b₀ ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) n else 0) :
    ∫ x in Set.Ioi (0 : ℝ),
      (wilsonPolyC a₀ b₀ ((u : ℂ) + z₀) ((u : ℂ) - z₀) m).eval ((x : ℂ) ^ 2) *
        (wilsonPolyC a₀ b₀ ((u : ℂ) + z₀) ((u : ℂ) - z₀) n).eval ((x : ℂ) ^ 2) *
        wHol a₀ b₀ ((u : ℂ) + z₀) ((u : ℂ) - z₀) x =
      if m = n then wNorm a₀ b₀ ((u : ℂ) + z₀) ((u : ℂ) - z₀) n else 0 := by
  let U : Set ℂ := {z : ℂ | |z.re| < u}
  have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_re)
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12 ↦ by
    change |z₁.re| < u at hz₁; change |z₂.re| < u at hz₂; change |(t₁ • z₁ + t₂ • z₂).re| < u
    have hre : |(t₁ • z₁ + t₂ • z₂).re| ≤ t₁ * |z₁.re| + t₂ * |z₂.re| := by
      simpa [abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂] using
        abs_add_le (t₁ * z₁.re) (t₂ * z₂.re)
    rcases eq_or_lt_of_le ht₁ with rfl | _ <;> nlinarith
  let F : ℂ → ℝ → ℂ := fun z x ↦
    (wilsonPolyC a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) m).eval ((x : ℂ) ^ 2) *
      (wilsonPolyC a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) n).eval ((x : ℂ) ^ 2) *
      wHol a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) x
  let G : ℂ → ℂ := fun z ↦ if m = n then wNorm a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) n else 0
  have haP (d : ℕ) : AnalyticOnNhd ℂ (fun w : ℂ ↦ (ascPochhammer ℂ d).eval w) Set.univ := by
    induction d with
    | zero => simp [analyticOnNhd_const]
    | succ d ih =>
      simp_rw [ascPochhammer_succ_eval]; exact ih.mul (analyticOnNhd_id.add analyticOnNhd_const)
  have hpc (d : ℕ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U) :
      AnalyticOnNhd ℂ (fun z ↦ (ascPochhammer ℂ d).eval (g z)) U :=
    (haP d).comp hg fun _ _ ↦ Set.mem_univ _
  have hzp (c : ℂ) : AnalyticOnNhd ℂ (fun z ↦ c + z) U := analyticOnNhd_const.add analyticOnNhd_id
  have hzm (c : ℂ) : AnalyticOnNhd ℂ (fun z ↦ c - z) U := analyticOnNhd_const.sub analyticOnNhd_id
  have hpoly_ana (k : ℕ) (x : ℝ) : AnalyticOnNhd ℂ
      (fun z ↦ (wilsonPolyC a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) k).eval ((x : ℂ) ^ 2)) U := by
    simp_rw [eval_wilsonPolyC]; refine Finset.analyticOnNhd_fun_sum _ fun j _ ↦ ?_
    have h1 : AnalyticOnNhd ℂ (fun z ↦
        (ascPochhammer ℂ j).eval ((k : ℂ) + a₀ + b₀ + ((u : ℂ) + z) + ((u : ℂ) - z) - 1)) U := by
      simp_rw [show ∀ z : ℂ, (k : ℂ) + a₀ + b₀ + ((u : ℂ) + z) + ((u : ℂ) - z) - 1 =
        (k : ℂ) + a₀ + b₀ + 2 * (u : ℂ) - 1 from fun z ↦ by ring]
      exact analyticOnNhd_const
    have h2 : AnalyticOnNhd ℂ (fun z ↦
        (ascPochhammer ℂ (k - j)).eval (a₀ + ((u : ℂ) + z) + (j : ℂ))) U := by
      simp_rw [show ∀ z : ℂ, a₀ + ((u : ℂ) + z) + (j : ℂ) = (a₀ + (u : ℂ) + (j : ℂ)) + z
        from fun z ↦ by ring]
      exact hpc _ (hzp _)
    have h3 : AnalyticOnNhd ℂ (fun z ↦
        (ascPochhammer ℂ (k - j)).eval (a₀ + ((u : ℂ) - z) + (j : ℂ))) U := by
      simp_rw [show ∀ z : ℂ, a₀ + ((u : ℂ) - z) + (j : ℂ) = (a₀ + (u : ℂ) + (j : ℂ)) - z
        from fun z ↦ by ring]
      exact hpc _ (hzm _)
    exact ((((analyticOnNhd_const.mul h1).mul analyticOnNhd_const).mul h2).mul h3).mul
      analyticOnNhd_const
  have hu_pos (z : ℂ) (hz : z ∈ U) : 0 < u + z.re ∧ 0 < u - z.re := by
    have h := abs_lt.mp (show |z.re| < u from hz); exact ⟨by linarith, by linarith⟩
  have hden_ne (x : ℝ) (hx : 0 < x) :
      Complex.Gamma (2 * Complex.I * (x : ℂ)) * Complex.Gamma (-2 * Complex.I * (x : ℂ)) ≠ 0 :=
    mul_ne_zero (by rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.Gamma_add_mul_I_ne_zero (by linarith))
      (by rw [show -2 * Complex.I * (x : ℂ) = 0 + ((-2 * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]; exact Complex.Gamma_add_mul_I_ne_zero (by linarith))
  have hW_ana (x : ℝ) (hx : 0 < x) :
      AnalyticOnNhd ℂ (fun z ↦ wHol a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) x) U := by
    have h1 : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (((u : ℂ) + z) + Complex.I * (x : ℂ))) U :=
      analyticOnNhd_gamma_comp _ (fun z hz ↦ by simpa using (hu_pos z hz).1)
        ((hzp (u : ℂ)).add analyticOnNhd_const)
    have h2 : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (((u : ℂ) + z) - Complex.I * (x : ℂ))) U :=
      analyticOnNhd_gamma_comp _ (fun z hz ↦ by simpa using (hu_pos z hz).1)
        ((hzp (u : ℂ)).sub analyticOnNhd_const)
    have h3 : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (((u : ℂ) - z) + Complex.I * (x : ℂ))) U :=
      analyticOnNhd_gamma_comp _ (fun z hz ↦ by simpa using (hu_pos z hz).2)
        ((hzm (u : ℂ)).add analyticOnNhd_const)
    have h4 : AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (((u : ℂ) - z) - Complex.I * (x : ℂ))) U :=
      analyticOnNhd_gamma_comp _ (fun z hz ↦ by simpa using (hu_pos z hz).2)
        ((hzm (u : ℂ)).sub analyticOnNhd_const)
    exact (((((((analyticOnNhd_const.mul analyticOnNhd_const).mul
      analyticOnNhd_const).mul analyticOnNhd_const).mul h1).mul h2).mul h3).mul h4).div
      analyticOnNhd_const fun _ _ ↦ hden_ne x hx
  have hF_ana (x : ℝ) (hx : 0 < x) : AnalyticOnNhd ℂ (fun z ↦ F z x) U :=
    ((hpoly_ana m x).mul (hpoly_ana n x)).mul (hW_ana x hx)
  have hF_meas (z : ℂ) (hz : z ∈ U) :
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := by
    have hp1 : 0 < ((u : ℂ) + z).re := by simpa using (hu_pos z hz).1
    have hp2 : 0 < ((u : ℂ) - z).re := by simpa using (hu_pos z hz).2
    have hcont_W : ContinuousOn (fun x ↦ wHol a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) x)
        (Set.Ioi (0 : ℝ)) := fun x (hx : 0 < x) ↦ by
      have hγp (w : ℂ) (hw : 0 < w.re) :
          ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_add_mul_I hw 1 x
      have hγm (w : ℂ) (hw : 0 < w.re) :
          ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w - Complex.I * (t : ℂ))) x := by
        simpa [sub_eq_add_neg] using continuousAt_gamma_add_mul_I hw (-1) x
      have h2p : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_two_I_mul two_ne_zero hx.ne'
      have h2m : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (-2 * Complex.I * (t : ℂ))) x := by
        simpa using continuousAt_gamma_two_I_mul (s := -2) (by norm_num) hx.ne'
      exact ((((((((hγp _ ha₀).mul (hγm _ ha₀)).mul (hγp _ hb₀)).mul (hγm _ hb₀)).mul
        (hγp _ hp1)).mul (hγm _ hp1)).mul (hγp _ hp2)).mul (hγm _ hp2)).div
        (h2p.mul h2m) (hden_ne x hx) |>.continuousWithinAt
    exact ((((continuous_eval_sq_ofReal _).continuousOn.mul
      (continuous_eval_sq_ofReal _).continuousOn).mul hcont_W).aestronglyMeasurable
      measurableSet_Ioi)
  have hF_bound (w : ℂ) (hw : w ∈ U) : ∃ r > 0, ∃ bound : ℝ → ℝ,
      Metric.closedBall w r ⊆ U ∧ IntegrableOn bound (Set.Ioi 0) volume ∧
      ∀ z ∈ Metric.closedBall w r, ∀ x : ℝ, 0 < x → ‖F z x‖ ≤ bound x := by
    change |w.re| < u at hw; let r := (u - |w.re|) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hw)
    have hre_cb (z : ℂ) (hz : z ∈ Metric.closedBall w r) : |z.re| ≤ |w.re| + r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - w.re| ≤ r := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm (z - w)).trans hz
      have hadd := abs_add_le (z.re - w.re) w.re
      rw [sub_add_cancel] at hadd; linarith
    have hcl : Metric.closedBall w r ⊆ U := fun z hz ↦ by
      change |z.re| < u; have := hre_cb z hz; dsimp only [r] at *; linarith
    let δ := min (min a₀.re b₀.re) r; let M := max (max ‖a₀‖ ‖b₀‖) (u + ‖w‖ + r)
    have hδ : 0 < δ := lt_min (lt_min ha₀ hb₀) hr
    have hM : 0 ≤ M := le_max_of_le_left (le_max_of_le_left (norm_nonneg a₀))
    obtain ⟨Cm, _, hPm⟩ := exists_wilsonPolyC_uniform_bound hM m
    obtain ⟨Cn, _, hPn⟩ := exists_wilsonPolyC_uniform_bound hM n
    let g : Fin 4 → ℂ → ℂ := fun i z ↦
      match i with | 0 => a₀ | 1 => b₀ | 2 => (u : ℂ) + z | 3 => (u : ℂ) - z
    have hg : ∀ i, ∀ z ∈ Metric.closedBall w r, δ ≤ (g i z).re ∧ ‖g i z‖ ≤ M := fun i z hz ↦ by
      have hre_ge : r ≤ u - |z.re| := by have := hre_cb z hz; dsimp only [r] at *; linarith
      have hre_b := abs_le.mp (le_refl |z.re|)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖w‖ + r := by
        have hadd := norm_add_le (z - w) w
        rw [sub_add_cancel] at hadd; linarith
      have hM_ge : u + (‖w‖ + r) ≤ M := by
        dsimp only [M]; linarith [le_max_right (max ‖a₀‖ ‖b₀‖) (u + ‖w‖ + r)]
      fin_cases i
      · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
          (le_max_left ‖a₀‖ ‖b₀‖).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans (min_le_right _ _),
          (le_max_right ‖a₀‖ ‖b₀‖).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans (by simp [g]; linarith [hre_b.1]),
          ((norm_add_le (u : ℂ) z).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg hu.le]; linarith)).trans hM_ge⟩
      · exact ⟨(min_le_right _ _).trans (by simp [g]; linarith [hre_b.2]),
          ((norm_sub_le (u : ℂ) z).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg hu.le]; linarith)).trans hM_ge⟩
    obtain ⟨Cw, _, P, hWbd⟩ := exists_holomorphic_gamma_weight_bound (k := 4)
      (by decide : 3 ≤ 4) hδ g hg
    refine ⟨r, hr, fun x ↦ (Cm * Cn * Cw) * ((1 + x) ^ (2 * m + 2 * n + P) *
        Real.exp (-Real.pi * x)), hcl,
      (integrableOn_Ioi_one_add_pow_mul_exp_neg Real.pi_pos _).const_mul _, fun z hz x hx ↦ ?_⟩
    have hmz := hPm a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) (hg 0 z hz).2 (hg 1 z hz).2
      (hg 2 z hz).2 (hg 3 z hz).2 x hx.le
    have hnz := hPn a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) (hg 0 z hz).2 (hg 1 z hz).2
      (hg 2 z hz).2 (hg 3 z hz).2 x hx.le
    have hwz : ‖wHol a₀ b₀ ((u : ℂ) + z) ((u : ℂ) - z) x‖ ≤
        Cw * (1 + x) ^ P * Real.exp (-Real.pi * x) := by
      simpa only [wHol, Fin.prod_univ_four, g, mul_assoc] using hWbd z hz x hx
    rw [norm_mul, norm_mul]
    calc _ ≤ (Cm * (1 + x) ^ (2 * m)) * (Cn * (1 + x) ^ (2 * n)) *
            (Cw * (1 + x) ^ P * Real.exp (-Real.pi * x)) := by gcongr
      _ = _ := by dsimp only; rw [pow_add, pow_add]; ring
  have hLHS_ana := analyticOnNhd_setIntegral_Ioi_of_dominated hU_open hF_ana hF_meas hF_bound
  have hG_ana : AnalyticOnNhd ℂ G U := by
    by_cases heq : m = n
    · have hGc (c : ℂ) (hc : ∀ z ∈ U, 0 < (c + z).re) :
          AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (c + z)) U :=
        analyticOnNhd_gamma_comp _ hc (hzp c)
      have hGs (c : ℂ) (hc : ∀ z ∈ U, 0 < (c - z).re) :
          AnalyticOnNhd ℂ (fun z ↦ Complex.Gamma (c - z)) U :=
        analyticOnNhd_gamma_comp _ hc (hzm c)
      have heq_G : G = fun z ↦
          ((2 * Real.pi : ℂ) * (n ! : ℂ) *
            (ascPochhammer ℂ n).eval ((n : ℂ) + a₀ + b₀ + 2 * (u : ℂ) - 1) *
            Complex.Gamma ((n : ℂ) + a₀ + b₀) * Complex.Gamma ((n : ℂ) + 2 * (u : ℂ)) /
            Complex.Gamma (2 * (n : ℂ) + a₀ + b₀ + 2 * (u : ℂ))) *
          Complex.Gamma ((n : ℂ) + a₀ + (u : ℂ) + z) *
          Complex.Gamma ((n : ℂ) + a₀ + (u : ℂ) - z) *
          Complex.Gamma ((n : ℂ) + b₀ + (u : ℂ) + z) *
          Complex.Gamma ((n : ℂ) + b₀ + (u : ℂ) - z) := by
        ext z; simp only [G, heq, ↓reduceIte, wNorm]
        rw [show (n : ℂ) + a₀ + b₀ + ((u : ℂ) + z) + ((u : ℂ) - z) - 1 =
            (n : ℂ) + a₀ + b₀ + 2 * (u : ℂ) - 1 by ring,
          show (n : ℂ) + ((u : ℂ) + z) + ((u : ℂ) - z) = (n : ℂ) + 2 * (u : ℂ) by ring,
          show 2 * (n : ℂ) + a₀ + b₀ + ((u : ℂ) + z) + ((u : ℂ) - z) =
            2 * (n : ℂ) + a₀ + b₀ + 2 * (u : ℂ) by ring,
          show (n : ℂ) + a₀ + ((u : ℂ) + z) = (n : ℂ) + a₀ + (u : ℂ) + z by ring,
          show (n : ℂ) + a₀ + ((u : ℂ) - z) = (n : ℂ) + a₀ + (u : ℂ) - z by ring,
          show (n : ℂ) + b₀ + ((u : ℂ) + z) = (n : ℂ) + b₀ + (u : ℂ) + z by ring,
          show (n : ℂ) + b₀ + ((u : ℂ) - z) = (n : ℂ) + b₀ + (u : ℂ) - z by ring]
        ring
      rw [heq_G]
      exact (((analyticOnNhd_const.mul (hGc _ fun z hz ↦ by
        simpa [add_assoc] using by linarith [(hu_pos z hz).1, ha₀])).mul
        (hGs _ fun z hz ↦ by
          simpa [sub_eq_add_neg, add_assoc] using by linarith [(hu_pos z hz).2, ha₀])).mul
        (hGc _ fun z hz ↦ by
          simpa [add_assoc] using by linarith [(hu_pos z hz).1, hb₀])).mul
        (hGs _ fun z hz ↦ by
          simpa [sub_eq_add_neg, add_assoc] using by linarith [(hu_pos z hz).2, hb₀])
    · simp only [G, heq, ↓reduceIte]; exact analyticOnNhd_const
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (∫ x in Set.Ioi (0 : ℝ), F z x) = G z := by
    rw [Filter.Frequently]; intro hs
    obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let t := min (u / 2) (δ / 2); have ht : 0 < t := lt_min (half_pos hu) (half_pos hδ)
    refine hmem ⟨?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩ (hreal t ?_)
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [abs_of_pos ht]; exact (min_le_left _ _).trans_lt (half_lt_self hu)
  exact (hLHS_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conv.isPreconnected
    (show (0 : ℂ) ∈ U by simpa [U] using hu) hfreq) hz₀

private lemma ofReal_eval_ascPochhammer (u : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (u : ℂ) := by
  change Complex.ofRealHom ((ascPochhammer ℝ n).eval u) = (ascPochhammer ℂ n).eval (u : ℂ)
  rw [← eval_map_apply, ascPochhammer_map]; rfl

private lemma wilsonNorm_symm_eq {a b c d a' b' c' d' : ℂ} (n : ℕ)
    (hm : ({a, b, c, d} : Multiset ℂ) = {a', b', c', d'}) :
    wNorm a b c d n = wNorm a' b' c' d' n :=
  eq_of_symm_quad (fun p q r s ↦ wNorm p q r s n)
    (fun p q r s ↦ by
      simp only [wNorm, show (n : ℂ) + q + p = (n : ℂ) + p + q by ring,
        show 2 * (n : ℂ) + q + p + r + s = 2 * (n : ℂ) + p + q + r + s by ring]; ring)
    (fun p q r s ↦ by
      simp only [wNorm, show (n : ℂ) + p + r + q + s - 1 = (n : ℂ) + p + q + r + s - 1 by ring,
        show (n : ℂ) + r + q = (n : ℂ) + q + r by ring,
        show 2 * (n : ℂ) + p + r + q + s = 2 * (n : ℂ) + p + q + r + s by ring]; ring)
    (fun p q r s ↦ by
      simp only [wNorm, show (n : ℂ) + p + q + s + r - 1 = (n : ℂ) + p + q + r + s - 1 by ring,
        show (n : ℂ) + s + r = (n : ℂ) + r + s by ring,
        show 2 * (n : ℂ) + p + q + s + r = 2 * (n : ℂ) + p + q + r + s by ring]; ring) hm

/-- Step 1 of conjugate-pair Wilson orthogonality: analytic continuation from positive real
parameters to two positive real parameters `(p₁, p₂)` and one conjugate-strip pair
`(u + z₀, u - z₀)` with `|z₀.re| < u`. -/
theorem wilson_orth_one_pair_analytic {p₁ p₂ u : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hu : 0 < u) (z₀ : ℂ) (hz₀ : |z₀.re| < u) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u : ℂ) + z₀) ((u : ℂ) - z₀) n).eval ((x : ℂ) ^ 2) *
          ((Complex.Gamma ((p₁ : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((p₁ : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma ((p₂ : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((p₂ : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) + z₀) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u : ℂ) - z₀) - Complex.I * (x : ℂ))) /
            (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
              Complex.Gamma (-2 * Complex.I * (x : ℂ)))) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) *
          (ascPochhammer ℂ n).eval ((n : ℂ) + (p₁ : ℂ) + (p₂ : ℂ) +
            ((u : ℂ) + z₀) + ((u : ℂ) - z₀) - 1) *
          Complex.Gamma ((n : ℂ) + (p₁ : ℂ) + (p₂ : ℂ)) *
          Complex.Gamma ((n : ℂ) + (p₁ : ℂ) + ((u : ℂ) + z₀)) *
          Complex.Gamma ((n : ℂ) + (p₁ : ℂ) + ((u : ℂ) - z₀)) *
          Complex.Gamma ((n : ℂ) + (p₂ : ℂ) + ((u : ℂ) + z₀)) *
          Complex.Gamma ((n : ℂ) + (p₂ : ℂ) + ((u : ℂ) - z₀)) *
          Complex.Gamma ((n : ℂ) + ((u : ℂ) + z₀) + ((u : ℂ) - z₀)) /
          Complex.Gamma (2 * (n : ℂ) + (p₁ : ℂ) + (p₂ : ℂ) + ((u : ℂ) + z₀) + ((u : ℂ) - z₀))
      else 0 := by
  refine wilson_orth_pair_analytic (by simpa using hp₁) (by simpa using hp₂) hu z₀ hz₀ m n ?_
  intro t ht
  have hut1 : 0 < u + t := by linarith [(abs_lt.mp ht).1]
  have hut2 : 0 < u - t := by linarith [(abs_lt.mp ht).2]
  have hconj_t : IsConjPairMultiset
      ({(p₁ : ℂ), (p₂ : ℂ), ((u + t : ℝ) : ℂ), ((u - t : ℝ) : ℂ)} : Multiset ℂ) := by
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
      isConjPairMultiset_of_real_pos (s := {p₁, p₂, u + t, u - t}) fun r hr ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ ↦ (Polynomial.wilsonPoly p₁ p₂ (u + t) (u - t) m).eval (x ^ 2) *
      (Polynomial.wilsonPoly p₁ p₂ (u + t) (u - t) n).eval (x ^ 2) *
      Polynomial.wilsonWeight p₁ p₂ (u + t) (u - t) x)).symm
  simp only [RCLike.ofReal_eq_complex_ofReal] at hof
  rw [show ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) m).eval
            ((x : ℂ) ^ 2) *
          (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) n).eval
            ((x : ℂ) ^ 2) *
          wHol (p₁ : ℂ) (p₂ : ℂ) ((u : ℂ) + (t : ℂ)) ((u : ℂ) - (t : ℂ)) x =
      (2 * Real.pi : ℂ) * ((∫ x in Set.Ioi (0 : ℝ),
        (Polynomial.wilsonPoly p₁ p₂ (u + t) (u - t) m).eval (x ^ 2) *
          (Polynomial.wilsonPoly p₁ p₂ (u + t) (u - t) n).eval (x ^ 2) *
          Polynomial.wilsonWeight p₁ p₂ (u + t) (u - t) x : ℝ) : ℂ) by
    rw [hof, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hm_c := eval_wilsonPolyC_ofReal_eq_wilsonPoly hp₁ hp₂ hut1 hut2 x m
    have hn_c := eval_wilsonPolyC_ofReal_eq_wilsonPoly hp₁ hp₂ hut1 hut2 x n
    have hw_c := wilsonRawWeight_eq_holomorphic_of_conj hconj_t hx
    rw [wilsonRawWeight_ofReal_eq] at hw_c
    dsimp only [wHol]; push_cast at hm_c hn_c hw_c ⊢; rw [← hm_c, ← hn_c, ← hw_c]; ring]
  split_ifs with heq
  · subst heq; have hG (r : ℝ) : (Real.Gamma r : ℂ) = Complex.Gamma (r : ℂ) :=
      (Complex.Gamma_ofReal r).symm
    rw [Polynomial.integral_Ioi_wilsonPoly_sq hp₁ hp₂ hut1 hut2 m]
    push_cast; rw [ofReal_eval_ascPochhammer, hG, hG, hG, hG, hG, hG, hG]; push_cast; ring
  · rw [Polynomial.integral_Ioi_wilsonPoly_mul_of_ne hp₁ hp₂ hut1 hut2 heq]; simp

/-- Step 2 of conjugate-pair Wilson orthogonality: analytic continuation to two conjugate-strip
pairs `((u₁ + z₁, u₁ - z₁), (u₂ + z₂, u₂ - z₂))` with `|z₁.re| < u₁` and `|z₂.re| < u₂`. -/
theorem wilson_orth_two_pairs_analytic {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (z₁ : ℂ) (hz₁ : |z₁.re| < u₁)
    (hu₂ : 0 < u₂) (z₂ : ℂ) (hz₂ : |z₂.re| < u₂) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + z₂) ((u₂ : ℂ) - z₂) m).eval
            ((x : ℂ) ^ 2) *
          (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + z₂) ((u₂ : ℂ) - z₂) n).eval
            ((x : ℂ) ^ 2) *
          ((Complex.Gamma (((u₁ : ℂ) + z₁) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₁ : ℂ) + z₁) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₁ : ℂ) - z₁) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₁ : ℂ) - z₁) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₂ : ℂ) + z₂) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₂ : ℂ) + z₂) - Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₂ : ℂ) - z₂) + Complex.I * (x : ℂ)) *
            Complex.Gamma (((u₂ : ℂ) - z₂) - Complex.I * (x : ℂ))) /
            (Complex.Gamma (2 * Complex.I * (x : ℂ)) *
              Complex.Gamma (-2 * Complex.I * (x : ℂ)))) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) *
          (ascPochhammer ℂ n).eval ((n : ℂ) + ((u₁ : ℂ) + z₁) + ((u₁ : ℂ) - z₁) +
            ((u₂ : ℂ) + z₂) + ((u₂ : ℂ) - z₂) - 1) *
          Complex.Gamma ((n : ℂ) + ((u₁ : ℂ) + z₁) + ((u₁ : ℂ) - z₁)) *
          Complex.Gamma ((n : ℂ) + ((u₁ : ℂ) + z₁) + ((u₂ : ℂ) + z₂)) *
          Complex.Gamma ((n : ℂ) + ((u₁ : ℂ) + z₁) + ((u₂ : ℂ) - z₂)) *
          Complex.Gamma ((n : ℂ) + ((u₁ : ℂ) - z₁) + ((u₂ : ℂ) + z₂)) *
          Complex.Gamma ((n : ℂ) + ((u₁ : ℂ) - z₁) + ((u₂ : ℂ) - z₂)) *
          Complex.Gamma ((n : ℂ) + ((u₂ : ℂ) + z₂) + ((u₂ : ℂ) - z₂)) /
          Complex.Gamma (2 * (n : ℂ) + ((u₁ : ℂ) + z₁) + ((u₁ : ℂ) - z₁) +
            ((u₂ : ℂ) + z₂) + ((u₂ : ℂ) - z₂))
      else 0 := by
  have h1p : 0 < ((u₁ : ℂ) + z₁).re := by simp; linarith [(abs_lt.mp hz₁).1]
  have h1m : 0 < ((u₁ : ℂ) - z₁).re := by simp; linarith [(abs_lt.mp hz₁).2]
  refine wilson_orth_pair_analytic h1p h1m hu₂ z₂ hz₂ m n fun t ht ↦ ?_
  let p₁ := u₂ + t; let p₂ := u₂ - t
  have hp₁ : 0 < p₁ := by dsimp [p₁]; linarith [(abs_lt.mp ht).1]
  have hp₂ : 0 < p₂ := by dsimp [p₂]; linarith [(abs_lt.mp ht).2]
  have h1 : (u₂ : ℂ) + (t : ℂ) = (p₁ : ℂ) := by dsimp [p₁]; push_cast; rfl
  have h2 : (u₂ : ℂ) - (t : ℂ) = (p₂ : ℂ) := by dsimp [p₂]; push_cast; rfl
  have hms : ({(u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁, (u₂ : ℂ) + (t : ℂ), (u₂ : ℂ) - (t : ℂ)} :
      Multiset ℂ) = {(p₁ : ℂ), (p₂ : ℂ), (u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁} := by
    rw [h1, h2]; exact Multiset.ext.mpr fun w ↦ by
      simp only [Multiset.insert_eq_cons, show ∀ z : ℂ, ({z} : Multiset ℂ) = z ::ₘ 0 from
        fun _ ↦ rfl, Multiset.count_cons, Multiset.count_zero]; ring
  rw [show ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + (t : ℂ))
            ((u₂ : ℂ) - (t : ℂ)) m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + (t : ℂ))
            ((u₂ : ℂ) - (t : ℂ)) n).eval ((x : ℂ) ^ 2) *
          wHol ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + (t : ℂ)) ((u₂ : ℂ) - (t : ℂ)) x =
      ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC (p₁ : ℂ) (p₂ : ℂ) ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) n).eval ((x : ℂ) ^ 2) *
          wHol (p₁ : ℂ) (p₂ : ℂ) ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) x by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [wilsonPolyC_of_multiset_eq hms m, wilsonPolyC_of_multiset_eq hms n, h1, h2]; ring,
    wilson_orth_one_pair_analytic hp₁ hp₂ hu₁ z₁ hz₁ m n]
  split_ifs
  · exact wilsonNorm_symm_eq n hms.symm
  · rfl

private lemma integral_Ioi_wilsonPolyC_mul_conj {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c d x : ℂ) =
      if m = n then wNorm a b c d n else 0 := by
  obtain ⟨hre, hmap⟩ := (isConjPairMultiset_iff _).mp hconj
  obtain ⟨u₁, u₂, z₁, z₂, hu₁, hu₂, hz₁, hz₂, _, _, hquad⟩ :=
    Hypergeometric.exists_conj_pair_quad (hre a (by simp)) (hre b (by simp))
      (hre c (by simp)) (hre d (by simp)) hmap
  have hconj' : IsConjPairMultiset
      ({(u₁ : ℂ) + z₁, (u₁ : ℂ) - z₁, (u₂ : ℂ) + z₂, (u₂ : ℂ) - z₂} : Multiset ℂ) := by
    rwa [← hquad]
  rw [show ∫ x in Set.Ioi (0 : ℝ), (wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c d x : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + z₂) ((u₂ : ℂ) - z₂) m).eval
            ((x : ℂ) ^ 2) *
          (wilsonPolyC ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + z₂) ((u₂ : ℂ) - z₂) n).eval
            ((x : ℂ) ^ 2) *
          wHol ((u₁ : ℂ) + z₁) ((u₁ : ℂ) - z₁) ((u₂ : ℂ) + z₂) ((u₂ : ℂ) - z₂) x by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [wilsonPolyC_of_multiset_eq hquad m, wilsonPolyC_of_multiset_eq hquad n,
      wilsonRawWeight_of_multiset_eq hquad x, wilsonRawWeight_eq_holomorphic_of_conj hconj' hx],
    wilson_orth_two_pairs_analytic hu₁ z₁ hz₁ hu₂ z₂ hz₂ m n]
  split_ifs
  · exact (wilsonNorm_symm_eq n hquad).symm
  · rfl

/-- Orthogonality of Wilson polynomials for distinct degrees under conjugate-pair parameters
(`Koekoek–Lesky–Swarttouw (9.1.2)`). -/
theorem integral_Ioi_wilsonPolyC_mul_of_ne {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonRawWeight a b c d x : ℂ) = 0 := by
  simp only [integral_Ioi_wilsonPolyC_mul_conj hconj m n, hmn, ↓reduceIte]

/-- Diagonal $L^2$ orthogonality norm of Wilson polynomials under conjugate-pair parameters in
pole-free form (`Koekoek–Lesky–Swarttouw (9.1.2)`). -/
theorem integral_Ioi_wilsonPolyC_sq {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonRawWeight a b c d x : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
        (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
        Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
        Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
        Complex.Gamma (2 * (n : ℂ) + a + b + c + d) := by
  simp only [integral_Ioi_wilsonPolyC_mul_conj hconj n n, ↓reduceIte]

/-- Koekoek `(9.1.2)` form of the diagonal Wilson $L^2$ orthogonality norm when
`(n : ℂ) + a + b + c + d ≠ 1` (i.e., `a + b + c + d ≠ 1 ∨ 0 < n`). -/
theorem integral_Ioi_wilsonPolyC_sq_koekoek {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) {n : ℕ}
    (hne : (n : ℂ) + a + b + c + d ≠ 1) :
    ∫ x in Set.Ioi (0 : ℝ),
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonRawWeight a b c d x : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
        Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
        Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
        ((2 * (n : ℂ) + a + b + c + d - 1) *
          Complex.Gamma ((n : ℂ) + a + b + c + d - 1)) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have hS : 0 < a.re + b.re + c.re + d.re := by
    linarith [hre a (by simp), hre b (by simp), hre c (by simp), hre d (by simp)]
  let u := (n : ℂ) + a + b + c + d - 1
  have hu : ∀ m : ℕ, u + (m : ℂ) ≠ 0 := fun m hm ↦ by
    cases m with
    | zero => exact hne (by dsimp [u] at hm; linear_combination hm)
    | succ k =>
      have hr := congrArg Complex.re hm
      simp only [u, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
        Complex.zero_re] at hr
      push_cast at hr; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have hG_eq : Complex.Gamma (2 * (n : ℂ) + a + b + c + d) =
      Complex.Gamma u * (ascPochhammer ℂ n).eval u * (2 * (n : ℂ) + a + b + c + d - 1) := by
    have h1 := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer (u := u) (n := n + 1)
      fun m _ ↦ hu m
    rw [show u + ((n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + a + b + c + d by dsimp [u]; push_cast; ring,
      ascPochhammer_succ_eval, show u + (n : ℂ) = 2 * (n : ℂ) + a + b + c + d - 1 by
        dsimp [u]; ring] at h1
    rw [h1]; ring
  have hGu_ne : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hu m (by linear_combination hm)
  have hP_ne : (ascPochhammer ℂ n).eval u ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero fun m _ ↦ hu m
  have h2n_ne : 2 * (n : ℂ) + a + b + c + d - 1 ≠ 0 := by
    simpa only [show u + (n : ℂ) = 2 * (n : ℂ) + a + b + c + d - 1 by dsimp [u]; ring] using hu n
  rw [integral_Ioi_wilsonPolyC_sq hconj n, show (n : ℂ) + a + b + c + d - 1 = u from rfl, hG_eq]
  field_simp [hGu_ne, hP_ne, h2n_ne]

/-- Norm-squared integral of `W_n(x^2; a, b, c, d)` against `wilsonRawWeight a b c d x` on
`(0, ∞)`. -/
theorem integral_Ioi_norm_wilsonPolyC_sq {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) (n : ℕ) :
    ((∫ x in Set.Ioi (0 : ℝ),
        ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
          wilsonRawWeight a b c d x : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * (n ! : ℂ) *
        (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
        Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
        Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
        Complex.Gamma (2 * (n : ℂ) + a + b + c + d) := by
  have hof := (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ ↦ ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
      wilsonRawWeight a b c d x)).symm
  simp only [RCLike.ofReal_eq_complex_ofReal] at hof
  rw [hof, show (fun x : ℝ ↦ ((‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 *
        wilsonRawWeight a b c d x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c d x : ℂ) by
    ext x; have hconj_s := conj_eval_wilsonPolyC_ofReal hconj (x ^ 2) n
    have hsq : ((‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 : ℝ) : ℂ) =
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; push_cast at hconj_s ⊢; rw [hconj_s]
    rw [Complex.ofReal_mul, hsq], integral_Ioi_wilsonPolyC_sq hconj n]

private lemma measurable_ofReal_wilsonRawWeight {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (wilsonRawWeight a b c d x)) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  exact ENNReal.measurable_ofReal.comp
    (measurable_wilsonRawWeight (hre a (by simp)) (hre b (by simp))
      (hre c (by simp)) (hre d (by simp)))

/-- Orthogonality of `W_m(x^2; a, b, c, d)` and `W_n(x^2; a, b, c, d)` with respect to the
weighted measure on `(0, ∞)` with density `wilsonRawWeight a b c d`. -/
theorem integral_withDensity_wilsonPolyC_mul {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) (m n : ℕ) :
    ∫ x : ℝ,
        (wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c d x))) =
      if m = n then
        (2 * Real.pi : ℂ) * (n ! : ℂ) *
          (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
          Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
          Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
          Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
          Complex.Gamma (2 * (n : ℂ) + a + b + c + d)
      else 0 := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_wilsonRawWeight hconj)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x : ℝ ↦ (ENNReal.ofReal (wilsonRawWeight a b c d x)).toReal •
        ((wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
          (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2))) =
      fun x : ℝ ↦ (wilsonPolyC a b c d m).eval ((x : ℂ) ^ 2) *
        (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c d x : ℂ) by
      ext x
      rw [ENNReal.toReal_ofReal (wilsonRawWeight_nonneg _ _ _ _ _), Complex.real_smul]; ring]
  split_ifs with hmn
  · subst hmn; exact integral_Ioi_wilsonPolyC_sq hconj m
  · exact integral_Ioi_wilsonPolyC_mul_of_ne hconj hmn

/-- Norm-squared integral of `W_n(x^2; a, b, c, d)` with respect to the weighted measure
`(volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c d x))`.
-/
theorem integral_withDensity_norm_wilsonPolyC_sq {a b c d : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, d}) (n : ℕ) :
    ∫ x : ℝ, ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c d x))) =
      2 * Real.pi * (n ! : ℝ) *
        ‖(ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
          Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
          Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
          Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
          Complex.Gamma (2 * (n : ℂ) + a + b + c + d)‖ := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_wilsonRawWeight hconj)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x : ℝ ↦ (ENNReal.ofReal (wilsonRawWeight a b c d x)).toReal •
        ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2) =
      fun x : ℝ ↦ ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 * wilsonRawWeight a b c d x by
      ext x; rw [ENNReal.toReal_ofReal (wilsonRawWeight_nonneg _ _ _ _ _), smul_eq_mul, mul_comm]]
  have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2 * wilsonRawWeight a b c d x :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (wilsonRawWeight_nonneg _ _ _ _ _)
  have hnorm := congrArg norm (integral_Ioi_norm_wilsonPolyC_sq hconj n)
  rw [Complex.norm_real, Real.norm_of_nonneg hnn] at hnorm
  have hrhs : wNorm a b c d n = ((2 * Real.pi : ℂ) * (n ! : ℂ)) *
      ((ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
        Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
        Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
        Complex.Gamma (2 * (n : ℂ) + a + b + c + d)) := by dsimp only [wNorm]; ring
  rw [hnorm]; change ‖wNorm a b c d n‖ = _
  simp only [hrhs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]

/-! ### 3. Weighted $L^2$ Growth Bound and Generating-Function $L^2$ Summability -/

/-- Weighted $L^2$ factorial-power bound for `W_n(x^2; a, b, c, d)`: for conjugate-pair
parameters, there exist `K > 0` and `σ > 0` independent of `n` such that
`∫ ‖W_n(x^2; a, b, c, d)‖^2 dμ ≤ (K * (n!)^3 * (1 + n)^σ)^2`. -/
theorem exists_wilson_l2_bound {a b c d : ℂ} (hconj : IsConjPairMultiset {a, b, c, d}) :
    ∃ K σ : ℝ, 0 < K ∧ 0 < σ ∧ ∀ n : ℕ,
      ∫ x : ℝ, ‖(wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c d x))) ≤
        (K * (n ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ σ) ^ 2 := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have hab : 0 < (a + b).re := by simp; linarith [hre a (by simp), hre b (by simp)]
  have hac : 0 < (a + c).re := by simp; linarith [hre a (by simp), hre c (by simp)]
  have had : 0 < (a + d).re := by simp; linarith [hre a (by simp), hre d (by simp)]
  have hbc : 0 < (b + c).re := by simp; linarith [hre b (by simp), hre c (by simp)]
  have hbd : 0 < (b + d).re := by simp; linarith [hre b (by simp), hre d (by simp)]
  have hcd : 0 < (c + d).re := by simp; linarith [hre c (by simp), hre d (by simp)]
  let S := a + b + c + d
  have hS : 0 < S.re := by
    simp only [S, Complex.add_re]
    linarith [hre a (by simp), hre b (by simp), hre c (by simp), hre d (by simp)]
  let C₀ := 2 * Real.pi * (‖Complex.Gamma S‖⁻¹ * max 1 (S.re⁻¹)) *
    (‖Complex.Gamma (a + b)‖ * ‖Complex.Gamma (a + c)‖ * ‖Complex.Gamma (a + d)‖ *
      ‖Complex.Gamma (b + c)‖ * ‖Complex.Gamma (b + d)‖ * ‖Complex.Gamma (c + d)‖)
  let K := Real.sqrt (max C₀ 1)
  let σ := (‖a + b‖ + ‖a + c‖ + ‖a + d‖ + ‖b + c‖ + ‖b + d‖ + ‖c + d‖ + 2) / 2
  refine ⟨K, σ, Real.sqrt_pos.mpr (by positivity), by positivity, fun n ↦ ?_⟩
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hγ_le (u : ℂ) (hu : 0 < u.re) :
      ‖Complex.Gamma ((n : ℂ) + u)‖ ≤ ‖Complex.Gamma u‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖u‖ := by
    rw [add_comm (n : ℂ) u, Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer
      (fun m _ h0 ↦ by have h := congrArg Complex.re h0; simp at h
                       linarith [Nat.cast_nonneg (α := ℝ) m]), norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Hypergeometric.norm_ascPochhammer_le u n) (norm_nonneg _)
  have hratio_le :
      ‖(ascPochhammer ℂ n).eval ((n : ℂ) + S - 1) / Complex.Gamma (2 * (n : ℂ) + S)‖ ≤
        ‖Complex.Gamma S‖⁻¹ * max 1 (S.re⁻¹) * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, one_div,
        norm_inv, add_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact le_mul_of_one_le_right (inv_nonneg.mpr (norm_nonneg _)) (le_max_left 1 _)
    | succ m =>
      have hG2 := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer (u := S)
        (n := 2 * (m + 1)) fun j _ h0 ↦ by
          have hr := congrArg Complex.re h0; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hsp1 := Hypergeometric.ascPochhammer_eval_add m (m + 2) S
      rw [show m + (m + 2) = 2 * (m + 1) by omega] at hsp1
      have hsp2 := ascPochhammer_succ_eval (m + 1) (S + (m : ℂ))
      have hlin : (1 : ℝ) ≤ ‖S + (m : ℂ) + ((m + 1 : ℕ) : ℂ)‖ :=
        (by simp only [Complex.add_re, Complex.natCast_re]; push_cast
            linarith [Nat.cast_nonneg (α := ℝ) m] :
          (1 : ℝ) ≤ (S + (m : ℂ) + ((m + 1 : ℕ) : ℂ)).re).trans (Complex.re_le_norm _)
      have hrew : (ascPochhammer ℂ (m + 1)).eval (((m + 1 : ℕ) : ℂ) + S - 1) /
            Complex.Gamma (2 * ((m + 1 : ℕ) : ℂ) + S) =
          (Complex.Gamma S)⁻¹ * ((ascPochhammer ℂ m).eval S)⁻¹ *
            (S + (m : ℂ) + ((m + 1 : ℕ) : ℂ))⁻¹ := by
        rw [show 2 * ((m + 1 : ℕ) : ℂ) + S = S + ((2 * (m + 1) : ℕ) : ℂ) by push_cast; ring,
          hG2, hsp1, hsp2, show ((m + 1 : ℕ) : ℂ) + S - 1 = S + (m : ℂ) by push_cast; ring]
        field_simp [Complex.Gamma_ne_zero_of_re_pos hS,
          Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hS m,
          Hypergeometric.ascPochhammer_eval_add_natCast_ne_zero_of_re_pos hS m (m + 1),
          norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hlin)]
      have hm_le : (1 + (m : ℝ)) / (m ! : ℝ) ≤
          (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 / ((m + 1 : ℕ)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          div_le_div_iff₀ (Nat.cast_pos.mpr m.factorial_pos) (by positivity)]
        have hsq : (1 + (m : ℝ)) * ((m : ℝ) + 1) ≤ (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        push_cast at hsq ⊢
        calc (1 + (m : ℝ)) * (((m : ℝ) + 1) * (m ! : ℝ))
            = (1 + (m : ℝ)) * ((m : ℝ) + 1) * (m ! : ℝ) := by ring
          _ ≤ (1 + ((m : ℝ) + 1)) ^ 2 * (m ! : ℝ) := by gcongr
      rw [hrew, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (Hypergeometric.inv_norm_ascPochhammer_le hS m)
        (inv_nonneg.mpr (norm_nonneg (Complex.Gamma S)))) (inv_le_one_of_one_le₀ hlin)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans ?_
      rw [mul_one]
      calc ‖Complex.Gamma S‖⁻¹ * (max 1 (S.re⁻¹) * (1 + (m : ℝ)) / (m ! : ℝ))
          = (‖Complex.Gamma S‖⁻¹ * max 1 (S.re⁻¹)) * ((1 + (m : ℝ)) / (m ! : ℝ)) := by ring
        _ ≤ (‖Complex.Gamma S‖⁻¹ * max 1 (S.re⁻¹)) *
              ((1 + ((m + 1 : ℕ) : ℝ)) ^ 2 / ((m + 1 : ℕ)! : ℝ)) := by gcongr
        _ = _ := by ring
  rw [integral_withDensity_norm_wilsonPolyC_sq hconj n,
    show (ascPochhammer ℂ n).eval ((n : ℂ) + a + b + c + d - 1) *
        Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
        Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
        Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d) /
        Complex.Gamma (2 * (n : ℂ) + a + b + c + d) =
      ((ascPochhammer ℂ n).eval ((n : ℂ) + S - 1) / Complex.Gamma (2 * (n : ℂ) + S)) *
        (Complex.Gamma ((n : ℂ) + a + b) * Complex.Gamma ((n : ℂ) + a + c) *
          Complex.Gamma ((n : ℂ) + a + d) * Complex.Gamma ((n : ℂ) + b + c) *
          Complex.Gamma ((n : ℂ) + b + d) * Complex.Gamma ((n : ℂ) + c + d)) by
      simp only [S, add_assoc]; ring, norm_mul]
  simp only [norm_mul]
  have hnf_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hK2 : C₀ ≤ K ^ 2 := (le_max_left C₀ 1).trans_eq (Real.sq_sqrt (by positivity)).symm
  have hrpow2 : (1 + (n : ℝ)) ^ 2 = (1 + (n : ℝ)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc _ ≤ 2 * Real.pi * (n ! : ℝ) *
          ((‖Complex.Gamma S‖⁻¹ * max 1 (S.re⁻¹) * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ)) *
            ((‖Complex.Gamma (a + b)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + b‖) *
             (‖Complex.Gamma (a + c)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + c‖) *
             (‖Complex.Gamma (a + d)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖a + d‖) *
             (‖Complex.Gamma (b + c)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖b + c‖) *
             (‖Complex.Gamma (b + d)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖b + d‖) *
             (‖Complex.Gamma (c + d)‖ * (n ! : ℝ) * (1 + (n : ℝ)) ^ ‖c + d‖))) := by
        gcongr <;> simpa only [add_assoc] using hγ_le _ ‹_›
    _ = C₀ * (n ! : ℝ) ^ 6 *
          ((1 + (n : ℝ)) ^ (2 : ℝ) * (1 + (n : ℝ)) ^ ‖a + b‖ * (1 + (n : ℝ)) ^ ‖a + c‖ *
            (1 + (n : ℝ)) ^ ‖a + d‖ * (1 + (n : ℝ)) ^ ‖b + c‖ * (1 + (n : ℝ)) ^ ‖b + d‖ *
            (1 + (n : ℝ)) ^ ‖c + d‖) := by
        rw [hrpow2]; dsimp only [C₀]; field_simp [hnf_ne]
    _ = C₀ * (n ! : ℝ) ^ 6 * (1 + (n : ℝ)) ^ (2 * σ) := by
        rw [← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n,
          ← Real.rpow_add h1n, ← Real.rpow_add h1n, ← Real.rpow_add h1n]
        congr 2; dsimp only [σ]; ring
    _ ≤ K ^ 2 * (n ! : ℝ) ^ 6 * (1 + (n : ℝ)) ^ (2 * σ) := by gcongr
    _ = (K * (n ! : ℝ) ^ 3 * (1 + (n : ℝ)) ^ σ) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((1 + (n : ℝ)) ^ σ) 2,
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

/-- Weighted $\ell^1$-$L^2$ summability for the first generalized Wilson generating function
(Corollary 6.1). -/
theorem summable_wilson_genFun_one_l2 {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c d h : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, h}) (hd : 0 < d.re) (hne : a + b + c + d ≠ 1) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ, ‖(wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
            ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
              (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) *
              (k ! : ℂ)) *
          Hypergeometric.generalized
            ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
            ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
          ρ ^ k‖ * s k) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have ha := hre a (by simp); have hb := hre b (by simp)
  have hc := hre c (by simp); have hh := hre h (by simp)
  have hac : 0 < (a + c).re := by simp; linarith
  have hbd : 0 < (b + d).re := by simp; linarith
  have hsd : 0 < (a + b + c + d).re := by simp; linarith
  have hsh : 0 < (a + b + c + h).re := by simp; linarith
  obtain ⟨K, σ, _, _, hbd_l2⟩ := exists_wilson_l2_bound hconj
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ
  let Ksh := max 1 ((a + b + c + h).re⁻¹); let Ksd := max 1 ((a + b + c + d).re⁻¹)
  let Kbd := max 1 ((b + d).re⁻¹); let Kac := max 1 ((a + c).re⁻¹)
  let C₄₃ := Ksh * Ksd * Kbd
  let τ₄₃ := ‖d - h‖ + (1 + ‖a + b + c + d - 1‖) + (1 + (‖a + b‖ + 1)) + (1 + ‖b + c‖)
  have hmaj : Summable (fun m : ℕ ↦ C₄₃ * ((1 + (m : ℝ)) ^ τ₄₃ * ‖ρ‖ ^ m)) :=
    (Hypergeometric.summable_one_add_nat_rpow_mul_pow τ₄₃ hρ).mul_left C₄₃
  let M₁ := ∑' m : ℕ, C₄₃ * ((1 + (m : ℝ)) ^ τ₄₃ * ‖ρ‖ ^ m)
  have hM₁ : 0 ≤ M₁ := tsum_nonneg fun _ ↦ by positivity
  have h43_bd (k : ℕ) : ‖Hypergeometric.generalized
      ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
      ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ‖ ≤ M₁ := by
    let av : Fin 4 → ℂ :=
      ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
    let bv : Fin 3 → ℂ :=
      ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d]
    have hbnr : Hypergeometric.NonResonantLower bv := fun j m ↦ by
      fin_cases j <;> dsimp [bv]
      · rcases Nat.eq_zero_or_pos (k + m) with h0 | hkm
        · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := ⟨by omega, by omega⟩
          simpa using sub_ne_zero.mpr hne
        · intro hm0; have hr := congrArg Complex.re hm0
          simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
            Complex.zero_re] at hr
          have h1 : (1 : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast hkm
          linarith
      · intro hm0; have hr := congrArg Complex.re hm0
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
          sub_zero, Complex.natCast_re, Complex.zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
      · intro hm0; have hr := congrArg Complex.re hm0
        simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    refine (Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl 4) av hbnr
      hρ).norm_le_of_bounded hmaj.hasSum fun m ↦ ?_
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have h1_le : 1 ≤ 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hr1 : ‖(ascPochhammer ℂ m).eval (d - h) / (m ! : ℂ)‖ ≤ (1 + (m : ℝ)) ^ ‖d - h‖ := by
      rw [norm_div, Complex.norm_natCast]
      exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
    have hr4 : ‖(ascPochhammer ℂ m).eval ((k : ℂ) + b + c) /
        (ascPochhammer ℂ m).eval ((k : ℂ) + b + d)‖ ≤ Kbd * (1 + (m : ℝ)) ^ (1 + ‖b + c‖) := by
      simpa only [add_assoc] using
        (Hypergeometric.norm_ascPochhammer_add_div_le hbd (b + c) k m).trans_eq
          (by dsimp [Kbd]; simp only [max_comm])
    have hr23 : ‖((ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) /
          (ascPochhammer ℂ m).eval ((k : ℂ) + a + b + c + d - 1)) *
        ((ascPochhammer ℂ m).eval ((k : ℂ) + a + b) /
          (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h))‖ ≤
        (Ksh * Ksd) *
          ((1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) * (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1))) := by
      cases k with
      | zero =>
        have hp0 := Hypergeometric.ascPochhammer_eval_ne_zero (n := m)
          (u := a + b + c + d - 1) fun j _ ↦ by simpa [bv] using hbnr 0 j
        simp only [Nat.cast_zero, mul_zero, zero_add]; rw [div_self hp0, one_mul]
        have h0 : ‖(ascPochhammer ℂ m).eval (a + b) / (ascPochhammer ℂ m).eval (a + b + c + h)‖ ≤
            Ksh * (1 + (m : ℝ)) ^ (1 + ‖a + b‖) := by
          simpa only [Nat.cast_zero, zero_add, add_assoc] using
            (Hypergeometric.norm_ascPochhammer_add_div_le hsh (a + b) 0 m).trans_eq
              (by dsimp [Ksh]; simp only [max_comm, add_assoc])
        have he1 : 1 ≤ Ksd * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) :=
          one_le_mul_of_one_le_of_one_le (le_max_left _ _)
            (Real.one_le_rpow h1_le (by positivity))
        have hr_exp : (1 + (m : ℝ)) ^ (1 + ‖a + b‖) ≤ (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
        calc _ ≤ 1 * (Ksh * (1 + (m : ℝ)) ^ (1 + ‖a + b‖)) := by simpa only [one_mul] using h0
          _ ≤ (Ksd * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖)) *
                (Ksh * (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1))) :=
              mul_le_mul he1 (mul_le_mul_of_nonneg_left hr_exp (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      | succ r =>
        have hswap : ((ascPochhammer ℂ m).eval (2 * ((r + 1 : ℕ) : ℂ) + a + b + c + d - 1) /
              (ascPochhammer ℂ m).eval (((r + 1 : ℕ) : ℂ) + a + b + c + d - 1)) *
            ((ascPochhammer ℂ m).eval (((r + 1 : ℕ) : ℂ) + a + b) /
              (ascPochhammer ℂ m).eval (2 * ((r + 1 : ℕ) : ℂ) + a + b + c + h)) =
            ((ascPochhammer ℂ m).eval (((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + d - 1)) /
              (ascPochhammer ℂ m).eval (((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + h))) *
            ((ascPochhammer ℂ m).eval ((r : ℂ) + (a + b + 1)) /
              (ascPochhammer ℂ m).eval ((r : ℂ) + (a + b + c + d))) := by
          rw [show ((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + d - 1) =
              2 * ((r + 1 : ℕ) : ℂ) + a + b + c + d - 1 by push_cast; ring,
            show ((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + h) =
              2 * ((r + 1 : ℕ) : ℂ) + a + b + c + h by push_cast; ring,
            show (r : ℂ) + (a + b + 1) = ((r + 1 : ℕ) : ℂ) + a + b by push_cast; ring,
            show (r : ℂ) + (a + b + c + d) = ((r + 1 : ℕ) : ℂ) + a + b + c + d - 1 by
              push_cast; ring, div_mul_div_comm, div_mul_div_comm,
            mul_comm ((ascPochhammer ℂ m).eval (((r + 1 : ℕ) : ℂ) + a + b + c + d - 1))]
        have hb1 : ‖(ascPochhammer ℂ m).eval (((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + d - 1)) /
            (ascPochhammer ℂ m).eval (((2 * (r + 1) : ℕ) : ℂ) + (a + b + c + h))‖ ≤
            Ksh * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) := by
          simpa only [add_assoc] using
            (Hypergeometric.norm_ascPochhammer_add_div_le hsh (a + b + c + d - 1)
              (2 * (r + 1)) m).trans_eq
              (by dsimp [Ksh]; simp only [max_comm, add_assoc])
        have hb2 : ‖(ascPochhammer ℂ m).eval ((r : ℂ) + (a + b + 1)) /
            (ascPochhammer ℂ m).eval ((r : ℂ) + (a + b + c + d))‖ ≤
            Ksd * (1 + (m : ℝ)) ^ (1 + ‖a + b + 1‖) := by
          simpa only [add_assoc] using
            (Hypergeometric.norm_ascPochhammer_add_div_le hsd (a + b + 1) r m).trans_eq
              (by dsimp [Ksd]; simp only [max_comm, add_assoc])
        have hexp : (1 + (m : ℝ)) ^ (1 + ‖a + b + 1‖) ≤ (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1)) :=
          Real.rpow_le_rpow_of_exponent_le h1_le
            (by linarith [norm_add_le (a + b) (1 : ℂ), (norm_one : ‖(1 : ℂ)‖ = 1)])
        rw [hswap, norm_mul]
        exact (mul_le_mul hb1 (hb2.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [av, bv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [show ((ascPochhammer ℂ m).eval (d - h) *
          (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ m).eval ((k : ℂ) + a + b) *
          (ascPochhammer ℂ m).eval ((k : ℂ) + b + c)) /
        ((m ! : ℂ) * ((ascPochhammer ℂ m).eval ((k : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h) *
          (ascPochhammer ℂ m).eval ((k : ℂ) + b + d))) * ρ ^ m =
      ((ascPochhammer ℂ m).eval (d - h) / (m ! : ℂ)) *
        (((ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) /
            (ascPochhammer ℂ m).eval ((k : ℂ) + a + b + c + d - 1)) *
          ((ascPochhammer ℂ m).eval ((k : ℂ) + a + b) /
            (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h))) *
        ((ascPochhammer ℂ m).eval ((k : ℂ) + b + c) /
          (ascPochhammer ℂ m).eval ((k : ℂ) + b + d)) * ρ ^ m by ring,
      norm_mul, norm_mul, norm_mul, norm_pow]
    calc _ ≤ (1 + (m : ℝ)) ^ ‖d - h‖ * ((Ksh * Ksd) *
              ((1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) * (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1)))) *
            (Kbd * (1 + (m : ℝ)) ^ (1 + ‖b + c‖)) * ‖ρ‖ ^ m := by gcongr
      _ = C₄₃ * ((1 + (m : ℝ)) ^ ‖d - h‖ * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) *
            (1 + (m : ℝ)) ^ (1 + (‖a + b‖ + 1)) * (1 + (m : ℝ)) ^ (1 + ‖b + c‖) * ‖ρ‖ ^ m) := by
          dsimp [C₄₃]; ring
      _ = _ := by rw [← Real.rpow_add h1m, ← Real.rpow_add h1m, ← Real.rpow_add h1m]
  refine ⟨s, fun k ↦ by positivity, hbd_l2, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_pow
      (σ + 3 + ‖a + b + c + d‖) hρ).mul_left (K * Ksh * Kac * Kbd * M₁))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsh_bd := norm_poch_shift_ratio_le (u₁ := a + b + c + d) hsh k
  have hac_inv := Hypergeometric.inv_norm_ascPochhammer_le hac k
  have hbd_inv := Hypergeometric.inv_norm_ascPochhammer_le hbd k
  rw [show (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
        ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
          (ascPochhammer ℂ k).eval (a + c) * (ascPochhammer ℂ k).eval (b + d) * (k ! : ℂ)) *
        Hypergeometric.generalized
          ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
          ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ * ρ ^ k =
      ((ascPochhammer ℂ k).eval ((k : ℂ) + (a + b + c + d) - 1) /
          (ascPochhammer ℂ k).eval ((k : ℂ) + (a + b + c + h) - 1)) *
        (((ascPochhammer ℂ k).eval (a + c))⁻¹ * ((ascPochhammer ℂ k).eval (b + d))⁻¹ *
          (k ! : ℂ)⁻¹) *
        Hypergeometric.generalized
          ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
          ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
        ρ ^ k by simp only [add_assoc]; ring]
  simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  calc _ ≤ (Ksh * (1 + (k : ℝ)) ^ (1 + ‖a + b + c + d‖)) *
          ((Kac * (1 + (k : ℝ)) / (k ! : ℝ)) * (Kbd * (1 + (k : ℝ)) / (k ! : ℝ)) * (k ! : ℝ)⁻¹) *
          M₁ * ‖ρ‖ ^ k * (K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ) := by gcongr; exact h43_bd k
    _ = (K * Ksh * Kac * Kbd * M₁) * (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 + ‖a + b + c + d‖) *
          (1 + (k : ℝ)) ^ (2 : ℝ)) * ‖ρ‖ ^ k) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hk_ne]
    _ = _ := by
        rw [← Real.rpow_add h1k, ← Real.rpow_add h1k,
          show σ + (1 + ‖a + b + c + d‖) + 2 = σ + 3 + ‖a + b + c + d‖ by ring]

/-- Weighted $\ell^1$-$L^2$ summability for the second generalized Wilson generating function
(Corollary 6.2). -/
theorem summable_wilson_genFun_two_l2 {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c d h : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, h}) (hd : 0 < d.re) :
    ∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
      (∀ k : ℕ,
        ∫ x : ℝ, ‖(wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))) ≤ (s k) ^ 2) ∧
      Summable (fun k : ℕ ↦
        ‖(ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ k).eval (a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
            (ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) *
            (ascPochhammer ℂ k).eval (a + d) * (k ! : ℂ)) *
          Hypergeometric.generalized
            ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
            ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ *
          ρ ^ k‖ * s k) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have ha := hre a (by simp); have hb := hre b (by simp)
  have hc := hre c (by simp); have hh := hre h (by simp)
  have hab : 0 < (a + b).re := by simp; linarith
  have hac : 0 < (a + c).re := by simp; linarith
  have had : 0 < (a + d).re := by simp; linarith
  have hsh : 0 < (a + b + c + h).re := by simp; linarith
  obtain ⟨K, σ, _, _, hbd_l2⟩ := exists_wilson_l2_bound hconj
  let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ
  let Ksh := max 1 ((a + b + c + h).re⁻¹); let Kad := max 1 ((a + d).re⁻¹)
  let Kab := max 1 ((a + b).re⁻¹); let Kac := max 1 ((a + c).re⁻¹)
  let C₃₂ := Ksh * Kad
  let τ₃₂ := (1 + ‖a + b + c + d - 1‖) + ‖d - h‖ + (1 + ‖b + c‖)
  have hmaj : Summable (fun m : ℕ ↦ C₃₂ * ((1 + (m : ℝ)) ^ τ₃₂ * ‖ρ‖ ^ m)) :=
    (Hypergeometric.summable_one_add_nat_rpow_mul_pow τ₃₂ hρ).mul_left C₃₂
  let M₂ := ∑' m : ℕ, C₃₂ * ((1 + (m : ℝ)) ^ τ₃₂ * ‖ρ‖ ^ m)
  have hM₂ : 0 ≤ M₂ := tsum_nonneg fun _ ↦ by positivity
  have h32_bd (k : ℕ) : ‖Hypergeometric.generalized
      ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
      ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ‖ ≤ M₂ := by
    let av : Fin 3 → ℂ := ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
    let bv : Fin 2 → ℂ := ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)]
    have hbnr : Hypergeometric.NonResonantLower bv := fun j m ↦ by
      fin_cases j <;> dsimp [bv] <;> intro hm0 <;> have hr := congrArg Complex.re hm0 <;>
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
          sub_zero, Complex.natCast_re, Complex.zero_re] at hr <;>
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    refine (Hypergeometric.hasSum_generalized_of_norm_lt_one (le_refl 3) av hbnr
      hρ).norm_le_of_bounded hmaj.hasSum fun m ↦ ?_
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have hb1 : ‖(ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) /
        (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h)‖ ≤
        Ksh * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) := by
      have h1 := Hypergeometric.norm_ascPochhammer_add_div_le hsh (a + b + c + d - 1) (2 * k) m
      rw [show ((2 * k : ℕ) : ℂ) + (a + b + c + d - 1) = 2 * (k : ℂ) + a + b + c + d - 1 by
          push_cast; ring,
        show ((2 * k : ℕ) : ℂ) + (a + b + c + h) = 2 * (k : ℂ) + a + b + c + h by
          push_cast; ring, max_comm] at h1
      exact h1
    have hb2 : ‖(ascPochhammer ℂ m).eval (d - h) / (m ! : ℂ)‖ ≤ (1 + (m : ℝ)) ^ ‖d - h‖ := by
      rw [norm_div, Complex.norm_natCast]
      exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
    have hb3 : ‖(ascPochhammer ℂ m).eval ((k : ℂ) + b + c) /
        (ascPochhammer ℂ m).eval (a + d + (k : ℂ))‖ ≤ Kad * (1 + (m : ℝ)) ^ (1 + ‖b + c‖) := by
      simpa only [add_assoc, add_comm (a + d) (k : ℂ)] using
        (Hypergeometric.norm_ascPochhammer_add_div_le had (b + c) k m).trans_eq
          (by dsimp [Kad]; simp only [max_comm])
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [av, bv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [show ((ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ m).eval (d - h) * (ascPochhammer ℂ m).eval ((k : ℂ) + b + c)) /
        ((m ! : ℂ) * ((ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h) *
          (ascPochhammer ℂ m).eval (a + d + (k : ℂ)))) * ρ ^ m =
      ((ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + d - 1) /
          (ascPochhammer ℂ m).eval (2 * (k : ℂ) + a + b + c + h)) *
        ((ascPochhammer ℂ m).eval (d - h) / (m ! : ℂ)) *
        ((ascPochhammer ℂ m).eval ((k : ℂ) + b + c) /
          (ascPochhammer ℂ m).eval (a + d + (k : ℂ))) * ρ ^ m by ring,
      norm_mul, norm_mul, norm_mul, norm_pow]
    calc _ ≤ (Ksh * (1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖)) *
            (1 + (m : ℝ)) ^ ‖d - h‖ * (Kad * (1 + (m : ℝ)) ^ (1 + ‖b + c‖)) * ‖ρ‖ ^ m := by gcongr
      _ = C₃₂ * (((1 + (m : ℝ)) ^ (1 + ‖a + b + c + d - 1‖) * (1 + (m : ℝ)) ^ ‖d - h‖ *
            (1 + (m : ℝ)) ^ (1 + ‖b + c‖)) * ‖ρ‖ ^ m) := by dsimp [C₃₂]; ring
      _ = _ := by rw [← Real.rpow_add h1m, ← Real.rpow_add h1m]
  refine ⟨s, fun k ↦ by positivity, hbd_l2, Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) ((Hypergeometric.summable_one_add_nat_rpow_mul_pow
      (σ + 4 + ‖a + b + c + d‖ + ‖a + b + c + d - 1‖) hρ).mul_left
      (K * Ksh * Kab * Kac * Kad * M₂))⟩
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsh_bd := norm_poch_shift_ratio_le (u₁ := a + b + c + d) hsh k
  have hs_bd : ‖(ascPochhammer ℂ k).eval (a + b + c + d - 1) / (k ! : ℂ)‖ ≤
      (1 + (k : ℝ)) ^ ‖a + b + c + d - 1‖ := by
    rw [norm_div, Complex.norm_natCast]
    exact Hypergeometric.norm_ascPochhammer_div_factorial_le _ _
  have hab_inv := Hypergeometric.inv_norm_ascPochhammer_le hab k
  have hac_inv := Hypergeometric.inv_norm_ascPochhammer_le hac k
  have had_inv := Hypergeometric.inv_norm_ascPochhammer_le had k
  rw [show (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
        (ascPochhammer ℂ k).eval (a + b + c + d - 1) /
      ((ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
        (ascPochhammer ℂ k).eval (a + b) * (ascPochhammer ℂ k).eval (a + c) *
        (ascPochhammer ℂ k).eval (a + d) * (k ! : ℂ)) *
      Hypergeometric.generalized
        ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
        ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ * ρ ^ k =
    ((ascPochhammer ℂ k).eval ((k : ℂ) + (a + b + c + d) - 1) /
        (ascPochhammer ℂ k).eval ((k : ℂ) + (a + b + c + h) - 1)) *
      ((ascPochhammer ℂ k).eval (a + b + c + d - 1) / (k ! : ℂ)) *
      (((ascPochhammer ℂ k).eval (a + b))⁻¹ * ((ascPochhammer ℂ k).eval (a + c))⁻¹ *
        ((ascPochhammer ℂ k).eval (a + d))⁻¹) *
      Hypergeometric.generalized
        ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
        ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ * ρ ^ k by
      simp only [add_assoc]; ring]
  simp only [norm_mul, norm_inv, norm_pow]
  calc _ ≤ (Ksh * (1 + (k : ℝ)) ^ (1 + ‖a + b + c + d‖)) * (1 + (k : ℝ)) ^ ‖a + b + c + d - 1‖ *
          ((Kab * (1 + (k : ℝ)) / (k ! : ℝ)) * (Kac * (1 + (k : ℝ)) / (k ! : ℝ)) *
            (Kad * (1 + (k : ℝ)) / (k ! : ℝ))) * M₂ * ‖ρ‖ ^ k *
          (K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ) := by gcongr; exact h32_bd k
    _ = (K * Ksh * Kab * Kac * Kad * M₂) *
          (((1 + (k : ℝ)) ^ σ * (1 + (k : ℝ)) ^ (1 + ‖a + b + c + d‖) *
            (1 + (k : ℝ)) ^ ‖a + b + c + d - 1‖ * (1 + (k : ℝ)) ^ (3 : ℝ)) * ‖ρ‖ ^ k) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hk_ne]
    _ = _ := by
        rw [← Real.rpow_add h1k, ← Real.rpow_add h1k, ← Real.rpow_add h1k,
          show σ + (1 + ‖a + b + c + d‖) + ‖a + b + c + d - 1‖ + 3 =
            σ + 4 + ‖a + b + c + d‖ + ‖a + b + c + d - 1‖ by ring]

end Papers.arxiv_1405_1918

end
