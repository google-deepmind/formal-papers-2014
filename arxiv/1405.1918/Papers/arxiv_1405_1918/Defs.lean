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

public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousDualHahn
public import PaperLib.Analysis.OrthogonalPolynomials.ContinuousHahn
public import PaperLib.Analysis.OrthogonalPolynomials.Wilson.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PochhammerBounds
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SlitContinuation

/-!
# Shared Definitions for Higher Continuous Askey-Scheme Generating Functions (`arXiv:1405.1918`)

Defines the complex-parameter Wilson polynomial carrier, the conjugate-pair parameter predicate for
complex multisets in the open right half-plane, and the continuous orthogonality weight functions
and Meixner–Pollaczek auxiliary radius/argument conventions used across `arXiv:1405.1918` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».IsConjPairMultiset`: predicate that every element of a complex
  multiset has positive real part and the multiset is invariant under complex conjugation.
* `Papers.«arxiv-1405.1918».wilsonPolyC`: pole-free complex-parameter Wilson polynomial
  $W_n(X; a, b, c, d) \in \mathbb{C}[X]$, bridged to `Polynomial.wilsonPoly` for real parameters
  and to `Hypergeometric.terminating4F3One` / `Hypergeometric.generalized` when $(a+b)_n, (a+c)_n,
  (a+d)_n \neq 0$.
* `Papers.«arxiv-1405.1918».wilsonRawWeight`, `Papers.«arxiv-1405.1918».cdhRawWeight`,
  `Papers.«arxiv-1405.1918».chRawWeight`: unnormalized continuous weight densities matching
  Section 6 of `arXiv:1405.1918` (the Meixner–Pollaczek weight is reused directly via
  `Polynomial.meixnerPollaczekWeight`).
* `Papers.«arxiv-1405.1918».MpRadiusCond`, `Papers.«arxiv-1405.1918».mpTildeRho`: the
  Meixner–Pollaczek convergence condition Eq. (5.5) and transformed generating variable
  $\tilde{\rho}$ from Section 5 of `arXiv:1405.1918`.

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v1`):
  * Section 2 (L300–305): complex Wilson polynomial $W_n(x^2; a, b, c, d)$ (`wilsonPolyC`).
  * Section 3 (L476–481): continuous dual Hahn polynomial $S_n(x^2; a, b, c)$ reused via
    `Polynomial.continuousDualHahnPoly`.
  * Section 4 (L753–760): continuous Hahn polynomial $p_n(x; a, b, \bar{a}, \bar{b})$ reused via
    `Polynomial.continuousHahnPoly`.
  * Section 5 (L1066–1077): `MpRadiusCond` (Eq. (5.5)) and `mpTildeRho`.
  * Section 6 (L1225–1228, L1330, L1405, L1475): `wilsonRawWeight` (Eq. (6.1)),
    `cdhRawWeight`, `chRawWeight`, and `Polynomial.meixnerPollaczekWeight`.

## Formalization notes

See `Papers/arxiv-1405.1918/README.md` for statement discrepancies in downstream sections.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Finset MeasureTheory Polynomial Set
open scoped Nat

/-! ### 1. Conjugate-Pair Parameter Predicate -/

/-- A complex multiset `s` has positive real parts with non-real entries occurring in complex
conjugate pairs if every `z ∈ s` satisfies `0 < z.re` and `s.map (starRingEnd ℂ) = s`. -/
def IsConjPairMultiset (s : Multiset ℂ) : Prop :=
  (∀ z ∈ s, 0 < z.re) ∧ s.map (starRingEnd ℂ) = s

theorem isConjPairMultiset_def (s : Multiset ℂ) :
    IsConjPairMultiset s ↔ (∀ z ∈ s, 0 < z.re) ∧ s.map (starRingEnd ℂ) = s := by
  rfl

@[simp, grind =]
theorem isConjPairMultiset_iff (s : Multiset ℂ) :
    IsConjPairMultiset s ↔ (∀ z ∈ s, 0 < z.re) ∧ s.map (starRingEnd ℂ) = s := by
  rfl

/-- Any multiset of positive real numbers coerced to `ℂ` satisfies `IsConjPairMultiset`. -/
theorem isConjPairMultiset_of_real_pos {s : Multiset ℝ} (hs : ∀ r ∈ s, 0 < r) :
    IsConjPairMultiset (s.map Complex.ofReal) := by
  rw [isConjPairMultiset_iff]
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
    simpa using hs r hr
  · rw [Multiset.map_map]
    have hfn : (starRingEnd ℂ ∘ Complex.ofReal) = Complex.ofReal := by
      funext r
      exact Complex.conj_ofReal r
    rw [hfn]

/-- Concrete 4-element conjugate-pair multiset witness `{1 + i, 1 - i, 2, 3}`. -/
theorem isConjPairMultiset_quad_witness :
    IsConjPairMultiset ({1 + Complex.I, 1 - Complex.I, (2 : ℂ), (3 : ℂ)} : Multiset ℂ) := by
  rw [isConjPairMultiset_iff]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num
  · have h1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by
      simp [map_add, Complex.conj_I, sub_eq_add_neg]
    have h2 : starRingEnd ℂ (1 - Complex.I) = 1 + Complex.I := by
      simp [map_sub, Complex.conj_I, sub_neg_eq_add]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h1, h2,
      map_ofNat]
    exact (Multiset.cons_swap (1 + Complex.I) (1 - Complex.I) _).symm

/-! ### 2. Complex-Parameter Wilson Polynomials -/

/-- Complex Wilson basis polynomial $\prod_{m=0}^{j-1} (X + (a + m)^2) \in \mathbb{C}[X]$. -/
def wilsonBasisPolyC (a : ℂ) (j : ℕ) : ℂ[X] :=
  ∏ m ∈ range j, (X + C ((a + (m : ℂ)) ^ 2))

theorem wilsonBasisPolyC_def (a : ℂ) (j : ℕ) :
    wilsonBasisPolyC a j = ∏ m ∈ range j, (X + C ((a + (m : ℂ)) ^ 2)) := by
  rfl

@[simp, grind =]
theorem wilsonBasisPolyC_zero (a : ℂ) : wilsonBasisPolyC a 0 = 1 := by
  simp [wilsonBasisPolyC]

@[simp, grind =]
theorem wilsonBasisPolyC_succ (a : ℂ) (j : ℕ) :
    wilsonBasisPolyC a (j + 1) = wilsonBasisPolyC a j * (X + C ((a + (j : ℂ)) ^ 2)) := by
  rw [wilsonBasisPolyC, prod_range_succ, ← wilsonBasisPolyC]

@[simp, grind =]
theorem eval_wilsonBasisPolyC (a : ℂ) (j : ℕ) (y : ℂ) :
    (wilsonBasisPolyC a j).eval y = ∏ m ∈ range j, (y + (a + (m : ℂ)) ^ 2) := by
  induction j with
  | zero => simp
  | succ j ih => simp [wilsonBasisPolyC_succ, ih, prod_range_succ]

/-- Evaluating `wilsonBasisPolyC a j` at `z ^ 2` factors as `(a + i z)_j (a - i z)_j`. -/
theorem eval_wilsonBasisPolyC_sq (a z : ℂ) (j : ℕ) :
    (wilsonBasisPolyC a j).eval (z ^ 2) =
      (ascPochhammer ℂ j).eval (a + Complex.I * z) *
        (ascPochhammer ℂ j).eval (a - Complex.I * z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [wilsonBasisPolyC_succ, eval_mul, eval_add, eval_X, eval_C, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hfactor : z ^ 2 + (a + (j : ℂ)) ^ 2 =
        (a + Complex.I * z + (j : ℂ)) * (a - Complex.I * z + (j : ℂ)) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (z ^ 2) * hI
    rw [hfactor]
    ring

/-- Compatibility of `wilsonBasisPolyC` with real `Polynomial.wilsonBasisPoly`. -/
theorem map_ofReal_wilsonBasisPoly (a : ℝ) (j : ℕ) :
    (Polynomial.wilsonBasisPoly a j).map (algebraMap ℝ ℂ) = wilsonBasisPolyC (a : ℂ) j := by
  rw [Polynomial.wilsonBasisPoly_def, wilsonBasisPolyC_def, Polynomial.map_prod]
  refine prod_congr rfl fun m _ ↦ ?_
  simp

/-- Pole-free complex-parameter Wilson polynomial $W_n(X; a, b, c, d) \in \mathbb{C}[X]$
(Koekoek–Lesky–Swarttouw `(9.1.1)`):
$$W_n(X; a, b, c, d) = \sum_{j=0}^n \binom{n}{j} (-1)^j (n + a + b + c + d - 1)_j
  (a + b + j)_{n - j} (a + c + j)_{n - j} (a + d + j)_{n - j}
  \prod_{m=0}^{j-1} (X + (a + m)^2).$$ -/
def wilsonPolyC (a b c d : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ range (n + 1),
    C ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
        (ascPochhammer ℂ j).eval ((n : ℂ) + a + b + c + d - 1) *
        (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
        (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
        (ascPochhammer ℂ (n - j)).eval (a + d + (j : ℂ))) *
      wilsonBasisPolyC a j

theorem wilsonPolyC_def (a b c d : ℂ) (n : ℕ) :
    wilsonPolyC a b c d n =
      ∑ j ∈ range (n + 1),
        C ((n.choose j : ℂ) * (-1 : ℂ) ^ j *
            (ascPochhammer ℂ j).eval ((n : ℂ) + a + b + c + d - 1) *
            (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
            (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
            (ascPochhammer ℂ (n - j)).eval (a + d + (j : ℂ))) *
          wilsonBasisPolyC a j := by
  rfl

@[simp, grind =]
theorem wilsonPolyC_zero (a b c d : ℂ) : wilsonPolyC a b c d 0 = 1 := by
  simp [wilsonPolyC]

/-- Pointwise evaluation of `wilsonPolyC a b c d n` at `y : ℂ`. -/
theorem eval_wilsonPolyC (a b c d y : ℂ) (n : ℕ) :
    (wilsonPolyC a b c d n).eval y =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (-1 : ℂ) ^ j *
          (ascPochhammer ℂ j).eval ((n : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval (a + d + (j : ℂ)) *
          (wilsonBasisPolyC a j).eval y := by
  rw [wilsonPolyC_def, ← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C]

/-- Pointwise evaluation of `wilsonPolyC a b c d n` at `z ^ 2`. -/
theorem eval_wilsonPolyC_sq (a b c d z : ℂ) (n : ℕ) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (-1 : ℂ) ^ j *
          (ascPochhammer ℂ j).eval ((n : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ (n - j)).eval (a + b + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval (a + c + (j : ℂ)) *
          (ascPochhammer ℂ (n - j)).eval (a + d + (j : ℂ)) *
          ((ascPochhammer ℂ j).eval (a + Complex.I * z) *
            (ascPochhammer ℂ j).eval (a - Complex.I * z)) := by
  rw [eval_wilsonPolyC]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_wilsonBasisPolyC_sq]

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n j : ℕ) :
    (ascPochhammer R j).eval (-(n : R)) = (-1 : R) ^ j * (j ! : R) * (n.choose j : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_split_of_le {R : Type*} [CommSemiring R] (w : R) {j n : ℕ}
    (hj : j ≤ n) :
    (ascPochhammer R j).eval w * (ascPochhammer R (n - j)).eval (w + (j : R)) =
      (ascPochhammer R n).eval w := by
  have h := congrArg (eval w) (ascPochhammer_mul R j (n - j))
  rw [Nat.add_sub_of_le hj, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
  exact h

private lemma ofReal_eval_ascPochhammer (u : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (u : ℂ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast
    rfl

/-- Terminating `${}_4F_3(1)` representation of `wilsonPolyC` when `(a + b)_n`, `(a + c)_n`, and
`(a + d)_n` are nonzero. -/
theorem eval_wilsonPolyC_sq_eq_terminating4F3One (a b c d z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (had : (ascPochhammer ℂ n).eval (a + d) ≠ 0) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
        (ascPochhammer ℂ n).eval (a + d) *
        Hypergeometric.terminating4F3One n ((n : ℂ) + a + b + c + d - 1)
          (a + Complex.I * z) (a - Complex.I * z) (a + b) (a + c) (a + d) := by
  rw [eval_wilsonPolyC_sq, Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsb := ascPochhammer_eval_split_of_le (a + b) hjn
  have hsc := ascPochhammer_eval_split_of_le (a + c) hjn
  have hsd := ascPochhammer_eval_split_of_le (a + d) hjn
  have hbj : (ascPochhammer ℂ j).eval (a + b) ≠ 0 := left_ne_zero_of_mul (hsb.symm ▸ hab)
  have hcj : (ascPochhammer ℂ j).eval (a + c) ≠ 0 := left_ne_zero_of_mul (hsc.symm ▸ hac)
  have hdj : (ascPochhammer ℂ j).eval (a + d) ≠ 0 := left_ne_zero_of_mul (hsd.symm ▸ had)
  have hjf : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [ascPochhammer_eval_neg_natCast_eq, ← hsb, ← hsc, ← hsd]
  field_simp [hbj, hcj, hdj, hjf]

/-- Full `Hypergeometric.generalized` `${}_4F_3(1)` representation of `wilsonPolyC` when
`(a + b)_n`, `(a + c)_n`, and `(a + d)_n` are nonzero. -/
theorem eval_wilsonPolyC_sq_eq_generalized (a b c d z : ℂ) (n : ℕ)
    (hab : (ascPochhammer ℂ n).eval (a + b) ≠ 0)
    (hac : (ascPochhammer ℂ n).eval (a + c) ≠ 0)
    (had : (ascPochhammer ℂ n).eval (a + d) ≠ 0) :
    (wilsonPolyC a b c d n).eval (z ^ 2) =
      (ascPochhammer ℂ n).eval (a + b) * (ascPochhammer ℂ n).eval (a + c) *
        (ascPochhammer ℂ n).eval (a + d) *
        Hypergeometric.generalized
          ![-(n : ℂ), (n : ℂ) + a + b + c + d - 1, a + Complex.I * z, a - Complex.I * z]
          ![a + b, a + c, a + d] 1 := by
  rw [eval_wilsonPolyC_sq_eq_terminating4F3One a b c d z n hab hac had,
    Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

/-- Compatibility of `wilsonPolyC` with `Polynomial.wilsonPoly` for positive real parameters. -/
theorem eval_wilsonPolyC_ofReal_eq_wilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (x : ℝ) (n : ℕ) :
    (wilsonPolyC (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) n).eval ((x : ℂ) ^ 2) =
      (((Polynomial.wilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) := by
  have hab : (ascPochhammer ℂ n).eval ((a : ℂ) + (b : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp; linarith) n
  have hac : (ascPochhammer ℂ n).eval ((a : ℂ) + (c : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp; linarith) n
  have had : (ascPochhammer ℂ n).eval ((a : ℂ) + (d : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp; linarith) n
  rw [eval_wilsonPolyC_sq_eq_terminating4F3One _ _ _ _ _ n hab hac had,
    Polynomial.wilsonPoly_def, eval_mul, eval_C, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Polynomial.eval_normalizedWilsonPoly_eq_terminating4F3One,
    ofReal_eval_ascPochhammer (a + b) n, ofReal_eval_ascPochhammer (a + c) n,
    ofReal_eval_ascPochhammer (a + d) n]
  push_cast
  rfl

/-! ### 3. Unnormalized Section 6 Weight Functions and Meixner–Pollaczek Conventions -/

/-- Unnormalized Wilson weight function Eq. (6.1) (`higher.tex:1227`):
$$w(x; a, b, c, d) = \left|\frac{\Gamma(a + i x)\,\Gamma(b + i x)\,\Gamma(c + i x)\,\Gamma(d + i x)}
  {\Gamma(2 i x)}\right|^2.$$ -/
def wilsonRawWeight (a b c d : ℂ) (x : ℝ) : ℝ :=
  ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
      Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (d + Complex.I * (x : ℂ)) /
      Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2

theorem wilsonRawWeight_def (a b c d : ℂ) :
    wilsonRawWeight a b c d = fun x : ℝ ↦
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
          Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (d + Complex.I * (x : ℂ)) /
          Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem wilsonRawWeight_apply (a b c d : ℂ) (x : ℝ) :
    wilsonRawWeight a b c d x =
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
          Complex.Gamma (c + Complex.I * (x : ℂ)) * Complex.Gamma (d + Complex.I * (x : ℂ)) /
          Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

/-- Bridge between `wilsonRawWeight` for real parameters and `2 * π * Polynomial.wilsonWeight`. -/
theorem wilsonRawWeight_ofReal_eq (a b c d x : ℝ) :
    wilsonRawWeight (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) x =
      2 * Real.pi * Polynomial.wilsonWeight a b c d x := by
  rw [wilsonRawWeight_apply, Polynomial.wilsonWeight_def]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcomm (r : ℝ) : (r : ℂ) + Complex.I * (x : ℂ) = (r : ℂ) + (x : ℂ) * Complex.I := by ring
  have h2x : 2 * Complex.I * (x : ℂ) = 2 * (x : ℂ) * Complex.I := by ring
  rw [hcomm a, hcomm b, hcomm c, hcomm d, h2x]
  field_simp [hpi]

/-- Unnormalized continuous dual Hahn weight function (`higher.tex:1330–1331`):
$$w_{\mathrm{CDH}}(x; a, b, c) =
  \left|\frac{\Gamma(a + i x)\,\Gamma(b + i x)\,\Gamma(c + i x)}{\Gamma(2 i x)}\right|^2.$$ -/
def cdhRawWeight (a b c : ℂ) (x : ℝ) : ℝ :=
  ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
      Complex.Gamma (c + Complex.I * (x : ℂ)) /
      Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2

theorem cdhRawWeight_def (a b c : ℂ) :
    cdhRawWeight a b c = fun x : ℝ ↦
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
          Complex.Gamma (c + Complex.I * (x : ℂ)) /
          Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem cdhRawWeight_apply (a b c : ℂ) (x : ℝ) :
    cdhRawWeight a b c x =
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
          Complex.Gamma (c + Complex.I * (x : ℂ)) /
          Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

/-- Unnormalized continuous Hahn weight function (`higher.tex:1405, 1439`):
$$w_{\mathrm{CH}}(x; a, c) = |\Gamma(a + i x)\,\Gamma(c + i x)|^2.$$ -/
def chRawWeight (a c : ℂ) (x : ℝ) : ℝ :=
  ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ))‖ ^ 2

theorem chRawWeight_def (a c : ℂ) :
    chRawWeight a c = fun x : ℝ ↦
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem chRawWeight_apply (a c : ℂ) (x : ℝ) :
    chRawWeight a c x =
      ‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ))‖ ^ 2 := by
  rfl

/-- The Meixner–Pollaczek radius condition Eq. (5.5) (`higher.tex:1067`):
$$|\rho|\,(\sin \phi + |\sin(\psi - \phi)|) < \sin \psi.$$ -/
def MpRadiusCond (phi psi : ℝ) (ρ : ℂ) : Prop :=
  ‖ρ‖ * (Real.sin phi + |Real.sin (psi - phi)|) < Real.sin psi

theorem mpRadiusCond_def (phi psi : ℝ) (ρ : ℂ) :
    MpRadiusCond phi psi ρ ↔ ‖ρ‖ * (Real.sin phi + |Real.sin (psi - phi)|) < Real.sin psi := by
  rfl

@[simp, grind =]
theorem mpRadiusCond_iff (phi psi : ℝ) (ρ : ℂ) :
    MpRadiusCond phi psi ρ ↔ ‖ρ‖ * (Real.sin phi + |Real.sin (psi - phi)|) < Real.sin psi := by
  rfl

/-- Under `phi ∈ (0, π)` and `MpRadiusCond phi psi ρ`, we automatically have `‖ρ‖ < 1`. -/
theorem norm_lt_one_of_mpRadiusCond {phi psi : ℝ} (hphi : phi ∈ Set.Ioo 0 Real.pi)
    {ρ : ℂ} (hρ : MpRadiusCond phi psi ρ) : ‖ρ‖ < 1 := by
  rw [mpRadiusCond_iff] at hρ
  have hsin_psi : Real.sin psi ≤ Real.sin phi + |Real.sin (psi - phi)| := by
    have hadd : psi = (psi - phi) + phi := by ring
    have hsin_eq :
        Real.sin psi =
          Real.sin (psi - phi) * Real.cos phi + Real.cos (psi - phi) * Real.sin phi := by
      conv_lhs => rw [hadd]
      exact Real.sin_add (psi - phi) phi
    have hc1 : |Real.cos phi| ≤ 1 := Real.abs_cos_le_one phi
    have hc2 : Real.cos (psi - phi) ≤ 1 := Real.cos_le_one (psi - phi)
    have hsphi : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hphi
    have h1 : Real.sin (psi - phi) * Real.cos phi ≤ |Real.sin (psi - phi)| := by
      calc Real.sin (psi - phi) * Real.cos phi
          ≤ |Real.sin (psi - phi) * Real.cos phi| := le_abs_self _
        _ = |Real.sin (psi - phi)| * |Real.cos phi| := abs_mul _ _
        _ ≤ |Real.sin (psi - phi)| * 1 :=
            mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
        _ = |Real.sin (psi - phi)| := mul_one _
    have h2 : Real.cos (psi - phi) * Real.sin phi ≤ Real.sin phi := by
      nlinarith
    linarith
  have hpos : 0 < Real.sin phi + |Real.sin (psi - phi)| :=
    add_pos_of_pos_of_nonneg (Real.sin_pos_of_mem_Ioo hphi) (abs_nonneg _)
  have hlt :
      ‖ρ‖ * (Real.sin phi + |Real.sin (psi - phi)|) <
        1 * (Real.sin phi + |Real.sin (psi - phi)|) := by
    linarith
  exact lt_of_mul_lt_mul_right hlt hpos.le

/-- Transformed generating parameter
$\tilde{\rho} = \frac{\rho \sin\phi}{\sin\psi - \rho \sin(\psi - \phi)}$
(`higher.tex:1076, 1480`). -/
def mpTildeRho (phi psi : ℝ) (ρ : ℂ) : ℂ :=
  ρ * (Real.sin phi : ℂ) / ((Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ))

theorem mpTildeRho_def (phi psi : ℝ) (ρ : ℂ) :
    mpTildeRho phi psi ρ =
      ρ * (Real.sin phi : ℂ) / ((Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ)) := by
  rfl

@[simp, grind =]
theorem mpTildeRho_apply (phi psi : ℝ) (ρ : ℂ) :
    mpTildeRho phi psi ρ =
      ρ * (Real.sin phi : ℂ) / ((Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ)) := by
  rfl

/-- Under `phi, psi ∈ (0, π)` and `MpRadiusCond phi psi ρ`, the denominator of `mpTildeRho` is
nonzero and `‖mpTildeRho phi psi ρ‖ < 1`. -/
theorem norm_mpTildeRho_lt_one {phi psi : ℝ} (hphi : phi ∈ Set.Ioo 0 Real.pi)
    (hpsi : psi ∈ Set.Ioo 0 Real.pi) {ρ : ℂ} (hρ : MpRadiusCond phi psi ρ) :
    (Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ) ≠ 0 ∧ ‖mpTildeRho phi psi ρ‖ < 1 := by
  rw [mpRadiusCond_iff] at hρ
  have hsphi : 0 < Real.sin phi := Real.sin_pos_of_mem_Ioo hphi
  have hspsi : 0 < Real.sin psi := Real.sin_pos_of_mem_Ioo hpsi
  have hsub : Real.sin psi - ‖ρ‖ * |Real.sin (psi - phi)| > ‖ρ‖ * Real.sin phi := by linarith
  have hden_pos : 0 < Real.sin psi - ‖ρ‖ * |Real.sin (psi - phi)| := by
    have : 0 ≤ ‖ρ‖ * Real.sin phi := mul_nonneg (norm_nonneg ρ) hsphi.le
    linarith
  have hden_norm : Real.sin psi - ‖ρ‖ * |Real.sin (psi - phi)| ≤
      ‖(Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ)‖ := by
    have htri := norm_sub_norm_le (Real.sin psi : ℂ) (ρ * (Real.sin (psi - phi) : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspsi, norm_mul] at htri
    exact htri
  have hden_ne : (Real.sin psi : ℂ) - ρ * (Real.sin (psi - phi) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_norm
    linarith
  refine ⟨hden_ne, ?_⟩
  rw [mpTildeRho_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsphi,
    div_lt_one (lt_of_lt_of_le hden_pos hden_norm)]
  exact lt_of_lt_of_le hsub hden_norm

end Papers.arxiv_1405_1918

end
