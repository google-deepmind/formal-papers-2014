module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Sadeghi, "Cauchy's Equations and Ulam's
   Problem", arXiv:1406.1979v1, https://arxiv.org/abs/1406.1979v1. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_1979.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 3: Superstability of the Cauchy Additive Functional Equation on Semigroups

Formalizes Section 3 (Theorem 3.1 and Corollary 3.2) of
`arXiv:1406.1979v1`, including explicit proofs that the standing hypotheses
of Theorem 3.1 and Corollary 3.2 are mutually contradictory (unsatisfiable), the resulting
vacuous verbatim statements, and non-vacuous sharp repairs.

## Formalization notes

- In Theorem 3.1 and Corollary 3.2, the hypotheses
  `|f(x * y) - f x - f y| ≤ φ x y`, `|f x| ≤ ψ x`, `ψ (x * p) ≤ ψ x`, `Re(f p) > 0`, and
  `∑_{m=0}^∞ φ(p, p^{m+1}) < ∞` are mutually contradictory: `ψ (x * p) ≤ ψ x` forces
  `|f(p^{n+1})| ≤ ψ p`, whereas the summable defect forces `Re(f(p^{n+1})) ≥ (n+1) Re(f p) - C → ∞`.
- Moreover, Section 3 defines `\widehat{ℂ} = {z ∈ ℂ | -π < arg(z) ≤ π}`, which equals
  all of `ℂ` (save `0` if restricted) and on which `Complex.exp` is `2πi`-periodic rather than
  injective.
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Topology

section SemigroupPowers

/-- Semigroup positive power `p^{n + 1}` defined without requiring an identity element. -/
@[expose]
def sgPowSucc {S : Type*} [Mul S] (p : S) : ℕ → S
  | 0 => p
  | n + 1 => sgPowSucc p n * p

@[simp]
theorem sgPowSucc_zero {S : Type*} [Mul S] (p : S) : sgPowSucc p 0 = p := rfl

@[simp]
theorem sgPowSucc_succ {S : Type*} [Mul S] (p : S) (n : ℕ) :
    sgPowSucc p (n + 1) = sgPowSucc p n * p := rfl

/-- The set `f(S)^+ = {p ∈ S | 0 < (f p).re}` from `main.tex` L1230-1231. -/
def posReLocus {S : Type*} (f : S → ℂ) : Set S :=
  {p : S | 0 < (f p).re}

@[simp]
theorem mem_posReLocus_iff {S : Type*} {f : S → ℂ} {p : S} :
    p ∈ posReLocus f ↔ 0 < (f p).re := Iff.rfl

/-- Principal argument domain `\widehat{ℂ} = {z ∈ ℂ | -π < arg(z) ≤ π}` (`main.tex` L1225). -/
def principalArgDomain : Set ℂ :=
  {z : ℂ | -Real.pi < Complex.arg z ∧ Complex.arg z ≤ Real.pi}

@[simp]
theorem mem_principalArgDomain (z : ℂ) : z ∈ principalArgDomain :=
  ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

theorem not_injOn_exp_principalArgDomain : ¬ Set.InjOn Complex.exp principalArgDomain := by
  intro hinj
  have h0 : (0 : ℂ) ∈ principalArgDomain := mem_principalArgDomain 0
  have h2 : (2 * Real.pi * Complex.I) ∈ principalArgDomain := mem_principalArgDomain _
  have heq : Complex.exp 0 = Complex.exp (2 * Real.pi * Complex.I) := by
    simp [Complex.exp_two_pi_mul_I]
  have hne : (0 : ℂ) ≠ 2 * Real.pi * Complex.I := by
    intro h
    have him := congr_arg Complex.im h
    simp [Real.pi_ne_zero] at him
  exact hne (hinj h0 h2 heq)

end SemigroupPowers

section Theorem41AndCorollary410

private lemma sgPowSucc_norm_sub_le {S : Type*} [CommSemigroup S] (f : S → ℂ)
    (φ : S → S → ℝ) (hφ : ∀ x y : S, ‖f (x * y) - f x - f y‖ ≤ φ x y) (p : S) (n : ℕ) :
    ‖f (sgPowSucc p n) - ((n + 1 : ℂ) * f p)‖ ≤
      ∑ m ∈ Finset.range n, φ p (sgPowSucc p m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : sgPowSucc p (n + 1) = p * sgPowSucc p n := by
      rw [sgPowSucc_succ, mul_comm]
    have hdecomp : f (sgPowSucc p (n + 1)) - (((n + 1 : ℕ) + 1 : ℂ) * f p) =
        (f (p * sgPowSucc p n) - f p - f (sgPowSucc p n)) +
          (f (sgPowSucc p n) - ((n + 1 : ℂ) * f p)) := by
      rw [hcomm]; push_cast; ring
    rw [hdecomp, Finset.sum_range_succ]
    exact (norm_add_le _ _).trans ((add_le_add (hφ p (sgPowSucc p n)) ih).trans_eq (add_comm _ _))

private lemma sgPowSucc_psi_le {S : Type*} [Mul S] (ψ : S → ℝ) (p : S)
    (hdec : ∀ x : S, ψ (x * p) ≤ ψ x) (n : ℕ) : ψ (sgPowSucc p n) ≤ ψ p := by
  induction n with
  | zero => simp
  | succ n ih => exact (hdec (sgPowSucc p n)).trans ih

/-- **Unsatisfiability of Theorem 4.1 hypotheses** (`main.tex` L1235-1249): no commutative
semigroup `S`, function `f : S → ℂ`, controls `φ, ψ`, and `p ∈ f(S)^+` can jointly satisfy
`|f(x * y) - f x - f y| ≤ φ x y`, `|f x| ≤ ψ x`, `ψ (x * p) ≤ ψ x`, and
`∑_{m=0}^∞ φ(p, p^{m+1}) < ∞`. -/
theorem thm_4_1_hypotheses_unsatisfiable {S : Type*} [CommSemigroup S]
    (f : S → ℂ) (φ : S → S → ℝ) (ψ : S → ℝ)
    (hφ : ∀ x y : S, ‖f (x * y) - f x - f y‖ ≤ φ x y)
    (hψ : ∀ x : S, ‖f x‖ ≤ ψ x)
    {p : S} (hp : p ∈ posReLocus f)
    (hsum : Summable (fun m : ℕ ↦ φ p (sgPowSucc p m)))
    (hdec : ∀ x : S, ψ (x * p) ≤ ψ x) : False := by
  have hp_pos : 0 < (f p).re := hp
  have hφ_nn : ∀ m : ℕ, 0 ≤ φ p (sgPowSucc p m) := fun m ↦
    (norm_nonneg _).trans (hφ p (sgPowSucc p m))
  let C : ℝ := ∑' m : ℕ, φ p (sgPowSucc p m)
  obtain ⟨N, hN⟩ := exists_nat_gt ((ψ p + C) / (f p).re)
  have h1 : ‖((N + 1 : ℂ) * f p) - f (sgPowSucc p N)‖ ≤ C := by
    rw [norm_sub_rev]
    refine (sgPowSucc_norm_sub_le f φ hφ p N).trans ?_
    exact hsum.sum_le_tsum (Finset.range N) (fun m _ ↦ hφ_nn m)
  have hre : ((N + 1 : ℝ) * (f p).re) - (f (sgPowSucc p N)).re ≤ C := by
    have hle : (((N + 1 : ℂ) * f p - f (sgPowSucc p N)).re) ≤ C :=
      (Complex.re_le_norm _).trans h1
    have hre_eq : (((N + 1 : ℂ) * f p - f (sgPowSucc p N)).re) =
        (N + 1 : ℝ) * (f p).re - (f (sgPowSucc p N)).re := by
      simp [Complex.sub_re, Complex.mul_re]
    linarith
  have hbd : (f (sgPowSucc p N)).re ≤ ψ p :=
    (Complex.re_le_norm _).trans ((hψ (sgPowSucc p N)).trans (sgPowSucc_psi_le ψ p hdec N))
  have hmul : (N + 1 : ℝ) * (f p).re ≤ ψ p + C := by linarith
  have hlt : ψ p + C < (N : ℝ) * (f p).re := (div_lt_iff₀ hp_pos).mp hN
  linarith

/-- **Verbatim Theorem 4.1** (`main.tex` L1235-1249, `\label{4.1,4.2,4.3,4.4}`): holds vacuously
because its standing hypotheses are contradictory (`thm_4_1_hypotheses_unsatisfiable`). -/
theorem thm_4_1_additive_superstability_verbatim {S : Type*} [CommSemigroup S]
    (f : S → ℂ) (φ : S → S → ℝ) (ψ : S → ℝ)
    (hφ : ∀ x y : S, ‖f (x * y) - f x - f y‖ ≤ φ x y)
    (hψ : ∀ x : S, ‖f x‖ ≤ ψ x)
    {p : S} (hp : p ∈ posReLocus f)
    (hsum : Summable (fun m : ℕ ↦ φ p (sgPowSucc p m)))
    (hdec : ∀ x : S, ψ (x * p) ≤ ψ x) :
    ∀ x y : S, f (x * y) = f x + f y :=
  False.elim (thm_4_1_hypotheses_unsatisfiable f φ ψ hφ hψ hp hsum hdec)

/-- **Unsatisfiability of Corollary 4.10 hypotheses** (`main.tex` L1361-1378): no multiplicative
subsemigroup `S` of `ℝ`, `L : S → ℝ`, `φ, ψ`, and `p ∈ S` with `L p ≠ 0` can satisfy the
stated inequalities and summability condition. -/
theorem cor_4_10_hypotheses_unsatisfiable {S : Subsemigroup ℝ}
    (L : S → ℝ) (φ : S → S → ℝ) (ψ : S → ℝ)
    (hφ : ∀ x y : S, |L (x * y) - L x - L y| ≤ φ x y)
    (hψ : ∀ x : S, |L x| ≤ ψ x)
    {p : S} (hp : L p ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ φ p (sgPowSucc p m)))
    (hdec : ∀ x : S, ψ (x * p) ≤ ψ x) : False := by
  let sgn : ℝ := if 0 < L p then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  let f : S → ℂ := fun x ↦ ((sgn * L x : ℝ) : ℂ)
  have hf_φ : ∀ x y : S, ‖f (x * y) - f x - f y‖ ≤ φ x y := fun x y ↦ by
    have hnorm : ‖f (x * y) - f x - f y‖ = |L (x * y) - L x - L y| := by
      dsimp [f]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show sgn * L (x * y) - sgn * L x - sgn * L y = sgn * (L (x * y) - L x - L y) by ring,
        abs_mul, hsgn_abs, one_mul]
    exact hnorm ▸ hφ x y
  have hf_ψ : ∀ x : S, ‖f x‖ ≤ ψ x := fun x ↦ by
    dsimp [f]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]
    exact hψ x
  have hfp : p ∈ posReLocus f := by
    rw [mem_posReLocus_iff]
    change 0 < ((sgn * L p : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    dsimp [sgn]
    split_ifs with h
    · simpa using h
    · have hlt : L p < 0 := lt_of_le_of_ne (not_lt.mp h) hp
      linarith
  exact thm_4_1_hypotheses_unsatisfiable f φ ψ hf_φ hf_ψ hfp hsum hdec

/-- **Verbatim Corollary 4.10** (`main.tex` L1361-1378, `\label{4.10}`): holds vacuously
because its standing hypotheses are contradictory (`cor_4_10_hypotheses_unsatisfiable`). -/
theorem cor_4_10_logarithmic_superstability_verbatim {S : Subsemigroup ℝ}
    (L : S → ℝ) (φ : S → S → ℝ) (ψ : S → ℝ)
    (hφ : ∀ x y : S, |L (x * y) - L x - L y| ≤ φ x y)
    (hψ : ∀ x : S, |L x| ≤ ψ x)
    {p : S} (hp : L p ≠ 0)
    (hsum : Summable (fun m : ℕ ↦ φ p (sgPowSucc p m)))
    (hdec : ∀ x : S, ψ (x * p) ≤ ψ x) :
    ∀ x y : S, L (x * y) = L x + L y :=
  False.elim (cor_4_10_hypotheses_unsatisfiable L φ ψ hφ hψ hp hsum hdec)

end Theorem41AndCorollary410

section SharpRepairs

/-- Sharp exponential-reduction repair of Theorem 4.1: if `f : S → ℂ` lies in the strip
`|Im(f x)| < π / 3` (where `exp(f(x*y)) = exp(f x + f y)` implies `f(x*y) = f x + f y`) and
`exp ∘ f` satisfies the multiplicative stability bound with control `Φ` having an unbounded set
`(exp ∘ f)(N_{exp ∘ f, Φ})` and uniform `y`-bound `∀ y, ⨅ a ∈ N, Φ a y / (‖exp (f a)‖ - 1) = 0`,
then `f` is additive. -/
theorem thm_4_1_exponential_strip_repair {S : Type*} [CommSemigroup S]
    (f : S → ℂ) (hstrip : ∀ x : S, |(f x).im| < Real.pi / 3)
    (Φ : S → S → ℝ)
    (hΦ : ∀ x y : S, ‖Complex.exp (f (x * y)) - Complex.exp (f x) * Complex.exp (f y)‖ ≤ Φ x y)
    (hzero : ∀ y : S, (⨅ a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ},
      Φ a.1 y / (‖Complex.exp (f a.1)‖ - 1)) = 0)
    (hne : (superstabSet (Complex.exp ∘ f) Φ).Nonempty) :
    ∀ x y : S, f (x * y) = f x + f y := by
  have hexp_eq : ∀ x y : S, Complex.exp (f (x * y)) = Complex.exp (f x) * Complex.exp (f y) := by
    have hΦ_nn : ∀ x y, 0 ≤ Φ x y := fun x y ↦ (norm_nonneg _).trans (hΦ x y)
    -- Take the fixed-point limit of exp ∘ f along any a ∈ N_{exp ∘ f, Φ}
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨hg1, hdec⟩ := (mem_superstabSet_iff).mp ha₀
    -- Use Theorem 3.3 directly by showing the limit T equals exp ∘ f
    have hstep : ∀ (a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ}) (y : S) (n : ℕ),
        ‖Complex.exp (f (y * sgPowSucc a.1 n)) -
          Complex.exp (f a.1) ^ (n + 1) * Complex.exp (f y)‖ ≤
          Φ a.1 y * (‖Complex.exp (f a.1)‖ ^ (n + 1) - 1) / (‖Complex.exp (f a.1)‖ - 1) := by
      intro a y n
      obtain ⟨ha1, hadec⟩ := (mem_superstabSet_iff).mp a.2
      have hden : 0 < ‖Complex.exp (f a.1)‖ - 1 := sub_pos.mpr ha1
      induction n with
      | zero =>
        simp only [sgPowSucc_zero, zero_add, pow_one, mul_comm y a.1]
        have hmul : Φ a.1 y * (‖Complex.exp (f a.1)‖ - 1) / (‖Complex.exp (f a.1)‖ - 1) =
            Φ a.1 y := by field_simp [hden.ne']
        rw [hmul]
        exact hΦ a.1 y
      | succ n ih =>
        have hcomm : y * sgPowSucc a.1 (n + 1) = a.1 * (y * sgPowSucc a.1 n) := by
          change y * (sgPowSucc a.1 n * a.1) = a.1 * (y * sgPowSucc a.1 n)
          ac_rfl
        have hdecomp : Complex.exp (f (y * sgPowSucc a.1 (n + 1))) -
            Complex.exp (f a.1) ^ (n + 2) * Complex.exp (f y) =
            (Complex.exp (f (a.1 * (y * sgPowSucc a.1 n))) -
              Complex.exp (f a.1) * Complex.exp (f (y * sgPowSucc a.1 n))) +
              Complex.exp (f a.1) * (Complex.exp (f (y * sgPowSucc a.1 n)) -
                Complex.exp (f a.1) ^ (n + 1) * Complex.exp (f y)) := by
          rw [hcomm]; ring
        have hpow_le : Φ a.1 (y * sgPowSucc a.1 n) ≤ Φ a.1 y := by
          clear ih hdecomp hcomm
          induction n generalizing y with
          | zero => rw [sgPowSucc_zero]; exact hadec a.1 y
          | succ m ihm =>
            rw [sgPowSucc_succ, ← mul_assoc]
            exact (hadec a.1 _).trans (ihm _)
        rw [hdecomp]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖Complex.exp (f (a.1 * (y * sgPowSucc a.1 n))) -
            Complex.exp (f a.1) * Complex.exp (f (y * sgPowSucc a.1 n))‖ ≤ Φ a.1 y :=
          (hΦ _ _).trans hpow_le
        have h2 : ‖Complex.exp (f a.1) * (Complex.exp (f (y * sgPowSucc a.1 n)) -
            Complex.exp (f a.1) ^ (n + 1) * Complex.exp (f y))‖ ≤
            ‖Complex.exp (f a.1)‖ *
              (Φ a.1 y * (‖Complex.exp (f a.1)‖ ^ (n + 1) - 1) / (‖Complex.exp (f a.1)‖ - 1)) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        refine (add_le_add h1 h2).trans_eq ?_
        have hden_ne : ‖Complex.exp (f a.1)‖ - 1 ≠ 0 := hden.ne'
        field_simp [hden_ne]
        ring
    intro x y
    have hclose : ∀ (a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ}) (z : S) (n : ℕ),
        ‖Complex.exp (f (z * sgPowSucc a.1 n)) / Complex.exp (f a.1) ^ (n + 1) -
          Complex.exp (f z)‖ ≤ Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1) := by
      intro a z n
      obtain ⟨ha1, _⟩ := (mem_superstabSet_iff).mp a.2
      have hpow_pos : 0 < ‖Complex.exp (f a.1)‖ ^ (n + 1) := pow_pos (zero_lt_one.trans ha1) _
      have hexp_ne : Complex.exp (f a.1) ^ (n + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.exp_ne_zero _)
      rw [show Complex.exp (f (z * sgPowSucc a.1 n)) / Complex.exp (f a.1) ^ (n + 1) -
          Complex.exp (f z) = (Complex.exp (f (z * sgPowSucc a.1 n)) -
            Complex.exp (f a.1) ^ (n + 1) * Complex.exp (f z)) /
          Complex.exp (f a.1) ^ (n + 1) by field_simp [hexp_ne],
        norm_div, norm_pow, div_le_iff₀ hpow_pos]
      refine (hstep a z n).trans ?_
      have hden : 0 < ‖Complex.exp (f a.1)‖ - 1 := sub_pos.mpr ha1
      have hnn : 0 ≤ Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1) := div_nonneg (hΦ_nn _ _) hden.le
      rw [mul_div_assoc]
      calc Φ a.1 z * ((‖Complex.exp (f a.1)‖ ^ (n + 1) - 1) / (‖Complex.exp (f a.1)‖ - 1))
          = (Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1)) * (‖Complex.exp (f a.1)‖ ^ (n + 1) - 1) := by
            ring
        _ ≤ (Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1)) * ‖Complex.exp (f a.1)‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hnn
    have hxy_n : ∀ n : ℕ, ‖Complex.exp (f ((x * y) * sgPowSucc a₀ n)) /
        Complex.exp (f a₀) ^ (n + 1) - Complex.exp (f x) *
        (Complex.exp (f (y * sgPowSucc a₀ n)) / Complex.exp (f a₀) ^ (n + 1))‖ ≤
        Φ x y / ‖Complex.exp (f a₀)‖ ^ (n + 1) := fun n ↦ by
      have hexp_ne : Complex.exp (f a₀) ^ (n + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.exp_ne_zero _)
      have hmul_assoc : (x * y) * sgPowSucc a₀ n = x * (y * sgPowSucc a₀ n) := mul_assoc _ _ _
      rw [hmul_assoc,
        show Complex.exp (f (x * (y * sgPowSucc a₀ n))) / Complex.exp (f a₀) ^ (n + 1) -
            Complex.exp (f x) *
              (Complex.exp (f (y * sgPowSucc a₀ n)) / Complex.exp (f a₀) ^ (n + 1)) =
            (Complex.exp (f (x * (y * sgPowSucc a₀ n))) -
              Complex.exp (f x) * Complex.exp (f (y * sgPowSucc a₀ n))) /
            Complex.exp (f a₀) ^ (n + 1) by field_simp [hexp_ne],
        norm_div, norm_pow]
      refine div_le_div_of_nonneg_right ((hΦ _ _).trans ?_) (by positivity)
      clear hexp_ne hmul_assoc
      induction n generalizing y with
      | zero => rw [sgPowSucc_zero]; exact hdec x y
      | succ m ihm =>
        rw [sgPowSucc_succ, ← mul_assoc]
        exact (hdec x _).trans (ihm _)
    have hcross : ∀ (a b : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ}) (z : S) (n : ℕ),
        ‖Complex.exp (f (z * sgPowSucc a.1 n)) / Complex.exp (f a.1) ^ (n + 1) -
          Complex.exp (f (z * sgPowSucc b.1 n)) / Complex.exp (f b.1) ^ (n + 1)‖ ≤
          (Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1)) / ‖Complex.exp (f b.1)‖ ^ (n + 1) +
            (Φ b.1 z / (‖Complex.exp (f b.1)‖ - 1)) / ‖Complex.exp (f a.1)‖ ^ (n + 1) := by
      intro a b z n
      obtain ⟨ha1, hadec⟩ := (mem_superstabSet_iff).mp a.2
      obtain ⟨hb1, hbdec⟩ := (mem_superstabSet_iff).mp b.2
      have hcomm : sgPowSucc a.1 n * sgPowSucc b.1 n = sgPowSucc b.1 n * sgPowSucc a.1 n :=
        mul_comm _ _
      have ha_ne : Complex.exp (f a.1) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have hb_ne : Complex.exp (f b.1) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have h_ab : Complex.exp (f (z * sgPowSucc a.1 n)) / Complex.exp (f a.1) ^ (n + 1) -
          Complex.exp (f (z * sgPowSucc b.1 n)) / Complex.exp (f b.1) ^ (n + 1) =
          (Complex.exp (f (z * sgPowSucc a.1 n)) -
            Complex.exp (f (z * sgPowSucc b.1 n * sgPowSucc a.1 n)) /
              Complex.exp (f b.1) ^ (n + 1)) / Complex.exp (f a.1) ^ (n + 1) +
          (Complex.exp (f (z * sgPowSucc a.1 n * sgPowSucc b.1 n)) /
              Complex.exp (f a.1) ^ (n + 1) -
            Complex.exp (f (z * sgPowSucc b.1 n))) / Complex.exp (f b.1) ^ (n + 1) := by
        rw [mul_assoc z (sgPowSucc a.1 n) (sgPowSucc b.1 n), hcomm, ← mul_assoc]
        field_simp [ha_ne, hb_ne]
        ring
      rw [h_ab]
      have h1 := hclose b (z * sgPowSucc a.1 n) n
      rw [norm_sub_rev] at h1
      have hdec_b : Φ b.1 (z * sgPowSucc a.1 n) ≤ Φ b.1 z := by
        clear h1 h_ab hcomm ha_ne hb_ne
        induction n generalizing z with
        | zero => rw [sgPowSucc_zero]; exact hadec b.1 z
        | succ m ihm =>
          rw [sgPowSucc_succ, ← mul_assoc]
          exact (hadec b.1 _).trans (ihm _)
      have h2 := hclose a (z * sgPowSucc b.1 n) n
      have hdec_a : Φ a.1 (z * sgPowSucc b.1 n) ≤ Φ a.1 z := by
        clear h1 h2 h_ab hcomm ha_ne hb_ne hdec_b
        induction n generalizing z with
        | zero => rw [sgPowSucc_zero]; exact hbdec a.1 z
        | succ m ihm =>
          rw [sgPowSucc_succ, ← mul_assoc]
          exact (hbdec a.1 _).trans (ihm _)
      have h1' : ‖Complex.exp (f (z * sgPowSucc a.1 n)) -
          Complex.exp (f (z * sgPowSucc b.1 n * sgPowSucc a.1 n)) /
            Complex.exp (f b.1) ^ (n + 1)‖ / ‖Complex.exp (f a.1) ^ (n + 1)‖ ≤
          (Φ b.1 z / (‖Complex.exp (f b.1)‖ - 1)) / ‖Complex.exp (f a.1)‖ ^ (n + 1) := by
        rw [mul_assoc z (sgPowSucc b.1 n) (sgPowSucc a.1 n), ← hcomm, ← mul_assoc, norm_pow]
        have hdenb : 0 < ‖Complex.exp (f b.1)‖ - 1 := sub_pos.mpr hb1
        refine div_le_div_of_nonneg_right (h1.trans ?_) (by positivity)
        exact div_le_div_of_nonneg_right hdec_b hdenb.le
      have h2' : ‖Complex.exp (f (z * sgPowSucc a.1 n * sgPowSucc b.1 n)) /
          Complex.exp (f a.1) ^ (n + 1) - Complex.exp (f (z * sgPowSucc b.1 n))‖ /
          ‖Complex.exp (f b.1) ^ (n + 1)‖ ≤
          (Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1)) / ‖Complex.exp (f b.1)‖ ^ (n + 1) := by
        rw [norm_pow, mul_assoc z (sgPowSucc a.1 n) (sgPowSucc b.1 n), hcomm, ← mul_assoc]
        have hdena : 0 < ‖Complex.exp (f a.1)‖ - 1 := sub_pos.mpr ha1
        refine div_le_div_of_nonneg_right (h2.trans ?_) (by positivity)
        exact div_le_div_of_nonneg_right hdec_a hdena.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div]
      exact (add_le_add h1' h2').trans_eq (add_comm _ _)
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
    rw [zero_add]
    have hexists_lt : ∀ (z : S) (δ : ℝ), 0 < δ →
        ∃ a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ},
          Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1) < δ := by
      intro z δ hδ
      by_contra hnone
      push Not at hnone
      have : Nonempty {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ} := ⟨⟨a₀, ha₀⟩⟩
      have hle : δ ≤ ⨅ a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ},
          Φ a.1 z / (‖Complex.exp (f a.1)‖ - 1) := le_ciInf hnone
      rw [hzero z] at hle
      linarith
    obtain ⟨a₁, ha₁⟩ := hexists_lt (x * y) (ε / 4) (by positivity)
    obtain ⟨a₂, ha₂⟩ := hexists_lt y (ε / (4 * (‖Complex.exp (f x)‖ + 1))) (by positivity)
    obtain ⟨ha₁_1, _⟩ := (mem_superstabSet_iff).mp a₁.2
    obtain ⟨ha₂_1, _⟩ := (mem_superstabSet_iff).mp a₂.2
    let ratio : S → S → ℕ → ℂ := fun a z n ↦
      Complex.exp (f (z * sgPowSucc a n)) / Complex.exp (f a) ^ (n + 1)
    have htri : ∀ n : ℕ, ‖Complex.exp (f (x * y)) - Complex.exp (f x) * Complex.exp (f y)‖ ≤
        (Φ a₁.1 (x * y) / (‖Complex.exp (f a₁.1)‖ - 1) +
          ‖Complex.exp (f x)‖ * (Φ a₂.1 y / (‖Complex.exp (f a₂.1)‖ - 1))) +
        (‖ratio a₁.1 (x * y) n - ratio a₀ (x * y) n‖ +
          ‖ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n‖ +
          ‖Complex.exp (f x)‖ * ‖ratio a₀ y n - ratio a₂.1 y n‖) := by
      intro n
      have hdecomp : Complex.exp (f (x * y)) - Complex.exp (f x) * Complex.exp (f y) =
          (Complex.exp (f (x * y)) - ratio a₁.1 (x * y) n) +
          (ratio a₁.1 (x * y) n - ratio a₀ (x * y) n) +
          (ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n) +
          Complex.exp (f x) * (ratio a₀ y n - ratio a₂.1 y n) +
          Complex.exp (f x) * (ratio a₂.1 y n - Complex.exp (f y)) := by ring
      rw [hdecomp]
      have h_xy : ‖Complex.exp (f (x * y)) - ratio a₁.1 (x * y) n‖ ≤
          Φ a₁.1 (x * y) / (‖Complex.exp (f a₁.1)‖ - 1) := by
        simpa only [ratio, norm_sub_rev] using hclose a₁ (x * y) n
      have h_y : ‖ratio a₂.1 y n - Complex.exp (f y)‖ ≤
          Φ a₂.1 y / (‖Complex.exp (f a₂.1)‖ - 1) := by
        simpa only [ratio] using hclose a₂ y n
      have h1 : ‖(Complex.exp (f (x * y)) - ratio a₁.1 (x * y) n) +
          (ratio a₁.1 (x * y) n - ratio a₀ (x * y) n) +
          (ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n)‖ ≤
          Φ a₁.1 (x * y) / (‖Complex.exp (f a₁.1)‖ - 1) +
            ‖ratio a₁.1 (x * y) n - ratio a₀ (x * y) n‖ +
            ‖ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h_xy le_rfl)) le_rfl)
      have h2 : ‖Complex.exp (f x) * (ratio a₀ y n - ratio a₂.1 y n) +
          Complex.exp (f x) * (ratio a₂.1 y n - Complex.exp (f y))‖ ≤
          ‖Complex.exp (f x)‖ * ‖ratio a₀ y n - ratio a₂.1 y n‖ +
            ‖Complex.exp (f x)‖ * (Φ a₂.1 y / (‖Complex.exp (f a₂.1)‖ - 1)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h_y (norm_nonneg _)
      have h45 := (norm_add_le _ _).trans (add_le_add h1 h2)
      calc ‖(Complex.exp (f (x * y)) - ratio a₁.1 (x * y) n) +
          (ratio a₁.1 (x * y) n - ratio a₀ (x * y) n) +
          (ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n) +
          Complex.exp (f x) * (ratio a₀ y n - ratio a₂.1 y n) +
          Complex.exp (f x) * (ratio a₂.1 y n - Complex.exp (f y))‖
          = ‖((Complex.exp (f (x * y)) - ratio a₁.1 (x * y) n) +
              (ratio a₁.1 (x * y) n - ratio a₀ (x * y) n) +
              (ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n)) +
              (Complex.exp (f x) * (ratio a₀ y n - ratio a₂.1 y n) +
              Complex.exp (f x) * (ratio a₂.1 y n - Complex.exp (f y)))‖ := by
              congr 1; ring
        _ ≤ _ := h45.trans_eq (by ring)
    have htail_tend : Tendsto (fun n : ℕ ↦
        ‖ratio a₁.1 (x * y) n - ratio a₀ (x * y) n‖ +
          ‖ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n‖ +
          ‖Complex.exp (f x)‖ * ‖ratio a₀ y n - ratio a₂.1 y n‖) atTop (𝓝 0) := by
      have hinv_tend : ∀ {a : S}, 1 < ‖Complex.exp (f a)‖ → ∀ C : ℝ,
          Tendsto (fun n : ℕ ↦ C / ‖Complex.exp (f a)‖ ^ (n + 1)) atTop (𝓝 0) := by
        intro a ha C
        have hlt1 : ‖Complex.exp (f a)‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
        simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp
            (tendsto_add_atTop_nat 1))
      have ht1 : Tendsto (fun n : ℕ ↦ ‖ratio a₁.1 (x * y) n - ratio a₀ (x * y) n‖)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hcross a₁ ⟨a₀, ha₀⟩ (x * y) n) ?_
        simpa using (hinv_tend hg1 _).add (hinv_tend ha₁_1 _)
      have ht2 : Tendsto (fun n : ℕ ↦
          ‖ratio a₀ (x * y) n - Complex.exp (f x) * ratio a₀ y n‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _) hxy_n (hinv_tend hg1 (Φ x y))
      have ht3 : Tendsto (fun n : ℕ ↦
          ‖Complex.exp (f x)‖ * ‖ratio a₀ y n - ratio a₂.1 y n‖) atTop (𝓝 0) := by
        have ht3' : Tendsto (fun n : ℕ ↦ ‖ratio a₀ y n - ratio a₂.1 y n‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hcross ⟨a₀, ha₀⟩ a₂ y n) ?_
          simpa using (hinv_tend ha₂_1 _).add (hinv_tend hg1 _)
        simpa using tendsto_const_nhds.mul ht3'
      simpa using (ht1.add ht2).add ht3
    obtain ⟨n, hn⟩ := (htail_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists
    have h2 : ‖Complex.exp (f x)‖ * (Φ a₂.1 y / (‖Complex.exp (f a₂.1)‖ - 1)) < ε / 4 := by
      have hpos : 0 < ‖Complex.exp (f x)‖ + 1 := by positivity
      calc ‖Complex.exp (f x)‖ * (Φ a₂.1 y / (‖Complex.exp (f a₂.1)‖ - 1))
          ≤ ‖Complex.exp (f x)‖ * (ε / (4 * (‖Complex.exp (f x)‖ + 1))) :=
            mul_le_mul_of_nonneg_left ha₂.le (norm_nonneg _)
        _ < (‖Complex.exp (f x)‖ + 1) * (ε / (4 * (‖Complex.exp (f x)‖ + 1))) := by
            have hdiv_pos : 0 < ε / (4 * (‖Complex.exp (f x)‖ + 1)) := by positivity
            exact mul_lt_mul_of_pos_right (lt_add_one _) hdiv_pos
        _ = ε / 4 := by field_simp [hpos.ne']
    linarith [htri n]
  intro x y
  have heq : Complex.exp (f (x * y)) = Complex.exp (f x + f y) := by
    rw [Complex.exp_add, hexp_eq x y]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : (f (x * y)).im = (f x).im + (f y).im + (k : ℝ) * (2 * Real.pi) := by
    have h := congr_arg Complex.im hk
    simpa [Complex.add_im, Complex.mul_im] using h
  have hpi : |(k : ℝ) * (2 * Real.pi)| < Real.pi := by
    have hdiff : |(k : ℝ) * (2 * Real.pi)| = |(f (x * y)).im - (f x).im - (f y).im| := by
      rw [him]; ring_nf
    rw [hdiff]
    have h1 := hstrip (x * y)
    have h2 := hstrip x
    have h3 := hstrip y
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith
  have hk_zero : k = 0 := by
    by_contra hk0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2pi : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  rw [hk, hk_zero]
  simp

/-- Sharp exponential-reduction repair of Corollary 4.10: for `L : S → ℝ` on a multiplicative
subsemigroup `S` of `ℝ`, if `exp ∘ L` satisfies the multiplicative control bound with `Φ` and the
infimum ratio vanishes pointwise on the nonempty `N_{exp ∘ L, Φ}`, then `L (x * y) = L x + L y`. -/
theorem cor_4_10_exponential_repair {S : Subsemigroup ℝ} (L : S → ℝ) (Φ : S → S → ℝ)
    (hΦ : ∀ x y : S, |Real.exp (L (x * y)) - Real.exp (L x) * Real.exp (L y)| ≤ Φ x y)
    (hzero : ∀ y : S, (⨅ a : {a : S // a ∈ superstabSet (fun x : S ↦ (Real.exp (L x) : ℂ)) Φ},
      Φ a.1 y / (‖(Real.exp (L a.1) : ℂ)‖ - 1)) = 0)
    (hne : (superstabSet (fun x : S ↦ (Real.exp (L x) : ℂ)) Φ).Nonempty) :
    ∀ x y : S, L (x * y) = L x + L y := by
  let f : S → ℂ := fun x ↦ (L x : ℂ)
  have hexp_eq : Complex.exp ∘ f = fun x : S ↦ (Real.exp (L x) : ℂ) := by
    ext x; simp [f, Complex.ofReal_exp]
  have hstrip : ∀ x : S, |(f x).im| < Real.pi / 3 := fun x ↦ by
    simp [f, Real.pi_pos]
  have hΦ_c : ∀ x y : S,
      ‖Complex.exp (f (x * y)) - Complex.exp (f x) * Complex.exp (f y)‖ ≤ Φ x y := fun x y ↦ by
    have hnorm : ‖Complex.exp (f (x * y)) - Complex.exp (f x) * Complex.exp (f y)‖ =
        |Real.exp (L (x * y)) - Real.exp (L x) * Real.exp (L y)| := by
      simp [f, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact hnorm ▸ hΦ x y
  have hzero_c : ∀ y : S, (⨅ a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ},
      Φ a.1 y / (‖Complex.exp (f a.1)‖ - 1)) = 0 := fun y ↦ by
    let e : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ} ≃
        {a : S // a ∈ superstabSet (fun x : S ↦ (Real.exp (L x) : ℂ)) Φ} :=
      Equiv.subtypeEquivRight fun a ↦ by rw [hexp_eq]
    have h_eq : (⨅ a : {a : S // a ∈ superstabSet (Complex.exp ∘ f) Φ},
          Φ a.1 y / (‖Complex.exp (f a.1)‖ - 1)) =
        ⨅ b : {a : S // a ∈ superstabSet (fun x : S ↦ (Real.exp (L x) : ℂ)) Φ},
          Φ b.1 y / (‖(Real.exp (L b.1) : ℂ)‖ - 1) :=
      Equiv.iInf_congr e fun a ↦ by simp [e, f, Complex.ofReal_exp]
    exact h_eq.trans (hzero y)
  have hne_c : (superstabSet (Complex.exp ∘ f) Φ).Nonempty := by
    rwa [hexp_eq]
  intro x y
  exact Complex.ofReal_injective (by
    simpa [f] using thm_4_1_exponential_strip_repair f hstrip Φ hΦ_c hzero_c hne_c x y)

end SharpRepairs

end Papers.arxiv_1406_1979
