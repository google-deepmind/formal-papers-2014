module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Jong Jin Seo, "A
   note on q-analogue of Boole polynomials", arXiv:1403.4447v1, https://arxiv.org/abs/1403.4447.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.ChangheePolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.FermionicQDistribution

/-!
# Definitions and Generating Series for $q$-Analogues of Boole Polynomials

This module formalizes Section 1 (Introduction, equations (1.1)–(1.8)) and the core definitions of
Section 2 of Dae San Kim, Taekyun Kim, and Jong Jin Seo, *A note on $q$-analogue of Boole
polynomials* (`arXiv:1403.4447v1`):

1. **Kim's fermionic $p$-adic $q$-integral and $q$-difference equations (equations (1.1)–(1.3))**:
   - The alternating $q$-bracket $[x]_{-q} = \frac{1 - (-q)^x}{1 + q}$ (`signedQBracket`) and the
     limit representation $I_{-q}(f) = \lim_{N \to \infty} \frac{1}{[p^N]_{-q}}
     \sum_{x=0}^{p^N - 1} f(x) (-q)^x$ (`tendsto_fermionicQSum_inv_signedQBracket`), together with
     a counterexample (`not_tendsto_unweighted_inv_signedQBracket_eq_fermionicQIntegral`) showing
     that the literal unweighted sum $\frac{1}{[p^N]_{-q}} \sum_{x=0}^{p^N - 1} f(x) (-1)^x$ printed
     in equation (1.1) (`main.tex:86`) does not equal $I_{-q}(f)$ for $q \ne 1$.
   - The $n$-step $q$-difference equation (1.2) (`fermionicQIntegral_pow_shift_add`) and the
     $1$-step $q$-difference equation (1.3) (`fermionicQIntegral_one_shift_add`).
2. **Classical Boole, Changhee, higher-order Euler, and Stirling generating functions
   (equations (1.4)–(1.8))**:
   - Classical Boole polynomials $Bl_n(x \mid \lambda)$ (`boolePoly`) and their exponential
     generating series $\frac{1}{1 + (1 + t)^\lambda}(1 + t)^x$ (`booleSeries`, equation (1.4)).
   - Changhee specialization $2 Bl_n(x \mid 1) = Ch_n(x)$ (`two_mul_boolePoly_one_eq_changhee`,
     equation (1.5)).
   - Higher-order Euler polynomials $E_n^{(\alpha)}(x)$ and numbers $E_n^{(\alpha)}$
     (`higherOrderEulerPoly`, `higherOrderEulerNumber`, `higherOrderEulerSeries`, equation (1.6)).
   - Stirling generating functions of the first and second kinds (equations (1.7)–(1.8)).
3. **Iterated fermionic $p$-adic $q$-integral and $q$-Euler / $q$-Boole / $q$-Changhee families**:
   - The $k$-fold fermionic $p$-adic $q$-integral (`iteratedFermionicQIntegral`) on
     $C(\mathbb{Z}_p^k, K)$ with product factorization (`iteratedFermionicQIntegral_prod`).
   - $q$-Euler polynomials $E_{n,q}(x)$ (`qEulerPoly`), numbers $E_{n,q}$ (`qEulerNumber`), and
     order-$k$ extensions $E_{n,q}^{(k)}(x)$ (`higherOrderQEulerPoly`) and $E_{n,q}^{(k)}$
     (`higherOrderQEulerNumber`) from equations (2.5)–(2.7) and (2.18).
   - $q$-Boole polynomials $Bl_{n,q}(x \mid \lambda)$ (`qBoolePoly`), numbers $Bl_{n,q}(\lambda)$
     (`qBooleNumber`), $q$-Changhee polynomials $Ch_{n,q}(x)$ (`qChangheePoly`), higher-order
     $q$-Boole numbers $Bl_{n,q}^{(k)}(\lambda)$ (`higherOrderQBooleNumber`) and polynomials
     $Bl_{n,q}^{(k)}(x \mid \lambda)$ (`higherOrderQBoolePoly`), and second-kind $q$-Boole
     polynomials $\widehat{Bl}_{n,q}(x \mid \lambda)$ (`qBoolePolySecond`), numbers
     $\widehat{Bl}_{n,q}(\lambda)$ (`qBooleNumberSecond`), and order-$k$ polynomials
     $\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda)$ (`higherOrderQBoolePolySecond`).
-/

public section

namespace Papers.arxiv_1403_4447

open Filter Topology Finset
open scoped Nat PowerSeries

/-! ### 1. Section 1: Fermionic $p$-adic $q$-integral and equations (1.1)–(1.3) -/

section Section1Fermionic

variable {K : Type*} [Field K]

/-- The alternating $q$-number $[n]_{-q} = \frac{1 - (-q)^n}{1 + q}$ from equation (1.1)
(`main.tex:87`). -/
noncomputable def signedQBracket (q : K) (n : ℕ) : K :=
  (1 - (-q) ^ n) / (1 + q)

/-- Definitional unfolding of `signedQBracket`. -/
theorem signedQBracket_def (q : K) (n : ℕ) :
    signedQBracket q n = (1 - (-q) ^ n) / (1 + q) := by rfl

/-- Notice that $[2]_q = 1 + q$ both for `QAnalogue.qInt` and for `Padic.qBracket`. -/
theorem qInt_two (q : K) : QAnalogue.qInt q 2 = 1 + q := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- For an odd prime $p \ne 2$, $[p^N]_{-q} = \frac{1 + q^{p^N}}{1 + q}$, so its reciprocal is
$\frac{1 + q}{1 + q^{p^N}}$. -/
@[simp] theorem inv_signedQBracket_prime_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (q : K) (N : ℕ) :
    (signedQBracket q (p ^ N))⁻¹ = (1 + q) / (1 + q ^ (p ^ N)) := by
  have hodd : Odd (p ^ N) := (hp.out.odd_of_ne_two hp2).pow
  rw [signedQBracket_def, hodd.neg_pow, sub_neg_eq_add, inv_div]

end Section1Fermionic

section Section1FermionicPadic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Analytic $q$-bracket specialization $[2]_q = 1 + q$ inside `Padic.expRadius p`. -/
theorem qBracket_two {q : K} (hq : ‖1 - q‖ < Padic.expRadius p) :
    Padic.qBracket q 2 = 1 + q := by
  simpa only [Nat.cast_ofNat, qInt_two] using Padic.qBracket_natCast hq 2

/-- **Equation (1.1)** (`main.tex:85-88`): Kim's fermionic $p$-adic $q$-integral is the limit of
$\frac{1}{[p^N]_{-q}} \sum_{x=0}^{p^N - 1} f(x) (-q)^x$ as $N \to \infty$. -/
theorem tendsto_fermionicQSum_inv_signedQBracket (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], K)) :
    Tendsto (fun N : ℕ ↦ (signedQBracket q (p ^ N))⁻¹ *
        ∑ x ∈ Finset.range (p ^ N), f (x : ℤ_[p]) * (-q) ^ x)
      atTop (𝓝 (PadicInt.fermionicQIntegral p hp2 q hq f)) := by
  refine (PadicInt.tendsto_fermionicQSum hp2 hq f).congr fun N ↦ ?_
  rw [PadicInt.fermionicQSum_def, inv_signedQBracket_prime_pow hp2 q N, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, mul_comm]

/-- **Counterexample to the literal unweighted sum in equation (1.1)** (`main.tex:86`):
For $p = 3$, $q = 4 \in \mathbb{Q}_3$ (satisfying $\lVert 1 - q \rVert_3 = 3^{-1} < 3^{-1/2} =
\mathrm{expRadius}(3)$) and the constant function $f = 1$, the unweighted sum
$\frac{1}{[3^N]_{-q}} \sum_{x=0}^{3^N - 1} (-1)^x$ converges to $\frac{5}{2}$, whereas
$I_{-q}(1) = 1 \ne \frac{5}{2}$. -/
theorem not_tendsto_unweighted_inv_signedQBracket_eq_fermionicQIntegral :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ hq : ‖(1 : ℚ_[3]) - (4 : ℚ_[3])‖ < Padic.expRadius 3,
      ∃ hq1 : ‖(4 : ℚ_[3]) - 1‖ < 1,
        let f : C(ℤ_[3], ℚ_[3]) := ContinuousMap.const ℤ_[3] (1 : ℚ_[3])
        Tendsto (fun N : ℕ ↦ (signedQBracket (4 : ℚ_[3]) (3 ^ N))⁻¹ *
            ∑ x ∈ Finset.range (3 ^ N), f (x : ℤ_[3]) * (-1 : ℚ_[3]) ^ x)
          atTop (𝓝 (5 / 2 : ℚ_[3])) ∧
        PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq1 f = 1 ∧
        (5 / 2 : ℚ_[3]) ≠ PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq1 f := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(1 : ℚ_[3]) - (4 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [show (1 : ℚ_[3]) - 4 = -((3 : ℕ) : ℚ_[3]) by norm_num, norm_neg, Padic.norm_p]
    exact Padic.inv_lt_expRadius (p := 3) (by decide)
  have hq1 : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
    rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  refine ⟨hq, hq1, ?_, PadicInt.fermionicQIntegral_const (p := 3) (by decide) hq1 1, ?_⟩
  · have hsum : ∀ N : ℕ, ∑ x ∈ Finset.range (3 ^ N),
        (ContinuousMap.const ℤ_[3] (1 : ℚ_[3])) (x : ℤ_[3]) * (-1 : ℚ_[3]) ^ x = 1 := fun N ↦ by
      have := PadicInt.fermionicSum_const (p := 3) (K := ℚ_[3]) (by decide) (1 : ℚ_[3]) N
      rw [PadicInt.fermionicSum_def] at this
      simpa only [ContinuousMap.const_apply, one_mul, smul_eq_mul, mul_one] using this
    have htwo : (1 + 1 : ℚ_[3]) ≠ 0 := by norm_num
    have hlim : Tendsto (fun N : ℕ ↦ (1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ (3 ^ N)))
        atTop (𝓝 ((1 + (4 : ℚ_[3])) / (1 + 1))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.add (PadicInt.tendsto_pow_pow_prime (p := 3) hq1)) htwo
    have heq : ((1 + (4 : ℚ_[3])) / (1 + 1)) = (5 / 2 : ℚ_[3]) := by norm_num
    rw [← heq]
    refine hlim.congr fun N ↦ ?_
    rw [inv_signedQBracket_prime_pow (p := 3) (by decide) (4 : ℚ_[3]) N, hsum N, mul_one]
  · rw [PadicInt.fermionicQIntegral_const]; norm_num

/-- **Equation (1.2)** (`main.tex:90-93`): for $n \ge 1$ and $f_n(x) = f(x + n)$,
$q^n I_{-q}(f_n) + (-1)^{n-1} I_{-q}(f) = [2]_q \sum_{l=0}^{n-1} (-1)^{n-1-l} q^l f(l)$. -/
theorem fermionicQIntegral_pow_shift_add (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], K)) {n : ℕ} (hn : 1 ≤ n) :
    q ^ n * PadicInt.fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
      (-1 : K) ^ (n - 1) * PadicInt.fermionicQIntegral p hp2 q hq f =
      QAnalogue.qInt q 2 *
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) * q ^ l * f (l : ℤ_[p]) := by
  have hrel := PadicInt.fermionicQIntegral_add_natCast hp2 hq f n
  simp only [smul_eq_mul] at hrel
  have hmul := congrArg (fun z : K ↦ (-1 : K) ^ (n - 1) * z) hrel
  have hqn : (-1 : K) ^ (n - 1) * (-q) ^ n = - (q ^ n) := by
    rw [neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add,
      show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_mul]
  have hsum : (-1 : K) ^ (n - 1) * ((1 + q) * ∑ j ∈ Finset.range n, (-q) ^ j * f (j : ℤ_[p])) =
      QAnalogue.qInt q 2 * ∑ l ∈ Finset.range n,
        (-1 : K) ^ (n - 1 - l) * q ^ l * f (l : ℤ_[p]) := by
    rw [qInt_two, mul_left_comm ((-1 : K) ^ (n - 1)) (1 + q), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt : l < n := Finset.mem_range.mp hl
    rw [neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_add]
    have hpow : (-1 : K) ^ (n - 1 + l) = (-1 : K) ^ (n - 1 - l) := by
      rw [show n - 1 + l = (n - 1 - l) + 2 * l by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [hpow]
  change (-1 : K) ^ (n - 1) * ((-q) ^ n * _ + (1 + q) * _) = _ at hmul
  rw [mul_add, ← mul_assoc, hqn, hsum] at hmul
  linear_combination -hmul

/-- **Equation (1.3)** (`main.tex:95-97`): for $n = 1$ and $f_1(x) = f(x + 1)$,
$q I_{-q}(f_1) + I_{-q}(f) = [2]_q f(0)$. -/
theorem fermionicQIntegral_one_shift_add (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], K)) :
    q * PadicInt.fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      PadicInt.fermionicQIntegral p hp2 q hq f = QAnalogue.qInt q 2 * f 0 := by
  simpa only [qInt_two, smul_eq_mul] using PadicInt.fermionicQIntegral_shift_eq hp2 hq f

end Section1FermionicPadic

/-! ### 2. Section 1: Classical Boole, Changhee, Euler, and Stirling series (1.4)–(1.8) -/

section Section1ClassicalSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- The denominator power series $1 + q (1 + X)^\lambda \in R\llbracket X \rrbracket$, whose
constant coefficient is $1 + q$. -/
noncomputable def qBooleDenomSeries (q lam : R) : R⟦X⟧ :=
  1 + q • PowerSeries.binomialSeries R lam

omit [Algebra ℚ R] in
/-- Definitional unfolding of `qBooleDenomSeries`. -/
theorem qBooleDenomSeries_def (q lam : R) :
    qBooleDenomSeries q lam = 1 + q • PowerSeries.binomialSeries R lam := by rfl

omit [Algebra ℚ R] in
/-- Constant coefficient of `qBooleDenomSeries q lam` is `1 + q`. -/
@[simp] theorem constantCoeff_qBooleDenomSeries (q lam : R) :
    PowerSeries.constantCoeff (qBooleDenomSeries q lam) = 1 + q := by
  simp [qBooleDenomSeries_def]

omit [Algebra ℚ R] in
/-- Degree-$n$ coefficient of `qBooleDenomSeries q lam`. -/
@[simp] theorem coeff_qBooleDenomSeries (q lam : R) (n : ℕ) :
    PowerSeries.coeff n (qBooleDenomSeries q lam) =
      (if n = 0 then 1 else 0) + q * Ring.choose lam n := by
  simp [qBooleDenomSeries_def, PowerSeries.coeff_one]

/-- Classical Boole generating series $\frac{1}{1 + (1 + X)^\lambda}(1 + X)^x \in
R\llbracket X \rrbracket$ from equation (1.4) (`main.tex:100`). -/
noncomputable def booleSeries (x lam : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (qBooleDenomSeries (1 : R) lam)
      (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))) *
    PowerSeries.binomialSeries R x

/-- Definitional unfolding of `booleSeries`. -/
theorem booleSeries_def (x lam : R) :
    booleSeries x lam =
      PowerSeries.invOfUnit (qBooleDenomSeries (1 : R) lam)
          (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))) *
        PowerSeries.binomialSeries R x := by rfl

/-- Classical Boole polynomial evaluation $Bl_n(x \mid \lambda) = n! [X^n] \mathrm{booleSeries}(x,
\lambda)$ from equation (1.4) (`main.tex:100`). -/
noncomputable def boolePoly (x lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (booleSeries x lam)

/-- Definitional unfolding of `boolePoly`. -/
theorem boolePoly_def (x lam : R) (n : ℕ) :
    boolePoly x lam n = (n.factorial : R) * PowerSeries.coeff n (booleSeries x lam) := by rfl

/-- **Equation (1.4)** (`main.tex:100`): $(1 + (1 + X)^\lambda) \sum_{n=0}^\infty Bl_n(x \mid
\lambda) \frac{X^n}{n!} = (1 + X)^x$ in $R\llbracket X \rrbracket$. -/
theorem qBooleDenomSeries_one_mul_booleSeries (x lam : R) :
    qBooleDenomSeries (1 : R) lam * booleSeries x lam = PowerSeries.binomialSeries R x := by
  rw [booleSeries_def, ← mul_assoc, PowerSeries.mul_invOfUnit, one_mul]
  simp [one_add_one_eq_two, map_ofNat]

/-- Coefficient formula $[X^n] \mathrm{booleSeries}(x, \lambda) = \frac{1}{n!} Bl_n(x \mid
\lambda)$ for equation (1.4). -/
@[simp] theorem coeff_booleSeries (x lam : R) (n : ℕ) :
    PowerSeries.coeff n (booleSeries x lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * boolePoly x lam n := by
  rw [boolePoly_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- **Equation (1.5)** (`main.tex:102-105`): when $\lambda = 1$, $2 \cdot \mathrm{booleSeries}(x,
1) = \mathrm{changheePoly}(x)$ in $R\llbracket X \rrbracket$. -/
theorem two_mul_booleSeries_one_eq_changheePoly (x : R) :
    (2 : R⟦X⟧) * booleSeries x (1 : R) = PowerSeries.changheePoly x := by
  have hdenom : qBooleDenomSeries (1 : R) (1 : R) = (2 + PowerSeries.X : R⟦X⟧) := by
    rw [qBooleDenomSeries_def, one_smul, ← Nat.cast_one (R := R), PowerSeries.binomialSeries_nat,
      pow_one, ← add_assoc, one_add_one_eq_two]
  have hmul : (2 + PowerSeries.X : R⟦X⟧) * ((2 : R⟦X⟧) * booleSeries x (1 : R)) =
      (2 + PowerSeries.X : R⟦X⟧) * PowerSeries.changheePoly x := by
    rw [mul_left_comm (2 + PowerSeries.X : R⟦X⟧) (2 : R⟦X⟧), ← hdenom,
      qBooleDenomSeries_one_mul_booleSeries, hdenom, PowerSeries.two_add_X_mul_changheePoly]
  have hu : IsUnit (2 + PowerSeries.X : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← hdenom, constantCoeff_qBooleDenomSeries,
      one_add_one_eq_two, ← map_ofNat (algebraMap ℚ R) 2]
    exact (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))).isUnit
  exact hu.mul_left_cancel hmul

/-- **Equation (1.5) coefficient identity** (`main.tex:102`): $2 Bl_n(x \mid 1) = Ch_n(x)$. -/
theorem two_mul_boolePoly_one_eq_changhee (x : R) (n : ℕ) :
    2 * boolePoly x (1 : R) n = Polynomial.aeval x (Polynomial.changhee n) := by
  rw [boolePoly_def, ← PowerSeries.factorial_mul_coeff_changheePoly,
    ← two_mul_booleSeries_one_eq_changheePoly]
  have hcoeff : PowerSeries.coeff n ((2 : R⟦X⟧) * booleSeries x (1 : R)) =
      2 * PowerSeries.coeff n (booleSeries x (1 : R)) := by
    rw [show (2 : R⟦X⟧) = PowerSeries.C (2 : R) by rfl, PowerSeries.coeff_C_mul]
  rw [hcoeff, mul_left_comm]

omit [BinomialRing R] in
/-- Exponential generating series $\left(\frac{2}{e^X + 1}\right)^\alpha e^{x X} \in
R\llbracket X \rrbracket$ of the Euler polynomials of order $\alpha \in \mathbb{N}$ from equation
(1.6) (`main.tex:107-109`). -/
noncomputable def higherOrderEulerSeries (α : ℕ) (x : R) : R⟦X⟧ :=
  (PowerSeries.eulerPoly (0 : R)) ^ α * PowerSeries.rescale x (PowerSeries.exp R)

omit [BinomialRing R] in
/-- Definitional unfolding of `higherOrderEulerSeries`. -/
theorem higherOrderEulerSeries_def (α : ℕ) (x : R) :
    higherOrderEulerSeries α x =
      (PowerSeries.eulerPoly (0 : R)) ^ α * PowerSeries.rescale x (PowerSeries.exp R) := by rfl

omit [BinomialRing R] in
/-- Euler polynomial $E_n^{(\alpha)}(x)$ of order $\alpha \in \mathbb{N}$ from equation (1.6)
(`main.tex:108`). -/
noncomputable def higherOrderEulerPoly (α : ℕ) (x : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (higherOrderEulerSeries α x)

omit [BinomialRing R] in
/-- Definitional unfolding of `higherOrderEulerPoly`. -/
theorem higherOrderEulerPoly_def (α : ℕ) (x : R) (n : ℕ) :
    higherOrderEulerPoly α x n =
      (n.factorial : R) * PowerSeries.coeff n (higherOrderEulerSeries α x) := by rfl

omit [BinomialRing R] in
/-- Euler numbers $E_n^{(\alpha)} = E_n^{(\alpha)}(0)$ of order $\alpha \in \mathbb{N}$
(`main.tex:110`). -/
noncomputable def higherOrderEulerNumber (α : ℕ) (n : ℕ) : R :=
  higherOrderEulerPoly α (0 : R) n

omit [BinomialRing R] in
/-- Definitional unfolding of `higherOrderEulerNumber`. -/
theorem higherOrderEulerNumber_def (α : ℕ) (n : ℕ) :
    higherOrderEulerNumber (R := R) α n = higherOrderEulerPoly α (0 : R) n := by rfl

omit [BinomialRing R] in
/-- **Equation (1.6)** (`main.tex:108`): $(e^X + 1)^\alpha \sum_{n=0}^\infty E_n^{(\alpha)}(x)
\frac{X^n}{n!} = 2^\alpha e^{x X}$ in $R\llbracket X \rrbracket$. -/
theorem exp_add_one_pow_mul_higherOrderEulerSeries (α : ℕ) (x : R) :
    (PowerSeries.exp R + 1) ^ α * higherOrderEulerSeries α x =
      (2 : R⟦X⟧) ^ α * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [higherOrderEulerSeries_def, ← mul_assoc, ← mul_pow,
    PowerSeries.exp_add_one_mul_eulerPoly_zero]

omit [BinomialRing R] in
/-- Coefficient formula $[X^n] \mathrm{higherOrderEulerSeries}(\alpha, x) =
\frac{1}{n!} E_n^{(\alpha)}(x)$ for equation (1.6). -/
@[simp] theorem coeff_higherOrderEulerSeries (α : ℕ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (higherOrderEulerSeries α x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * higherOrderEulerPoly α x n := by
  rw [higherOrderEulerPoly_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial,
    ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one, one_mul]

omit [BinomialRing R] in
/-- For $\alpha = 1$, $E_n^{(1)}(x) = E_n(x)$ agrees with the ordinary Euler polynomial
`Polynomial.euler n` (`main.tex:111`). -/
@[simp] theorem higherOrderEulerPoly_one_eq_euler (x : R) (n : ℕ) :
    higherOrderEulerPoly 1 x n = Polynomial.aeval x (Polynomial.euler n) := by
  have heq : higherOrderEulerSeries 1 x = PowerSeries.eulerPoly x := by
    rw [higherOrderEulerSeries_def, pow_one]
    have hu : IsUnit (PowerSeries.exp R + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp,
        map_one, one_add_one_eq_two, ← map_ofNat (algebraMap ℚ R) 2]
      exact (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))).isUnit
    refine hu.mul_left_cancel ?_
    rw [← mul_assoc, PowerSeries.exp_add_one_mul_eulerPoly_zero,
      PowerSeries.exp_add_one_mul_eulerPoly]
  rw [higherOrderEulerPoly_def, heq, PowerSeries.eulerPoly_def, PowerSeries.coeff_mk,
    Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

omit [BinomialRing R] in
/-- **Equation (1.7)** (`main.tex:113-115`): $(\log(1 + X))^m = m! \sum_{l=m}^\infty S_1(l, m)
\frac{X^l}{l!}$ in $R\llbracket X \rrbracket$. -/
theorem log_pow_eq_factorial_mul_stirlingFirstPow (m : ℕ) :
    (PowerSeries.log R) ^ m = (m.factorial : R) • PowerSeries.stirlingFirstPow R m :=
  PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow m

omit [BinomialRing R] in
/-- **Equation (1.8)** (`main.tex:117-119`): $(e^X - 1)^m = m! \sum_{l=m}^\infty S_2(l, m)
\frac{X^l}{l!}$ in $R\llbracket X \rrbracket$. -/
theorem exp_sub_one_pow_eq_factorial_mul_stirlingSecondPow (m : ℕ) :
    (PowerSeries.exp R - 1) ^ m = (m.factorial : R) • PowerSeries.stirlingSecondPow R m :=
  PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow m

end Section1ClassicalSeries

/-! ### 3. Section 2: Iterated fermionic $p$-adic $q$-integral on $C(\mathbb{Z}_p^k, K)$ -/

section IteratedFermionicQIntegral

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma continuous_cons_pair_local (r : ℕ) :
    Continuous (fun z : ℤ_[p] × (Fin r → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma continuous_cons_fixed_local (r : ℕ) (x : ℤ_[p]) :
    Continuous (fun xs : Fin r → ℤ_[p] ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs) :=
  (continuous_cons_pair_local (p := p) r).comp (continuous_const.prodMk continuous_id)

/-- **$k$-fold iterated Kim fermionic $p$-adic $q$-integral** on $C(\mathbb{Z}_p^k, K)$ for odd
prime $p \ne 2$ and $\lVert q - 1 \rVert < 1$, used in equations (2.16), (2.18), (2.22), and
(2.33). -/
noncomputable def iteratedFermionicQIntegral (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (k : ℕ) : C(Fin k → ℤ_[p], K) →L[K] K :=
  (Nat.rec (motive := fun n ↦ { L : C(Fin n → ℤ_[p], K) →L[K] K // ∀ f, ‖L f‖ ≤ ‖f‖ })
    ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ f Fin.elim0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        f.norm_coe_le_norm Fin.elim0,
      fun f ↦ f.norm_coe_le_norm Fin.elim0⟩
    (fun r ih ↦
      let consMap : C(ℤ_[p] × (Fin r → ℤ_[p]), Fin (r + 1) → ℤ_[p]) :=
        ⟨fun z ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2, continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩
      let slice : C(Fin (r + 1) → ℤ_[p], K) → C(ℤ_[p], C(Fin r → ℤ_[p], K)) :=
        fun f ↦ (f.comp consMap).curry
      let hbd : ∀ f : C(Fin (r + 1) → ℤ_[p], K), ‖PadicInt.fermionicQIntegral p hp2 q hq
            ⟨fun x ↦ ih.1 (slice f x), ih.1.continuous.comp (slice f).continuous⟩‖ ≤ ‖f‖ :=
        fun f ↦ (PadicInt.norm_fermionicQIntegral_le hp2 hq _).trans <|
          (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ (ih.2 _).trans <|
            (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun xs ↦
              f.norm_coe_le_norm (Fin.cons (α := fun _ ↦ ℤ_[p]) x xs)
      ⟨LinearMap.mkContinuous
        { toFun := fun f ↦ PadicInt.fermionicQIntegral p hp2 q hq
            ⟨fun x ↦ ih.1 (slice f x), ih.1.continuous.comp (slice f).continuous⟩
          map_add' := fun f g ↦ by
            rw [← map_add]; exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.1 (slice (f + g) x) = ih.1 (slice f x) + ih.1 (slice g x)
              rw [show slice (f + g) x = slice f x + slice g x by ext xs; rfl, map_add]
          map_smul' := fun c f ↦ by
            dsimp only [RingHom.id_apply]; rw [← map_smul]
            exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.1 (slice (c • f) x) = c • ih.1 (slice f x)
              rw [show slice (c • f) x = c • slice f x by ext xs; rfl, map_smul] }
        1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using hbd f,
        hbd⟩) k).1

/-- Base case $k = 0$: `iteratedFermionicQIntegral` evaluates at `Fin.elim0`. -/
@[simp] theorem iteratedFermionicQIntegral_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Fin 0 → ℤ_[p], K)) :
    iteratedFermionicQIntegral hp2 q hq 0 f = f Fin.elim0 := by rfl

/-- Recursive step: `iteratedFermionicQIntegral` at $k + 1$ integrates out the first coordinate
after applying `iteratedFermionicQIntegral` at $k$ to each `Fin.cons x` slice. -/
theorem iteratedFermionicQIntegral_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (k : ℕ)
    (f : C(Fin (k + 1) → ℤ_[p], K)) :
    iteratedFermionicQIntegral hp2 q hq (k + 1) f =
      PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun x ↦ iteratedFermionicQIntegral hp2 q hq k
            (f.comp ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
              continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩),
          (iteratedFermionicQIntegral hp2 q hq k).continuous.comp
            (f.comp ⟨fun z : ℤ_[p] × (Fin k → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2,
              continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩).curry.continuous⟩ := by rfl

/-- One-variable specialization $k = 1$: `iteratedFermionicQIntegral` reduces to
`PadicInt.fermionicQIntegral`. -/
@[simp] theorem iteratedFermionicQIntegral_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Fin 1 → ℤ_[p], K)) :
    iteratedFermionicQIntegral hp2 q hq 1 f =
      PadicInt.fermionicQIntegral p hp2 q hq (f.comp ⟨fun x _ ↦ x, by fun_prop⟩) := by
  rw [iteratedFermionicQIntegral_succ]; congr 1; ext x
  simp only [ContinuousMap.coe_mk, iteratedFermionicQIntegral_zero, ContinuousMap.comp_apply]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- On constant functions, `iteratedFermionicQIntegral` returns the constant. -/
@[simp] theorem iteratedFermionicQIntegral_const (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (c : K) : ∀ k : ℕ, iteratedFermionicQIntegral hp2 q hq k (ContinuousMap.const _ c) = c
  | 0 => by rfl
  | k + 1 => by
    rw [iteratedFermionicQIntegral_succ]
    refine Eq.trans (congrArg _ <| ContinuousMap.ext fun x ↦ ?_)
      (PadicInt.fermionicQIntegral_const hp2 hq c)
    change iteratedFermionicQIntegral hp2 q hq k _ = c
    rw [show (ContinuousMap.const (Fin (k + 1) → ℤ_[p]) c).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_cons_fixed_local k x⟩ =
        ContinuousMap.const (Fin k → ℤ_[p]) c by ext; rfl,
      iteratedFermionicQIntegral_const hp2 hq c k]

/-- **Product factorization (multivariate Fubini)** for `iteratedFermionicQIntegral`:
for $g : \mathrm{Fin}\,k \to C(\mathbb{Z}_p, K)$, the $k$-fold integral of
$xs \mapsto \prod_{j} g_j(xs_j)$ equals $\prod_{j} I_{-q}(g_j)$. -/
theorem iteratedFermionicQIntegral_prod (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) :
    ∀ (k : ℕ) (g : Fin k → C(ℤ_[p], K)),
      iteratedFermionicQIntegral hp2 q hq k
          ⟨fun xs ↦ ∏ j : Fin k, g j (xs j),
            continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ =
        ∏ j : Fin k, PadicInt.fermionicQIntegral p hp2 q hq (g j)
  | 0, _ => by simp
  | k + 1, g => by
    rw [iteratedFermionicQIntegral_succ, Fin.prod_univ_succ]
    set tail : K := ∏ j : Fin k, PadicInt.fermionicQIntegral p hp2 q hq (g j.succ)
    rw [mul_comm (PadicInt.fermionicQIntegral p hp2 q hq (g 0)) tail, ← smul_eq_mul, ← map_smul]
    refine congrArg _ <| ContinuousMap.ext fun x ↦ ?_
    change iteratedFermionicQIntegral hp2 q hq k _ = tail * g 0 x
    have hslice : (⟨fun xs ↦ ∏ j : Fin (k + 1), g j (xs j),
          continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ :
          C(Fin (k + 1) → ℤ_[p], K)).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_cons_fixed_local k x⟩ =
        (g 0 x) • ⟨fun xs ↦ ∏ j : Fin k, g j.succ (xs j), continuous_finsetProd _ fun j _ ↦
          (g j.succ).continuous.comp (continuous_apply j)⟩ :=
      ContinuousMap.ext fun xs ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hslice, map_smul, smul_eq_mul, iteratedFermionicQIntegral_prod hp2 hq k (fun j ↦ g j.succ),
      mul_comm]

end IteratedFermionicQIntegral

/-! ### 4. Section 2: $q$-Euler, $q$-Boole, and $q$-Changhee Polynomials and Numbers -/

section Section2CoordMaps

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- Continuous affine coordinate map $y \mapsto x + \lambda y$ on $\mathbb{Z}_p$. -/
noncomputable def affinePadicMap (x lam : K) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ x + lam * algebraMap ℚ_[p] K (y : ℚ_[p]),
    continuous_const.add (continuous_const.mul
      ((continuous_algebraMap ℚ_[p] K).comp PadicInt.isEmbedding_coe_ringHom.continuous))⟩

/-- Pointwise evaluation of `affinePadicMap`. -/
@[simp] theorem affinePadicMap_apply (x lam : K) (y : ℤ_[p]) :
    affinePadicMap x lam y = x + lam * algebraMap ℚ_[p] K (y : ℚ_[p]) := by rfl

/-- Continuous multivariate affine sum map $(x_1, \dots, x_k) \mapsto \lambda(x_1 + \cdots + x_k) +
x$ on $\mathbb{Z}_p^k$. -/
noncomputable def multiAffinePadicMap (k : ℕ) (x lam : K) : C(Fin k → ℤ_[p], K) :=
  ⟨fun xs : Fin k → ℤ_[p] ↦
      (∑ i : Fin k, lam * algebraMap ℚ_[p] K (xs i : ℚ_[p])) + x,
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((continuous_algebraMap ℚ_[p] K).comp
        PadicInt.isEmbedding_coe_ringHom.continuous).comp (continuous_apply i))).add
      continuous_const⟩

/-- Pointwise evaluation of `multiAffinePadicMap`. -/
@[simp] theorem multiAffinePadicMap_apply (k : ℕ) (x lam : K) (xs : Fin k → ℤ_[p]) :
    multiAffinePadicMap k x lam xs =
      (∑ i : Fin k, lam * algebraMap ℚ_[p] K (xs i : ℚ_[p])) + x := by rfl

/-- Continuous falling-factorial composition $z \mapsto (g(z))_n$ for $g \in C(X, K)$. -/
noncomputable def descPochhammerComp {X : Type*} [TopologicalSpace X] (g : C(X, K)) (n : ℕ) :
    C(X, K) :=
  ⟨fun z ↦ (descPochhammer K n).eval (g z),
    (descPochhammer K n).continuous.comp g.continuous⟩

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
/-- Pointwise evaluation of `descPochhammerComp`. -/
@[simp] theorem descPochhammerComp_apply {X : Type*} [TopologicalSpace X] (g : C(X, K)) (n : ℕ)
    (z : X) :
    descPochhammerComp g n z = (descPochhammer K n).eval (g z) := by rfl

end Section2CoordMaps

section Section2Definitions

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **$q$-Euler polynomial** $E_{n,q}(x) = \int_{\mathbb{Z}_p} (x + y)^n\,\mathrm{d}\mu_{-q}(y)$
from equations (2.5)–(2.7) (`main.tex:149-162`). -/
noncomputable def qEulerPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) : K :=
  PadicInt.fermionicQIntegral p hp2 q hq ((affinePadicMap x 1) ^ n)

/-- Definitional unfolding of `qEulerPoly`. -/
theorem qEulerPoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    qEulerPoly hp2 hq x n =
      PadicInt.fermionicQIntegral p hp2 q hq ((affinePadicMap x 1) ^ n) := by rfl

/-- **$q$-Euler numbers** $E_{n,q} = E_{n,q}(0)$ (`main.tex:153`). -/
noncomputable def qEulerNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) : K :=
  qEulerPoly hp2 hq 0 n

/-- Definitional unfolding of `qEulerNumber`. -/
theorem qEulerNumber_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    qEulerNumber hp2 hq n = qEulerPoly hp2 hq 0 n := by rfl

/-- **Higher-order $q$-Euler polynomial**
$E_{n,q}^{(k)}(x) = \int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p}
(x_1 + \cdots + x_k + x)^n\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k)$
from equation (2.18) (`main.tex:243-251`). -/
noncomputable def higherOrderQEulerPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) (n : ℕ) : K :=
  iteratedFermionicQIntegral hp2 q hq k ((multiAffinePadicMap k x 1) ^ n)

/-- Definitional unfolding of `higherOrderQEulerPoly`. -/
theorem higherOrderQEulerPoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x : K) (n : ℕ) :
    higherOrderQEulerPoly hp2 hq k x n =
      iteratedFermionicQIntegral hp2 q hq k ((multiAffinePadicMap k x 1) ^ n) := by rfl

/-- **Higher-order $q$-Euler numbers** $E_{n,q}^{(k)} = E_{n,q}^{(k)}(0)$ (`main.tex:252`). -/
noncomputable def higherOrderQEulerNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (n : ℕ) : K :=
  higherOrderQEulerPoly hp2 hq k 0 n

/-- Definitional unfolding of `higherOrderQEulerNumber`. -/
theorem higherOrderQEulerNumber_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (n : ℕ) :
    higherOrderQEulerNumber hp2 hq k n = higherOrderQEulerPoly hp2 hq k 0 n := by rfl

/-- At order $k = 1$, `higherOrderQEulerPoly` agrees with `qEulerPoly`. -/
@[simp] theorem higherOrderQEulerPoly_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x : K) (n : ℕ) :
    higherOrderQEulerPoly hp2 hq 1 x n = qEulerPoly hp2 hq x n := by
  rw [higherOrderQEulerPoly_def, qEulerPoly_def, iteratedFermionicQIntegral_one]
  congr 1; ext y
  simp [add_comm]

/-- At order $k = 1$, `higherOrderQEulerNumber` agrees with `qEulerNumber`. -/
@[simp] theorem higherOrderQEulerNumber_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    higherOrderQEulerNumber hp2 hq 1 n = qEulerNumber hp2 hq n := by
  rw [higherOrderQEulerNumber_def, higherOrderQEulerPoly_one, qEulerNumber_def]

/-- **$q$-Boole polynomial** $Bl_{n,q}(x \mid \lambda) =
\frac{1}{[2]_q} \int_{\mathbb{Z}_p} (x + \lambda y)_n\,\mathrm{d}\mu_{-q}(y)$
from equations (2.2)–(2.3) and line 182 (`main.tex:132-183`). -/
noncomputable def qBoolePoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) : K :=
  (QAnalogue.qInt q 2)⁻¹ *
    PadicInt.fermionicQIntegral p hp2 q hq (descPochhammerComp (affinePadicMap x lam) n)

/-- Definitional unfolding of `qBoolePoly`. -/
theorem qBoolePoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) :
    qBoolePoly hp2 hq x lam n =
      (QAnalogue.qInt q 2)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq (descPochhammerComp (affinePadicMap x lam) n) := by
  rfl

/-- **$q$-Boole numbers** $Bl_{n,q}(\lambda) = Bl_{n,q}(0 \mid \lambda)$ (`main.tex:140`). -/
noncomputable def qBooleNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (lam : K) (n : ℕ) : K :=
  qBoolePoly hp2 hq 0 lam n

/-- Definitional unfolding of `qBooleNumber`. -/
theorem qBooleNumber_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (lam : K) (n : ℕ) :
    qBooleNumber hp2 hq lam n = qBoolePoly hp2 hq 0 lam n := by rfl

/-- **$q$-Changhee polynomial** $Ch_{n,q}(x) = \int_{\mathbb{Z}_p} (x + y)_n\,\mathrm{d}\mu_{-q}(y)$
from equations (2.10)–(2.12) (`main.tex:189-200`). -/
noncomputable def qChangheePoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) : K :=
  PadicInt.fermionicQIntegral p hp2 q hq (descPochhammerComp (affinePadicMap x 1) n)

/-- Definitional unfolding of `qChangheePoly`. -/
theorem qChangheePoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    qChangheePoly hp2 hq x n =
      PadicInt.fermionicQIntegral p hp2 q hq (descPochhammerComp (affinePadicMap x 1) n) := by rfl

/-- **Higher-order $q$-Boole polynomial of the first kind**
$Bl_{n,q}^{(k)}(x \mid \lambda) = \frac{1}{[2]_q^k} \int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p}
(\lambda x_1 + \cdots + \lambda x_k + x)_n\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k)$
from equation (2.22) (`main.tex:285-290`). -/
noncomputable def higherOrderQBoolePoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) : K :=
  ((QAnalogue.qInt q 2) ^ k)⁻¹ *
    iteratedFermionicQIntegral hp2 q hq k
      (descPochhammerComp (multiAffinePadicMap k x lam) n)

/-- Definitional unfolding of `higherOrderQBoolePoly`. -/
theorem higherOrderQBoolePoly_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) :
    higherOrderQBoolePoly hp2 hq k x lam n =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ *
        iteratedFermionicQIntegral hp2 q hq k
          (descPochhammerComp (multiAffinePadicMap k x lam) n) := by rfl

/-- **$q$-Boole numbers of the first kind with order $k$**
$Bl_{n,q}^{(k)}(\lambda) = Bl_{n,q}^{(k)}(0 \mid \lambda)$ from equation (2.16)
(`main.tex:224-227`). -/
noncomputable def higherOrderQBooleNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) (n : ℕ) : K :=
  higherOrderQBoolePoly hp2 hq k 0 lam n

/-- Definitional unfolding of `higherOrderQBooleNumber`. -/
theorem higherOrderQBooleNumber_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (lam : K) (n : ℕ) :
    higherOrderQBooleNumber hp2 hq k lam n = higherOrderQBoolePoly hp2 hq k 0 lam n := by rfl

/-- At order $k = 1$, `higherOrderQBoolePoly` agrees with `qBoolePoly`. -/
@[simp] theorem higherOrderQBoolePoly_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) :
    higherOrderQBoolePoly hp2 hq 1 x lam n = qBoolePoly hp2 hq x lam n := by
  rw [higherOrderQBoolePoly_def, qBoolePoly_def, pow_one, iteratedFermionicQIntegral_one]
  congr 2; ext y
  simp [add_comm]

/-- At order $k = 1$, `higherOrderQBooleNumber` agrees with `qBooleNumber`. -/
@[simp] theorem higherOrderQBooleNumber_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (lam : K) (n : ℕ) :
    higherOrderQBooleNumber hp2 hq 1 lam n = qBooleNumber hp2 hq lam n := by
  rw [higherOrderQBooleNumber_def, higherOrderQBoolePoly_one, qBooleNumber_def]

/-- **$q$-Boole polynomial of the second kind**
$\widehat{Bl}_{n,q}(x \mid \lambda) = \frac{1}{[2]_q} \int_{\mathbb{Z}_p}
(-\lambda y + x)_n\,\mathrm{d}\mu_{-q}(y)$ from equation (2.28) (`main.tex:341-344`). -/
noncomputable def qBoolePolySecond (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) : K :=
  (QAnalogue.qInt q 2)⁻¹ *
    PadicInt.fermionicQIntegral p hp2 q hq
      (descPochhammerComp
        ⟨fun y : ℤ_[p] ↦ -(lam * algebraMap ℚ_[p] K (y : ℚ_[p])) + x,
          ((continuous_const.mul ((continuous_algebraMap ℚ_[p] K).comp
            PadicInt.isEmbedding_coe_ringHom.continuous)).neg).add continuous_const⟩
        n)

/-- Definitional unfolding of `qBoolePolySecond`. -/
theorem qBoolePolySecond_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x lam : K) (n : ℕ) :
    qBoolePolySecond hp2 hq x lam n =
      (QAnalogue.qInt q 2)⁻¹ *
        PadicInt.fermionicQIntegral p hp2 q hq
          (descPochhammerComp
            ⟨fun y : ℤ_[p] ↦ -(lam * algebraMap ℚ_[p] K (y : ℚ_[p])) + x,
              ((continuous_const.mul ((continuous_algebraMap ℚ_[p] K).comp
                PadicInt.isEmbedding_coe_ringHom.continuous)).neg).add continuous_const⟩
            n) := by rfl

/-- **$q$-Boole numbers of the second kind** $\widehat{Bl}_{n,q}(\lambda) =
\widehat{Bl}_{n,q}(0 \mid \lambda)$ (`main.tex:350`). -/
noncomputable def qBooleNumberSecond (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (lam : K) (n : ℕ) : K :=
  qBoolePolySecond hp2 hq 0 lam n

/-- Definitional unfolding of `qBooleNumberSecond`. -/
theorem qBooleNumberSecond_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (lam : K) (n : ℕ) :
    qBooleNumberSecond hp2 hq lam n = qBoolePolySecond hp2 hq 0 lam n := by rfl

/-- **$q$-Boole polynomial of the second kind with order $k$**
$\widehat{Bl}_{n,q}^{(k)}(x \mid \lambda) = \frac{1}{[2]_q^k}
\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p}
(-(\lambda x_1 + \cdots + \lambda x_k) + x)_n\,\mathrm{d}\mu_{-q}(x_1)\cdots\mathrm{d}\mu_{-q}(x_k)$
from equation (2.33) (`main.tex:378-381`). -/
noncomputable def higherOrderQBoolePolySecond (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) : K :=
  ((QAnalogue.qInt q 2) ^ k)⁻¹ *
    iteratedFermionicQIntegral hp2 q hq k
      (descPochhammerComp
        ⟨fun xs : Fin k → ℤ_[p] ↦
            -(∑ i : Fin k, lam * algebraMap ℚ_[p] K (xs i : ℚ_[p])) + x,
          ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul
            (((continuous_algebraMap ℚ_[p] K).comp
              PadicInt.isEmbedding_coe_ringHom.continuous).comp
              (continuous_apply i))).neg).add continuous_const⟩
        n)

/-- Definitional unfolding of `higherOrderQBoolePolySecond`. -/
theorem higherOrderQBoolePolySecond_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (k : ℕ) (x lam : K) (n : ℕ) :
    higherOrderQBoolePolySecond hp2 hq k x lam n =
      ((QAnalogue.qInt q 2) ^ k)⁻¹ *
        iteratedFermionicQIntegral hp2 q hq k
          (descPochhammerComp
            ⟨fun xs : Fin k → ℤ_[p] ↦
                -(∑ i : Fin k, lam * algebraMap ℚ_[p] K (xs i : ℚ_[p])) + x,
              ((continuous_finsetSum _ fun i _ ↦ continuous_const.mul
                (((continuous_algebraMap ℚ_[p] K).comp
                  PadicInt.isEmbedding_coe_ringHom.continuous).comp
                  (continuous_apply i))).neg).add continuous_const⟩
            n) := by rfl

/-- At order $k = 1$, `higherOrderQBoolePolySecond` agrees with `qBoolePolySecond`. -/
@[simp] theorem higherOrderQBoolePolySecond_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (x lam : K) (n : ℕ) :
    higherOrderQBoolePolySecond hp2 hq 1 x lam n = qBoolePolySecond hp2 hq x lam n := by
  rw [higherOrderQBoolePolySecond_def, qBoolePolySecond_def, pow_one,
    iteratedFermionicQIntegral_one]
  congr 2; ext y
  simp; rfl

end Section2Definitions

end Papers.arxiv_1403_4447
