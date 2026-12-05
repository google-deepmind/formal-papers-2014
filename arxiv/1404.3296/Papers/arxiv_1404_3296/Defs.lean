module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Scale Parameters, Singular Series, Shifted Arcs, and Exponential Sums for Even Ternary Primes

This module defines the scale parameters, arithmetic series, shifted Farey arcs, prime and integer
exponential sums, and Archimedean singular integral of Jin Li (`arXiv:1404.3296v1`) for
representing large even integers as $N = p_1 + p_2 + 2p_3$ with $p_1, p_2$ near $N/2$ and
$2 < p_3 \le A$, together with positivity, Ramanujan-sum bridges, unconditional membership
characterizations, $1$-periodicity, `@[fun_prop]` continuity, and the concrete benchmark
$R(16, 4) > 0$.

## Main declarations

- `windowWidthA`, `majorCutoffQ`, `arcParamTau`,
  `vinogradovParamH`: asymptotic scale parameters $A, Q, \tau, H$, with
  `arcParamTau_eq_div` and `arcParamTau_lt_windowWidthA`.
- `coprimeStdExpSum_eq_intRamanujanSum`,
  `coprimeStdExpSum_range_eq_intRamanujanSum`,
  `abs_intRamanujanSum_le_totient`: Ramanujan sum exponential bridge and totient
  bound $|C_q(m)| \le \varphi(q)$.
- `evenTernaryPrimeTriples`, `evenTernaryRepWeight`,
  `evenTernaryRepWeight_sixteen_four_pos`: constrained prime triples and weighted
  representation sum $R(N, A)$.
- `singularSeriesTerm`, `evenSingularSeriesD`,
  `evenSingularSeriesG`, `evenSingularSeriesTruncD`: singular series
  $D(N)$, $G(N)$, and $D(N, Q)$, with `abs_singularSeriesTerm_le`.
- `shiftedUnitInterval`, `shiftedMajorArc`,
  `shiftedMajorArcUnion`, `shiftedMinorArcs`: shifted major and minor
  arcs in $[-1/\tau, 1 - 1/\tau]$.
- `windowPrimeFinset`, `doubledPrimeFinset`,
  `windowPrimeExpSum`, `doubledPrimeExpSum`,
  `windowIntFinset`, `doubledIntFinset`,
  `windowIntExpSum`, `doubledIntExpSum`,
  `archimedeanSingularIntegral`, `progChebyshevTheta`,
  `windowChebyshevTheta`: prime/integer exponential sums, singular integral $J(N, A)$,
  and Chebyshev sums $\theta(t; q, r)$ and $\theta(N, A)$.

## Source correspondence

- `arXiv:1404.3296v1`, Section 2 (Notation): `windowWidthA`,
  `majorCutoffQ`, `arcParamTau`,
  `coprimeStdExpSum_eq_intRamanujanSum`,
  `coprimeStdExpSum_range_eq_intRamanujanSum`.
- `arXiv:1404.3296v1`, Section 3.1 (Main theorem): `evenTernaryPrimeTriples`,
  `mem_evenTernaryPrimeTriples_iff`, `evenTernaryRepWeight`.
- `arXiv:1404.3296v1`, Section 3.2 (The singular series): `singularSeriesTerm`,
  `abs_intRamanujanSum_le_totient`, `abs_singularSeriesTerm_le`,
  `evenSingularSeriesD`, `evenSingularSeriesG`,
  `evenSingularSeriesTruncD`.
- `arXiv:1404.3296v1`, Section 3.3 (Decomposition into major and minor arcs):
  `shiftedUnitInterval`, `shiftedMajorArc`,
  `shiftedMajorArcUnion`, `shiftedMinorArcs`,
  `windowPrimeFinset`, `doubledPrimeFinset`,
  `windowPrimeExpSum`, `doubledPrimeExpSum`.
- `arXiv:1404.3296v1`, Section 3.4 (The integral over the major arcs):
  `windowIntFinset`, `doubledIntFinset`,
  `windowIntExpSum`, `doubledIntExpSum`,
  `archimedeanSingularIntegral`, `progChebyshevTheta`.
- `arXiv:1404.3296v1`, Section 3.5 (Minor-arc estimate and main proof):
  `vinogradovParamH`, `windowChebyshevTheta`.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Asymptotic scale parameters -/

/-- Window half-width $A = N e^{-\varepsilon \sqrt{\log N}}$ around $N/2$ and upper bound for the
doubled prime $p_3$. -/
noncomputable def windowWidthA (N : ℕ) (ε : ℝ) : ℝ :=
  (N : ℝ) * Real.exp (-ε * Real.sqrt (Real.log N))

/-- Definitional equality for `windowWidthA`. -/
theorem windowWidthA_def (N : ℕ) (ε : ℝ) :
    windowWidthA N ε = (N : ℝ) * Real.exp (-ε * Real.sqrt (Real.log N)) := by rfl

/-- Major-arc denominator cutoff $Q = (\log N)^\lambda$. -/
noncomputable def majorCutoffQ (N : ℕ) (lam : ℝ) : ℝ :=
  (Real.log N) ^ lam

/-- Definitional equality for `majorCutoffQ`. -/
theorem majorCutoffQ_def (N : ℕ) (lam : ℝ) :
    majorCutoffQ N lam = (Real.log N) ^ lam := by rfl

/-- Shifted Farey arc parameter $\tau = A^2 N^{-1} Q^{-1}$ whose reciprocal $1/\tau$ is the
half-width of each individual shifted major arc. -/
noncomputable def arcParamTau (N : ℕ) (ε lam : ℝ) : ℝ :=
  (windowWidthA N ε) ^ 2 * (N : ℝ)⁻¹ * (majorCutoffQ N lam)⁻¹

/-- Definitional equality for `arcParamTau`. -/
theorem arcParamTau_def (N : ℕ) (ε lam : ℝ) :
    arcParamTau N ε lam = (windowWidthA N ε) ^ 2 * (N : ℝ)⁻¹ * (majorCutoffQ N lam)⁻¹ := by rfl

/-- Vinogradov prime-exponential-sum auxiliary scale $H = e^{\frac{1}{2}\sqrt{\log N}}$. -/
noncomputable def vinogradovParamH (N : ℕ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log N))

/-- Definitional equality for `vinogradovParamH`. -/
theorem vinogradovParamH_def (N : ℕ) :
    vinogradovParamH N = Real.exp ((1 / 2 : ℝ) * Real.sqrt (Real.log N)) := by rfl

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log N := by
  have hexp3 : Real.exp 1 < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp3

/-- Positivity of `windowWidthA N ε` for every $N \ge 1$ and $\varepsilon \in
\mathbb{R}$. -/
theorem windowWidthA_pos {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) : 0 < windowWidthA N ε := by
  rw [windowWidthA_def]
  exact mul_pos (Nat.cast_pos.mpr hN) (Real.exp_pos _)

/-- For $\varepsilon \ge 0$, the window width $A = N e^{-\varepsilon \sqrt{\log N}}$ is at most
$N$. -/
theorem windowWidthA_le_natCast (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : windowWidthA N ε ≤ N := by
  rw [windowWidthA_def]
  have hexp_le : Real.exp (-ε * Real.sqrt (Real.log N)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (Real.sqrt_nonneg _)
  exact mul_le_of_le_one_right (Nat.cast_nonneg N) hexp_le

/-- For $N \ge 2$ and $\varepsilon > 0$, the window width $A$ satisfies $A < N$. -/
theorem windowWidthA_lt_natCast {N : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hε : 0 < ε) :
    windowWidthA N ε < N := by
  rw [windowWidthA_def]
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hexp_lt : Real.exp (-ε * Real.sqrt (Real.log N)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (Real.sqrt_pos.mpr hlog)
  exact mul_lt_of_lt_one_right (by positivity) hexp_lt

/-- Positivity of `majorCutoffQ N lam` for every $N \ge 2$ and $\lambda \in
\mathbb{R}$. -/
theorem majorCutoffQ_pos {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) : 0 < majorCutoffQ N lam := by
  rw [majorCutoffQ_def]
  exact Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hN)) lam

/-- For $N \ge 3$ and $\lambda > 0$, the major-arc cutoff satisfies $1 < (\log N)^\lambda$. -/
theorem one_lt_majorCutoffQ {N : ℕ} {lam : ℝ} (hN : 3 ≤ N) (hlam : 0 < lam) :
    1 < majorCutoffQ N lam := by
  rw [majorCutoffQ_def]
  exact Real.one_lt_rpow (one_lt_log_of_three_le hN) hlam

/-- Positivity of `arcParamTau N ε lam` for every $N \ge 2$ and
$\varepsilon, \lambda \in \mathbb{R}$. -/
theorem arcParamTau_pos {N : ℕ} (hN : 2 ≤ N) (ε lam : ℝ) : 0 < arcParamTau N ε lam := by
  rw [arcParamTau_def]
  have hA : 0 < windowWidthA N ε := windowWidthA_pos (by omega) ε
  have hQ : 0 < majorCutoffQ N lam := majorCutoffQ_pos hN lam
  have hNR : (0 : ℝ) < N := by positivity
  positivity

/-- Positivity of `vinogradovParamH N` for all $N \in \mathbb{N}$. -/
theorem vinogradovParamH_pos (N : ℕ) : 0 < vinogradovParamH N := by
  rw [vinogradovParamH_def]
  exact Real.exp_pos _

/-- For $N \ge 2$, the Vinogradov parameter satisfies $1 < H$. -/
theorem one_lt_vinogradovParamH {N : ℕ} (hN : 2 ≤ N) : 1 < vinogradovParamH N := by
  rw [vinogradovParamH_def, Real.one_lt_exp_iff]
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  positivity

/-- Explicit quotient formula $\tau = N e^{-2\varepsilon\sqrt{\log N}} / (\log N)^\lambda$ for
`arcParamTau`. -/
theorem arcParamTau_eq_div (N : ℕ) (ε lam : ℝ) :
    arcParamTau N ε lam =
      (N : ℝ) * Real.exp (-2 * ε * Real.sqrt (Real.log N)) / (Real.log N) ^ lam := by
  rw [arcParamTau_def, windowWidthA_def, majorCutoffQ_def, mul_pow, ← Real.exp_nat_mul]
  have hsq :
      (N : ℝ) ^ 2 * Real.exp (((2 : ℕ) : ℝ) * (-ε * Real.sqrt (Real.log N))) * (N : ℝ)⁻¹ =
        (N : ℝ) * Real.exp (-2 * ε * Real.sqrt (Real.log N)) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [show ((2 : ℕ) : ℝ) * (-ε * Real.sqrt (Real.log N)) = -2 * ε * Real.sqrt (Real.log N) by
        push_cast; ring]
      field_simp [hNR]
  rw [hsq, div_eq_mul_inv]

/-- For $N \ge 3$, $\varepsilon > 0$, and $\lambda > 0$, the arc parameter satisfies $\tau < A$. -/
theorem arcParamTau_lt_windowWidthA {N : ℕ} {ε lam : ℝ} (hN : 3 ≤ N) (hε : 0 < ε)
    (hlam : 0 < lam) :
    arcParamTau N ε lam < windowWidthA N ε := by
  have hN2 : 2 ≤ N := by omega
  have hA_pos : 0 < windowWidthA N ε := windowWidthA_pos (by omega) ε
  have hA_lt_N : windowWidthA N ε < N := windowWidthA_lt_natCast hN2 hε
  have hQ_gt1 : 1 < majorCutoffQ N lam := one_lt_majorCutoffQ hN hlam
  have hQ_pos : 0 < majorCutoffQ N lam := zero_lt_one.trans hQ_gt1
  have hNR_pos : (0 : ℝ) < N := by positivity
  rw [arcParamTau_def, show (windowWidthA N ε) ^ 2 * (N : ℝ)⁻¹ * (majorCutoffQ N lam)⁻¹ =
    windowWidthA N ε * ((windowWidthA N ε / N) * (majorCutoffQ N lam)⁻¹) by ring]
  have hdiv_lt1 : windowWidthA N ε / N < 1 := (div_lt_one hNR_pos).mpr hA_lt_N
  have hinv_lt1 : (majorCutoffQ N lam)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ_gt1
  have hprod_lt1 : (windowWidthA N ε / N) * (majorCutoffQ N lam)⁻¹ < 1 := by
    calc (windowWidthA N ε / N) * (majorCutoffQ N lam)⁻¹
        < 1 * 1 := mul_lt_mul'' hdiv_lt1 hinv_lt1 (by positivity) (by positivity)
      _ = 1 := one_mul 1
  exact mul_lt_of_lt_one_right hA_pos hprod_lt1

/-! ### 2. Ramanujan sum bridge -/

/-- Coprime exponential-sum representation of `ZMod.intRamanujanSum` over $0 \le a < q$:
for $q \ge 1$ and $m \in \mathbb{Z}$,
$\sum_{0 \le a < q,\, \gcd(a, q) = 1} e(ma/q) = C_q(m)$. -/
theorem coprimeStdExpSum_range_eq_intRamanujanSum {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), stdExp ((m : ℝ) * a / q)) =
      (ZMod.intRamanujanSum q m : ℂ) := by
  have hq_ne : NeZero q := ⟨by omega⟩
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum q m,
    ZMod.ramanujanSum_eq_sum_coprime (m : ZMod q)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcastR : (m : ℝ) * a = ((m * (a : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcastR, stdExp_div_eq_stdAddChar (q := q) (m * (a : ℤ))]
  push_cast
  rfl

/-- Coprime exponential-sum representation of `ZMod.intRamanujanSum` over $1 \le a \le q$:
for $q \ge 1$ and $m \in \mathbb{Z}$,
$\sum_{1 \le a \le q,\, \gcd(a, q) = 1} e(ma/q) = C_q(m)$. -/
theorem coprimeStdExpSum_eq_intRamanujanSum {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), stdExp ((m : ℝ) * a / q)) =
      (ZMod.intRamanujanSum q m : ℂ) := by
  rw [← coprimeStdExpSum_range_eq_intRamanujanSum hq m]
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hIcc : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
    have hRange : (Finset.range 1).filter (Nat.Coprime · 1) = {0} := by decide
    rw [hIcc, hRange, Finset.sum_singleton, Finset.sum_singleton]
    simp
  · congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha1, haq⟩, hcop⟩
      refine ⟨?_, hcop⟩
      rcases eq_or_lt_of_le haq with rfl | hlt
      · rw [Nat.coprime_self] at hcop
        omega
      · exact hlt
    · rintro ⟨haq, hcop⟩
      refine ⟨⟨?_, by omega⟩, hcop⟩
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [Nat.coprime_zero_left] at hcop
        omega
      · omega

/-- Triangle-inequality bound $|C_q(m)| \le \varphi(q)$ for `ZMod.intRamanujanSum` at every modulus
$q \ge 1$ and integer $m \in \mathbb{Z}$. -/
theorem abs_intRamanujanSum_le_totient {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    |(ZMod.intRamanujanSum q m : ℝ)| ≤ q.totient := by
  have hnorm : |(ZMod.intRamanujanSum q m : ℝ)| = ‖(ZMod.intRamanujanSum q m : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← coprimeStdExpSum_range_eq_intRamanujanSum hq m]
  have hcard : ((Finset.range q).filter (Nat.Coprime · q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  calc ‖∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), stdExp ((m : ℝ) * a / q)‖
      ≤ ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), ‖stdExp ((m : ℝ) * a / q)‖ :=
        norm_sum_le _ _
    _ = (((Finset.range q).filter (Nat.Coprime · q)).card : ℝ) := by simp
    _ = q.totient := by exact_mod_cast hcard

/-! ### 3. Weighted representation sum $R(N, A)$ -/

/-- Finite set of prime triples $(p_1, p_2, p_3) \in \mathbb{N}^3$ satisfying
$p_1 + p_2 + 2p_3 = N$, $N/2 - A < p_1, p_2 \le N/2 + A$, and $2 < p_3 \le A$. -/
noncomputable def evenTernaryPrimeTriples (N : ℕ) (A : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 0 N ×ˢ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).filter fun t ↦
    t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 + t.2.1 + 2 * t.2.2 = N ∧
      (N : ℝ) / 2 - A < t.1 ∧ (t.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
      (N : ℝ) / 2 - A < t.2.1 ∧ (t.2.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
      (2 : ℝ) < t.2.2 ∧ (t.2.2 : ℝ) ≤ A

/-- Definitional equality for `evenTernaryPrimeTriples`. -/
theorem evenTernaryPrimeTriples_def (N : ℕ) (A : ℝ) :
    evenTernaryPrimeTriples N A =
      (Finset.Icc 0 N ×ˢ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)).filter fun t ↦
        t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
          t.1 + t.2.1 + 2 * t.2.2 = N ∧
          (N : ℝ) / 2 - A < t.1 ∧ (t.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
          (N : ℝ) / 2 - A < t.2.1 ∧ (t.2.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
          (2 : ℝ) < t.2.2 ∧ (t.2.2 : ℝ) ≤ A := by rfl

attribute [irreducible] evenTernaryPrimeTriples

/-- Unconditional membership characterization for `evenTernaryPrimeTriples`. -/
@[simp, grind =]
theorem mem_evenTernaryPrimeTriples_iff {N : ℕ} {A : ℝ} {t : ℕ × ℕ × ℕ} :
    t ∈ evenTernaryPrimeTriples N A ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
        t.1 + t.2.1 + 2 * t.2.2 = N ∧
        (N : ℝ) / 2 - A < t.1 ∧ (t.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
        (N : ℝ) / 2 - A < t.2.1 ∧ (t.2.1 : ℝ) ≤ (N : ℝ) / 2 + A ∧
        (2 : ℝ) < t.2.2 ∧ (t.2.2 : ℝ) ≤ A := by
  rw [evenTernaryPrimeTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hsum := h.2.2.2.1
  exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩

/-- Logarithmic weighted representation sum
$R(N, A) = \sum_{p_1 + p_2 + 2p_3 = N} \log p_1 \cdot \log p_2 \cdot \log p_3$ over
`evenTernaryPrimeTriples N A`. -/
noncomputable def evenTernaryRepWeight (N : ℕ) (A : ℝ) : ℝ :=
  ∑ t ∈ evenTernaryPrimeTriples N A, Real.log t.1 * Real.log t.2.1 * Real.log t.2.2

/-- Definitional equality for `evenTernaryRepWeight`. -/
theorem evenTernaryRepWeight_def (N : ℕ) (A : ℝ) :
    evenTernaryRepWeight N A =
      ∑ t ∈ evenTernaryPrimeTriples N A, Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 := by rfl

attribute [irreducible] evenTernaryRepWeight

/-- Nonnegativity $R(N, A) \ge 0$ of `evenTernaryRepWeight`. -/
theorem evenTernaryRepWeight_nonneg (N : ℕ) (A : ℝ) : 0 ≤ evenTernaryRepWeight N A := by
  rw [evenTernaryRepWeight_def]
  refine Finset.sum_nonneg fun t ht ↦ ?_
  rw [mem_evenTernaryPrimeTriples_iff] at ht
  have h1 : 0 ≤ Real.log t.1 := Real.log_nonneg (by exact_mod_cast ht.1.one_le)
  have h2 : 0 ≤ Real.log t.2.1 := Real.log_nonneg (by exact_mod_cast ht.2.1.one_le)
  have h3 : 0 ≤ Real.log t.2.2 := Real.log_nonneg (by exact_mod_cast ht.2.2.1.one_le)
  positivity

/-- Positivity $R(N, A) > 0$ implies the existence of a valid constrained prime triple in
`evenTernaryPrimeTriples N A`. -/
theorem exists_mem_evenTernaryPrimeTriples_of_pos {N : ℕ} {A : ℝ}
    (h : 0 < evenTernaryRepWeight N A) :
    ∃ t, t ∈ evenTernaryPrimeTriples N A := by
  by_contra! hemp
  have h0 : evenTernaryPrimeTriples N A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hemp
  rw [evenTernaryRepWeight_def, h0, Finset.sum_empty] at h
  exact lt_irrefl 0 h

/-- Concrete benchmark check $R(16, 4) > 0$, witnessed by the odd-prime representation
$16 = 5 + 5 + 2 \cdot 3$ with $8 - 4 < 5 \le 8 + 4$ and $2 < 3 \le 4$. -/
theorem evenTernaryRepWeight_sixteen_four_pos : 0 < evenTernaryRepWeight 16 4 := by
  rw [evenTernaryRepWeight_def]
  have hmem : ((5, 5, 3) : ℕ × ℕ × ℕ) ∈ evenTernaryPrimeTriples 16 4 := by
    rw [mem_evenTernaryPrimeTriples_iff]
    refine ⟨by decide, by decide, by decide, rfl, ?_⟩
    norm_num
  have hpos : 0 < Real.log (5 : ℕ) * Real.log (5 : ℕ) * Real.log (3 : ℕ) := by
    have h5 : 0 < Real.log (5 : ℕ) := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log (3 : ℕ) := Real.log_pos (by norm_num)
    positivity
  have hle : Real.log (5 : ℕ) * Real.log (5 : ℕ) * Real.log (3 : ℕ) ≤
      ∑ t ∈ evenTernaryPrimeTriples 16 4, Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 := by
    refine Finset.single_le_sum
      (f := fun t : ℕ × ℕ × ℕ ↦ Real.log t.1 * Real.log t.2.1 * Real.log t.2.2)
      (fun t ht ↦ ?_) hmem
    rw [mem_evenTernaryPrimeTriples_iff] at ht
    have h1 : 0 ≤ Real.log t.1 := Real.log_nonneg (by exact_mod_cast ht.1.one_le)
    have h2 : 0 ≤ Real.log t.2.1 := Real.log_nonneg (by exact_mod_cast ht.2.1.one_le)
    have h3 : 0 ≤ Real.log t.2.2 := Real.log_nonneg (by exact_mod_cast ht.2.2.1.one_le)
    positivity
  exact hpos.trans_le hle

/-! ### 4. Singular series $D(N)$, $G(N)$, and $D(N, Q)$ -/

/-- Individual $q$-th singular-series term $\mu(q) C_q(-N) / \varphi(q)^3$ for $q \ge 1$ (and $0$
at $q = 0$). -/
noncomputable def singularSeriesTerm (N : ℤ) (q : ℕ) : ℝ :=
  if q = 0 then 0
  else ((ArithmeticFunction.moebius q : ℝ) * (ZMod.intRamanujanSum q (-N) : ℝ)) /
    ((q.totient : ℝ) ^ 3)

/-- Definitional equality for `singularSeriesTerm`. -/
theorem singularSeriesTerm_def (N : ℤ) (q : ℕ) :
    singularSeriesTerm N q =
      if q = 0 then 0
      else ((ArithmeticFunction.moebius q : ℝ) * (ZMod.intRamanujanSum q (-N) : ℝ)) /
        ((q.totient : ℝ) ^ 3) := by rfl

/-- At $q = 0$, `singularSeriesTerm N 0` vanishes. -/
@[simp, grind =]
theorem singularSeriesTerm_zero (N : ℤ) : singularSeriesTerm N 0 = 0 := by simp [singularSeriesTerm]

/-- At $q = 1$, `singularSeriesTerm N 1` evaluates to $1$. -/
@[simp, grind =]
theorem singularSeriesTerm_one (N : ℤ) : singularSeriesTerm N 1 = 1 := by simp [singularSeriesTerm]

/-- Evaluation of `singularSeriesTerm N q` for $q > 0$. -/
theorem singularSeriesTerm_of_pos {N : ℤ} {q : ℕ} (hq : 0 < q) :
    singularSeriesTerm N q =
      ((ArithmeticFunction.moebius q : ℝ) * (ZMod.intRamanujanSum q (-N) : ℝ)) /
        ((q.totient : ℝ) ^ 3) := by
  rw [singularSeriesTerm_def, ite_eq_right hq.ne']

@[simp, grind =]
theorem singularSeriesTerm_neg (N : ℤ) (q : ℕ) :
    singularSeriesTerm (-N) q = singularSeriesTerm N q := by
  simp [singularSeriesTerm]

/-- Pointwise singular-series term bound $|\mu(q) C_q(-N) / \varphi(q)^3| \le 1 / \varphi(q)^2$
for all $q \ge 1$. -/
theorem abs_singularSeriesTerm_le {N : ℤ} {q : ℕ} (hq : 1 ≤ q) :
    |singularSeriesTerm N q| ≤ 1 / (q.totient : ℝ) ^ 2 := by
  have hq_pos : 0 < q := hq
  have hphi_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have hmu_le : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hram_le : |(ZMod.intRamanujanSum q (-N) : ℝ)| ≤ q.totient :=
    abs_intRamanujanSum_le_totient hq (-N)
  rw [singularSeriesTerm_of_pos hq_pos, abs_div, abs_mul, abs_of_pos (pow_pos hphi_pos 3)]
  have hnum_le :
      |(ArithmeticFunction.moebius q : ℝ)| * |(ZMod.intRamanujanSum q (-N) : ℝ)| ≤ q.totient := by
    calc |(ArithmeticFunction.moebius q : ℝ)| * |(ZMod.intRamanujanSum q (-N) : ℝ)|
        ≤ 1 * (q.totient : ℝ) := mul_le_mul hmu_le hram_le (abs_nonneg _) zero_le_one
      _ = q.totient := one_mul _
  calc |(ArithmeticFunction.moebius q : ℝ)| * |(ZMod.intRamanujanSum q (-N) : ℝ)| /
        (q.totient : ℝ) ^ 3
      ≤ (q.totient : ℝ) / (q.totient : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hnum_le (pow_nonneg hphi_pos.le 3)
    _ = 1 / (q.totient : ℝ) ^ 2 := by field_simp [hphi_pos.ne']

/-- Alternating singular series
$D(N) = \sum_{q \ge 1,\, q\text{ odd}} \frac{\mu(q) C_q(-N)}{\varphi(q)^3}
  - \sum_{q \ge 1,\, q\text{ even}} \frac{\mu(q) C_q(-N)}{\varphi(q)^3}$. -/
noncomputable def evenSingularSeriesD (N : ℤ) : ℝ :=
  (∑' q : ℕ, if Odd q then singularSeriesTerm N q else 0) -
    (∑' q : ℕ, if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0)

/-- Definitional equality for `evenSingularSeriesD`. -/
theorem evenSingularSeriesD_def (N : ℤ) :
    evenSingularSeriesD N =
      (∑' q : ℕ, if Odd q then singularSeriesTerm N q else 0) -
        (∑' q : ℕ, if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0) := by rfl

/-- Full singular series $G(N) = \sum_{q = 1}^\infty \frac{\mu(q) C_q(-N)}{\varphi(q)^3}$. -/
noncomputable def evenSingularSeriesG (N : ℤ) : ℝ :=
  ∑' q : ℕ, singularSeriesTerm N q

/-- Definitional equality for `evenSingularSeriesG`. -/
theorem evenSingularSeriesG_def (N : ℤ) :
    evenSingularSeriesG N = ∑' q : ℕ, singularSeriesTerm N q := by rfl

/-- Truncated alternating singular series
$D(N, Q) = \sum_{1 \le q \le Q,\, q\text{ odd}} \frac{\mu(q) C_q(-N)}{\varphi(q)^3}
  - \sum_{1 \le q \le Q,\, q\text{ even}} \frac{\mu(q) C_q(-N)}{\varphi(q)^3}$. -/
noncomputable def evenSingularSeriesTruncD (N : ℤ) (Q : ℝ) : ℝ :=
  (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Odd, singularSeriesTerm N q) -
    (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Even, singularSeriesTerm N q)

/-- Definitional equality for `evenSingularSeriesTruncD`. -/
theorem evenSingularSeriesTruncD_def (N : ℤ) (Q : ℝ) :
    evenSingularSeriesTruncD N Q =
      (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Odd, singularSeriesTerm N q) -
        (∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Even, singularSeriesTerm N q) := by rfl

/-- When $Q < 1$, the truncated singular series $D(N, Q)$ has empty summation range and vanishes. -/
@[simp, grind =]
theorem evenSingularSeriesTruncD_of_lt_one {N : ℤ} {Q : ℝ} (hQ : Q < 1) :
    evenSingularSeriesTruncD N Q = 0 := by
  rw [evenSingularSeriesTruncD_def, Nat.floor_eq_zero.mpr hQ]
  simp

/-- Single-sum signed rewrite of `evenSingularSeriesTruncD N Q` over
`Finset.Icc 1 ⌊Q⌋₊`. -/
theorem evenSingularSeriesTruncD_eq_sum (N : ℤ) (Q : ℝ) :
    evenSingularSeriesTruncD N Q =
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        if Odd q then singularSeriesTerm N q else -singularSeriesTerm N q := by
  rw [evenSingularSeriesTruncD_def, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases Nat.even_or_odd q with hEven | hOdd
  · have hNotOdd : ¬Odd q := Nat.not_odd_iff_even.mpr hEven
    simp [hEven, hNotOdd]
  · have hNotEven : ¬Even q := Nat.not_even_iff_odd.mpr hOdd
    simp [hOdd, hNotEven]

/-! ### 5. Shifted major and minor arcs -/

/-- Shifted unit-length integration interval $[-1/\tau, 1 - 1/\tau]$. -/
noncomputable def shiftedUnitInterval (τ : ℝ) : Set ℝ := Set.Icc (-(1 / τ)) (1 - 1 / τ)

/-- Definitional equality for `shiftedUnitInterval`. -/
theorem shiftedUnitInterval_def (τ : ℝ) :
    shiftedUnitInterval τ = Set.Icc (-(1 / τ)) (1 - 1 / τ) := by rfl

@[simp, grind =]
theorem mem_shiftedUnitInterval_iff {τ α : ℝ} :
    α ∈ shiftedUnitInterval τ ↔ -(1 / τ) ≤ α ∧ α ≤ 1 - 1 / τ := Set.mem_Icc

/-- Measurability of `shiftedUnitInterval`. -/
theorem measurableSet_shiftedUnitInterval (τ : ℝ) : MeasurableSet (shiftedUnitInterval τ) :=
  measurableSet_Icc

/-- Individual shifted major arc
$\mathcal{M}(q, a) = \{\alpha \in [-1/\tau, 1 - 1/\tau] : |\alpha - a/q| \le 1/\tau\}$. -/
noncomputable def shiftedMajorArc (q a : ℕ) (τ : ℝ) : Set ℝ :=
  {α ∈ shiftedUnitInterval τ | |α - (a : ℝ) / q| ≤ 1 / τ}

/-- Definitional equality for `shiftedMajorArc`. -/
theorem shiftedMajorArc_def (q a : ℕ) (τ : ℝ) :
    shiftedMajorArc q a τ = {α ∈ shiftedUnitInterval τ | |α - (a : ℝ) / q| ≤ 1 / τ} := by rfl

@[simp, grind =]
theorem mem_shiftedMajorArc_iff {q a : ℕ} {τ α : ℝ} :
    α ∈ shiftedMajorArc q a τ ↔ α ∈ shiftedUnitInterval τ ∧ |α - (a : ℝ) / q| ≤ 1 / τ := by rfl

/-- Every individual shifted major arc lies in `shiftedUnitInterval τ`. -/
theorem shiftedMajorArc_subset (q a : ℕ) (τ : ℝ) :
    shiftedMajorArc q a τ ⊆ shiftedUnitInterval τ := fun _ h ↦ h.1

/-- Measurability of each individual shifted major arc `shiftedMajorArc`. -/
theorem measurableSet_shiftedMajorArc (q a : ℕ) (τ : ℝ) :
    MeasurableSet (shiftedMajorArc q a τ) := by
  have hcont : Continuous fun α : ℝ ↦ |α - (a : ℝ) / q| := by fun_prop
  exact (measurableSet_shiftedUnitInterval τ).inter (hcont.measurable measurableSet_Iic)

/-- When $1 \le q$, $a < q$, and $2q \le \tau$, the shifted major arc $\mathcal{M}(q, a)$ coincides
with the closed interval $[a/q - 1/\tau, a/q + 1/\tau]$. -/
theorem shiftedMajorArc_eq_Icc {q a : ℕ} {τ : ℝ} (hq : 1 ≤ q) (haq : a < q)
    (hτ : 2 * (q : ℝ) ≤ τ) :
    shiftedMajorArc q a τ = Set.Icc ((a : ℝ) / q - 1 / τ) ((a : ℝ) / q + 1 / τ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hτ_pos : 0 < τ := by linarith
  have ha_nonneg : 0 ≤ (a : ℝ) / q := div_nonneg (Nat.cast_nonneg a) hq_pos.le
  have ha_ub : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
    have hle : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q from haq)
    rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
  have h2τ : 1 / τ + 1 / τ ≤ 1 / (q : ℝ) := by
    rw [← add_div, one_add_one_eq_two, div_le_div_iff₀ hτ_pos hq_pos]
    linarith
  ext α
  rw [mem_shiftedMajorArc_iff, mem_shiftedUnitInterval_iff, Set.mem_Icc, abs_le]
  exact ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Pairwise disjointness of distinct reduced shifted major arcs $\mathcal{M}(q, a)$ and
$\mathcal{M}(q', a')$ for $1 \le q, q' \le Q$ whenever $2Q^2 < \tau$. -/
theorem disjoint_shiftedMajorArc {q q' a a' : ℕ} {Q τ : ℝ}
    (hq1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) (hq'1 : 1 ≤ q') (hq'Q : (q' : ℝ) ≤ Q)
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (hτ : 2 * Q ^ 2 < τ) (hne : (q, a) ≠ (q', a')) :
    Disjoint (shiftedMajorArc q a τ) (shiftedMajorArc q' a' τ) := by
  rw [Set.disjoint_left]
  intro α hα hα'
  rw [mem_shiftedMajorArc_iff] at hα hα'
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'1
  have hQ_pos : 0 < Q := lt_of_lt_of_le hq_pos hqQ
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have hnum_ne : (a : ℤ) * q' - (a' : ℤ) * q ≠ 0 := by
    intro h0
    have heq : (a : ℤ) * q' = (a' : ℤ) * q := sub_eq_zero.mp h0
    have heqN : a * q' = a' * q := by exact_mod_cast heq
    have hq_dvd : q ∣ q' :=
      hcop.symm.dvd_of_dvd_mul_left ⟨a', by rw [heqN, mul_comm]⟩
    have hq'_dvd : q' ∣ q :=
      hcop'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← heqN, mul_comm]⟩
    obtain rfl : q = q' := Nat.dvd_antisymm hq_dvd hq'_dvd
    have ha_eq : a = a' := Nat.eq_of_mul_eq_mul_right hq1 heqN
    exact hne (Prod.ext rfl ha_eq)
  have hspac : 1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
    have hfrac : (a : ℝ) / q - (a' : ℝ) / q' =
        (((a : ℤ) * q' - (a' : ℤ) * q : ℤ) : ℝ) / ((q : ℝ) * q') := by
      field_simp [hq_pos.ne', hq'_pos.ne']
      push_cast
      ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hq_pos hq'_pos)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hnum_ne) (by positivity)
  have htri : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ 2 / τ := by
    calc |(a : ℝ) / q - (a' : ℝ) / q'|
        = |((a : ℝ) / q - α) + (α - (a' : ℝ) / q')| := by ring_nf
      _ ≤ |(a : ℝ) / q - α| + |α - (a' : ℝ) / q'| := abs_add_le _ _
      _ = |α - (a : ℝ) / q| + |α - (a' : ℝ) / q'| := by rw [abs_sub_comm]
      _ ≤ 1 / τ + 1 / τ := add_le_add hα.2 hα'.2
      _ = 2 / τ := by ring
  have hlt : 2 / τ < 1 / ((q : ℝ) * q') := by
    have hqq' : (q : ℝ) * q' ≤ Q ^ 2 := by
      rw [sq]
      exact mul_le_mul hqQ hq'Q hq'_pos.le hQ_pos.le
    rw [div_lt_div_iff₀ hτ_pos (mul_pos hq_pos hq'_pos)]
    linarith
  linarith

/-- Union $\mathcal{M} = \bigcup_{1 \le q \le Q} \bigcup_{0 \le a < q,\, \gcd(a, q) = 1}
\mathcal{M}(q, a)$ of shifted major arcs up to denominator $Q$. -/
noncomputable def shiftedMajorArcUnion (Q τ : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ⋃ a ∈ (Finset.range q).filter (Nat.Coprime · q),
    shiftedMajorArc q a τ

/-- Definitional equality for `shiftedMajorArcUnion`. -/
theorem shiftedMajorArcUnion_def (Q τ : ℝ) :
    shiftedMajorArcUnion Q τ =
      ⋃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ⋃ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        shiftedMajorArc q a τ := by rfl

/-- Membership characterization for `shiftedMajorArcUnion`. -/
theorem mem_shiftedMajorArcUnion_iff {Q τ α : ℝ} :
    α ∈ shiftedMajorArcUnion Q τ ↔
      ∃ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∃ a ∈ Finset.range q,
        Nat.Coprime a q ∧ α ∈ shiftedMajorArc q a τ := by
  simp only [shiftedMajorArcUnion_def, Set.mem_iUnion, Finset.mem_filter, exists_prop]
  exact ⟨fun ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩,
    fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩⟩

/-- Inclusion of an individual reduced shifted major arc into
`shiftedMajorArcUnion Q τ`. -/
theorem subset_shiftedMajorArcUnion {Q τ : ℝ} {q a : ℕ} (hq : q ∈ Finset.Icc 1 ⌊Q⌋₊)
    (ha : a ∈ Finset.range q) (hcop : Nat.Coprime a q) :
    shiftedMajorArc q a τ ⊆ shiftedMajorArcUnion Q τ :=
  fun _ hα ↦ mem_shiftedMajorArcUnion_iff.mpr ⟨q, hq, a, ha, hcop, hα⟩

/-- The shifted major-arc union lies in `shiftedUnitInterval τ`. -/
theorem shiftedMajorArcUnion_subset (Q τ : ℝ) :
    shiftedMajorArcUnion Q τ ⊆ shiftedUnitInterval τ := by
  intro α hα
  rcases mem_shiftedMajorArcUnion_iff.mp hα with ⟨q, _, a, _, _, hmem⟩
  exact shiftedMajorArc_subset q a τ hmem

/-- Measurability of `shiftedMajorArcUnion`. -/
theorem measurableSet_shiftedMajorArcUnion (Q τ : ℝ) :
    MeasurableSet (shiftedMajorArcUnion Q τ) :=
  Finset.measurableSet_biUnion _ fun q _ ↦
    Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_shiftedMajorArc q a τ

/-- Shifted minor-arc complement $m = [-1/\tau, 1 - 1/\tau] \setminus \mathcal{M}$. -/
noncomputable def shiftedMinorArcs (Q τ : ℝ) : Set ℝ :=
  shiftedUnitInterval τ \ shiftedMajorArcUnion Q τ

/-- Definitional equality for `shiftedMinorArcs`. -/
theorem shiftedMinorArcs_def (Q τ : ℝ) :
    shiftedMinorArcs Q τ = shiftedUnitInterval τ \ shiftedMajorArcUnion Q τ := by rfl

@[simp, grind =]
theorem mem_shiftedMinorArcs_iff {Q τ α : ℝ} :
    α ∈ shiftedMinorArcs Q τ ↔ α ∈ shiftedUnitInterval τ ∧ α ∉ shiftedMajorArcUnion Q τ := by rfl

/-- Shifted minor arcs form a subset of `shiftedUnitInterval τ`. -/
theorem shiftedMinorArcs_subset (Q τ : ℝ) :
    shiftedMinorArcs Q τ ⊆ shiftedUnitInterval τ := Set.sdiff_subset

/-- Measurability of `shiftedMinorArcs`. -/
theorem measurableSet_shiftedMinorArcs (Q τ : ℝ) : MeasurableSet (shiftedMinorArcs Q τ) :=
  (measurableSet_shiftedUnitInterval τ).diff (measurableSet_shiftedMajorArcUnion Q τ)

/-- Disjointness of `shiftedMajorArcUnion Q τ` and
`shiftedMinorArcs Q τ`. -/
theorem disjoint_shiftedMajorArcUnion_shiftedMinorArcs (Q τ : ℝ) :
    Disjoint (shiftedMajorArcUnion Q τ) (shiftedMinorArcs Q τ) := disjoint_sdiff_self_right

/-- Partition identity $\mathcal{M} \cup m = [-1/\tau, 1 - 1/\tau]$ for shifted major and minor
arcs. -/
theorem shiftedMajorArcUnion_union_shiftedMinorArcs (Q τ : ℝ) :
    shiftedMajorArcUnion Q τ ∪ shiftedMinorArcs Q τ = shiftedUnitInterval τ :=
  Set.union_sdiff_cancel' (fun _ h ↦ h) (shiftedMajorArcUnion_subset Q τ)

/-! ### 6. Exponential sums, singular integral, and progression Chebyshev sums -/

/-- Finite set of primes $p$ in the window $(N/2 - A, N/2 + A]$. -/
noncomputable def windowPrimeFinset (N : ℕ) (A : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊(N : ℝ) / 2 + A⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) / 2 - A < p ∧ (p : ℝ) ≤ (N : ℝ) / 2 + A)

/-- Definitional equality for `windowPrimeFinset`. -/
theorem windowPrimeFinset_def (N : ℕ) (A : ℝ) :
    windowPrimeFinset N A =
      (Finset.Icc 2 ⌊(N : ℝ) / 2 + A⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) / 2 - A < p ∧ (p : ℝ) ≤ (N : ℝ) / 2 + A) := by rfl

@[simp, grind =]
theorem mem_windowPrimeFinset_iff {N : ℕ} {A : ℝ} {p : ℕ} :
    p ∈ windowPrimeFinset N A ↔
      p.Prime ∧ (N : ℝ) / 2 - A < p ∧ (p : ℝ) ≤ (N : ℝ) / 2 + A := by
  rw [windowPrimeFinset_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun ⟨hp, hlo, hhi⟩ ↦ ⟨⟨hp.two_le, Nat.le_floor hhi⟩, hp, hlo, hhi⟩⟩

/-- Finite set of odd primes $p$ satisfying $2 < p \le A$. -/
noncomputable def doubledPrimeFinset (A : ℝ) : Finset ℕ :=
  (Finset.Icc 3 ⌊A⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (2 : ℝ) < p ∧ (p : ℝ) ≤ A)

/-- Definitional equality for `doubledPrimeFinset`. -/
theorem doubledPrimeFinset_def (A : ℝ) :
    doubledPrimeFinset A =
      (Finset.Icc 3 ⌊A⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (2 : ℝ) < p ∧ (p : ℝ) ≤ A) := by rfl

@[simp, grind =]
theorem mem_doubledPrimeFinset_iff {A : ℝ} {p : ℕ} :
    p ∈ doubledPrimeFinset A ↔ p.Prime ∧ (2 : ℝ) < p ∧ (p : ℝ) ≤ A := by
  rw [doubledPrimeFinset_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hp, hlo, hhi⟩ ↦ ⟨⟨?_, Nat.le_floor hhi⟩, hp, hlo, hhi⟩⟩
  have h2p : 2 < p := by exact_mod_cast hlo
  omega

/-- Product-filter decomposition of `evenTernaryPrimeTriples N A` in terms of
`windowPrimeFinset N A` and `doubledPrimeFinset A`. -/
theorem evenTernaryPrimeTriples_eq_filter_product (N : ℕ) (A : ℝ) :
    evenTernaryPrimeTriples N A =
      (windowPrimeFinset N A ×ˢ (windowPrimeFinset N A ×ˢ doubledPrimeFinset A)).filter
        (fun t ↦ t.1 + t.2.1 + 2 * t.2.2 = N) := by
  ext t
  simp only [mem_evenTernaryPrimeTriples_iff, Finset.mem_filter, Finset.mem_product,
    mem_windowPrimeFinset_iff, mem_doubledPrimeFinset_iff]
  tauto

/-- Windowed prime exponential sum
$F(\alpha, A) = \sum_{N/2 - A < p \le N/2 + A} (\log p)\,e(\alpha p)$. -/
noncomputable def windowPrimeExpSum (N : ℕ) (A α : ℝ) : ℂ :=
  ∑ p ∈ windowPrimeFinset N A, (Real.log p : ℂ) * stdExp (α * p)

/-- Definitional equality for `windowPrimeExpSum`. -/
theorem windowPrimeExpSum_def (N : ℕ) (A α : ℝ) :
    windowPrimeExpSum N A α =
      ∑ p ∈ windowPrimeFinset N A, (Real.log p : ℂ) * stdExp (α * p) := by rfl

@[simp, grind =]
theorem windowPrimeExpSum_add_intCast (N : ℕ) (A α : ℝ) (m : ℤ) :
    windowPrimeExpSum N A (α + m) = windowPrimeExpSum N A α := by
  simp only [windowPrimeExpSum_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (α + (m : ℝ)) * (p : ℝ) = α * p + ((m * (p : ℤ) : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

@[simp, grind =]
theorem windowPrimeExpSum_add_one (N : ℕ) (A α : ℝ) :
    windowPrimeExpSum N A (α + 1) = windowPrimeExpSum N A α := by
  simpa using windowPrimeExpSum_add_intCast N A α 1

/-- Periodicity of `windowPrimeExpSum N A` with period $1$. -/
theorem windowPrimeExpSum_periodic (N : ℕ) (A : ℝ) :
    Function.Periodic (windowPrimeExpSum N A) 1 := windowPrimeExpSum_add_one N A

/-- Continuity of `windowPrimeExpSum N A`. -/
@[fun_prop]
theorem continuous_windowPrimeExpSum (N : ℕ) (A : ℝ) : Continuous (windowPrimeExpSum N A) := by
  rw [show windowPrimeExpSum N A =
    fun α ↦ ∑ p ∈ windowPrimeFinset N A, (Real.log p : ℂ) * stdExp (α * p) from
    funext (windowPrimeExpSum_def N A)]
  fun_prop

/-- Doubled odd-prime exponential sum
$\tilde{F}(\alpha, A) = \sum_{2 < p \le A} (\log p)\,e(\alpha \cdot 2p)$. -/
noncomputable def doubledPrimeExpSum (A α : ℝ) : ℂ :=
  ∑ p ∈ doubledPrimeFinset A, (Real.log p : ℂ) * stdExp (α * (2 * (p : ℝ)))

/-- Definitional equality for `doubledPrimeExpSum`. -/
theorem doubledPrimeExpSum_def (A α : ℝ) :
    doubledPrimeExpSum A α =
      ∑ p ∈ doubledPrimeFinset A, (Real.log p : ℂ) * stdExp (α * (2 * (p : ℝ))) := by rfl

@[simp, grind =]
theorem doubledPrimeExpSum_add_intCast (A α : ℝ) (m : ℤ) :
    doubledPrimeExpSum A (α + m) = doubledPrimeExpSum A α := by
  simp only [doubledPrimeExpSum_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (α + (m : ℝ)) * (2 * (p : ℝ)) = α * (2 * (p : ℝ)) + ((2 * m * (p : ℤ) : ℤ) : ℝ) by
    push_cast; ring, stdExp_add_intCast]

@[simp, grind =]
theorem doubledPrimeExpSum_add_one (A α : ℝ) :
    doubledPrimeExpSum A (α + 1) = doubledPrimeExpSum A α := by
  simpa using doubledPrimeExpSum_add_intCast A α 1

/-- Periodicity of `doubledPrimeExpSum A` with period $1$. -/
theorem doubledPrimeExpSum_periodic (A : ℝ) :
    Function.Periodic (doubledPrimeExpSum A) 1 := doubledPrimeExpSum_add_one A

/-- Continuity of `doubledPrimeExpSum A`. -/
@[fun_prop]
theorem continuous_doubledPrimeExpSum (A : ℝ) : Continuous (doubledPrimeExpSum A) := by
  rw [show doubledPrimeExpSum A =
    fun α ↦ ∑ p ∈ doubledPrimeFinset A, (Real.log p : ℂ) * stdExp (α * (2 * (p : ℝ))) from
    funext (doubledPrimeExpSum_def A)]
  fun_prop

/-- Finite set of integers $n \in \mathbb{Z}$ in the window $(N/2 - A, N/2 + A]$. -/
noncomputable def windowIntFinset (N : ℕ) (A : ℝ) : Finset ℤ :=
  (Finset.Icc (⌊(N : ℝ) / 2 - A⌋ + 1) ⌊(N : ℝ) / 2 + A⌋).filter
    (fun n : ℤ ↦ (N : ℝ) / 2 - A < n ∧ (n : ℝ) ≤ (N : ℝ) / 2 + A)

/-- Definitional equality for `windowIntFinset`. -/
theorem windowIntFinset_def (N : ℕ) (A : ℝ) :
    windowIntFinset N A =
      (Finset.Icc (⌊(N : ℝ) / 2 - A⌋ + 1) ⌊(N : ℝ) / 2 + A⌋).filter
        (fun n : ℤ ↦ (N : ℝ) / 2 - A < n ∧ (n : ℝ) ≤ (N : ℝ) / 2 + A) := by rfl

/-- Unconditional membership characterization for `windowIntFinset`. -/
@[simp, grind =]
theorem mem_windowIntFinset_iff {N : ℕ} {A : ℝ} {n : ℤ} :
    n ∈ windowIntFinset N A ↔ (N : ℝ) / 2 - A < n ∧ (n : ℝ) ≤ (N : ℝ) / 2 + A := by
  rw [windowIntFinset_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hlo, hhi⟩ ↦ ⟨⟨?_, Int.le_floor.mpr hhi⟩, hlo, hhi⟩⟩
  have hlt : ⌊(N : ℝ) / 2 - A⌋ < n := Int.floor_lt.mpr hlo
  omega

/-- Identification of `windowIntFinset N A` with the half-open integer interval
`Finset.Ioc ⌊(N : ℝ) / 2 - A⌋ ⌊(N : ℝ) / 2 + A⌋`. -/
theorem windowIntFinset_eq_Ioc (N : ℕ) (A : ℝ) :
    windowIntFinset N A = Finset.Ioc ⌊(N : ℝ) / 2 - A⌋ ⌊(N : ℝ) / 2 + A⌋ := by
  ext n
  rw [mem_windowIntFinset_iff, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

/-- Finite set of natural numbers $n \in \mathbb{N}$ satisfying $2 < n \le A$. -/
noncomputable def doubledIntFinset (A : ℝ) : Finset ℕ := Finset.Icc 3 ⌊A⌋₊

/-- Definitional equality for `doubledIntFinset`. -/
theorem doubledIntFinset_def (A : ℝ) : doubledIntFinset A = Finset.Icc 3 ⌊A⌋₊ := by rfl

@[simp, grind =]
theorem mem_doubledIntFinset_iff {A : ℝ} {n : ℕ} :
    n ∈ doubledIntFinset A ↔ (2 : ℝ) < n ∧ (n : ℝ) ≤ A := by
  rw [doubledIntFinset_def, Finset.mem_Icc]
  constructor
  · rintro ⟨hn3, hnA⟩
    have hn_gt2 : (2 : ℝ) < n := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]
    have hA_nonneg : 0 ≤ A := by
      by_contra! hA_neg
      have hfl0 : ⌊A⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact ⟨hn_gt2, (Nat.cast_le.mpr hnA).trans (Nat.floor_le hA_nonneg)⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by linarith [show 2 < n by exact_mod_cast hlo], Nat.le_floor hhi⟩

/-- Unweighted windowed integer exponential sum
$u(\beta, A) = \sum_{N/2 - A < n \le N/2 + A} e(\beta n)$. -/
noncomputable def windowIntExpSum (N : ℕ) (A β : ℝ) : ℂ :=
  ∑ n ∈ windowIntFinset N A, stdExp (β * (n : ℝ))

/-- Definitional equality for `windowIntExpSum`. -/
theorem windowIntExpSum_def (N : ℕ) (A β : ℝ) :
    windowIntExpSum N A β = ∑ n ∈ windowIntFinset N A, stdExp (β * (n : ℝ)) := by rfl

@[simp, grind =]
theorem windowIntExpSum_add_intCast (N : ℕ) (A β : ℝ) (m : ℤ) :
    windowIntExpSum N A (β + m) = windowIntExpSum N A β := by
  simp only [windowIntExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (β + (m : ℝ)) * (n : ℝ) = β * n + ((m * n : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

@[simp, grind =]
theorem windowIntExpSum_add_one (N : ℕ) (A β : ℝ) :
    windowIntExpSum N A (β + 1) = windowIntExpSum N A β := by
  simpa using windowIntExpSum_add_intCast N A β 1

/-- Periodicity of `windowIntExpSum N A` with period $1$. -/
theorem windowIntExpSum_periodic (N : ℕ) (A : ℝ) :
    Function.Periodic (windowIntExpSum N A) 1 := windowIntExpSum_add_one N A

/-- Continuity of `windowIntExpSum N A`. -/
@[fun_prop]
theorem continuous_windowIntExpSum (N : ℕ) (A : ℝ) : Continuous (windowIntExpSum N A) := by
  rw [show windowIntExpSum N A =
    fun β ↦ ∑ n ∈ windowIntFinset N A, stdExp (β * (n : ℝ)) from
    funext (windowIntExpSum_def N A)]
  fun_prop

/-- Unweighted doubled integer exponential sum
$\tilde{u}(\beta, A) = \sum_{2 < n \le A} e(\beta \cdot 2n)$. -/
noncomputable def doubledIntExpSum (A β : ℝ) : ℂ :=
  ∑ n ∈ doubledIntFinset A, stdExp (β * (2 * (n : ℝ)))

/-- Definitional equality for `doubledIntExpSum`. -/
theorem doubledIntExpSum_def (A β : ℝ) :
    doubledIntExpSum A β = ∑ n ∈ doubledIntFinset A, stdExp (β * (2 * (n : ℝ))) := by rfl

@[simp, grind =]
theorem doubledIntExpSum_add_intCast (A β : ℝ) (m : ℤ) :
    doubledIntExpSum A (β + m) = doubledIntExpSum A β := by
  simp only [doubledIntExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (β + (m : ℝ)) * (2 * (n : ℝ)) = β * (2 * (n : ℝ)) + ((2 * m * (n : ℤ) : ℤ) : ℝ) by
    push_cast; ring, stdExp_add_intCast]

@[simp, grind =]
theorem doubledIntExpSum_add_one (A β : ℝ) :
    doubledIntExpSum A (β + 1) = doubledIntExpSum A β := by
  simpa using doubledIntExpSum_add_intCast A β 1

/-- Periodicity of `doubledIntExpSum A` with period $1$. -/
theorem doubledIntExpSum_periodic (A : ℝ) :
    Function.Periodic (doubledIntExpSum A) 1 := doubledIntExpSum_add_one A

/-- Continuity of `doubledIntExpSum A`. -/
@[fun_prop]
theorem continuous_doubledIntExpSum (A : ℝ) : Continuous (doubledIntExpSum A) := by
  rw [show doubledIntExpSum A =
    fun β ↦ ∑ n ∈ doubledIntFinset A, stdExp (β * (2 * (n : ℝ))) from
    funext (doubledIntExpSum_def A)]
  fun_prop

/-- Archimedean singular integral
$J(N, A) = \int_{-1/\tau}^{1 - 1/\tau} u(\beta, A)^2\,\tilde{u}(\beta, A)\,e(-N\beta)\,d\beta$. -/
noncomputable def archimedeanSingularIntegral (N : ℕ) (A τ : ℝ) : ℂ :=
  ∫ β in (-(1 / τ))..(1 - 1 / τ),
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)

/-- Definitional equality for `archimedeanSingularIntegral`. -/
theorem archimedeanSingularIntegral_def (N : ℕ) (A τ : ℝ) :
    archimedeanSingularIntegral N A τ =
      ∫ β in (-(1 / τ))..(1 - 1 / τ),
        (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β) := by rfl

/-- By $1$-periodicity, `archimedeanSingularIntegral N A τ` equals the integral over
$[c, c + 1]$ for every real shift $c \in \mathbb{R}$. -/
theorem archimedeanSingularIntegral_eq_integral_add_one (N : ℕ) (A τ c : ℝ) :
    archimedeanSingularIntegral N A τ =
      ∫ β in c..(c + 1),
        (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β) := by
  let f : ℝ → ℂ := fun β ↦
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)
  have hper : Function.Periodic f 1 := fun β ↦ by
    dsimp [f]
    rw [windowIntExpSum_add_one, doubledIntExpSum_add_one,
      show -(N : ℝ) * (β + 1) = -(N : ℝ) * β - ((N : ℤ) : ℝ) by push_cast; ring,
      stdExp_sub_intCast]
  have heq := hper.intervalIntegral_add_eq (-(1 / τ)) c
  rw [archimedeanSingularIntegral_def, show (1 : ℝ) - 1 / τ = -(1 / τ) + 1 by ring]
  exact heq

/-- Independence of $\tau$: `archimedeanSingularIntegral N A τ` coincides with the
integral over $[0, 1]$. -/
theorem archimedeanSingularIntegral_eq_integral_zero_one (N : ℕ) (A τ : ℝ) :
    archimedeanSingularIntegral N A τ =
      ∫ β in (0 : ℝ)..1,
        (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β) := by
  simpa using archimedeanSingularIntegral_eq_integral_add_one N A τ 0

/-- Arithmetic-progression Chebyshev prime-log sum
$\theta(t; q, r) = \sum_{p \le t,\, p \equiv r \pmod q} \log p$. -/
noncomputable def progChebyshevTheta (t : ℝ) (q : ℕ) (r : ℤ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]), Real.log p

/-- Definitional equality for `progChebyshevTheta`. -/
theorem progChebyshevTheta_def (t : ℝ) (q : ℕ) (r : ℤ) :
    progChebyshevTheta t q r =
      ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q]),
        Real.log p := by rfl

/-- When $t < 2$, `progChebyshevTheta t q r` vanishes. -/
@[simp, grind =]
theorem progChebyshevTheta_of_lt_two {t : ℝ} (ht : t < 2) (q : ℕ) (r : ℤ) :
    progChebyshevTheta t q r = 0 := by
  rw [progChebyshevTheta_def]
  have hfl : ⌊t⌋₊ < 2 := by
    rcases lt_or_ge t 0 with ht0 | ht0
    · rw [Nat.floor_of_nonpos ht0.le]
      omega
    · exact (Nat.floor_lt ht0).mpr ht
  have hemp : Finset.Icc 2 ⌊t⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
  simp [hemp]

/-- Nonnegativity $\theta(t; q, r) \ge 0$ of `progChebyshevTheta`. -/
theorem progChebyshevTheta_nonneg (t : ℝ) (q : ℕ) (r : ℤ) : 0 ≤ progChebyshevTheta t q r := by
  rw [progChebyshevTheta_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)

/-- Windowed Chebyshev prime-log sum $\theta(N, A) = \sum_{N/2 - A < p \le N/2 + A} \log p$. -/
noncomputable def windowChebyshevTheta (N : ℕ) (A : ℝ) : ℝ :=
  ∑ p ∈ windowPrimeFinset N A, Real.log p

/-- Definitional equality for `windowChebyshevTheta`. -/
theorem windowChebyshevTheta_def (N : ℕ) (A : ℝ) :
    windowChebyshevTheta N A = ∑ p ∈ windowPrimeFinset N A, Real.log p := by rfl

/-- Nonnegativity $\theta(N, A) \ge 0$ of `windowChebyshevTheta`. -/
theorem windowChebyshevTheta_nonneg (N : ℕ) (A : ℝ) : 0 ≤ windowChebyshevTheta N A := by
  rw [windowChebyshevTheta_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [mem_windowPrimeFinset_iff] at hp
  exact Real.log_nonneg (by exact_mod_cast hp.1.one_le)

@[simp, grind =]
theorem windowPrimeExpSum_zero_right (N : ℕ) (A : ℝ) :
    windowPrimeExpSum N A 0 = (windowChebyshevTheta N A : ℂ) := by
  simp [windowPrimeExpSum_def, windowChebyshevTheta_def]

end Papers.arxiv_1404_3296
