module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle-Method Integral Decomposition and Archimedean Singular Integral

This module formalizes the circle-method integral decomposition of the logarithmic representation
weight $R(N, A)$ over the shifted unit interval $[-1/\tau, 1 - 1/\tau]$ into shifted major and
minor arcs, together with the exact lattice-counting formula, asymptotic evaluation, and
major-arc oscillatory truncation estimate for the Archimedean singular integral $J(N, A)$ in
Jin Li (`arXiv:1404.3296v1`).

## Main declarations

- `integral_add_one_stdExp_intCast_mul`: unit-interval orthogonality
  $\int_c^{c + 1} e(k\alpha)\,d\alpha = \delta_{k, 0}$ for $c \in \mathbb{R}$ and
  $k \in \mathbb{Z}$.
- `evenTernaryRepWeight_eq_intervalIntegral`,
  `evenTernaryRepWeight_eq_major_add_minor_integral`,
  `integral_shiftedMajorArcUnion_eq_sum`: circle-method representation of $R(N, A)$,
  partition into shifted major and minor arc integrals, and decomposition over reduced fractions
  $a/q$ for $2 Q^2 < \tau$.
- `archimedeanSingularIntegral_eq_card`,
  `abs_archimedeanSingularIntegral_sub_sq_le`,
  `exists_archimedeanSingularIntegral_asymptotic`,
  `not_exists_archimedeanSingularIntegral_two_mul_sq`: exact lattice-triple count for
  $J(N, A)$, uniform asymptotic $J(N, A) = A^2 + O(A)$ for even $N$, and refutation of the
  unrepaired coefficient $2 A^2$ on the paper's standing scale parameters.
- `norm_windowIntExpSum_le_of_abs_le_half`,
  `norm_windowIntExpSum_le_two`,
  `norm_windowIntExpSum_le_two_mul_add_one`,
  `norm_doubledIntExpSum_le_of_abs_le_quarter`,
  `norm_doubledIntExpSum_le_max`: geometric-progression and cardinality bounds for
  $u(\beta, A)$ and $\tilde{u}(\beta, A)$.
- `norm_integral_Icc_inv_tau_sub_archimedeanSingularIntegral_le`,
  `exists_norm_majorArcKernelIntegral_sub_sq_le`: oscillatory tail bound from
  $[-1/\tau, 1/\tau]$ to $J(N, A)$ and resulting asymptotic
  $A^2 + O(A^2 e^{-2\varepsilon\sqrt{\log N}})$ under the standing parameter choices.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.3 (Decomposition into major and minor arcs):
  `integral_add_one_stdExp_intCast_mul`,
  `evenTernaryRepWeight_eq_intervalIntegral`,
  `evenTernaryRepWeight_eq_major_add_minor_integral`,
  `integral_shiftedMajorArcUnion_eq_sum`.
- `arXiv:1404.3296v1`, Section 3.4 (Archimedean singular integral $J(N, A)$):
  `archimedeanSingularIntegral_eq_card`,
  `abs_archimedeanSingularIntegral_sub_sq_le`,
  `exists_archimedeanSingularIntegral_asymptotic`,
  `not_exists_archimedeanSingularIntegral_two_mul_sq`.
- `arXiv:1404.3296v1`, Section 3.4 (Major-arc kernel truncation on $[-1/\tau, 1/\tau]$):
  `norm_windowIntExpSum_le_of_abs_le_half`,
  `norm_windowIntExpSum_le_two`,
  `norm_windowIntExpSum_le_two_mul_add_one`,
  `norm_doubledIntExpSum_le_of_abs_le_quarter`,
  `norm_doubledIntExpSum_le_max`,
  `norm_integral_Icc_inv_tau_sub_archimedeanSingularIntegral_le`,
  `exists_norm_majorArcKernelIntegral_sub_sq_le`.

## Formalization notes

- In Section 3.4 of `arXiv:1404.3296v1`, the evaluation of $J(N, A)$ states $J(N, A) = 2A^2 + O(A)$
  (with a typo $A - d_3$ for $A - d_1$ in the penultimate line) because the inner condition
  $2 n_3 < A \pm d_1$ was counted without dividing by $2$; the same factor of $2$ propagates to
  the truncated major-arc integral $\int_{-1/\tau}^{1/\tau} u(\beta, A)^2 \tilde{u}(\beta, A)
  e(-N\beta)\,d\beta$. For even $N$ and $A \ge 1$, the true asymptotic is $J(N, A) = A^2 + O(A)$
  (`abs_archimedeanSingularIntegral_sub_sq_le`), and the coefficient $2$ does not
  hold on the paper's scale parameters
  (`not_exists_archimedeanSingularIntegral_two_mul_sq`); correspondingly, the
  truncated kernel integral is $A^2 + O(A^2 e^{-2\varepsilon\sqrt{\log N}})$
  (`exists_norm_majorArcKernelIntegral_sub_sq_le`).
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Additive-character orthogonality and circle-method decomposition of $R(N, A)$ -/

/-- Orthogonality of `CircleMethod.stdExp` over any unit-length interval $[c, c + 1]$: for every
$c \in \mathbb{R}$ and $k \in \mathbb{Z}$, $\int_c^{c + 1} e(k\alpha)\,d\alpha$ equals $1$ when
$k = 0$ and $0$ otherwise. -/
theorem integral_add_one_stdExp_intCast_mul (c : ℝ) (k : ℤ) :
    (∫ α in c..(c + 1), stdExp ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun α : ℝ ↦ stdExp ((k : ℝ) * α)) 1 := fun α ↦ by
    dsimp
    rw [mul_add, mul_one, stdExp_add_intCast]
  have hshift := hper.intervalIntegral_add_eq c 0
  rw [zero_add] at hshift
  rw [hshift]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte]
    set z : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hz_ne : z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ stdExp ((k : ℝ) * t) / z) (stdExp ((k : ℝ) * α)) α := by
      intro α _
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) ((k : ℝ) * 1) α :=
        ((hasDerivAt_id α).const_mul (k : ℝ))
      have hd := ((hasDerivAt_stdExp ((k : ℝ) * α)).scomp α hlin).div_const z
      have hval : (((k : ℝ) * 1) • (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * α))) / z =
          stdExp ((k : ℝ) * α) := by
        rw [Complex.real_smul, mul_one, Complex.ofReal_intCast]
        dsimp [z]
        field_simp [hz_ne]
      rwa [hval] at hd
    have hint : IntervalIntegrable (fun α : ℝ ↦ stdExp ((k : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun α : ℝ ↦ stdExp ((k : ℝ) * α)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      mul_one, mul_zero, stdExp_intCast, stdExp_zero, sub_self]

/-- Circle-method interval-integral formula
$R(N, A) = \int_{-1/\tau}^{1 - 1/\tau} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha$
for `evenTernaryRepWeight`. -/
theorem evenTernaryRepWeight_eq_intervalIntegral (N : ℕ) (A τ : ℝ) :
    ((evenTernaryRepWeight N A : ℝ) : ℂ) =
      ∫ α in (-(1 / τ))..(1 - 1 / τ),
        (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α) := by
  set P : Finset (ℕ × ℕ × ℕ) :=
    windowPrimeFinset N A ×ˢ (windowPrimeFinset N A ×ˢ doubledPrimeFinset A)
  have hexpand : ∀ α : ℝ,
      (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α) =
        ∑ t ∈ P, ((Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 : ℝ) : ℂ) *
          stdExp ((((t.1 + t.2.1 + 2 * t.2.2 : ℕ) : ℤ) - (N : ℤ) : ℤ) * α) := by
    intro α
    dsimp only [P]
    simp_rw [Finset.sum_product]
    rw [sq, windowPrimeExpSum_def, doubledPrimeExpSum_def, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum (windowPrimeFinset N A), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
    have hexp :
        stdExp (α * (p₁ : ℝ)) * stdExp (α * (p₂ : ℝ)) *
            stdExp (α * (2 * (p₃ : ℝ))) * stdExp (-(N : ℝ) * α) =
          stdExp ((((p₁ + p₂ + 2 * p₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) * α) := by
      rw [← stdExp_add, ← stdExp_add, ← stdExp_add]
      congr 1
      push_cast
      ring
    calc ((Real.log p₁ : ℂ) * stdExp (α * p₁) * ((Real.log p₂ : ℂ) * stdExp (α * p₂)) *
            ((Real.log p₃ : ℂ) * stdExp (α * (2 * p₃))) * stdExp (-(N : ℝ) * α))
        = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) * (Real.log p₃ : ℂ)) *
            (stdExp (α * p₁) * stdExp (α * p₂) * stdExp (α * (2 * p₃)) *
              stdExp (-(N : ℝ) * α)) := by ring
      _ = ((Real.log p₁ * Real.log p₂ * Real.log p₃ : ℝ) : ℂ) *
            stdExp ((((p₁ + p₂ + 2 * p₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) * α) := by
          rw [hexp]
          push_cast
          rfl
  simp_rw [hexpand, show (1 : ℝ) - 1 / τ = -(1 / τ) + 1 by ring]
  rw [intervalIntegral.integral_finsetSum fun t _ ↦
    (by fun_prop : Continuous fun α : ℝ ↦
      ((Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 : ℝ) : ℂ) *
        stdExp ((((t.1 + t.2.1 + 2 * t.2.2 : ℕ) : ℤ) - (N : ℤ) : ℤ) * α)).intervalIntegrable _ _]
  have hterm : ∀ t ∈ P,
      (∫ α in (-(1 / τ))..(-(1 / τ) + 1),
          ((Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 : ℝ) : ℂ) *
            stdExp ((((t.1 + t.2.1 + 2 * t.2.2 : ℕ) : ℤ) - (N : ℤ) : ℤ) * α)) =
        if t.1 + t.2.1 + 2 * t.2.2 = N then
          ((Real.log t.1 * Real.log t.2.1 * Real.log t.2.2 : ℝ) : ℂ)
        else 0 := by
    intro t _
    rw [intervalIntegral.integral_const_mul, integral_add_one_stdExp_intCast_mul]
    have hiff : (((t.1 + t.2.1 + 2 * t.2.2 : ℕ) : ℤ) - (N : ℤ)) = 0 ↔
        t.1 + t.2.1 + 2 * t.2.2 = N := by
      rw [sub_eq_zero]
      exact_mod_cast Iff.rfl
    by_cases hEq : t.1 + t.2.1 + 2 * t.2.2 = N
    · rw [ite_eq_left (hiff.mpr hEq), ite_eq_left hEq, mul_one]
    · rw [ite_eq_right (mt hiff.mp hEq), ite_eq_right hEq, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    ← evenTernaryPrimeTriples_eq_filter_product N A, evenTernaryRepWeight_def, Complex.ofReal_sum]

/-- Partition of `evenTernaryRepWeight` into integrals over
`shiftedMajorArcUnion` and `shiftedMinorArcs`:
$R(N, A) = \int_{\mathcal{M}} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha
  + \int_{m} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha$. -/
theorem evenTernaryRepWeight_eq_major_add_minor_integral (N : ℕ) (A Q τ : ℝ) :
    ((evenTernaryRepWeight N A : ℝ) : ℂ) =
      (∫ α in shiftedMajorArcUnion Q τ,
        (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)) +
      (∫ α in shiftedMinorArcs Q τ,
        (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)) := by
  set g : ℝ → ℂ := fun α ↦
    (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hint : MeasureTheory.IntegrableOn g (shiftedUnitInterval τ) := by
    rw [shiftedUnitInterval_def]
    exact hg_cont.continuousOn.integrableOn_Icc
  rw [evenTernaryRepWeight_eq_intervalIntegral N A τ,
    intervalIntegral.integral_of_le (by linarith : -(1 / τ) ≤ 1 - 1 / τ),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← shiftedUnitInterval_def,
    ← shiftedMajorArcUnion_union_shiftedMinorArcs Q τ,
    MeasureTheory.setIntegral_union (disjoint_shiftedMajorArcUnion_shiftedMinorArcs Q τ)
      (measurableSet_shiftedMinorArcs Q τ)
      (hint.mono_set (shiftedMajorArcUnion_subset Q τ))
      (hint.mono_set (shiftedMinorArcs_subset Q τ))]

/-- Decomposition of the integral of a continuous function $g : \mathbb{R} \to \mathbb{C}$ over
`shiftedMajorArcUnion Q τ` into a double sum of interval integrals over
$[a/q - 1/\tau, a/q + 1/\tau]$ whenever $2 Q^2 < \tau$. -/
theorem integral_shiftedMajorArcUnion_eq_sum {Q τ : ℝ} (hτ : 2 * Q ^ 2 < τ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ α in shiftedMajorArcUnion Q τ, g α) =
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
          ∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), g α := by
  set idx : Finset (Σ _q : ℕ, ℕ) :=
    (Finset.Icc 1 ⌊Q⌋₊).sigma fun q ↦ (Finset.range q).filter (Nat.Coprime · q)
  have hunion : shiftedMajorArcUnion Q τ = ⋃ p ∈ idx, shiftedMajorArc p.1 p.2 τ := by
    ext α
    rw [mem_shiftedMajorArcUnion_iff]
    simp only [idx, Set.mem_iUnion, Finset.mem_sigma, Finset.mem_filter, Sigma.exists]
    exact ⟨fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩,
      fun ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩⟩
  have hq_le_Q : ∀ {q : ℕ}, q ∈ Finset.Icc 1 ⌊Q⌋₊ → 1 ≤ q ∧ (q : ℝ) ≤ Q := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hQ_nn : 0 ≤ Q := by
      by_contra! hneg
      have hfl0 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact ⟨hq.1, (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hQ_nn)⟩
  have hdisj : Set.Pairwise (idx : Set (Σ _q : ℕ, ℕ))
      (Function.onFun Disjoint fun p ↦ shiftedMajorArc p.1 p.2 τ) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, idx] at hp₁ hp₂
    obtain ⟨hq₁1, hq₁Q⟩ := hq_le_Q hp₁.1
    obtain ⟨hq₂1, hq₂Q⟩ := hq_le_Q hp₂.1
    exact disjoint_shiftedMajorArc hq₁1 hq₁Q hq₂1 hq₂Q hp₁.2.2 hp₂.2.2 hτ fun hprod ↦
      hne (Sigma.ext (Prod.mk.inj hprod).1 (heq_of_eq (Prod.mk.inj hprod).2))
  have hint_unit : MeasureTheory.IntegrableOn g (shiftedUnitInterval τ) := by
    rw [shiftedUnitInterval_def]
    exact hg.continuousOn.integrableOn_Icc
  rw [hunion, MeasureTheory.integral_biUnion_finset idx
    (fun p _ ↦ measurableSet_shiftedMajorArc p.1 p.2 τ) hdisj
    (fun p _ ↦ hint_unit.mono_set (shiftedMajorArc_subset p.1 p.2 τ)), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨hq1, hqQ⟩ := hq_le_Q hq
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have h1Q : (1 : ℝ) ≤ Q := (show (1 : ℝ) ≤ q by exact_mod_cast hq1).trans hqQ
  have h2q : 2 * (q : ℝ) ≤ τ := by nlinarith [sq_nonneg Q]
  have hτ_pos : 0 < τ := by linarith [sq_nonneg Q]
  have hrad_nn : 0 ≤ 1 / τ := (one_div_pos.mpr hτ_pos).le
  rw [shiftedMajorArc_eq_Icc hq1 ha.1 h2q, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-! ### 2. Lattice-triple count, asymptotic $J(N, A) = A^2 + O(A)$, and counterexample -/

/-- Exact integer-lattice counting formula for `archimedeanSingularIntegral`:
$J(N, A)$ equals the number of triples $(n_1, n_2, n_3)$ with
$N/2 - A < n_1, n_2 \le N/2 + A$, $2 < n_3 \le A$, and $n_1 + n_2 + 2n_3 = N$. -/
theorem archimedeanSingularIntegral_eq_card (N : ℕ) (A τ : ℝ) :
    archimedeanSingularIntegral N A τ =
      ((((windowIntFinset N A ×ˢ (windowIntFinset N A ×ˢ doubledIntFinset A)).filter
        fun t ↦ t.1 + t.2.1 + 2 * (t.2.2 : ℤ) = (N : ℤ)).card : ℕ) : ℂ) := by
  set P : Finset (ℤ × ℤ × ℕ) :=
    windowIntFinset N A ×ˢ (windowIntFinset N A ×ˢ doubledIntFinset A)
  have hexpand : ∀ β : ℝ,
      (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β) =
        ∑ t ∈ P, stdExp (((t.1 + t.2.1 + 2 * (t.2.2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    dsimp only [P]
    simp_rw [Finset.sum_product]
    rw [sq, windowIntExpSum_def, doubledIntExpSum_def, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum (windowIntFinset N A), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [← stdExp_add, ← stdExp_add, ← stdExp_add]
    congr 1
    push_cast
    ring
  rw [archimedeanSingularIntegral_eq_integral_zero_one N A τ]
  simp_rw [hexpand]
  have h01 : (1 : ℝ) = (0 : ℝ) + 1 := by ring
  rw [h01, intervalIntegral.integral_finsetSum fun t _ ↦
    (by fun_prop : Continuous fun β : ℝ ↦
      stdExp (((t.1 + t.2.1 + 2 * (t.2.2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * β)).intervalIntegrable _ _]
  have hterm : ∀ t ∈ P,
      (∫ β in (0 : ℝ)..((0 : ℝ) + 1),
          stdExp (((t.1 + t.2.1 + 2 * (t.2.2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * β)) =
        if t.1 + t.2.1 + 2 * (t.2.2 : ℤ) = (N : ℤ) then (1 : ℂ) else 0 := by
    intro t _
    rw [integral_add_one_stdExp_intCast_mul]
    simp only [sub_eq_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_one]

private lemma sum_Icc_one_two_mul (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, (2 * (n : ℝ)) = (K : ℝ) * ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ih]
    push_cast
    ring

private lemma sum_Icc_three_two_mul_sub {A : ℝ} {K : ℕ} (hK : 3 ≤ K) :
    ∑ n ∈ Finset.Icc 3 K, 2 * (A - (n : ℝ)) =
      2 * A * ((K : ℝ) - 2) - ((K : ℝ) ^ 2 + (K : ℝ) - 6) := by
  have hsplit : Finset.Icc 1 K = insert 1 (insert 2 (Finset.Icc 3 K)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : 1 ∉ insert 2 (Finset.Icc 3 K) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h2_not : 2 ∉ Finset.Icc 3 K := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_id : ∑ n ∈ Finset.Icc 3 K, (2 * (n : ℝ)) = (K : ℝ) ^ 2 + (K : ℝ) - 6 := by
    have h := sum_Icc_one_two_mul K
    rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert h2_not] at h
    push_cast at h
    linarith
  have hcard : ((Finset.Icc 3 K).card : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.card_Icc]
    have hk : K + 1 - 3 = K - 2 := by omega
    rw [hk, Nat.cast_sub (by omega : 2 ≤ K)]
    norm_num
  have hsub : ∑ n ∈ Finset.Icc 3 K, 2 * (A - (n : ℝ)) =
      (∑ _n ∈ Finset.Icc 3 K, (2 * A)) - ∑ n ∈ Finset.Icc 3 K, (2 * (n : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsub, Finset.sum_const, nsmul_eq_mul, hcard, hsum_id]
  ring

private lemma card_latticeTriples_eq_sum_Ioo {M : ℕ} {A : ℝ} :
    (((windowIntFinset (M + M) A ×ˢ (windowIntFinset (M + M) A ×ˢ doubledIntFinset A)).filter
      fun t ↦ t.1 + t.2.1 + 2 * (t.2.2 : ℤ) = ((M + M : ℕ) : ℤ)).card) =
      ∑ n₃ ∈ Finset.Icc 3 ⌊A⌋₊, (Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card := by
  set T := (windowIntFinset (M + M) A ×ˢ (windowIntFinset (M + M) A ×ˢ doubledIntFinset A)).filter
    fun t ↦ t.1 + t.2.1 + 2 * (t.2.2 : ℤ) = ((M + M : ℕ) : ℤ)
  set S : Finset (Σ _n₃ : ℕ, ℤ) :=
    (Finset.Icc 3 ⌊A⌋₊).sigma fun n₃ ↦ Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉
  have hhalf : ((M + M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
  have hbij : T.card = S.card := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.2, t.1 - (M : ℤ)⟩) ?_ ?_ ?_
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, mem_windowIntFinset_iff,
        doubledIntFinset_def, hhalf] at ht
      rcases ht with ⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩, hn₃⟩, hsum⟩
      simp only [S, Finset.mem_sigma, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]
      refine ⟨hn₃, ?_, ?_⟩
      · push_cast
        linarith
      · have ht2 : (t.2.1 : ℝ) = (M : ℝ) - ((t.1 : ℝ) - (M : ℝ)) - 2 * (t.2.2 : ℝ) := by
          have hsumR : (t.1 : ℝ) + (t.2.1 : ℝ) + 2 * (t.2.2 : ℝ) = 2 * (M : ℝ) := by
            have := congrArg (Int.cast : ℤ → ℝ) hsum
            push_cast at this
            linarith
          linarith
        push_cast
        linarith
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [T, Finset.mem_filter] at ht₁ ht₂
      have hn₃_eq : t₁.2.2 = t₂.2.2 := (Sigma.mk.inj_iff.mp heq).1
      have hx₁_eq : t₁.1 - (M : ℤ) = t₂.1 - (M : ℤ) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have ht₁_eq : t₁.1 = t₂.1 := by linarith
      have ht₂_eq : t₁.2.1 = t₂.2.1 := by
        have h1 := ht₁.2
        have h2 := ht₂.2
        rw [ht₁_eq, hn₃_eq] at h1
        linarith
      exact Prod.ext ht₁_eq (Prod.ext ht₂_eq hn₃_eq)
    · intro p hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioo, Int.floor_lt,
        Int.lt_ceil] at hp
      rcases hp with ⟨⟨hn₃3, hn₃A⟩, hxlo, hxhi⟩
      have hn₃_pos : (0 : ℝ) < p.1 := by exact_mod_cast (by omega : 0 < p.1)
      let n₁ : ℤ := (M : ℤ) + p.2
      let n₂ : ℤ := (M : ℤ) - p.2 - 2 * (p.1 : ℤ)
      refine ⟨(n₁, n₂, p.1), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_product, mem_windowIntFinset_iff,
          doubledIntFinset_def, Finset.mem_Icc, hhalf]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hn₃3, hn₃A⟩⟩, ?_⟩
        · dsimp [n₁]; push_cast; linarith
        · dsimp [n₁]; push_cast; linarith
        · dsimp [n₂]; push_cast; linarith
        · dsimp [n₂]; push_cast; linarith
        · dsimp [n₁, n₂]; ring
      · ext
        · rfl
        · exact heq_of_eq (by dsimp [n₁]; ring)
  rw [hbij, Finset.card_sigma]

private lemma abs_card_Ioo_sub_two_mul_le {A : ℝ} {n₃ : ℕ} (hn₃ : (n₃ : ℝ) ≤ A) :
    |((Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card : ℝ) - 2 * (A - (n₃ : ℝ))| ≤ 1 := by
  rw [Int.card_Ioo]
  set m : ℤ := ⌈A - 2 * (n₃ : ℝ)⌉ - ⌊-A⌋ - 1
  have hm_lo : 2 * (A - (n₃ : ℝ)) - 1 ≤ (m : ℝ) := by
    have h1 : A - 2 * (n₃ : ℝ) ≤ (⌈A - 2 * (n₃ : ℝ)⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌊-A⌋ : ℝ) ≤ -A := Int.floor_le _
    dsimp [m]
    push_cast
    linarith
  have hm_hi : (m : ℝ) ≤ 2 * (A - (n₃ : ℝ)) + 1 := by
    have h1 : (⌈A - 2 * (n₃ : ℝ)⌉ : ℝ) < A - 2 * (n₃ : ℝ) + 1 := Int.ceil_lt_add_one _
    have h2 : -A - 1 < (⌊-A⌋ : ℝ) := Int.sub_one_lt_floor _
    dsimp [m]
    push_cast
    linarith
  rw [abs_le]
  rcases le_or_gt 0 m with hm0 | hm_neg
  · have htoNat : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [htoNat]
    exact ⟨by linarith, by linarith⟩
  · have htoNat : m.toNat = 0 := Int.toNat_of_nonpos hm_neg.le
    have hm_negR : (m : ℝ) < 0 := by exact_mod_cast hm_neg
    rw [htoNat, Nat.cast_zero]
    exact ⟨by linarith, by linarith⟩

/-- Uniform quantitative asymptotic $|J(N, A) - A^2| \le 6 A$ for
`archimedeanSingularIntegral` at every even integer $N$, real $A \ge 1$, and shift
parameter $\tau \in \mathbb{R}$. -/
theorem abs_archimedeanSingularIntegral_sub_sq_le {N : ℕ} (hN : Even N) {A : ℝ} (hA : 1 ≤ A)
    (τ : ℝ) :
    ‖archimedeanSingularIntegral N A τ - ((A ^ 2 : ℝ) : ℂ)‖ ≤ 6 * A := by
  obtain ⟨M, rfl⟩ := hN
  rw [archimedeanSingularIntegral_eq_card, card_latticeTriples_eq_sum_Ioo]
  set K : ℕ := ⌊A⌋₊
  set J_nat : ℕ := ∑ n₃ ∈ Finset.Icc 3 K, (Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card
  have hnorm : ‖((J_nat : ℂ) - ((A ^ 2 : ℝ) : ℂ))‖ = |(J_nat : ℝ) - A ^ 2| := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  rcases lt_or_ge A 3 with hA3 | hA3
  · have hK_lt3 : K < 3 := (Nat.floor_lt (by positivity)).mpr hA3
    have hemp : Finset.Icc 3 K = ∅ := Finset.Icc_eq_empty (by omega)
    have hJ0 : J_nat = 0 := by dsimp [J_nat]; rw [hemp, Finset.sum_empty]
    rw [hJ0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg A)]
    nlinarith
  · have hK3 : 3 ≤ K := Nat.le_floor hA3
    have hKA : (K : ℝ) ≤ A := Nat.floor_le (by positivity)
    have hAK1 : A < (K : ℝ) + 1 := Nat.lt_floor_add_one A
    set S : ℝ := ∑ n₃ ∈ Finset.Icc 3 K, 2 * (A - (n₃ : ℝ))
    have hJS : |(J_nat : ℝ) - S| ≤ A := by
      have hcast : (J_nat : ℝ) - S =
          ∑ n₃ ∈ Finset.Icc 3 K,
            (((Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card : ℝ) - 2 * (A - (n₃ : ℝ))) := by
        dsimp [J_nat, S]
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
      rw [hcast]
      have hcard : ((Finset.Icc 3 K).card : ℝ) ≤ A := by
        have hc : (Finset.Icc 3 K).card ≤ K := by rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr hc).trans hKA
      calc |∑ n₃ ∈ Finset.Icc 3 K,
              (((Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card : ℝ) - 2 * (A - (n₃ : ℝ)))|
          ≤ ∑ n₃ ∈ Finset.Icc 3 K,
              |((Finset.Ioo ⌊-A⌋ ⌈A - 2 * (n₃ : ℝ)⌉).card : ℝ) - 2 * (A - (n₃ : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n₃ ∈ Finset.Icc 3 K, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n₃ hn₃ ↦ abs_card_Ioo_sub_two_mul_le ?_
            rw [Finset.mem_Icc] at hn₃
            exact (Nat.cast_le.mpr hn₃.2).trans hKA
        _ = ((Finset.Icc 3 K).card : ℝ) := by simp
        _ ≤ A := hcard
    have hSA : |S - A ^ 2| ≤ 5 * A := by
      have hS_eq : S = 2 * A * ((K : ℝ) - 2) - ((K : ℝ) ^ 2 + (K : ℝ) - 6) :=
        sum_Icc_three_two_mul_sub hK3
      set δ : ℝ := A - (K : ℝ)
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
      have hδ1 : δ < 1 := by dsimp [δ]; linarith
      have hid : S - A ^ 2 = -5 * A + 6 + δ * (1 - δ) := by
        rw [hS_eq]
        dsimp [δ]
        ring
      rw [hid, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    calc |(J_nat : ℝ) - A ^ 2|
        = |((J_nat : ℝ) - S) + (S - A ^ 2)| := by ring_nf
      _ ≤ |(J_nat : ℝ) - S| + |S - A ^ 2| := abs_add_le _ _
      _ ≤ A + 5 * A := add_le_add hJS hSA
      _ = 6 * A := by ring

/-- Existential $O(A)$ asymptotic bound $J(N, A) = A^2 + O(A)$ for
`archimedeanSingularIntegral` uniformly over even $N$, $A \ge 1$, and
$\tau \in \mathbb{R}$. -/
theorem exists_archimedeanSingularIntegral_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, Even N → ∀ {A : ℝ}, 1 ≤ A → ∀ τ : ℝ,
      ‖archimedeanSingularIntegral N A τ - ((A ^ 2 : ℝ) : ℂ)‖ ≤ C * A := by
  refine ⟨6, by norm_num, ?_⟩
  intro N hN A hA τ
  exact abs_archimedeanSingularIntegral_sub_sq_le hN hA τ

/-- On the paper's standing scale parameters $A = N e^{-\varepsilon\sqrt{\log N}}$ and
$\tau = A^2 N^{-1} Q^{-1}$ with $\varepsilon > 0$, the unrepaired asymptotic
$J(N, A) = 2 A^2 + O(A)$ fails for every implied constant $C > 0$ and threshold
$N_0 \in \mathbb{N}$. -/
theorem not_exists_archimedeanSingularIntegral_two_mul_sq {ε lam : ℝ} (hε : 0 < ε) :
    ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖archimedeanSingularIntegral N (windowWidthA N ε) (arcParamTau N ε lam) -
        ((2 * (windowWidthA N ε) ^ 2 : ℝ) : ℂ)‖ ≤ C * windowWidthA N ε := by
  rintro ⟨C, N₀, hC_pos, hbound⟩
  set S₀ : ℝ := ε + C + 7
  have hS₀_pos : 1 < S₀ := by dsimp [S₀]; linarith
  set K : ℕ := max N₀ (⌊Real.exp (S₀ ^ 2)⌋₊ + 1)
  set N : ℕ := K + K
  have hN_even : Even N := ⟨K, rfl⟩
  have hN₀_le : N₀ ≤ N := by
    have hK : N₀ ≤ K := le_max_left _ _
    dsimp [N]
    omega
  have hexp_lt_N : Real.exp (S₀ ^ 2) < (N : ℝ) := by
    have hfl : Real.exp (S₀ ^ 2) < (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp (S₀ ^ 2))
    have hle : (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) ≤ N := by
      have hK : ⌊Real.exp (S₀ ^ 2)⌋₊ + 1 ≤ K := le_max_right _ _
      dsimp [N]
      omega
    exact hfl.trans_le (by exact_mod_cast hle)
  have hNR_pos : (0 : ℝ) < N := (Real.exp_pos _).trans hexp_lt_N
  have hlog_gt : S₀ ^ 2 < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  set s : ℝ := Real.sqrt (Real.log N)
  have hs_gt : S₀ < s := by
    have h0 : 0 ≤ S₀ := by linarith
    simpa [s, Real.sqrt_sq h0] using Real.sqrt_lt_sqrt (sq_nonneg S₀) hlog_gt
  have hs_sq : s ^ 2 = Real.log N := Real.sq_sqrt (by linarith [sq_nonneg S₀])
  have hN_exp : (N : ℝ) = Real.exp (s ^ 2) := by
    rw [hs_sq, Real.exp_log hNR_pos]
  have hA_eq : windowWidthA N ε = Real.exp (s ^ 2 - ε * s) := by
    rw [windowWidthA_def]
    change (N : ℝ) * Real.exp (-ε * s) = Real.exp (s ^ 2 - ε * s)
    rw [hN_exp, ← Real.exp_add]
    congr 1
    ring
  have hA_gt : C + 7 < windowWidthA N ε := by
    have hexp_arg : C + 7 < s ^ 2 - ε * s := by
      have h1 : 1 < s := hS₀_pos.trans hs_gt
      have h2 : C + 7 < s - ε := by dsimp [S₀] at hs_gt; linarith
      have hpos : 0 < C + 7 := by linarith
      nlinarith
    have hlin := Real.add_one_le_exp (s ^ 2 - ε * s)
    rw [hA_eq]
    linarith
  have hA1 : 1 ≤ windowWidthA N ε := by linarith
  have hJ1 := abs_archimedeanSingularIntegral_sub_sq_le hN_even hA1 (arcParamTau N ε lam)
  have hJ2 := hbound N hN₀_le hN_even
  set A : ℝ := windowWidthA N ε
  set J : ℂ := archimedeanSingularIntegral N A (arcParamTau N ε lam)
  have hA2_le : A ^ 2 ≤ (C + 6) * A := by
    have hdiff : ((A ^ 2 : ℝ) : ℂ) = (J - ((A ^ 2 : ℝ) : ℂ)) - (J - ((2 * A ^ 2 : ℝ) : ℂ)) := by
      push_cast
      ring
    have hnormA2 : ‖((A ^ 2 : ℝ) : ℂ)‖ = A ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg A)]
    calc A ^ 2
        = ‖((A ^ 2 : ℝ) : ℂ)‖ := hnormA2.symm
      _ = ‖(J - ((A ^ 2 : ℝ) : ℂ)) - (J - ((2 * A ^ 2 : ℝ) : ℂ))‖ := by rw [← hdiff]
      _ ≤ ‖J - ((A ^ 2 : ℝ) : ℂ)‖ + ‖J - ((2 * A ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 6 * A + C * A := add_le_add hJ1 hJ2
      _ = (C + 6) * A := by ring
  nlinarith

/-! ### 3. Pointwise integer exponential-sum bounds and major-arc kernel truncation -/

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : Real.distInt u = |u| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |u - m| + |u| := by
      simpa [abs_sub_comm (m : ℝ) u] using abs_sub_le (m : ℝ) u 0
    linarith

private lemma sum_Ioc_stdExp_eq_geom (a : ℤ) (M : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.Ioc a (a + M), stdExp (θ * (n : ℝ)) =
      stdExp (θ * ((a + 1 : ℤ) : ℝ)) * ∑ j ∈ Finset.range M, stdExp θ ^ j := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hins : Finset.Ioc a (a + ↑(M + 1)) = insert (a + ↑M + 1) (Finset.Ioc a (a + ↑M)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : a + (M : ℤ) + 1 ∉ Finset.Ioc a (a + ↑M) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hins, Finset.sum_insert hnot, ih, Finset.sum_range_succ, mul_add, add_comm]
    congr 1
    rw [show θ * ((a + (M : ℤ) + 1 : ℤ) : ℝ) = θ * ((a + 1 : ℤ) : ℝ) + (M : ℝ) * θ by
      push_cast; ring, stdExp_add, stdExp_nat_mul]

private lemma norm_sum_Ioc_stdExp_le_inv_two_mul_distInt (a b : ℤ) {θ : ℝ}
    (hθ : 0 < Real.distInt θ) :
    ‖∑ n ∈ Finset.Ioc a b, stdExp (θ * (n : ℝ))‖ ≤ 1 / (2 * Real.distInt θ) := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ioc_eq_empty_of_le hba, Finset.sum_empty, norm_zero]
    positivity
  · set M : ℕ := (b - a).toNat
    have hM : b = a + M := by omega
    have h4 := four_mul_distInt_le_norm_stdExp_sub_one θ
    have hne1 : stdExp θ ≠ 1 := fun heq ↦ by rw [heq, sub_self, norm_zero] at h4; linarith
    rw [hM, sum_Ioc_stdExp_eq_geom, geom_sum_eq hne1, norm_mul, norm_stdExp, one_mul, norm_div]
    have hnum : ‖stdExp θ ^ M - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    calc ‖stdExp θ ^ M - 1‖ / ‖stdExp θ - 1‖
        ≤ 2 / (4 * Real.distInt θ) := div_le_div₀ zero_le_two hnum (by positivity) h4
      _ = 1 / (2 * Real.distInt θ) := by field_simp; ring

/-- Geometric-progression bound $|u(\beta, A)| \le (2|\beta|)^{-1}$ for
`windowIntExpSum` whenever $0 < |\beta| \le 1/2$. -/
theorem norm_windowIntExpSum_le_of_abs_le_half (N : ℕ) (A : ℝ) {β : ℝ} (hβ₀ : 0 < |β|)
    (hβ₁ : |β| ≤ 1 / 2) :
    ‖windowIntExpSum N A β‖ ≤ 1 / (2 * |β|) := by
  have hdist : Real.distInt β = |β| := distInt_eq_abs_of_abs_le_half hβ₁
  rw [windowIntExpSum_def, windowIntFinset_eq_Ioc, ← hdist]
  exact norm_sum_Ioc_stdExp_le_inv_two_mul_distInt _ _ (hdist ▸ hβ₀)

/-- Uniform bound $|u(\beta, A)| \le 2$ for `windowIntExpSum` on the outer range
$1/4 \le |\beta| \le 1/2$. -/
theorem norm_windowIntExpSum_le_two (N : ℕ) (A : ℝ) {β : ℝ} (hβ₀ : 1 / 4 ≤ |β|)
    (hβ₁ : |β| ≤ 1 / 2) :
    ‖windowIntExpSum N A β‖ ≤ 2 := by
  have hpos : 0 < |β| := by linarith
  calc ‖windowIntExpSum N A β‖
      ≤ 1 / (2 * |β|) := norm_windowIntExpSum_le_of_abs_le_half N A hpos hβ₁
    _ ≤ 1 / (2 * (1 / 4 : ℝ)) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- Trivial cardinality bound $|u(\beta, A)| \le 2 A + 1$ for `windowIntExpSum`
whenever $A \ge 0$. -/
theorem norm_windowIntExpSum_le_two_mul_add_one (N : ℕ) {A : ℝ} (hA : 0 ≤ A) (β : ℝ) :
    ‖windowIntExpSum N A β‖ ≤ 2 * A + 1 := by
  rw [windowIntExpSum_def, windowIntFinset_eq_Ioc]
  set a : ℤ := ⌊(N : ℝ) / 2 - A⌋
  set b : ℤ := ⌊(N : ℝ) / 2 + A⌋
  calc ‖∑ n ∈ Finset.Ioc a b, stdExp (β * (n : ℝ))‖
      ≤ ∑ n ∈ Finset.Ioc a b, ‖stdExp (β * (n : ℝ))‖ := norm_sum_le _ _
    _ = ((Finset.Ioc a b).card : ℝ) := by simp
    _ ≤ 2 * A + 1 := by
        rw [Int.card_Ioc]
        rcases le_or_gt b a with hba | hab
        · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
          linarith
        · have htoNat : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          have hb : (b : ℝ) ≤ (N : ℝ) / 2 + A := Int.floor_le _
          have ha : (N : ℝ) / 2 - A - 1 < (a : ℝ) := Int.sub_one_lt_floor _
          rw [htoNat]
          push_cast
          linarith

/-- Geometric-progression bound $|\tilde{u}(\beta, A)| \le (4|\beta|)^{-1}$ for
`doubledIntExpSum` whenever $0 < |\beta| \le 1/4$. -/
theorem norm_doubledIntExpSum_le_of_abs_le_quarter (A : ℝ) {β : ℝ} (hβ₀ : 0 < |β|)
    (hβ₁ : |β| ≤ 1 / 4) :
    ‖doubledIntExpSum A β‖ ≤ 1 / (4 * |β|) := by
  have hbij : doubledIntExpSum A β =
      ∑ z ∈ Finset.Ioc (2 : ℤ) (⌊A⌋₊ : ℤ), stdExp ((2 * β) * (z : ℝ)) := by
    rw [doubledIntExpSum_def, doubledIntFinset_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ioc]
      omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro n _
      rw [Int.cast_natCast, show β * (2 * (n : ℝ)) = (2 * β) * (n : ℝ) by ring]
  have habs2 : |2 * β| = 2 * |β| := by rw [abs_mul, abs_of_pos two_pos]
  have h2β_half : |2 * β| ≤ 1 / 2 := by linarith
  have hdist2 : Real.distInt (2 * β) = 2 * |β| :=
    (distInt_eq_abs_of_abs_le_half h2β_half).trans habs2
  have hdist_pos : 0 < Real.distInt (2 * β) := by linarith
  rw [hbij]
  calc ‖∑ z ∈ Finset.Ioc (2 : ℤ) (⌊A⌋₊ : ℤ), stdExp ((2 * β) * (z : ℝ))‖
      ≤ 1 / (2 * Real.distInt (2 * β)) :=
        norm_sum_Ioc_stdExp_le_inv_two_mul_distInt _ _ hdist_pos
    _ = 1 / (4 * |β|) := by rw [hdist2]; ring

/-- Trivial cardinality bound $|\tilde{u}(\beta, A)| \le \max(A, 0)$ for
`doubledIntExpSum` at all $A, \beta \in \mathbb{R}$. -/
theorem norm_doubledIntExpSum_le_max (A β : ℝ) :
    ‖doubledIntExpSum A β‖ ≤ max A 0 := by
  rw [doubledIntExpSum_def, doubledIntFinset_def]
  have hcard : (Finset.Icc 3 ⌊A⌋₊).card ≤ ⌊A⌋₊ := by rw [Nat.card_Icc]; omega
  have hfl : (⌊A⌋₊ : ℝ) ≤ max A 0 := by
    rcases lt_or_ge A 0 with hneg | hnn
    · rw [Nat.floor_of_nonpos hneg.le, Nat.cast_zero]
      exact le_max_right A 0
    · exact (Nat.floor_le hnn).trans (le_max_left A 0)
  calc ‖∑ n ∈ Finset.Icc 3 ⌊A⌋₊, stdExp (β * (2 * (n : ℝ)))‖
      ≤ ∑ n ∈ Finset.Icc 3 ⌊A⌋₊, ‖stdExp (β * (2 * (n : ℝ)))‖ := norm_sum_le _ _
    _ = ((Finset.Icc 3 ⌊A⌋₊).card : ℝ) := by simp
    _ ≤ (⌊A⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ max A 0 := hfl

private lemma norm_majorArcKernel_le_inv_cube {N : ℕ} {A β : ℝ} (hβ₀ : 0 < |β|)
    (hβ₁ : |β| ≤ 1 / 4) :
    ‖(windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)‖ ≤
      (1 / 2 : ℝ) * (|β| ^ 3)⁻¹ := by
  have hu := norm_windowIntExpSum_le_of_abs_le_half N A hβ₀ (by linarith : |β| ≤ 1 / 2)
  have hutilde := norm_doubledIntExpSum_le_of_abs_le_quarter A hβ₀ hβ₁
  rw [norm_mul, norm_mul, norm_pow, norm_stdExp, mul_one]
  have hu_sq : ‖windowIntExpSum N A β‖ ^ 2 ≤ (1 / (2 * |β|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 2
  calc ‖windowIntExpSum N A β‖ ^ 2 * ‖doubledIntExpSum A β‖
      ≤ (1 / (2 * |β|)) ^ 2 * (1 / (4 * |β|)) :=
        mul_le_mul hu_sq hutilde (norm_nonneg _) (by positivity)
    _ = (1 / 16 : ℝ) * (|β| ^ 3)⁻¹ := by field_simp [hβ₀.ne']; ring
    _ ≤ (1 / 2 : ℝ) * (|β| ^ 3)⁻¹ := by
        have hpos : 0 ≤ (|β| ^ 3)⁻¹ := by positivity
        linarith

private lemma norm_majorArcKernel_le_four_mul {N : ℕ} {A β : ℝ} (hA : 1 ≤ A)
    (hβ₀ : 1 / 4 ≤ |β|) (hβ₁ : |β| ≤ 1 / 2) :
    ‖(windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)‖ ≤ 4 * A := by
  have hu := norm_windowIntExpSum_le_two N A hβ₀ hβ₁
  have hutilde : ‖doubledIntExpSum A β‖ ≤ A :=
    (norm_doubledIntExpSum_le_max A β).trans_eq (max_eq_left (by linarith))
  rw [norm_mul, norm_mul, norm_pow, norm_stdExp, mul_one]
  have hu_sq : ‖windowIntExpSum N A β‖ ^ 2 ≤ 4 := by
    calc ‖windowIntExpSum N A β‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
      _ = 4 := by norm_num
  exact mul_le_mul hu_sq hutilde (norm_nonneg _) (by positivity)

private lemma integral_inv_cube_Icc_le {τ : ℝ} (hτ : 4 ≤ τ) :
    (∫ β in (1 / τ)..(1 / 4 : ℝ), (1 / 2 : ℝ) * (β ^ 3)⁻¹) ≤ (1 / 2 : ℝ) * τ ^ 2 := by
  have hτ_pos : 0 < τ := by linarith
  have h1τ_pos : 0 < 1 / τ := one_div_pos.mpr hτ_pos
  have hle : 1 / τ ≤ (1 / 4 : ℝ) := (one_div_le_one_div hτ_pos (by norm_num)).mpr hτ
  have hβ_pos : ∀ β ∈ Set.uIcc (1 / τ) (1 / 4 : ℝ), 0 < β := by
    intro β hβ
    rw [Set.uIcc_of_le hle, Set.mem_Icc] at hβ
    linarith
  have hderiv : ∀ β ∈ Set.uIcc (1 / τ) (1 / 4 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * (t ^ 2)⁻¹) ((1 / 2 : ℝ) * (β ^ 3)⁻¹) β := by
    intro β hβ
    have hb : β ≠ 0 := (hβ_pos β hβ).ne'
    have hd := ((hasDerivAt_pow 2 β).inv (pow_ne_zero 2 hb)).const_mul (-(1 / 4 : ℝ))
    refine hd.congr_deriv ?_
    field_simp [hb]
    ring
  have hcont : ContinuousOn (fun β : ℝ ↦ (1 / 2 : ℝ) * (β ^ 3)⁻¹)
      (Set.uIcc (1 / τ) (1 / 4 : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 3) ?_)
    intro β hβ
    exact pow_ne_zero 3 (hβ_pos β hβ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hval : -(1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ 2)⁻¹ - -(1 / 4 : ℝ) * ((1 / τ) ^ 2)⁻¹ =
      (1 / 4 : ℝ) * τ ^ 2 - 4 := by
    field_simp [hτ_pos.ne']
    ring
  rw [hval]
  nlinarith

/-- Oscillatory tail bound comparing the truncated major-arc kernel integral over
$[-1/\tau, 1/\tau]$ with `archimedeanSingularIntegral` for $A \ge 1$ and
$\tau \ge 4$. -/
theorem norm_integral_Icc_inv_tau_sub_archimedeanSingularIntegral_le {N : ℕ} {A τ : ℝ}
    (hA : 1 ≤ A) (hτ : 4 ≤ τ) :
    ‖(∫ β in (-(1 / τ))..(1 / τ),
        (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)) -
      archimedeanSingularIntegral N A τ‖ ≤ τ ^ 2 + 4 * A := by
  set K : ℝ → ℂ := fun β ↦
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)
  have hK_cont : Continuous K := by dsimp [K]; fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable K MeasureTheory.volume a b :=
    fun a b ↦ hK_cont.intervalIntegrable a b
  have hτ_pos : 0 < τ := by linarith
  have hle_inner : 1 / τ ≤ (1 / 4 : ℝ) := (one_div_le_one_div hτ_pos (by norm_num)).mpr hτ
  have hJ_half : archimedeanSingularIntegral N A τ = ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K β := by
    rw [archimedeanSingularIntegral_eq_integral_add_one N A τ (-(1 / 2 : ℝ)),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have hsplit : (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), K β) - (∫ β in (-(1 / τ))..(1 / τ), K β) =
      (∫ β in (-(1 / 2 : ℝ))..(-(1 / 4 : ℝ)), K β) +
      (∫ β in (-(1 / 4 : ℝ))..(-(1 / τ)), K β) +
      (∫ β in (1 / τ)..(1 / 4 : ℝ), K β) +
      (∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(1 / 2)) (-(1 / 4))) (hint (-(1 / 4)) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(1 / 4)) (-(1 / τ))) (hint (-(1 / τ)) (1 / 2))
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint (-(1 / τ)) (1 / τ)) (hint (1 / τ) (1 / 2))
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hint (1 / τ) (1 / 4)) (hint (1 / 4) (1 / 2))
    rw [← h4] at h3
    rw [← h3] at h2
    rw [← h2] at h1
    rw [← h1]
    ring
  have hneg_outer : ∫ β in (-(1 / 2 : ℝ))..(-(1 / 4 : ℝ)), K β =
      ∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (-β) := by simp
  have hneg_inner : ∫ β in (-(1 / 4 : ℝ))..(-(1 / τ)), K β =
      ∫ β in (1 / τ)..(1 / 4 : ℝ), K (-β) := by simp
  have hbound_outer : ∀ s : ℝ → ℝ, (∀ β, |s β| = |β|) →
      ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (s β)‖ ≤ A := by
    intro s hs
    have hpt : ∀ β ∈ Set.uIoc (1 / 4 : ℝ) (1 / 2 : ℝ), ‖K (s β)‖ ≤ 4 * A := by
      intro β hβ
      rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at hβ
      have habs : |s β| = β := (hs β).trans (abs_of_pos (by linarith))
      exact norm_majorArcKernel_le_four_mul hA (by linarith) (by linarith)
    calc ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (s β)‖
        ≤ (4 * A) * |(1 / 2 : ℝ) - (1 / 4 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = A := by norm_num; ring
  have hbound_inner : ∀ s : ℝ → ℝ, (∀ β, |s β| = |β|) →
      ‖∫ β in (1 / τ)..(1 / 4 : ℝ), K (s β)‖ ≤ (1 / 2 : ℝ) * τ ^ 2 := by
    intro s hs
    have hg_cont : ContinuousOn (fun β : ℝ ↦ (1 / 2 : ℝ) * (β ^ 3)⁻¹)
        (Set.uIcc (1 / τ) (1 / 4 : ℝ)) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 3) ?_)
      intro β hβ
      rw [Set.uIcc_of_le hle_inner, Set.mem_Icc] at hβ
      exact pow_ne_zero 3 (by linarith [one_div_pos.mpr hτ_pos])
    have hae : ∀ᵐ β ∂MeasureTheory.volume, β ∈ Set.Ioc (1 / τ) (1 / 4 : ℝ) →
        ‖K (s β)‖ ≤ (1 / 2 : ℝ) * (β ^ 3)⁻¹ := by
      refine Filter.Eventually.of_forall fun β hβ ↦ ?_
      rw [Set.mem_Ioc] at hβ
      have hβ_pos : 0 < β := lt_trans (one_div_pos.mpr hτ_pos) hβ.1
      have habs : |s β| = β := (hs β).trans (abs_of_pos hβ_pos)
      have hb := norm_majorArcKernel_le_inv_cube (N := N) (A := A) (β := s β)
        (by linarith) (by linarith)
      rwa [habs] at hb
    exact (intervalIntegral.norm_integral_le_of_norm_le hle_inner hae
      hg_cont.intervalIntegrable).trans (integral_inv_cube_Icc_le hτ)
  rw [norm_sub_rev, hJ_half, hsplit, hneg_outer, hneg_inner]
  have h1 := hbound_outer (fun β ↦ -β) abs_neg
  have h2 := hbound_inner (fun β ↦ -β) abs_neg
  have h3 := hbound_inner id (fun _ ↦ rfl)
  have h4 := hbound_outer id (fun _ ↦ rfl)
  calc ‖(∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (-β)) +
          (∫ β in (1 / τ)..(1 / 4 : ℝ), K (-β)) +
          (∫ β in (1 / τ)..(1 / 4 : ℝ), K β) +
          (∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K β)‖
      ≤ ‖(∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (-β)) +
          (∫ β in (1 / τ)..(1 / 4 : ℝ), K (-β)) +
          (∫ β in (1 / τ)..(1 / 4 : ℝ), K β)‖ +
          ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K β‖ := norm_add_le _ _
    _ ≤ ‖(∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (-β)) +
          (∫ β in (1 / τ)..(1 / 4 : ℝ), K (-β))‖ +
          ‖∫ β in (1 / τ)..(1 / 4 : ℝ), K β‖ +
          ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K β‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K (-β)‖ +
          ‖∫ β in (1 / τ)..(1 / 4 : ℝ), K (-β)‖ +
          ‖∫ β in (1 / τ)..(1 / 4 : ℝ), K β‖ +
          ‖∫ β in (1 / 4 : ℝ)..(1 / 2 : ℝ), K β‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ A + (1 / 2 : ℝ) * τ ^ 2 + (1 / 2 : ℝ) * τ ^ 2 + A :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ ≤ τ ^ 2 + 4 * A := by linarith

/-- Under the paper's standing scale parameters $A = N e^{-\varepsilon\sqrt{\log N}}$,
$Q = (\log N)^\lambda$, and $\tau = A^2 N^{-1} Q^{-1}$ with $\varepsilon > 0$ and $\lambda > 0$,
the truncated major-arc kernel integral satisfies
$\int_{-1/\tau}^{1/\tau} u(\beta, A)^2\,\tilde{u}(\beta, A)\,e(-N\beta)\,d\beta
  = A^2 + O(A^2 e^{-2\varepsilon\sqrt{\log N}})$ for all sufficiently large even integers $N$. -/
theorem exists_norm_majorArcKernelIntegral_sub_sq_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖(∫ β in (-(1 / arcParamTau N ε lam))..(1 / arcParamTau N ε lam),
          (windowIntExpSum N (windowWidthA N ε) β) ^ 2 *
            doubledIntExpSum (windowWidthA N ε) β * stdExp (-(N : ℝ) * β)) -
        (((windowWidthA N ε) ^ 2 : ℝ) : ℂ)‖ ≤
        C * (windowWidthA N ε) ^ 2 * Real.exp (-2 * ε * Real.sqrt (Real.log N)) := by
  set S₀ : ℝ := 3 * ε + 2 * lam + 4
  have hS₀_gt4 : 4 < S₀ := by dsimp [S₀]; linarith
  set N₀ : ℕ := max 3 (⌊Real.exp (S₀ ^ 2)⌋₊ + 1)
  refine ⟨11, by norm_num, N₀, fun N hN₀ hN_even ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN₀
  have hexp_lt_N : Real.exp (S₀ ^ 2) < (N : ℝ) := by
    have hfl : Real.exp (S₀ ^ 2) < (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp (S₀ ^ 2))
    have hle : (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN₀
    exact hfl.trans_le (by exact_mod_cast hle)
  have hNR_pos : (0 : ℝ) < N := (Real.exp_pos _).trans hexp_lt_N
  have hlog_gt : S₀ ^ 2 < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  set s : ℝ := Real.sqrt (Real.log N)
  have hs_gt : S₀ < s := by
    have h0 : 0 ≤ S₀ := by linarith
    simpa [s, Real.sqrt_sq h0] using Real.sqrt_lt_sqrt (sq_nonneg S₀) hlog_gt
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = Real.log N := Real.sq_sqrt (by linarith [sq_nonneg S₀])
  have hN_exp : (N : ℝ) = Real.exp (s ^ 2) := by
    rw [hs_sq, Real.exp_log hNR_pos]
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hQ_gt1 : 1 < Q := one_lt_majorCutoffQ hN3 hlam
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have hrpow_le : (Real.log N) ^ lam ≤ Real.exp (2 * lam * s) := by
    have hlog_pos : 0 < Real.log N := by linarith [sq_nonneg S₀]
    rw [Real.rpow_def_of_pos hlog_pos, ← hs_sq, Real.log_pow, Nat.cast_ofNat]
    have hlogs : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hτ_ge4 : 4 ≤ τ := by
    have hτ_eq : τ = Real.exp (s ^ 2 - 2 * ε * s) / (Real.log N) ^ lam := by
      dsimp [τ]
      rw [arcParamTau_eq_div]
      change (N : ℝ) * Real.exp (-2 * ε * s) / (Real.log N) ^ lam =
        Real.exp (s ^ 2 - 2 * ε * s) / (Real.log N) ^ lam
      rw [hN_exp, ← Real.exp_add]
      congr 2
      ring
    have hdiv_ge : Real.exp (s ^ 2 - 2 * ε * s - 2 * lam * s) ≤ τ := by
      rw [hτ_eq, sub_eq_add_neg (s ^ 2 - 2 * ε * s), Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (Real.rpow_pos_of_pos (by linarith [sq_nonneg S₀]) lam) hrpow_le
    have harg_ge3 : 3 ≤ s ^ 2 - 2 * ε * s - 2 * lam * s := by
      have h1 : 4 < s := hS₀_gt4.trans hs_gt
      have h2 : 4 < s - 2 * ε - 2 * lam := by dsimp [S₀] at hs_gt; linarith
      nlinarith
    have hexp_ge4 : 4 ≤ Real.exp (s ^ 2 - 2 * ε * s - 2 * lam * s) := by
      linarith [Real.add_one_le_exp (s ^ 2 - 2 * ε * s - 2 * lam * s)]
    exact hexp_ge4.trans hdiv_ge
  have hτ_lt_A : τ < A := arcParamTau_lt_windowWidthA hN3 hε hlam
  have hA_ge1 : 1 ≤ A := by linarith
  have hτ_sq_le : τ ^ 2 ≤ A ^ 2 * Real.exp (-2 * ε * s) := by
    have hτ_fac : τ = A * Real.exp (-ε * s) * Q⁻¹ := by
      dsimp [τ, A, Q]
      rw [arcParamTau_def, windowWidthA_def]
      field_simp [hNR_pos.ne']
      ring
    have hQinv_lt1 : Q⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hQ_gt1).le
    have hQinv_sq : (Q⁻¹) ^ 2 ≤ 1 := by
      calc (Q⁻¹) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hQ_pos.le) hQinv_lt1 2
        _ = 1 := one_pow 2
    have hexp_sq : (Real.exp (-ε * s)) ^ 2 = Real.exp (-2 * ε * s) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc τ ^ 2
        = A ^ 2 * (Real.exp (-ε * s)) ^ 2 * (Q⁻¹) ^ 2 := by rw [hτ_fac]; ring
      _ = (A ^ 2 * Real.exp (-2 * ε * s)) * (Q⁻¹) ^ 2 := by rw [hexp_sq]
      _ ≤ (A ^ 2 * Real.exp (-2 * ε * s)) * 1 :=
          mul_le_mul_of_nonneg_left hQinv_sq (by positivity)
      _ = A ^ 2 * Real.exp (-2 * ε * s) := mul_one _
  have hA_le_target : A ≤ A ^ 2 * Real.exp (-2 * ε * s) := by
    have hprod_eq : A * Real.exp (-2 * ε * s) = Real.exp (s ^ 2 - 3 * ε * s) := by
      dsimp [A]
      rw [windowWidthA_def]
      change (N : ℝ) * Real.exp (-ε * s) * Real.exp (-2 * ε * s) = Real.exp (s ^ 2 - 3 * ε * s)
      rw [hN_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have harg_nn : 0 ≤ s ^ 2 - 3 * ε * s := by
      have h3ε : 3 * ε < s := by dsimp [S₀] at hs_gt; linarith
      nlinarith
    have h1_le : 1 ≤ A * Real.exp (-2 * ε * s) := by
      rw [hprod_eq, Real.one_le_exp_iff]
      exact harg_nn
    calc A = A * 1 := (mul_one A).symm
      _ ≤ A * (A * Real.exp (-2 * ε * s)) := mul_le_mul_of_nonneg_left h1_le hA_pos.le
      _ = A ^ 2 * Real.exp (-2 * ε * s) := by ring
  have htail := norm_integral_Icc_inv_tau_sub_archimedeanSingularIntegral_le (N := N) hA_ge1 hτ_ge4
  have hJ := abs_archimedeanSingularIntegral_sub_sq_le hN_even hA_ge1 τ
  set I : ℂ := ∫ β in (-(1 / τ))..(1 / τ),
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)
  set J : ℂ := archimedeanSingularIntegral N A τ
  calc ‖I - ((A ^ 2 : ℝ) : ℂ)‖
      = ‖(I - J) + (J - ((A ^ 2 : ℝ) : ℂ))‖ := by ring_nf
    _ ≤ ‖I - J‖ + ‖J - ((A ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (τ ^ 2 + 4 * A) + 6 * A := add_le_add htail hJ
    _ = τ ^ 2 + 10 * A := by ring
    _ ≤ A ^ 2 * Real.exp (-2 * ε * s) + 10 * (A ^ 2 * Real.exp (-2 * ε * s)) :=
        add_le_add hτ_sq_le (mul_le_mul_of_nonneg_left hA_le_target (by norm_num))
    _ = 11 * A ^ 2 * Real.exp (-2 * ε * s) := by ring

end Papers.arxiv_1404_3296
