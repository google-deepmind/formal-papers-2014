module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import Mathlib.Analysis.Polynomial.MahlerMeasure

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Arc Mahler Measure, Polynomial Classes, and Rudin–Shapiro Identities

This module formalizes the core definitions and Section 1 identities from Tamás Erdélyi,
*The Mahler measure of the Rudin-Shapiro polynomials* (`arXiv:1406.2233v1`).

## Main definitions

- `arcLpMean`, `arcLpMean_def`: the subarc $L^q$ mean $M_q(p, [\alpha, \beta])$ of a polynomial
  $p \in \mathbb{C}[X]$ on $\{e^{it} : t \in [\alpha, \beta]\}$ for $\alpha < \beta$.
- `arcMahlerMeasure`, `arcMahlerMeasure_def`: the subarc Mahler measure $M_0(p, [\alpha, \beta])$
  of $p \in \mathbb{C}[X]$ for $\alpha < \beta$.
- `littlewoodClass`, `mem_littlewoodClass`, `unimodularClass`, `mem_unimodularClass`: the classes
  $\mathcal{L}_n$ of Littlewood polynomials (degree $n$ with coefficients in $\{-1, 1\}$) and
  $\mathcal{K}_n$ of unimodular polynomials (degree $n$ with complex coefficients of modulus $1$).
- `rudinShapiroP`, `rudinShapiroQ`, `rudinShapiroP_def`, `rudinShapiroQ_def`: the recursively
  defined Rudin–Shapiro polynomials $P_n, Q_n \in \mathcal{L}_{2^n - 1}$, instantiated from the
  canonical `TauCeti.rudinShapiroPolyP` and `TauCeti.rudinShapiroPolyQ`.
- `normRudinShapiroP`, `normRudinShapiroQ`, `normRudinShapiroP_def`, `normRudinShapiroQ_def`: the
  $L^2$-normalized Rudin–Shapiro polynomials $\widetilde{P}_n = 2^{-(n+1)/2} P_n$ and
  $\widetilde{Q}_n = 2^{-(n+1)/2} Q_n$.
- `circleMoment`, `circleMoment_def`: the $q$-th moment $I_q(p) = (M_q(p, [0, 2\pi]))^q$ on the
  unit circle.

## Main results

- `arcMahlerMeasure_zero_two_pi` and `arcMahlerMeasure_zero_two_pi_eq_leadingCoeff_mul_prod_roots`:
  compatibility of $M_0(p, [0, 2\pi])$ with `Polynomial.mahlerMeasure` and Jensen's product
  formula.
- `tendsto_arcLpMean_zero_nhdsGT`: limit $M_q(p, [\alpha, \beta]) \to M_0(p, [\alpha, \beta])$ as
  $q \to 0^+$ for every nonzero $p \in \mathbb{C}[X]$ and $\alpha < \beta$.
- `arcMahlerMeasure_rpow_sub_eq_mul`: subarc multiplicativity
  $M_0(p, [\alpha, \beta])^{\beta - \alpha} = M_0(p, [\alpha, \gamma])^{\gamma - \alpha}
  M_0(p, [\gamma, \beta])^{\beta - \gamma}$.
- `littlewoodClass_subset_unimodularClass`, `arcLpMean_two_eq_sqrt_of_mem_unimodularClass`, and
  `mahlerMeasure_le_arcLpMean_two_of_mem_unimodularClass`: inclusion $\mathcal{L}_n \subseteq
  \mathcal{K}_n$ and Parseval's bound $M_0(p, [0, 2\pi]) \le M_2(p, [0, 2\pi]) = \sqrt{n + 1}$ for
  $p \in \mathcal{K}_n$.
- `norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ`, `norm_rudinShapiroQ_eq_norm_rudinShapiroP_neg`,
  `norm_sq_normRudinShapiroP_add_norm_sq_normRudinShapiroQ`, and `arcLpMean_two_rudinShapiroP`:
  the parallelogram identity $|P_n(z)|^2 + |Q_n(z)|^2 = 2^{n+1}$, the reflection identity
  $|Q_n(z)| = |P_n(-z)|$ on $|z| = 1$, the normalized identity $|\widetilde{P}_n(z)|^2 +
  |\widetilde{Q}_n(z)|^2 = 1$, and Parseval's identity $M_2(P_n, [0, 2\pi]) = 2^{n/2}$.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

section ArcMeans

/-- The subarc $L^q$ mean $M_q(p, [\alpha, \beta])$ of a complex polynomial $p$ on the arc
$\{e^{it} : t \in [\alpha, \beta]\}$ for $\alpha < \beta$ (and $0$ when $\beta \le \alpha$). -/
noncomputable def arcLpMean (p : ℂ[X]) (q α β : ℝ) : ℝ :=
  if α < β then
    ((β - α)⁻¹ * ∫ t in α..β, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q) ^ (1 / q)
  else 0

theorem arcLpMean_def (p : ℂ[X]) (q α β : ℝ) :
    arcLpMean p q α β =
      if α < β then
        ((β - α)⁻¹ * ∫ t in α..β, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q) ^ (1 / q)
      else 0 := by
  rfl

@[simp]
theorem arcLpMean_of_le {p : ℂ[X]} {q α β : ℝ} (h : β ≤ α) : arcLpMean p q α β = 0 := by
  simp [arcLpMean, not_lt.mpr h]

theorem arcLpMean_nonneg (p : ℂ[X]) (q α β : ℝ) : 0 ≤ arcLpMean p q α β := by
  rw [arcLpMean]
  split_ifs with hαβ
  · refine Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hαβ.le)) ?_) _
    exact intervalIntegral.integral_nonneg hαβ.le fun t _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

@[simp]
theorem arcLpMean_zero {q α β : ℝ} (hq : 0 < q) : arcLpMean 0 q α β = 0 := by
  rw [arcLpMean]
  split_ifs with hαβ
  · have h1 : (1 / q : ℝ) ≠ 0 := one_div_ne_zero hq.ne'
    simp only [eval_zero, norm_zero, Real.zero_rpow hq.ne', intervalIntegral.integral_zero,
      mul_zero]
    exact Real.zero_rpow h1
  · rfl

theorem arcLpMean_const_mul (c : ℂ) (p : ℂ[X]) {q : ℝ} (hq : q ≠ 0) (α β : ℝ) :
    arcLpMean (C c * p) q α β = ‖c‖ * arcLpMean p q α β := by
  by_cases hαβ : α < β
  · by_cases hc : c = 0
    · by_cases hq_pos : 0 < q
      · simp [hc, arcLpMean_zero hq_pos]
      · simp only [hc, map_zero, zero_mul, norm_zero, zero_mul, arcLpMean, hαβ, ↓reduceIte,
          eval_zero, norm_zero, Real.zero_rpow hq, intervalIntegral.integral_zero, mul_zero]
        exact Real.zero_rpow (one_div_ne_zero hq)
    · have hI : 0 ≤ (β - α)⁻¹ * ∫ t in α..β, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q := by
        refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hαβ.le)) ?_
        exact intervalIntegral.integral_nonneg hαβ.le fun t _ ↦
          Real.rpow_nonneg (norm_nonneg _) _
      have hfn : (fun t : ℝ ↦ ‖(C c * p).eval (Complex.exp (Complex.I * t))‖ ^ q) =
          fun t : ℝ ↦ ‖c‖ ^ q * ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q := by
        ext t
        simp [Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
      simp only [arcLpMean, hαβ, ↓reduceIte, hfn, intervalIntegral.integral_const_mul]
      rw [show (β - α)⁻¹ * (‖c‖ ^ q * ∫ t in α..β, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q) =
          ‖c‖ ^ q * ((β - α)⁻¹ * ∫ t in α..β, ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q) by ring]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) q) hI, ← Real.rpow_mul (norm_nonneg c),
        mul_one_div_cancel hq, Real.rpow_one]
  · have hle : β ≤ α := not_lt.mp hαβ
    simp [arcLpMean_of_le hle]

/-- The subarc Mahler measure $M_0(p, [\alpha, \beta])$ of a complex polynomial $p$ on the arc
$\{e^{it} : t \in [\alpha, \beta]\}$ for $p \ne 0$ and $\alpha < \beta$ (and $0$ otherwise). -/
noncomputable def arcMahlerMeasure (p : ℂ[X]) (α β : ℝ) : ℝ :=
  if p ≠ 0 ∧ α < β then
    Real.exp ((β - α)⁻¹ * ∫ t in α..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖)
  else 0

theorem arcMahlerMeasure_def (p : ℂ[X]) (α β : ℝ) :
    arcMahlerMeasure p α β =
      if p ≠ 0 ∧ α < β then
        Real.exp ((β - α)⁻¹ * ∫ t in α..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖)
      else 0 := by
  rfl

theorem arcMahlerMeasure_def_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {α β : ℝ} (hαβ : α < β) :
    arcMahlerMeasure p α β =
      Real.exp ((β - α)⁻¹ * ∫ t in α..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖) := by
  simp [arcMahlerMeasure, hp, hαβ]

@[simp]
theorem arcMahlerMeasure_of_le {p : ℂ[X]} {α β : ℝ} (h : β ≤ α) :
    arcMahlerMeasure p α β = 0 := by
  simp [arcMahlerMeasure, not_lt.mpr h]

@[simp]
theorem arcMahlerMeasure_zero (α β : ℝ) : arcMahlerMeasure 0 α β = 0 := by
  simp [arcMahlerMeasure]

theorem arcMahlerMeasure_nonneg (p : ℂ[X]) (α β : ℝ) : 0 ≤ arcMahlerMeasure p α β := by
  rw [arcMahlerMeasure]
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

theorem arcMahlerMeasure_pos_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {α β : ℝ} (hαβ : α < β) :
    0 < arcMahlerMeasure p α β := by
  rw [arcMahlerMeasure_def_of_ne_zero hp hαβ]
  exact Real.exp_pos _

@[simp]
theorem arcMahlerMeasure_eq_zero_iff {p : ℂ[X]} {α β : ℝ} (hαβ : α < β) :
    arcMahlerMeasure p α β = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact arcMahlerMeasure_zero α β⟩
  by_contra hp
  exact (arcMahlerMeasure_pos_of_ne_zero hp hαβ).ne' h

private lemma intervalIntegrable_log_norm_eval (p : ℂ[X]) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log ‖p.eval (Complex.exp (Complex.I * t))‖)
      volume a b := by
  have hlog : (fun t : ℝ ↦ Real.log ‖p.eval (Complex.exp (Complex.I * t))‖) =
      fun t : ℝ ↦ Real.log ‖Polynomial.aeval (circleMap 0 1 t) p‖ := by
    ext t
    simp [Polynomial.aeval_def, Polynomial.eval₂_id, circleMap_zero, mul_comm Complex.I]
  have ha : AnalyticOnNhd ℝ (fun t : ℝ ↦ Polynomial.aeval (circleMap 0 1 t) p) (Set.uIcc a b) :=
    ((analyticOnNhd_id.aeval_polynomial p).restrictScalars (𝕜' := ℝ)).comp
      (analyticOnNhd_circleMap 0 1) (Set.mapsTo_univ _ _)
  rw [hlog]
  exact ha.meromorphicOn.intervalIntegrable_log_norm

private lemma ae_eval_exp_ne_zero {p : ℂ[X]} (hp : p ≠ 0) (a b : ℝ) :
    ∀ᵐ t : ℝ, t ∈ Set.uIoc a b → p.eval (Complex.exp (Complex.I * t)) ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  have hs_fin : ({t : ℝ | t ∈ Set.uIoc a b ∧ p.eval (Complex.exp (Complex.I * t)) = 0}).Finite := by
    have hsub : {t : ℝ | t ∈ Set.uIoc a b ∧ p.eval (Complex.exp (Complex.I * t)) = 0} ⊆
        Set.Icc (min a b) (max a b) ∩
          {t : ℝ | p.eval (Complex.exp (Complex.I * t)) = 0} := by
      rintro t ⟨ht, hev⟩
      exact ⟨Set.uIoc_subset_uIcc ht, hev⟩
    refine Set.Finite.subset ?_ hsub
    obtain ⟨k, hk⟩ := exists_nat_ge (max a b - min a b)
    let N : ℕ := k + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hcover : Set.Icc (min a b) (max a b) ⊆
        ⋃ i ∈ Finset.range N, Set.Ico (min a b + i) (min a b + (i + 1)) := by
      intro t ht
      simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_Ico]
      refine ⟨⌊t - min a b⌋₊, ?_, ?_, ?_⟩
      · have h1 : t - min a b < N := by
          have hlt : (k : ℝ) < N := by simp [N]
          linarith [ht.2]
        exact Nat.floor_lt (sub_nonneg.mpr ht.1) |>.mpr h1
      · linarith [Nat.floor_le (sub_nonneg.mpr ht.1)]
      · have := Nat.lt_floor_add_one (t - min a b)
        linarith
    have hsub₂ : (Set.Icc (min a b) (max a b) ∩
        {t : ℝ | p.eval (Complex.exp (Complex.I * t)) = 0}) ⊆
        ⋃ i ∈ Finset.range N, (Set.Ico (min a b + i) (min a b + (i + 1)) ∩
          {t : ℝ | p.eval (Complex.exp (Complex.I * t)) = 0}) := by
      rintro t ⟨ht1, ht2⟩
      obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hcover ht1)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hti, ht2⟩
    refine Set.Finite.subset ((Finset.range N).finite_toSet.biUnion fun i _ ↦ ?_) hsub₂
    have heq : (Set.Ico (min a b + i) (min a b + (i + 1)) ∩
        {t : ℝ | p.eval (Complex.exp (Complex.I * t)) = 0}) =
        {t : ℝ | t ∈ Set.Ico (min a b + i) (min a b + (i + 1)) ∧
          p.eval (circleMap 0 1 t) = 0} := by
      ext t
      simp [circleMap_zero, mul_comm Complex.I]
    rw [heq]
    refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
    · rintro z ⟨t, ⟨_, hev⟩, rfl⟩
      exact (mem_roots hp).mpr hev
    · intro t₁ ht₁ t₂ ht₂ h12
      exact injOn_circleMap_of_abs_sub_le' one_ne_zero
        (by linarith [Real.two_le_pi]) ht₁.1 ht₂.1 h12
  convert hs_fin.measure_zero volume using 2
  ext t
  simp

theorem arcMahlerMeasure_const (c : ℂ) {α β : ℝ} (hαβ : α < β) :
    arcMahlerMeasure (C c) α β = ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hCc : C c ≠ 0 := C_ne_zero.mpr hc
    have hsub : β - α ≠ 0 := sub_ne_zero.mpr hαβ.ne'
    rw [arcMahlerMeasure_def_of_ne_zero hCc hαβ]
    simp [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsub,
      Real.exp_log (norm_pos_iff.mpr hc)]

theorem arcMahlerMeasure_mul (p q : ℂ[X]) (α β : ℝ) :
    arcMahlerMeasure (p * q) α β = arcMahlerMeasure p α β * arcMahlerMeasure q α β := by
  by_cases hαβ : α < β
  · by_cases hp : p = 0
    · simp [hp]
    · by_cases hq : q = 0
      · simp [hq]
      · have hpq : p * q ≠ 0 := mul_ne_zero hp hq
        rw [arcMahlerMeasure_def_of_ne_zero hpq hαβ, arcMahlerMeasure_def_of_ne_zero hp hαβ,
          arcMahlerMeasure_def_of_ne_zero hq hαβ, ← Real.exp_add, ← mul_add]
        congr 2
        rw [← intervalIntegral.integral_add (intervalIntegrable_log_norm_eval p α β)
          (intervalIntegrable_log_norm_eval q α β)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_eval_exp_ne_zero hp α β, ae_eval_exp_ne_zero hq α β] with t hpt hqt ht
        simp only [eval_mul, Complex.norm_mul]
        exact Real.log_mul (norm_ne_zero_iff.mpr (hpt ht)) (norm_ne_zero_iff.mpr (hqt ht))
  · have hle : β ≤ α := not_lt.mp hαβ
    simp [arcMahlerMeasure_of_le hle]

theorem arcMahlerMeasure_const_mul (c : ℂ) (p : ℂ[X]) (α β : ℝ) :
    arcMahlerMeasure (C c * p) α β = ‖c‖ * arcMahlerMeasure p α β := by
  by_cases hαβ : α < β
  · rw [arcMahlerMeasure_mul, arcMahlerMeasure_const c hαβ]
  · have hle : β ≤ α := not_lt.mp hαβ
    simp [arcMahlerMeasure_of_le hle]

theorem arcMahlerMeasure_zero_two_pi (p : ℂ[X]) :
    arcMahlerMeasure p 0 (2 * Real.pi) = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [arcMahlerMeasure_def_of_ne_zero hp Real.two_pi_pos,
      Polynomial.mahlerMeasure_def_of_ne_zero hp]
    congr 2
    · ring
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [circleMap_zero, mul_comm Complex.I]

theorem arcMahlerMeasure_zero_two_pi_eq_leadingCoeff_mul_prod_roots (p : ℂ[X]) :
    arcMahlerMeasure p 0 (2 * Real.pi) =
      ‖p.leadingCoeff‖ * (p.roots.map (fun a ↦ max 1 ‖a‖)).prod := by
  rw [arcMahlerMeasure_zero_two_pi, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]

theorem arcMahlerMeasure_rpow_sub_eq_mul {p : ℂ[X]} (hp : p ≠ 0) {α γ β : ℝ}
    (hαγ : α < γ) (hγβ : γ < β) :
    (arcMahlerMeasure p α β) ^ (β - α) =
      (arcMahlerMeasure p α γ) ^ (γ - α) * (arcMahlerMeasure p γ β) ^ (β - γ) := by
  have hαβ : α < β := lt_trans hαγ hγβ
  rw [arcMahlerMeasure_def_of_ne_zero hp hαβ, arcMahlerMeasure_def_of_ne_zero hp hαγ,
    arcMahlerMeasure_def_of_ne_zero hp hγβ]
  simp only [← Real.exp_mul]
  have h1 : (β - α)⁻¹ * (∫ t in α..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖) * (β - α) =
      ∫ t in α..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖ := by
    field_simp [sub_ne_zero.mpr hαβ.ne']
  have h2 : (γ - α)⁻¹ * (∫ t in α..γ, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖) * (γ - α) =
      ∫ t in α..γ, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖ := by
    field_simp [sub_ne_zero.mpr hαγ.ne']
  have h3 : (β - γ)⁻¹ * (∫ t in γ..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖) * (β - γ) =
      ∫ t in γ..β, Real.log ‖p.eval (Complex.exp (Complex.I * t))‖ := by
    field_simp [sub_ne_zero.mpr hγβ.ne']
  rw [h1, h2, h3, ← Real.exp_add]
  congr 1
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_norm_eval p α γ) (intervalIntegrable_log_norm_eval p γ β)).symm

private lemma abs_rpow_sub_one_div_le {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    |(x ^ q - 1) / q| ≤ max 1 x * |Real.log x| := by
  rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  rcases le_or_gt 1 x with h1x | hx1
  · have hxq1 : 1 ≤ x ^ q := Real.one_le_rpow h1x hq0.le
    rw [abs_of_nonneg (sub_nonneg.mpr hxq1), abs_of_nonneg (Real.log_nonneg h1x)]
    have hexp : -q * Real.log x + 1 ≤ Real.exp (-q * Real.log x) :=
      Real.add_one_le_exp (-q * Real.log x)
    have hxq_eq : x ^ q = Real.exp (q * Real.log x) := by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    have hinv : Real.exp (-q * Real.log x) = (x ^ q)⁻¹ := by
      rw [hxq_eq, ← Real.exp_neg]
      ring_nf
    rw [hinv] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx.le q)
    rw [mul_add, mul_one, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx q).ne'] at hmul
    have hxq_le_x : x ^ q ≤ x := by
      calc x ^ q ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x hq1
        _ = x := Real.rpow_one x
    have hle_max : x ≤ max 1 x := le_max_right 1 x
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg h1x
    nlinarith [mul_nonneg (sub_nonneg.mpr (hxq_le_x.trans hle_max)) (mul_nonneg hq0.le hlog_nn)]
  · have hxq1 : x ^ q ≤ 1 := Real.rpow_le_one hx.le hx1.le hq0.le
    rw [abs_of_nonpos (sub_nonpos.mpr hxq1), abs_of_neg (Real.log_neg hx hx1), neg_sub]
    have hexp : q * Real.log x + 1 ≤ Real.exp (q * Real.log x) :=
      Real.add_one_le_exp (q * Real.log x)
    have hxq_eq : x ^ q = Real.exp (q * Real.log x) := by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [← hxq_eq] at hexp
    have h1_le_max : (1 : ℝ) ≤ max 1 x := le_max_left 1 x
    have hneg_log : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_neg hx hx1).le
    nlinarith [mul_nonneg (sub_nonneg.mpr h1_le_max) (mul_nonneg hq0.le hneg_log)]

private lemma tendsto_rpow_sub_one_div_zero {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun q : ℝ ↦ (x ^ q - 1) / q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log x)) := by
  have hd : HasDerivAt (fun q : ℝ ↦ x ^ q) (Real.log x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log x)).exp
    simpa [Real.rpow_def_of_pos hx, mul_comm] using h
  have hsl := hd.tendsto_slope_zero
  simp only [smul_eq_mul, Real.rpow_zero, zero_add] at hsl
  refine (hsl.mono_left (nhdsWithin_mono 0 fun q (hq : q ∈ Set.Ioi (0 : ℝ)) ↦
    (Set.mem_Ioi.mp hq).ne')).congr fun q ↦ ?_
  ring

private lemma tendsto_log_div_sub_one :
    Filter.Tendsto (fun u : ℝ ↦ if u = 1 then (1 : ℝ) else Real.log u / (u - 1))
      (nhds 1) (nhds 1) := by
  have hd : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log one_ne_zero
  have hsl := hd.tendsto_slope_zero
  simp only [smul_eq_mul, Real.log_one, sub_zero] at hsl
  rw [Metric.tendsto_nhdsWithin_nhds] at hsl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hsl ε hε
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with u hu
  by_cases hu1 : u = 1
  · simp [hu1, hε]
  · have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have h0 : u - 1 ∈ ({0}ᶜ : Set ℝ) := hsub
    have hdist : dist (u - 1) 0 < δ := by
      simpa [Real.dist_eq] using hu
    simpa [hu1, div_eq_inv_mul, sub_add_cancel] using hball h0 hdist

theorem tendsto_arcLpMean_zero_nhdsGT {p : ℂ[X]} (hp : p ≠ 0) {α β : ℝ} (hαβ : α < β) :
    Filter.Tendsto (fun q ↦ arcLpMean p q α β) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (arcMahlerMeasure p α β)) := by
  let y : ℝ → ℝ := fun t ↦ ‖p.eval (Complex.exp (Complex.I * t))‖
  have hy_cont : Continuous y := by unfold y; fun_prop
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.continuousOn
  let B : ℝ := max 1 B₀
  have hB_ge_one : 1 ≤ B := le_max_left 1 B₀
  have hy_le_B : ∀ t ∈ Set.uIoc α β, max 1 (y t) ≤ B := by
    intro t ht
    have ht_icc : t ∈ Set.Icc α β := by
      rw [Set.uIoc_of_le hαβ.le] at ht
      exact Set.Ioc_subset_Icc_self ht
    have hyt : y t ≤ B₀ := by
      have := hB₀ t ht_icc
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact max_le hB_ge_one (hyt.trans (le_max_right 1 B₀))
  let L : ℝ := β - α
  have hL_pos : 0 < L := sub_pos.mpr hαβ
  let M : ℝ → ℝ := fun q ↦ L⁻¹ * ∫ t in α..β, y t ^ q
  have hM_pos : ∀ {q : ℝ}, 0 < q → 0 < M q := by
    intro q hq
    refine mul_pos (inv_pos.mpr hL_pos) ?_
    rw [intervalIntegral.integral_of_le hαβ.le,
      MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun t ↦ Real.rpow_nonneg (norm_nonneg _) q)
        (hy_cont.rpow_const fun _ ↦ Or.inr hq.le).integrableOn_Ioc]
    by_contra hnonpos
    rw [not_lt, nonpos_iff_eq_zero] at hnonpos
    have hcompl : (volume.restrict (Set.Ioc α β))
        (Function.support (fun t ↦ y t ^ q))ᶜ = 0 := by
      have hsub : (Function.support (fun t ↦ y t ^ q))ᶜ ∩ Set.Ioc α β ⊆
          {t : ℝ | p.eval (Complex.exp (Complex.I * t)) = 0} ∩ Set.uIoc α β := by
        rintro t ⟨hnot, ht⟩
        refine ⟨?_, ?_⟩
        · by_contra hev
          have hyp : 0 < y t := norm_pos_iff.mpr hev
          exact hnot (Real.rpow_pos_of_pos hyp q).ne'
        · rwa [Set.uIoc_of_le hαβ.le]
      rw [Measure.restrict_apply' (measurableSet_Ioc : MeasurableSet (Set.Ioc α β))]
      refine measure_mono_null hsub ?_
      have hae := ae_eval_exp_ne_zero hp α β
      rw [MeasureTheory.ae_iff] at hae
      convert hae using 2
      ext t
      simp [and_comm]
    have huniv : (volume.restrict (Set.Ioc α β)) Set.univ = 0 := by
      rw [← Set.union_compl_self (Function.support (fun t ↦ y t ^ q))]
      exact measure_union_null hnonpos hcompl
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_eq_zero] at huniv
    linarith
  have hM_sub_one_div : Filter.Tendsto (fun q ↦ (M q - 1) / q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (L⁻¹ * ∫ t in α..β, Real.log (y t))) := by
    have h_eq : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (M q - 1) / q = L⁻¹ * ∫ t in α..β, ((y t ^ q - 1) / q) := by
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      have h1 : (1 : ℝ) = L⁻¹ * ∫ _t in α..β, (1 : ℝ) := by
        simp [L, inv_mul_cancel₀ hL_pos.ne']
      have hint1 : IntervalIntegrable (fun t ↦ y t ^ q) volume α β :=
        (hy_cont.rpow_const fun _ ↦ Or.inr hq.le).intervalIntegrable α β
      have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume α β :=
        intervalIntegrable_const
      dsimp only [M]
      nth_rw 1 [h1]
      rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, div_eq_inv_mul,
        mul_left_comm q⁻¹ L⁻¹, ← intervalIntegral.integral_const_mul q⁻¹]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_eq) ?_
    refine Filter.Tendsto.const_mul L⁻¹ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ B * |Real.log (y t)|) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact ((hy_cont.rpow_const fun _ ↦ Or.inr hq.le).sub continuous_const |>.div_const q
        ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
      filter_upwards [ae_eval_exp_ne_zero hp α β] with t hpt ht
      have hyt_pos : 0 < y t := norm_pos_iff.mpr (hpt ht)
      calc ‖(y t ^ q - 1) / q‖ = |(y t ^ q - 1) / q| := Real.norm_eq_abs _
        _ ≤ max 1 (y t) * |Real.log (y t)| := abs_rpow_sub_one_div_le hyt_pos hq.1 hq.2.le
        _ ≤ B * |Real.log (y t)| :=
          mul_le_mul_of_nonneg_right (hy_le_B t ht) (abs_nonneg _)
    · exact (intervalIntegrable_log_norm_eval p α β).abs.const_mul B
    · filter_upwards [ae_eval_exp_ne_zero hp α β] with t hpt ht
      exact tendsto_rpow_sub_one_div_zero (norm_pos_iff.mpr (hpt ht))
  have hM_tendsto_one : Filter.Tendsto M (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hmul : Filter.Tendsto (fun q ↦ q * ((M q - 1) / q)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (0 * (L⁻¹ * ∫ t in α..β, Real.log (y t)))) :=
      (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul hM_sub_one_div
    rw [zero_mul] at hmul
    have hM1 : Filter.Tendsto (fun q ↦ M q - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact mul_div_cancel₀ _ hq.ne'
    simpa using hM1.add_const 1
  let g : ℝ → ℝ := fun u ↦ if u = 1 then 1 else Real.log u / (u - 1)
  have hg_tendsto : Filter.Tendsto (fun q ↦ g (M q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_log_div_sub_one.comp hM_tendsto_one
  have hlog_div : Filter.Tendsto (fun q ↦ Real.log (M q) / q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (L⁻¹ * ∫ t in α..β, Real.log (y t))) := by
    have hprod := hg_tendsto.mul hM_sub_one_div
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    dsimp only [g]
    split_ifs with hMq1
    · simp [hMq1]
    · have hne : M q - 1 ≠ 0 := sub_ne_zero.mpr hMq1
      field_simp [hq.ne', hne]
  rw [arcMahlerMeasure_def_of_ne_zero hp hαβ]
  refine (Real.continuous_exp.tendsto _ |>.comp hlog_div).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have hMq_pos : 0 < M q := hM_pos hq
  simp only [Function.comp_apply, arcLpMean, hαβ, ↓reduceIte, L, M, y]
  rw [Real.rpow_def_of_pos hMq_pos]
  congr 1
  ring

end ArcMeans

section PolynomialClasses

/-- The class $\mathcal{L}_n$ of Littlewood polynomials of degree $n$: complex polynomials of
degree $n$ whose coefficients of degree $0, \dots, n$ lie in $\{-1, 1\}$. -/
def littlewoodClass (n : ℕ) : Set ℂ[X] :=
  {p | p.natDegree = n ∧ ∀ k ≤ n, p.coeff k = 1 ∨ p.coeff k = -1}

/-- Unfolding membership lemma for `littlewoodClass`. -/
@[simp, grind =]
theorem mem_littlewoodClass {n : ℕ} {p : ℂ[X]} :
    p ∈ littlewoodClass n ↔ p.natDegree = n ∧ ∀ k ≤ n, p.coeff k = 1 ∨ p.coeff k = -1 := by
  rfl

/-- The class $\mathcal{K}_n$ of unimodular polynomials of degree $n$: complex polynomials of
degree $n$ whose coefficients of degree $0, \dots, n$ have modulus $1$. -/
def unimodularClass (n : ℕ) : Set ℂ[X] :=
  {p | p.natDegree = n ∧ ∀ k ≤ n, ‖p.coeff k‖ = 1}

/-- Unfolding membership lemma for `unimodularClass`. -/
@[simp, grind =]
theorem mem_unimodularClass {n : ℕ} {p : ℂ[X]} :
    p ∈ unimodularClass n ↔ p.natDegree = n ∧ ∀ k ≤ n, ‖p.coeff k‖ = 1 := by
  rfl

theorem littlewoodClass_subset_unimodularClass (n : ℕ) :
    littlewoodClass n ⊆ unimodularClass n := by
  rintro p ⟨hdeg, hcoeff⟩
  refine ⟨hdeg, fun k hk ↦ ?_⟩
  rcases hcoeff k hk with h1 | hm1
  · simp [h1]
  · simp [hm1]

theorem arcLpMean_two_eq_sqrt_of_mem_unimodularClass {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ unimodularClass n) :
    arcLpMean p 2 0 (2 * Real.pi) = Real.sqrt (n + 1) := by
  rcases hp with ⟨hdeg, hcoeff⟩
  simp only [arcLpMean, Real.two_pi_pos, ↓reduceIte, sub_zero]
  have havg : (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖p.eval (Complex.exp (Complex.I * t))‖ ^ (2 : ℝ) =
      Real.circleAverage (fun θ ↦ ‖p.eval θ‖ ^ 2) 0 1 := by
    rw [Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [circleMap_zero, mul_comm Complex.I]
  rw [havg, ← Polynomial.sum_sq_norm_coeff_eq_circleAverage, ← Real.sqrt_eq_rpow]
  have hsupp : p.support = Finset.range (n + 1) := by
    ext k
    simp only [mem_support_iff, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rw [← hdeg]
      exact Polynomial.le_natDegree_of_ne_zero hk
    · have h1 := hcoeff k hk
      intro h0
      simp [h0] at h1
  rw [hsupp]
  have hsum : ∑ i ∈ Finset.range (n + 1), ‖p.coeff i‖ ^ 2 = (n + 1 : ℝ) := by
    have : ∀ i ∈ Finset.range (n + 1), ‖p.coeff i‖ ^ 2 = 1 := by
      intro i hi
      rw [hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  rw [hsum]

theorem mahlerMeasure_le_arcLpMean_two_of_mem_unimodularClass {n : ℕ} {p : ℂ[X]}
    (hp : p ∈ unimodularClass n) :
    arcMahlerMeasure p 0 (2 * Real.pi) ≤ arcLpMean p 2 0 (2 * Real.pi) := by
  rw [arcMahlerMeasure_zero_two_pi, arcLpMean_two_eq_sqrt_of_mem_unimodularClass hp]
  refine (Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff p).trans_eq ?_
  rcases hp with ⟨hdeg, hcoeff⟩
  have hsupp : p.support = Finset.range (n + 1) := by
    ext k
    simp only [mem_support_iff, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hk ↦ hdeg ▸ Polynomial.le_natDegree_of_ne_zero hk, fun hk ↦ ?_⟩
    have h1 := hcoeff k hk
    intro h0
    simp [h0] at h1
  rw [hsupp]
  have hsum : ∑ i ∈ Finset.range (n + 1), ‖p.coeff i‖ ^ 2 = (n + 1 : ℝ) := by
    have : ∀ i ∈ Finset.range (n + 1), ‖p.coeff i‖ ^ 2 = 1 := by
      intro i hi
      rw [hcoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  rw [hsum]

end PolynomialClasses

section RudinShapiro

/-- The $n$-th Rudin–Shapiro polynomial $P_n := \sum_{k < 2^n} \varepsilon_{\mathrm{RS}}(k) X^k$,
instantiated from `TauCeti.rudinShapiroPolyP`. -/
noncomputable def rudinShapiroP (n : ℕ) : ℂ[X] := TauCeti.rudinShapiroPolyP n X

/-- The $n$-th companion Rudin–Shapiro polynomial
$Q_n := \sum_{k < 2^n} \varepsilon_{\mathrm{RS}}(2^n + k) X^k$, instantiated from
`TauCeti.rudinShapiroPolyQ`. -/
noncomputable def rudinShapiroQ (n : ℕ) : ℂ[X] := TauCeti.rudinShapiroPolyQ n X

theorem rudinShapiroP_def (n : ℕ) : rudinShapiroP n = TauCeti.rudinShapiroPolyP n X := by
  rfl

theorem rudinShapiroQ_def (n : ℕ) : rudinShapiroQ n = TauCeti.rudinShapiroPolyQ n X := by
  rfl

theorem eval_rudinShapiroP_eq (n : ℕ) (z : ℂ) :
    (rudinShapiroP n).eval z = TauCeti.rudinShapiroPolyP n z := by
  rw [rudinShapiroP_def, TauCeti.rudinShapiroPolyP_def, TauCeti.rudinShapiroPolyP_def,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem eval_rudinShapiroQ_eq (n : ℕ) (z : ℂ) :
    (rudinShapiroQ n).eval z = TauCeti.rudinShapiroPolyQ n z := by
  rw [rudinShapiroQ_def, TauCeti.rudinShapiroPolyQ_def, TauCeti.rudinShapiroPolyQ_def,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

@[simp, grind =]
theorem rudinShapiroP_zero : rudinShapiroP 0 = 1 :=
  TauCeti.rudinShapiroPolyP_zero X

@[simp, grind =]
theorem rudinShapiroQ_zero : rudinShapiroQ 0 = 1 :=
  TauCeti.rudinShapiroPolyQ_zero X

@[simp, grind =]
theorem rudinShapiroP_succ (n : ℕ) :
    rudinShapiroP (n + 1) = rudinShapiroP n + X ^ (2 ^ n) * rudinShapiroQ n :=
  TauCeti.rudinShapiroPolyP_succ n X

@[simp, grind =]
theorem rudinShapiroQ_succ (n : ℕ) :
    rudinShapiroQ (n + 1) = rudinShapiroP n - X ^ (2 ^ n) * rudinShapiroQ n :=
  TauCeti.rudinShapiroPolyQ_succ n X

private lemma coeff_X_pow_mul_eq (q : ℂ[X]) (m k : ℕ) :
    (X ^ m * q).coeff k = if m ≤ k then q.coeff (k - m) else 0 := by
  by_cases hmk : m ≤ k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    simp [add_comm m d, Polynomial.coeff_X_pow_mul]
  · simp only [hmk, ↓reduceIte, Polynomial.coeff_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    split_ifs with h1
    · omega
    · simp

private theorem coeff_rudinShapiro_eq_zero_of_ge (n : ℕ) :
    ∀ k : ℕ, 2 ^ n ≤ k → (rudinShapiroP n).coeff k = 0 ∧ (rudinShapiroQ n).coeff k = 0 := by
  induction n with
  | zero =>
    intro k hk
    have hk1 : 1 ≤ k := by simpa using hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  | succ n ih =>
    intro k hk
    have hpow : 2 ^ n + 2 ^ n ≤ k := by simpa [pow_succ, mul_two] using hk
    have h1 : 2 ^ n ≤ k := by omega
    have h2 : 2 ^ n ≤ k - 2 ^ n := by omega
    simp [rudinShapiroP_succ, rudinShapiroQ_succ, coeff_X_pow_mul_eq, h1, (ih k h1).1,
      (ih (k - 2 ^ n) h2).2]

theorem coeff_rudinShapiroP_eq_zero_of_ge {n k : ℕ} (hk : 2 ^ n ≤ k) :
    (rudinShapiroP n).coeff k = 0 :=
  (coeff_rudinShapiro_eq_zero_of_ge n k hk).1

theorem coeff_rudinShapiroQ_eq_zero_of_ge {n k : ℕ} (hk : 2 ^ n ≤ k) :
    (rudinShapiroQ n).coeff k = 0 :=
  (coeff_rudinShapiro_eq_zero_of_ge n k hk).2

private theorem coeff_rudinShapiro_eq_one_or_neg_one (n : ℕ) :
    ∀ k : ℕ, k < 2 ^ n →
      ((rudinShapiroP n).coeff k = 1 ∨ (rudinShapiroP n).coeff k = -1) ∧
      ((rudinShapiroQ n).coeff k = 1 ∨ (rudinShapiroQ n).coeff k = -1) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    simp [hk0]
  | succ n ih =>
    intro k hk
    have hk' : k < 2 ^ n + 2 ^ n := by simpa [pow_succ, mul_two] using hk
    by_cases hlt : k < 2 ^ n
    · have hnotle : ¬ (2 ^ n ≤ k) := not_le.mpr hlt
      simp only [rudinShapiroP_succ, rudinShapiroQ_succ, coeff_add, coeff_sub,
        coeff_X_pow_mul_eq, hnotle, ↓reduceIte, add_zero, sub_zero]
      exact ⟨(ih k hlt).1, (ih k hlt).1⟩
    · have hle : 2 ^ n ≤ k := not_lt.mp hlt
      have hsub : k - 2 ^ n < 2 ^ n := by omega
      simp only [rudinShapiroP_succ, rudinShapiroQ_succ, coeff_add, coeff_sub,
        coeff_X_pow_mul_eq, hle, ↓reduceIte,
        coeff_rudinShapiroP_eq_zero_of_ge hle, zero_add, zero_sub]
      rcases (ih (k - 2 ^ n) hsub).2 with h1 | hm1
      · simp [h1]
      · simp [hm1]

theorem coeff_rudinShapiroP_eq_one_or_neg_one {n k : ℕ} (hk : k < 2 ^ n) :
    (rudinShapiroP n).coeff k = 1 ∨ (rudinShapiroP n).coeff k = -1 :=
  (coeff_rudinShapiro_eq_one_or_neg_one n k hk).1

theorem coeff_rudinShapiroQ_eq_one_or_neg_one {n k : ℕ} (hk : k < 2 ^ n) :
    (rudinShapiroQ n).coeff k = 1 ∨ (rudinShapiroQ n).coeff k = -1 :=
  (coeff_rudinShapiro_eq_one_or_neg_one n k hk).2

@[simp, grind =]
theorem natDegree_rudinShapiroP (n : ℕ) : (rudinShapiroP n).natDegree = 2 ^ n - 1 := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_rudinShapiroP_eq_zero_of_ge (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rcases coeff_rudinShapiroP_eq_one_or_neg_one (n := n) (k := 2 ^ n - 1) (by omega) with h | h <;>
      simp [h]

@[simp, grind =]
theorem natDegree_rudinShapiroQ (n : ℕ) : (rudinShapiroQ n).natDegree = 2 ^ n - 1 := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_rudinShapiroQ_eq_zero_of_ge (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rcases coeff_rudinShapiroQ_eq_one_or_neg_one (n := n) (k := 2 ^ n - 1) (by omega) with h | h <;>
      simp [h]

theorem rudinShapiroP_ne_zero (n : ℕ) : rudinShapiroP n ≠ 0 := by
  intro h
  have hc := coeff_rudinShapiroP_eq_one_or_neg_one (n := n) (k := 0) (Nat.two_pow_pos (w := n))
  simp [h] at hc

theorem rudinShapiroQ_ne_zero (n : ℕ) : rudinShapiroQ n ≠ 0 := by
  intro h
  have hc := coeff_rudinShapiroQ_eq_one_or_neg_one (n := n) (k := 0) (Nat.two_pow_pos (w := n))
  simp [h] at hc

theorem rudinShapiroP_mem_littlewoodClass (n : ℕ) :
    rudinShapiroP n ∈ littlewoodClass (2 ^ n - 1) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact ⟨natDegree_rudinShapiroP n, fun k hk ↦ coeff_rudinShapiroP_eq_one_or_neg_one (by omega)⟩

theorem rudinShapiroQ_mem_littlewoodClass (n : ℕ) :
    rudinShapiroQ n ∈ littlewoodClass (2 ^ n - 1) := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact ⟨natDegree_rudinShapiroQ n, fun k hk ↦ coeff_rudinShapiroQ_eq_one_or_neg_one (by omega)⟩

/-- The $L^2$-normalized Rudin–Shapiro polynomial $\widetilde{P}_n := 2^{-(n+1)/2} P_n$. -/
noncomputable def normRudinShapiroP (n : ℕ) : ℂ[X] :=
  C (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * rudinShapiroP n

/-- The $L^2$-normalized companion Rudin–Shapiro polynomial
$\widetilde{Q}_n := 2^{-(n+1)/2} Q_n$. -/
noncomputable def normRudinShapiroQ (n : ℕ) : ℂ[X] :=
  C (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * rudinShapiroQ n

theorem normRudinShapiroP_def (n : ℕ) :
    normRudinShapiroP n =
      C (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * rudinShapiroP n := by
  rfl

theorem normRudinShapiroQ_def (n : ℕ) :
    normRudinShapiroQ n =
      C (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * rudinShapiroQ n := by
  rfl

theorem normRudinShapiroP_ne_zero (n : ℕ) : normRudinShapiroP n ≠ 0 := by
  rw [normRudinShapiroP_def]
  refine mul_ne_zero (C_ne_zero.mpr ?_) (rudinShapiroP_ne_zero n)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'

theorem normRudinShapiroQ_ne_zero (n : ℕ) : normRudinShapiroQ n ≠ 0 := by
  rw [normRudinShapiroQ_def]
  refine mul_ne_zero (C_ne_zero.mpr ?_) (rudinShapiroQ_ne_zero n)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'

@[simp, grind =]
theorem eval_normRudinShapiroP (n : ℕ) (z : ℂ) :
    (normRudinShapiroP n).eval z =
      (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * (rudinShapiroP n).eval z := by
  simp [normRudinShapiroP]

@[simp, grind =]
theorem eval_normRudinShapiroQ (n : ℕ) (z : ℂ) :
    (normRudinShapiroQ n).eval z =
      (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2)) : ℝ) : ℂ) * (rudinShapiroQ n).eval z := by
  simp [normRudinShapiroQ]

/-- The $q$-th unit-circle moment $I_q(p) := (M_q(p, [0, 2\pi]))^q$. -/
noncomputable def circleMoment (p : ℂ[X]) (q : ℝ) : ℝ :=
  (arcLpMean p q 0 (2 * Real.pi)) ^ q

theorem circleMoment_def (p : ℂ[X]) (q : ℝ) :
    circleMoment p q = (arcLpMean p q 0 (2 * Real.pi)) ^ q := by
  rfl

theorem circleMoment_eq_integral {p : ℂ[X]} {q : ℝ} (hq : 0 < q) :
    circleMoment p q =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q := by
  simp only [circleMoment, arcLpMean, Real.two_pi_pos, ↓reduceIte, sub_zero]
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖p.eval (Complex.exp (Complex.I * t))‖ ^ q := by
    refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ ↦
      Real.rpow_nonneg (norm_nonneg _) q
  rw [← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one]

private lemma complex_parallelogram_norm_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im]
  ring

theorem norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(rudinShapiroP n).eval z‖ ^ 2 + ‖(rudinShapiroQ n).eval z‖ ^ 2 = (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ n ih =>
    simp only [rudinShapiroP_succ, rudinShapiroQ_succ, eval_add, eval_sub, eval_mul, eval_pow,
      eval_X]
    rw [complex_parallelogram_norm_sq, norm_mul, norm_pow, hz, one_pow, one_mul, ih]
    ring

private theorem rudinShapiro_reciprocal_rec (n : ℕ) :
    ∀ {z : ℂ}, z ≠ 0 →
      (rudinShapiroQ n).eval z =
        (-1 : ℂ) ^ n * z ^ (2 ^ n - 1) * (rudinShapiroP n).eval (-z⁻¹) ∧
      (rudinShapiroP (n + 1)).eval z =
        (-1 : ℂ) ^ n * z ^ (2 ^ (n + 1) - 1) * (rudinShapiroQ (n + 1)).eval (-z⁻¹) := by
  induction n with
  | zero =>
    intro z hz
    refine ⟨by simp, ?_⟩
    simp only [rudinShapiroP_succ, rudinShapiroP_zero, rudinShapiroQ_succ, rudinShapiroQ_zero,
      pow_zero, pow_one, eval_add, eval_sub, eval_one, eval_X, mul_one, one_mul]
    have hmul : z * (-z⁻¹) = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hz]
    calc (1 : ℂ) + z = z * 1 - z * (-z⁻¹) := by rw [hmul]; ring
      _ = z ^ (2 ^ (0 + 1) - 1) * (1 - (-z⁻¹)) := by norm_num; ring
  | succ n ih =>
    intro z hz
    have hnz : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
    have hinv_inv : -(-z⁻¹)⁻¹ = z := by simp
    have h1 := (ih hnz).1
    rw [hinv_inv] at h1
    have h2 := (ih hz).2
    have hpos_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpos_n1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hsplit_n1 : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
    have hsplit_n2 : 2 ^ (n + 2) - 1 = 2 ^ (n + 1) + (2 ^ (n + 1) - 1) := by
      have : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
    have hodd : (-1 : ℂ) ^ (2 ^ (n + 1) - 1) = -1 := by
      have : Odd (2 ^ (n + 1) - 1) := by
        refine ⟨2 ^ n - 1, ?_⟩
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      exact this.neg_one_pow
    have heven : (-1 : ℂ) ^ (2 ^ (n + 1)) = 1 := by
      rw [pow_succ', pow_mul]
      norm_num
    have hterm1 : (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) * (rudinShapiroP n).eval (-z⁻¹) =
        -(z ^ (2 ^ n) * ((rudinShapiroQ n).eval z)) := by
      rw [(ih hz).1, hsplit_n1, pow_add, pow_succ]
      ring
    have hterm2 : (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
        ((-z⁻¹) ^ (2 ^ n) * ((-1 : ℂ) ^ n * (-z⁻¹) ^ (2 ^ n - 1) * (rudinShapiroP n).eval z)) =
        (rudinShapiroP n).eval z := by
      have hp1 : (-z⁻¹) ^ (2 ^ n) * (-z⁻¹) ^ (2 ^ n - 1) = (-z⁻¹) ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_add, ← hsplit_n1]
      have hp2 : (-z⁻¹) ^ (2 ^ (n + 1) - 1) = (-1 : ℂ) ^ (2 ^ (n + 1) - 1) *
          (z⁻¹) ^ (2 ^ (n + 1) - 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hp3 : z ^ (2 ^ (n + 1) - 1) * (z⁻¹) ^ (2 ^ (n + 1) - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      have hp4 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n * (-1 : ℂ) = 1 := by
        rw [pow_succ (-1 : ℂ) n]
        have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc (-1 : ℂ) ^ n * (-1) * (-1 : ℂ) ^ n * (-1) =
              ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((-1) * (-1)) := by ring
          _ = 1 := by rw [hsq]; norm_num
      calc (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
            ((-z⁻¹) ^ (2 ^ n) * ((-1 : ℂ) ^ n * (-z⁻¹) ^ (2 ^ n - 1) *
              (rudinShapiroP n).eval z))
          = (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n * z ^ (2 ^ (n + 1) - 1) *
              ((-z⁻¹) ^ (2 ^ n) * (-z⁻¹) ^ (2 ^ n - 1)) * (rudinShapiroP n).eval z := by ring
        _ = (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n * (-1 : ℂ) *
              (z ^ (2 ^ (n + 1) - 1) * (z⁻¹) ^ (2 ^ (n + 1) - 1)) *
              (rudinShapiroP n).eval z := by
            rw [hp1, hp2, hodd]
            ring
        _ = (rudinShapiroP n).eval z := by rw [hp3, hp4, mul_one, one_mul]
    have hQ : (rudinShapiroQ (n + 1)).eval z =
        (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) * (rudinShapiroP (n + 1)).eval (-z⁻¹) := by
      calc (rudinShapiroQ (n + 1)).eval z
          = (rudinShapiroP n).eval z - z ^ (2 ^ n) * (rudinShapiroQ n).eval z := by
            simp [rudinShapiroQ_succ]
        _ = (rudinShapiroP n).eval z + -(z ^ (2 ^ n) * (rudinShapiroQ n).eval z) := by ring
        _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
              ((-z⁻¹) ^ (2 ^ n) * ((-1 : ℂ) ^ n * (-z⁻¹) ^ (2 ^ n - 1) *
                (rudinShapiroP n).eval z)) +
              (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
                (rudinShapiroP n).eval (-z⁻¹) := by
            rw [hterm2, hterm1]
        _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
              ((rudinShapiroP n).eval (-z⁻¹) +
                (-z⁻¹) ^ (2 ^ n) * ((-1 : ℂ) ^ n * (-z⁻¹) ^ (2 ^ n - 1) *
                  (rudinShapiroP n).eval z)) := by
            ring
        _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) *
              ((rudinShapiroP n).eval (-z⁻¹) +
                (-z⁻¹) ^ (2 ^ n) * (rudinShapiroQ n).eval (-z⁻¹)) := by
            rw [h1]
        _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 1) - 1) * (rudinShapiroP (n + 1)).eval (-z⁻¹) := by
            simp [rudinShapiroP_succ]
    refine ⟨hQ, ?_⟩
    have hp_even : (-z⁻¹) ^ (2 ^ (n + 1)) = (z⁻¹) ^ (2 ^ (n + 1)) := by
      rw [neg_eq_neg_one_mul, mul_pow, heven, one_mul]
    have htermA : (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
        (rudinShapiroP (n + 1)).eval (-z⁻¹) =
        z ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval z := by
      rw [hQ, hsplit_n2, pow_add]
      ring
    have htermB : (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
        ((-z⁻¹) ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval (-z⁻¹)) =
        -((rudinShapiroP (n + 1)).eval z) := by
      have hcancel : z ^ (2 ^ (n + 1)) * (z⁻¹) ^ (2 ^ (n + 1)) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
        simp [pow_succ]
      calc (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
            ((-z⁻¹) ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval (-z⁻¹))
          = -((-1 : ℂ) ^ n) * (z ^ (2 ^ (n + 1)) * z ^ (2 ^ (n + 1) - 1)) *
              ((z⁻¹) ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval (-z⁻¹)) := by
            rw [hsign, hp_even, hsplit_n2, pow_add]
        _ = -((z ^ (2 ^ (n + 1)) * (z⁻¹) ^ (2 ^ (n + 1))) *
              ((-1 : ℂ) ^ n * z ^ (2 ^ (n + 1) - 1) * (rudinShapiroQ (n + 1)).eval (-z⁻¹))) := by
            ring
        _ = -((rudinShapiroP (n + 1)).eval z) := by rw [hcancel, one_mul, ← h2]
    calc (rudinShapiroP (n + 2)).eval z
        = (rudinShapiroP (n + 1)).eval z + z ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval z := by
          simp [rudinShapiroP_succ]
      _ = z ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval z -
            -((rudinShapiroP (n + 1)).eval z) := by ring
      _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
            (rudinShapiroP (n + 1)).eval (-z⁻¹) -
          (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
            ((-z⁻¹) ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval (-z⁻¹)) := by
          rw [htermA, htermB]
      _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) *
            ((rudinShapiroP (n + 1)).eval (-z⁻¹) -
              (-z⁻¹) ^ (2 ^ (n + 1)) * (rudinShapiroQ (n + 1)).eval (-z⁻¹)) := by
          ring
      _ = (-1 : ℂ) ^ (n + 1) * z ^ (2 ^ (n + 2) - 1) * (rudinShapiroQ (n + 2)).eval (-z⁻¹) := by
          simp [rudinShapiroQ_succ]

private theorem conj_eval_rudinShapiroP (n : ℕ) (w : ℂ) :
    starRingEnd ℂ ((rudinShapiroP n).eval w) = (rudinShapiroP n).eval (starRingEnd ℂ w) := by
  rw [eval_eq_sum_range, map_sum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_mul, map_pow]
  have hreal : starRingEnd ℂ ((rudinShapiroP n).coeff k) = (rudinShapiroP n).coeff k := by
    have hk_lt : k < (rudinShapiroP n).natDegree + 1 := Finset.mem_range.mp hk
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hdeg := natDegree_rudinShapiroP n
    have hlt : k < 2 ^ n := by omega
    rcases coeff_rudinShapiroP_eq_one_or_neg_one hlt with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [hreal]

theorem norm_rudinShapiroQ_eq_norm_rudinShapiroP_neg {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(rudinShapiroQ n).eval z‖ = ‖(rudinShapiroP n).eval (-z)‖ := by
  have hz_ne : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  rw [(rudinShapiro_reciprocal_rec n hz_ne).1]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hz]
  have hconj : -z⁻¹ = starRingEnd ℂ (-z) := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    have hinv : z⁻¹ = starRingEnd ℂ z := inv_eq_of_mul_eq_one_right hmul
    rw [hinv, map_neg]
  rw [hconj, ← conj_eval_rudinShapiroP, Complex.norm_conj]

theorem norm_sq_normRudinShapiroP_add_norm_sq_normRudinShapiroQ {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(normRudinShapiroP n).eval z‖ ^ 2 + ‖(normRudinShapiroQ n).eval z‖ ^ 2 = 1 := by
  simp only [eval_normRudinShapiroP, eval_normRudinShapiroQ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hsq : ((2 : ℝ) ^ (-((n + 1 : ℝ) / 2))) ^ 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have hexp : -((n + 1 : ℝ) / 2) * (2 : ℕ) = -((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  calc (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2))) * ‖(rudinShapiroP n).eval z‖) ^ 2 +
        (((2 : ℝ) ^ (-((n + 1 : ℝ) / 2))) * ‖(rudinShapiroQ n).eval z‖) ^ 2
      = ((2 : ℝ) ^ (-((n + 1 : ℝ) / 2))) ^ 2 *
          (‖(rudinShapiroP n).eval z‖ ^ 2 + ‖(rudinShapiroQ n).eval z‖ ^ 2) := by ring
    _ = ((2 : ℝ) ^ (n + 1))⁻¹ * (2 : ℝ) ^ (n + 1) := by
        rw [hsq, norm_sq_rudinShapiroP_add_norm_sq_rudinShapiroQ hz n]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

theorem arcLpMean_two_rudinShapiroP (n : ℕ) :
    arcLpMean (rudinShapiroP n) 2 0 (2 * Real.pi) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have hunim : rudinShapiroP n ∈ unimodularClass (2 ^ n - 1) :=
    littlewoodClass_subset_unimodularClass _ (rudinShapiroP_mem_littlewoodClass n)
  rw [arcLpMean_two_eq_sqrt_of_mem_unimodularClass hunim]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hcast : (((2 ^ n - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ (n : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel,
      Real.rpow_natCast]
  rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  congr 1
  ring

end RudinShapiro

end Papers.arxiv_1406_2233
