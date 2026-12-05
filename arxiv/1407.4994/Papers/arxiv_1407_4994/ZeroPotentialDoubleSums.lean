module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v1),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.ZeroPotentialSingleSums

import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Zero-Potential Double-Sum Bounds (`arXiv:1407.4994v1`)

This module proves summability and `O(ρ(|N|) / |N|^2)` bounds for the zero-potential double
perturbation remainders `sumRemSZero` and `sumRemIZero` (Eqs. (3.21)–(3.25)), via
erased shifted box Fourier partial sums and `∫₀ᵃ (Q - Q₀)² q = 0`.

## Main declarations

- `sumRemSZero`, `sumRemSZero_def`, `sumRemIZero`, `sumRemIZero_def`: zero-potential double-sum
  remainders `S⁰(N)` and `I⁰(N)`.
- `summable_sumRemSZero`, `summable_sumRemIZero`: absolute convergence of `S⁰(N)` and `I⁰(N)`.
- `norm_sumRemSZero_le`, `norm_sumRemIZero_le`: `O(ρ(|N|) / |N|^2)` bounds (Eq. (3.21),
  Eq. (3.25)).

## Source correspondence

- `main.tex` (`arXiv:1407.4994v1`): Section 3, equations
  Eq. (3.10) and Eqs. (3.21)–(3.25).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 4. Double-Sum `S(m)` and `I(m)` Zero-Potential Bounds (Eqs. (3.21)–(3.25)) -/

section DoubleSumZero

/-- Zero-potential double-sum remainder `S⁰(N)` (Eq. (3.20)). -/
noncomputable def sumRemSZero (a : ℝ) (q : ℝ → ℝ) (N : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (-p.1 - p.2) /
        ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
    else 0

/-- Unfolding definition of `sumRemSZero`. -/
theorem sumRemSZero_def (a : ℝ) (q : ℝ → ℝ) (N : ℤ) :
    sumRemSZero a q N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (-p.1 - p.2) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 := by
  rw [sumRemSZero]

/-- Zero-potential double-sum remainder `I⁰(N)` (Eq. (3.18)). -/
noncomputable def sumRemIZero (a : ℝ) (q : ℝ → ℝ) (N : ℤ) : ℂ :=
  ∑' p : ℤ × ℤ,
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (N - p.1 - p.2) /
        ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
    else 0

/-- Unfolding definition of `sumRemIZero`. -/
theorem sumRemIZero_def (a : ℝ) (q : ℝ → ℝ) (N : ℤ) :
    sumRemIZero a q N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (N - p.1 - p.2) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 := by
  rw [sumRemIZero]

private def boxIndexEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1, p.1 + p.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private lemma summable_double_zero_denom {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ)
    (c : ℤ × ℤ → ℂ) {B : ℝ} (hc : ∀ p : ℤ × ℤ, ‖c p‖ ≤ B) :
    Summable fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * c p /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 := by
  rw [← boxIndexEquiv.symm.summable_iff]
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  have hB_nn : 0 ≤ B := (norm_nonneg (c (0, 0))).trans (hc (0, 0))
  set g : ℤ → ℝ := fun k ↦
    if k ≠ 0 ∧ k ≠ N then ((k.natAbs : ℝ) * ((N - k).natAbs : ℝ))⁻¹ else 0
  have hg_sum : Summable g := summable_one_div_abs_mul_sub N
  have hmaj : Summable fun r : ℤ × ℤ ↦ (Mq ^ 2 * B) * (g r.1 * g r.2) :=
    (hg_sum.mul_of_nonneg hg_sum (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [g]; split_ifs <;> positivity)).mul_left (Mq ^ 2 * B)
  refine hmaj.of_norm_bounded fun r ↦ ?_
  simp only [Function.comp_apply, boxIndexEquiv, Equiv.coe_fn_symm_mk]
  split_ifs with hr
  · have h1 : r.1 ≠ 0 ∧ r.1 ≠ N := ⟨hr.1, hr.2.2.2.1⟩
    have h2 : r.2 ≠ 0 ∧ r.2 ≠ N := ⟨by omega, by omega⟩
    have hden' : (r.1 : ℂ) * (N - r.1) * (r.1 + ((r.2 - r.1 : ℤ) : ℂ)) *
          (N - r.1 - ((r.2 - r.1 : ℤ) : ℂ)) =
        (r.1 : ℂ) * ((N - r.1 : ℤ) : ℂ) * (r.2 : ℂ) * ((N - r.2 : ℤ) : ℂ) := by
      push_cast; ring
    have hden : ‖(r.1 : ℂ) * (N - r.1) * (r.1 + ((r.2 - r.1 : ℤ) : ℂ)) *
          (N - r.1 - ((r.2 - r.1 : ℤ) : ℂ))‖ =
        (r.1.natAbs : ℝ) * ((N - r.1).natAbs : ℝ) *
          (r.2.natAbs : ℝ) * ((N - r.2).natAbs : ℝ) := by
      rw [hden', norm_mul, norm_mul, norm_mul, norm_intCast_eq_natAbs, norm_intCast_eq_natAbs,
        norm_intCast_eq_natAbs, norm_intCast_eq_natAbs]
    rw [norm_div, hden, div_eq_mul_inv]
    have hnum : ‖fourierCoeffQ a q r.1 * fourierCoeffQ a q (r.2 - r.1) * c (r.1, r.2 - r.1)‖ ≤
        Mq ^ 2 * B := by
      rw [norm_mul, norm_mul, sq]
      exact mul_le_mul (mul_le_mul (norm_fourierCoeffQ_le ha q r.1)
        (norm_fourierCoeffQ_le ha q (r.2 - r.1)) (norm_nonneg _) hMq_nn) (hc _) (norm_nonneg _)
        (mul_nonneg hMq_nn hMq_nn)
    have hinv : ((r.1.natAbs : ℝ) * ((N - r.1).natAbs : ℝ) *
        (r.2.natAbs : ℝ) * ((N - r.2).natAbs : ℝ))⁻¹ = g r.1 * g r.2 := by
      have hg1 : g r.1 = ((r.1.natAbs : ℝ) * ((N - r.1).natAbs : ℝ))⁻¹ := by
        dsimp [g]; split_ifs with h <;> [rfl; exact absurd h1 h]
      have hg2 : g r.2 = ((r.2.natAbs : ℝ) * ((N - r.2).natAbs : ℝ))⁻¹ := by
        dsimp [g]; split_ifs with h <;> [rfl; exact absurd h2 h]
      rw [hg1, hg2, ← mul_inv]; congr 1; ring
    rw [hinv]
    exact mul_le_mul_of_nonneg_right hnum (by dsimp [g]; split_ifs <;> positivity)
  · dsimp [g]; simp only [norm_zero]; split_ifs <;> positivity

/-- Summability of the zero-potential double sum `sumRemSZero`. -/
theorem summable_sumRemSZero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ) :
    Summable fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (-p.1 - p.2) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 :=
  summable_double_zero_denom ha N (fun p ↦ fourierCoeffQ a q (-p.1 - p.2))
    (fun p ↦ norm_fourierCoeffQ_le ha q (-p.1 - p.2))

/-- Summability of the zero-potential double sum `sumRemIZero`. -/
theorem summable_sumRemIZero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (N : ℤ) :
    Summable fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (N - p.1 - p.2) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 :=
  summable_double_zero_denom ha N (fun p ↦ fourierCoeffQ a q (N - p.1 - p.2))
    (fun p ↦ norm_fourierCoeffQ_le ha q (N - p.1 - p.2))

private lemma tendsto_symmBox_tsum {g : ℤ × ℤ → ℂ} (hg : Summable g) :
    Tendsto (fun K : ℕ ↦ ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K, g p)
      atTop (𝓝 (∑' p : ℤ × ℤ, g p)) :=
  hg.hasSum.comp (Filter.tendsto_atTop_finset_of_monotone
    (fun _ _ hK p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun p ↦ ⟨max p.1.natAbs p.2.natAbs, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩))

private lemma sum_erase_sum_erase {S₁ S₂ : Finset ℤ} {t₁ t₂ : ℤ} (ht₁ : t₁ ∈ S₁) (ht₂ : t₂ ∈ S₂)
    (g : ℤ → ℤ → ℂ) :
    ∑ k₁ ∈ S₁.erase t₁, ∑ k₂ ∈ S₂.erase t₂, g k₁ k₂ =
      (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, g k₁ k₂) - (∑ k₂ ∈ S₂, g t₁ k₂) -
        (∑ k₁ ∈ S₁, g k₁ t₂) + g t₁ t₂ := by
  have h1 : ∀ k₁, ∑ k₂ ∈ S₂.erase t₂, g k₁ k₂ = (∑ k₂ ∈ S₂, g k₁ k₂) - g k₁ t₂ := fun k₁ ↦
    eq_sub_of_add_eq (Finset.sum_erase_add S₂ (g k₁) ht₂)
  simp_rw [h1, Finset.sum_sub_distrib]
  have h2 : ∑ k₁ ∈ S₁.erase t₁, ∑ k₂ ∈ S₂, g k₁ k₂ =
      (∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂, g k₁ k₂) - ∑ k₂ ∈ S₂, g t₁ k₂ :=
    eq_sub_of_add_eq (Finset.sum_erase_add S₁ (fun k₁ ↦ ∑ k₂ ∈ S₂, g k₁ k₂) ht₁)
  have h3 : ∑ k₁ ∈ S₁.erase t₁, g k₁ t₂ = (∑ k₁ ∈ S₁, g k₁ t₂) - g t₁ t₂ :=
    eq_sub_of_add_eq (Finset.sum_erase_add S₁ (fun k₁ ↦ g k₁ t₂) ht₁)
  rw [h2, h3]; ring

private noncomputable def erasedBoxLimit {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (u v : ℝ → ℂ)
    (r t₁ t₂ : ℤ) : ℂ :=
  ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, u x * v x * (q x : ℂ) * fourier r (x : AddCircle a))
    - fourierCoeffOn ha u t₁ *
        ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, v x * (q x : ℂ) * fourier (r + t₁) (x : AddCircle a))
    - fourierCoeffOn ha v t₂ *
        ((a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, u x * (q x : ℂ) * fourier (r + t₂) (x : AddCircle a))
    + fourierCoeffOn ha u t₁ * fourierCoeffOn ha v t₂ * fourierCoeffQ a q (-t₁ - t₂ - r)

private lemma tendsto_erasedBoxSum {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u v : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hu_bv : BoundedVariationOn u (Icc 0 a))
    (hu_eq : u 0 = u a) (hu0 : fourierCoeffOn ha u 0 = 0) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hdu : ∀ j : ℤ, j ≠ 0 → ‖fourierCoeffOn ha u j‖ ≤ Cu / (j.natAbs : ℝ))
    (hv_cont : ContinuousOn v (Icc 0 a)) (hv_bv : BoundedVariationOn v (Icc 0 a))
    (hv_eq : v 0 = v a) (hv0 : fourierCoeffOn ha v 0 = 0) {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hdv : ∀ l : ℤ, l ≠ 0 → ‖fourierCoeffOn ha v l‖ ≤ Cv / (l.natAbs : ℝ))
    (s₁ s₂ r t₁ t₂ : ℤ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    Tendsto (fun K : ℕ ↦
        ∑ k₁ ∈ ((Finset.Icc (s₁ - (K : ℤ)) (s₁ + (K : ℤ))).erase 0).erase t₁,
        ∑ k₂ ∈ ((Finset.Icc (s₂ - (K : ℤ)) (s₂ + (K : ℤ))).erase 0).erase t₂,
          fourierCoeffOn ha u k₁ * fourierCoeffOn ha v k₂ * fourierCoeffQ a q (-k₁ - k₂ - r))
      atTop (𝓝 (erasedBoxLimit ha q u v r t₁ t₂)) := by
  rw [erasedBoxLimit]
  have h1 := tendsto_shiftedBoxSum_fourierCoeffOn_mul ha hq hu_cont hu_bv hu_eq hu0 hCu hdu
    hv_cont hv_bv hv_eq hv0 hCv hdv s₁ s₂ r
  have h2 := (tendsto_shiftedSymmSum_fourierCoeffOn_mul ha hq hv_cont hv_bv hv_eq hv0 hCv hdv
    s₂ (r + t₁)).const_mul (fourierCoeffOn ha u t₁)
  have h3 := (tendsto_shiftedSymmSum_fourierCoeffOn_mul ha hq hu_cont hu_bv hu_eq hu0 hCu hdu
    s₁ (r + t₂)).const_mul (fourierCoeffOn ha v t₂)
  have h4 := tendsto_const_nhds (f := (atTop : Filter ℕ))
    (x := fourierCoeffOn ha u t₁ * fourierCoeffOn ha v t₂ * fourierCoeffQ a q (-t₁ - t₂ - r))
  refine (((h1.sub h2).sub h3).add h4).congr'
    (eventually_atTop.mpr ⟨s₁.natAbs + t₁.natAbs + s₂.natAbs + t₂.natAbs, fun K hK ↦ ?_⟩)
  have hmem₁ : t₁ ∈ (Finset.Icc (s₁ - (K : ℤ)) (s₁ + (K : ℤ))).erase 0 :=
    Finset.mem_erase.mpr ⟨ht₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hmem₂ : t₂ ∈ (Finset.Icc (s₂ - (K : ℤ)) (s₂ + (K : ℤ))).erase 0 :=
    Finset.mem_erase.mpr ⟨ht₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  dsimp only
  rw [sum_erase_sum_erase hmem₁ hmem₂]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) rfl
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [show -t₁ - k₂ - r = -k₂ - (r + t₁) by ring]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [show -k₁ - t₂ - r = -k₁ - (r + t₂) by ring]; ring

private lemma norm_erasedBoxLimit_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {u v : ℝ → ℂ} {r t₁ t₂ : ℤ} {N : ℤ}
    {C₀ Cu₁ Cv₂ : ℝ} (hCu₁ : 0 ≤ Cu₁) (hCv₂ : 0 ≤ Cv₂) (ht₂ : t₂ ≠ 0)
    (hu_cont : ContinuousOn u (Icc 0 a)) (hv_cont : ContinuousOn v (Icc 0 a))
    (hu_bd : ∀ x ∈ Icc 0 a, ‖u x‖ ≤ 4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|))
    (hv_bd : ∀ x ∈ Icc 0 a, ‖v x‖ ≤ 4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|))
    (hI_bd : ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
      u x * v x * (q x : ℂ) * fourier r (x : AddCircle a)‖ ≤ C₀ * rhoOsc a q N.natAbs)
    (hut₁ : ‖fourierCoeffOn ha u t₁‖ ≤ Cu₁ * rhoOsc a q N.natAbs)
    (hvt₂ : ‖fourierCoeffOn ha v t₂‖ ≤ Cv₂ * rhoOsc a q N.natAbs)
    (hvt₂_all : ‖fourierCoeffOn ha v t₂‖ ≤
      (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) / (2 * Real.pi) / (t₂.natAbs : ℝ)) :
    ‖erasedBoxLimit ha q u v r t₁ t₂‖ ≤
      (C₀ + Cu₁ * (4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 +
        (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 / (2 * Real.pi)) +
        Cv₂ * (4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2)) * rhoOsc a q N.natAbs := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  have hint_slice : ∀ {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Icc 0 a))
      (hf_bd : ∀ x ∈ Icc 0 a, ‖f x‖ ≤ 4 * Mq) (s : ℤ),
      ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, f x * (q x : ℂ) * fourier s (x : AddCircle a)‖ ≤
        4 * Mq ^ 2 := fun {f} hf_cont hf_bd s ↦ by
    have hf_int : IntervalIntegrable (fun x ↦ f x * (q x : ℂ) * fourier s (x : AddCircle a))
        volume 0 a :=
      ((intervalIntegrable_q_mul_fourier hq s).continuousOn_mul
        (by rw [uIcc_of_le ha.le]; exact hf_cont)).congr fun _ _ ↦ by ring
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, f x * (q x : ℂ) * fourier s (x : AddCircle a)‖
        ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, ‖f x * (q x : ℂ) * fourier s (x : AddCircle a)‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.le)
            (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, (4 * Mq) * |q x| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le hf_int.norm
            (hq.abs.const_mul _) fun x hx ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
                Circle.norm_coe, mul_one]
              exact mul_le_mul_of_nonneg_right (hf_bd x hx) (abs_nonneg _)) (inv_nonneg.mpr ha.le)
      _ = 4 * Mq ^ 2 := by rw [intervalIntegral.integral_const_mul]; dsimp [Mq]; ring
  have h2 : ‖fourierCoeffOn ha u t₁ * ((a : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..a, v x * (q x : ℂ) * fourier (r + t₁) (x : AddCircle a))‖ ≤
      Cu₁ * (4 * Mq ^ 2) * rhoOsc a q N.natAbs := by
    rw [norm_mul]
    calc ‖fourierCoeffOn ha u t₁‖ * ‖(a : ℂ)⁻¹ * _‖
        ≤ (Cu₁ * rhoOsc a q N.natAbs) * (4 * Mq ^ 2) :=
          mul_le_mul hut₁ (hint_slice hv_cont hv_bd (r + t₁)) (norm_nonneg _)
            (mul_nonneg hCu₁ (rhoOsc_nonneg _ _ _))
      _ = Cu₁ * (4 * Mq ^ 2) * rhoOsc a q N.natAbs := by ring
  have h3 : ‖fourierCoeffOn ha v t₂ * ((a : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..a, u x * (q x : ℂ) * fourier (r + t₂) (x : AddCircle a))‖ ≤
      Cv₂ * (4 * Mq ^ 2) * rhoOsc a q N.natAbs := by
    rw [norm_mul]
    calc ‖fourierCoeffOn ha v t₂‖ * ‖(a : ℂ)⁻¹ * _‖
        ≤ (Cv₂ * rhoOsc a q N.natAbs) * (4 * Mq ^ 2) :=
          mul_le_mul hvt₂ (hint_slice hu_cont hu_bd (r + t₂)) (norm_nonneg _)
            (mul_nonneg hCv₂ (rhoOsc_nonneg _ _ _))
      _ = Cv₂ * (4 * Mq ^ 2) * rhoOsc a q N.natAbs := by ring
  have hvt₂_le : ‖fourierCoeffOn ha v t₂‖ ≤ Mq / (2 * Real.pi) :=
    hvt₂_all.trans (div_le_self (div_nonneg hMq_nn (by positivity))
      (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr ht₂)))
  have h4 : ‖fourierCoeffOn ha u t₁ * fourierCoeffOn ha v t₂ *
      fourierCoeffQ a q (-t₁ - t₂ - r)‖ ≤
      Cu₁ * (Mq ^ 2 / (2 * Real.pi)) * rhoOsc a q N.natAbs := by
    rw [norm_mul, norm_mul]
    calc ‖fourierCoeffOn ha u t₁‖ * ‖fourierCoeffOn ha v t₂‖ * ‖fourierCoeffQ a q (-t₁ - t₂ - r)‖
        ≤ (Cu₁ * rhoOsc a q N.natAbs) * (Mq / (2 * Real.pi)) * Mq :=
          mul_le_mul
            (mul_le_mul hut₁ hvt₂_le (norm_nonneg _) (mul_nonneg hCu₁ (rhoOsc_nonneg _ _ _)))
            (norm_fourierCoeffQ_le ha q _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCu₁ (rhoOsc_nonneg _ _ _))
              (div_nonneg hMq_nn (by positivity)))
      _ = Cu₁ * (Mq ^ 2 / (2 * Real.pi)) * rhoOsc a q N.natAbs := by ring
  rw [erasedBoxLimit]
  refine (norm_sub_sub_add_le _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add hI_bd h2) h3) h4).trans_eq ?_)
  ring

private lemma norm_auxG_sub_le_four_Mq {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) (x : ℝ) (hx : x ∈ Icc 0 a) :
    ‖auxG a q N x - auxGZero a q N‖ ≤ 4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) :=
  (norm_auxG_sub_auxGZero_le ha hq N hx).trans (by
    calc 4 * a⁻¹ * rhoOsc a q N.natAbs ≤ 4 * a⁻¹ * ∫ t in (0 : ℝ)..a, |q t| := by
          gcongr; exact rhoOsc_le_integral_abs ha hq N.natAbs
      _ = 4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) := by ring)

private lemma norm_integral_mul_auxG_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (N : ℤ) {u v : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Icc 0 a)) (hv_cont : ContinuousOn v (Icc 0 a))
    (hu_bd : ∀ x ∈ Icc 0 a, ‖u x‖ ≤ 4 * a⁻¹ * rhoOsc a q N.natAbs)
    (hv_bd : ∀ x ∈ Icc 0 a, ‖v x‖ ≤ 4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|)) (r : ℤ) :
    ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a, u x * v x * (q x : ℂ) * fourier r (x : AddCircle a)‖ ≤
      16 * a⁻¹ * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 * rhoOsc a q N.natAbs := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hint : IntervalIntegrable (fun x ↦ u x * v x * (q x : ℂ) * fourier r (x : AddCircle a))
      volume 0 a :=
    ((intervalIntegrable_q_mul_fourier hq r).continuousOn_mul
      (by rw [uIcc_of_le ha.le]; exact hu_cont.mul hv_cont)).congr fun _ _ ↦ by
        simp only [Pi.mul_apply]; ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc a⁻¹ * ‖∫ x in (0 : ℝ)..a, u x * v x * (q x : ℂ) * fourier r (x : AddCircle a)‖
      ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, ‖u x * v x * (q x : ℂ) * fourier r (x : AddCircle a)‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ha.le)
          (inv_nonneg.mpr ha.le)
    _ ≤ a⁻¹ * ∫ x in (0 : ℝ)..a, (4 * a⁻¹ * rhoOsc a q N.natAbs) * (4 * Mq) * |q x| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ha.le hint.norm
          (hq.abs.const_mul _) fun x hx ↦ by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
              Circle.norm_coe, mul_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hu_bd x hx) (hv_bd x hx) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr ha.le))
                (rhoOsc_nonneg _ _ _))) (abs_nonneg _)) (inv_nonneg.mpr ha.le)
    _ = 16 * a⁻¹ * Mq ^ 2 * rhoOsc a q N.natAbs := by
        rw [intervalIntegral.integral_const_mul]; dsimp [Mq]; ring

private lemma norm_integral_uQ_sq_mul_q_fourier_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (r : ℤ) :
    ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
      ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) *
        (q x : ℂ) * fourier r (x : AddCircle a)‖ ≤
      12 * a⁻¹ * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 * rhoOsc a q r.natAbs := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  have hf_ac : AbsolutelyContinuousOnInterval (fun x ↦ auxQ a q x - auxQZero a q) 0 a :=
    (absolutelyContinuousOnInterval_auxQ hq).sub
      (LipschitzWith.const (auxQZero a q)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hw_ac : AbsolutelyContinuousOnInterval
      (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ))
      0 a := by
    have h1 := Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hf_ac.mul hf_ac)
    exact h1.congr fun x _ ↦ by simp only [Function.comp_apply, Pi.mul_apply, Complex.ofReal_mul]
  have hw_der : ∀ᵐ x, x ∈ uIoc 0 a → HasDerivAt
      (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ))
      (2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ))) x := by
    filter_upwards [ae_hasDerivAt_auxQ_sub hq] with x hx hmem
    exact ((hx hmem).mul (hx hmem)).congr_deriv (by ring)
  have hw'_int : IntervalIntegrable
      (fun x ↦ 2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ)))
      volume 0 a := by
    have h1 := ((intervalIntegrable_ofReal_q hq).const_mul (a : ℂ)⁻¹).continuousOn_mul
      (by rw [uIcc_of_le ha.le]; exact continuousOn_auxQ_sub ha hq)
    exact (h1.const_mul 2).congr fun _ _ ↦ by ring
  have hw_bd : ∀ x ∈ Icc 0 a,
      ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖ ≤
        4 * Mq ^ 2 := fun x hx ↦ by
    have hbd : ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖ ≤ 2 * Mq := by
      rw [Complex.norm_real]
      exact (norm_auxQ_sub_auxQZero_le ha hq hx).trans_eq (by dsimp [Mq]; ring)
    calc ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖
        = ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖ *
            ‖((auxQ a q x - auxQZero a q : ℝ) : ℂ)‖ := norm_mul _ _
      _ ≤ (2 * Mq) * (2 * Mq) := mul_le_mul hbd hbd (norm_nonneg _) (by positivity)
      _ = 4 * Mq ^ 2 := by ring
  have hw'_norm : ∫ x in (0 : ℝ)..a,
      ‖2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ))‖ ≤ 8 * Mq ^ 2 := by
    have hmono : (∫ x in (0 : ℝ)..a,
        ‖2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ))‖) ≤
        ∫ x in (0 : ℝ)..a, 4 * Mq * a⁻¹ * |q x| := by
      refine intervalIntegral.integral_mono_on ha.le hw'_int.norm (hq.abs.const_mul _)
        fun x hx ↦ ?_
      have hbd : |auxQ a q x - auxQZero a q| ≤ 2 * Mq :=
        (norm_auxQ_sub_auxQZero_le ha hq hx).trans_eq (by dsimp [Mq]; ring)
      simp only [norm_mul, Complex.norm_ofNat, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
      calc 2 * |auxQ a q x - auxQZero a q| * (a⁻¹ * |q x|)
          ≤ 2 * (2 * Mq) * (a⁻¹ * |q x|) := by gcongr
        _ = 4 * Mq * a⁻¹ * |q x| := by ring
    calc ∫ x in (0 : ℝ)..a,
          ‖2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ))‖
        ≤ ∫ x in (0 : ℝ)..a, 4 * Mq * a⁻¹ * |q x| := hmono
      _ = 4 * Mq ^ 2 := by rw [intervalIntegral.integral_const_mul]; dsimp [Mq]; ring
      _ ≤ 8 * Mq ^ 2 := by linarith [sq_nonneg Mq]
  have hibp := norm_integral_mul_q_fourier_le_of_eq_endpoints ha hq hw_ac hw_der hw'_int hw_bd r
  calc ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
        ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) *
          (q x : ℂ) * fourier r (x : AddCircle a)‖
      ≤ a⁻¹ * (4 * Mq ^ 2 + ∫ x in (0 : ℝ)..a,
          ‖2 * ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * ((a : ℂ)⁻¹ * (q x : ℂ))‖) *
          rhoOsc a q r.natAbs := hibp
    _ ≤ a⁻¹ * (4 * Mq ^ 2 + 8 * Mq ^ 2) * rhoOsc a q r.natAbs :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw'_norm) (inv_nonneg.mpr ha.le))
          (rhoOsc_nonneg _ _ _)
    _ = 12 * a⁻¹ * Mq ^ 2 * rhoOsc a q r.natAbs := by ring

private lemma norm_fourierCoeffOn_auxG_sub_at_mode_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (M k N : ℤ) (hk : k ≠ 0) (hkm : k + M = 0 ∨ (k + M).natAbs = N.natAbs) :
    ‖fourierCoeffOn ha (fun x ↦ auxG a q M x - auxGZero a q M) k‖ ≤
      (2 * Real.pi * a)⁻¹ * rhoOsc a q N.natAbs := by
  rw [fourierCoeffOn_auxG_sub_of_ne ha hq M hk]
  rcases hkm with h0 | hnat
  · rw [h0, fourierCoeffQ_zero_of_integral_zero q hq0, zero_div, norm_zero]
    exact mul_nonneg (by positivity) (rhoOsc_nonneg _ _ _)
  · rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_intCast_eq_natAbs]
    have hfc := norm_fourierCoeffQ_int_le_rhoOsc ha hq (k + M)
    rw [hnat] at hfc
    calc ‖fourierCoeffQ a q (k + M)‖ / (2 * Real.pi * (k.natAbs : ℝ))
        ≤ (a⁻¹ * rhoOsc a q N.natAbs) / (2 * Real.pi * 1) :=
          div_le_div₀ (mul_nonneg (inv_nonneg.mpr ha.le) (rhoOsc_nonneg _ _ _)) hfc
            (by positivity) (mul_le_mul_of_nonneg_left
              (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hk)) (by positivity))
      _ = (2 * Real.pi * a)⁻¹ * rhoOsc a q N.natAbs := by ring

private lemma sum_BK_mul_bij {K : ℕ} {N : ℤ} {A₁ A₂ : Finset ℤ} {φ₁ φ₂ : ℤ → ℤ}
    (h1 : ∀ g : ℤ → ℂ,
      ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g (φ₁ j) = ∑ k ∈ A₁, g k)
    (h2 : ∀ g : ℤ → ℂ,
      ∑ l ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, g (φ₂ l) = ∑ k ∈ A₂, g k)
    (F G : ℤ → ℤ → ℂ) (c : ℂ)
    (hpt : ∀ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
      ∀ l ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, F j l = c * G (φ₁ j) (φ₂ l)) :
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
      ∑ l ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N, F j l =
    c * ∑ k₁ ∈ A₁, ∑ k₂ ∈ A₂, G k₁ k₂ := by
  rw [Finset.mul_sum]
  calc ∑ j ∈ _, ∑ l ∈ _, F j l
      = ∑ j ∈ _, ∑ l ∈ _, c * G (φ₁ j) (φ₂ l) :=
        Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ hpt j hj l hl
    _ = ∑ j ∈ _, c * ∑ k₂ ∈ A₂, G (φ₁ j) k₂ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, h2 (G (φ₁ j))]
    _ = ∑ k₁ ∈ A₁, c * ∑ k₂ ∈ A₂, G k₁ k₂ := h1 (fun k₁ ↦ c * ∑ k₂ ∈ A₂, G k₁ k₂)

private lemma sum_symmBox_eq_erased {a : ℝ} {q : ℝ → ℝ} (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {N : ℤ} (hN : N ≠ 0) {K : ℕ} (hK : N.natAbs + 1 ≤ K) (t : ℤ) :
    (∑ r ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K,
      (fun p : ℤ × ℤ ↦
        if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (t - (p.1 + p.2)) /
            ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
        else 0) (boxIndexEquiv.symm r)) =
    ∑ j ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
      ∑ l ∈ ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N,
        fourierCoeffQ a q j * fourierCoeffQ a q (l - j) * fourierCoeffQ a q (t - l) /
          ((j : ℂ) * (N - j) * (l : ℂ) * (N - l)) := by
  set F : ℤ × ℤ → ℂ := fun p ↦
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (t - (p.1 + p.2)) /
        ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
    else 0
  set B_K : Finset ℤ := ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hN_mem : N ∈ (Finset.Icc (-(K : ℤ)) K).erase 0 :=
    Finset.mem_erase.mpr ⟨hN, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [Finset.sum_product]
  have hdrop : (∑ j ∈ Finset.Icc (-(K : ℤ)) K,
      ∑ l ∈ Finset.Icc (-(K : ℤ)) K, F (boxIndexEquiv.symm (j, l))) =
      ∑ j ∈ B_K, ∑ l ∈ Finset.Icc (-(K : ℤ)) K, F (boxIndexEquiv.symm (j, l)) := by
    have hz : ∑ l ∈ Finset.Icc (-(K : ℤ)) K, F (boxIndexEquiv.symm (0, l)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by dsimp only [F]; simp [boxIndexEquiv]
    have hn : ∑ l ∈ Finset.Icc (-(K : ℤ)) K, F (boxIndexEquiv.symm (N, l)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by dsimp only [F]; simp [boxIndexEquiv]
    rw [← Finset.sum_erase_add _ _ h0_mem, hz, add_zero,
      ← Finset.sum_erase_add _ _ hN_mem, hn, add_zero]
  rw [hdrop]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ne : j ≠ 0 ∧ j ≠ N :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1⟩
  rw [← Finset.sum_erase_add _ _ h0_mem, show F (boxIndexEquiv.symm (j, 0)) = 0 by
    dsimp only [F]; simp [boxIndexEquiv], add_zero, ← Finset.sum_erase_add _ _ hN_mem,
    show F (boxIndexEquiv.symm (j, N)) = 0 by dsimp only [F]; simp [boxIndexEquiv], add_zero]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_ne : l ≠ 0 ∧ l ≠ N :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, (Finset.mem_erase.mp hl).1⟩
  by_cases hjl : l - j = 0
  · dsimp only [F]
    simp [boxIndexEquiv, sub_eq_zero.mp hjl, fourierCoeffQ_zero_of_integral_zero q hq0]
  · dsimp only [F, boxIndexEquiv, Equiv.coe_fn_symm_mk]
    rw [show j + (l - j) = l by ring]
    split_ifs with hc
    · congr 1; push_cast; ring
    · exact absurd ⟨hj_ne.1, hjl, hl_ne.1, hj_ne.2, hl_ne.2⟩ hc

private lemma sum_double_partial_fraction (S : Finset ℤ) {N : ℤ} (hN : N ≠ 0)
    (h0 : (0 : ℤ) ∉ S) (hNS : N ∉ S) (num : ℤ → ℤ → ℂ) :
    (∑ j ∈ S, ∑ l ∈ S, num j l / ((j : ℂ) * (N - j) * (l : ℂ) * (N - l))) =
      (N : ℂ)⁻¹ ^ 2 *
        ((∑ j ∈ S, ∑ l ∈ S, num j l / ((j : ℂ) * (l : ℂ))) +
          (∑ j ∈ S, ∑ l ∈ S, num j l / (((N : ℂ) - j) * (l : ℂ))) +
          (∑ j ∈ S, ∑ l ∈ S, num j l / ((j : ℂ) * ((N : ℂ) - l))) +
          (∑ j ∈ S, ∑ l ∈ S, num j l / (((N : ℂ) - j) * ((N : ℂ) - l)))) := by
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hj0 : (j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ h0 (h ▸ hj)
  have hjN : (N : ℂ) - j ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne fun h ↦ hNS (h ▸ hj))
  have hl0 : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ h0 (h ▸ hl)
  have hlN : (N : ℂ) - l ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne fun h ↦ hNS (h ▸ hl))
  have hN_c : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN
  field_simp [hN_c, hj0, hjN, hl0, hlN]; ring

private lemma sum_symmBox_eq_erased_combo {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {N : ℤ} (hN : N ≠ 0) {K : ℕ} (hK : N.natAbs + 1 ≤ K) (t : ℤ) :
    (∑ r ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K,
      (fun p : ℤ × ℤ ↦
        if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (t - (p.1 + p.2)) /
            ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
        else 0) (boxIndexEquiv.symm r)) =
    (N : ℂ)⁻¹ ^ 2 * (((4 * Real.pi ^ 2 : ℝ) : ℂ) *
      (∑ k₁ ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase N,
        ∑ k₂ ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase (-N),
          fourierCoeffOn ha (fun x ↦ auxG a q 0 x - auxGZero a q 0) k₁ *
            fourierCoeffOn ha (fun x ↦ auxG a q t x - auxGZero a q t) k₂ *
            fourierCoeffQ a q (-k₁ - k₂ - 0)) -
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
      (∑ k₁ ∈ ((Finset.Icc (-N - (K : ℤ)) (-N + (K : ℤ))).erase 0).erase (-N),
        ∑ k₂ ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase (-N),
          fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) k₁ *
            fourierCoeffOn ha (fun x ↦ auxG a q t x - auxGZero a q t) k₂ *
            fourierCoeffQ a q (-k₁ - k₂ - N)) -
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
      (∑ k₁ ∈ ((Finset.Icc (0 - (K : ℤ)) (0 + (K : ℤ))).erase 0).erase N,
        ∑ k₂ ∈ ((Finset.Icc (N - (K : ℤ)) (N + (K : ℤ))).erase 0).erase N,
          fourierCoeffOn ha (fun x ↦ auxG a q 0 x - auxGZero a q 0) k₁ *
            fourierCoeffOn ha (fun x ↦ auxG a q (t - N) x - auxGZero a q (t - N)) k₂ *
            fourierCoeffQ a q (-k₁ - k₂ - (-N))) +
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
      (∑ k₁ ∈ ((Finset.Icc (-N - (K : ℤ)) (-N + (K : ℤ))).erase 0).erase (-N),
        ∑ k₂ ∈ ((Finset.Icc (N - (K : ℤ)) (N + (K : ℤ))).erase 0).erase N,
          fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) k₁ *
            fourierCoeffOn ha (fun x ↦ auxG a q (t - N) x - auxGZero a q (t - N)) k₂ *
            fourierCoeffQ a q (-k₁ - k₂ - 0))) := by
  set B_K : Finset ℤ := ((Finset.Icc (-(K : ℤ)) K).erase 0).erase N
  set c4pi2 : ℂ := ((4 * Real.pi ^ 2 : ℝ) : ℂ)
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sum_symmBox_eq_erased hq0 hN hK t,
    sum_double_partial_fraction B_K hN
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
      (fun h ↦ (Finset.mem_erase.mp h).1 rfl)]
  have hS1 := sum_BK_mul_bij (sum_B_id K N) (sum_B_neg K N)
    (fun j l ↦ fourierCoeffQ a q j * fourierCoeffQ a q (l - j) * fourierCoeffQ a q (t - l) /
      ((j : ℂ) * (l : ℂ)))
    (fun k₁ k₂ ↦ fourierCoeffOn ha (fun x ↦ auxG a q 0 x - auxGZero a q 0) k₁ *
      fourierCoeffOn ha (fun x ↦ auxG a q t x - auxGZero a q t) k₂ *
      fourierCoeffQ a q (-k₁ - k₂ - 0))
    c4pi2 fun j hj l hl ↦ by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [fourierCoeffOn_auxG_sub_of_ne ha hq 0 hj0, add_zero,
        fourierCoeffOn_auxG_sub_of_ne ha hq t (neg_ne_zero.mpr hl0),
        show (-l + t : ℤ) = t - l by ring, show (-j - (-l) - 0 : ℤ) = l - j by ring]
      dsimp [c4pi2]; push_cast
      field_simp [hpi_c, Complex.I_ne_zero, Int.cast_ne_zero.mpr hj0, Int.cast_ne_zero.mpr hl0]
      simp only [Complex.I_sq]; ring
  have hS2 := sum_BK_mul_bij (sum_B_sub K N) (sum_B_neg K N)
    (fun j l ↦ fourierCoeffQ a q j * fourierCoeffQ a q (l - j) * fourierCoeffQ a q (t - l) /
      (((N : ℂ) - j) * (l : ℂ)))
    (fun k₁ k₂ ↦ fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) k₁ *
      fourierCoeffOn ha (fun x ↦ auxG a q t x - auxGZero a q t) k₂ *
      fourierCoeffQ a q (-k₁ - k₂ - N))
    (-c4pi2) fun j hj l hl ↦ by
      have hjn : j - N ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hj).1
      have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [fourierCoeffOn_auxG_sub_of_ne ha hq N hjn, show (j - N + N : ℤ) = j by ring,
        fourierCoeffOn_auxG_sub_of_ne ha hq t (neg_ne_zero.mpr hl0),
        show (-l + t : ℤ) = t - l by ring, show -(j - N) - (-l) - N = l - j by ring]
      have hjn_c : ((j - N : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hjn
      have hjN_c : (N : ℂ) - j ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne (Finset.mem_erase.mp hj).1.symm)
      dsimp [c4pi2]; push_cast at hjn_c ⊢
      field_simp [hpi_c, Complex.I_ne_zero, hjn_c, hjN_c, Int.cast_ne_zero.mpr hl0]
      simp only [Complex.I_sq]; ring
  have hS3 := sum_BK_mul_bij (sum_B_id K N) (sum_B_rsub K N)
    (fun j l ↦ fourierCoeffQ a q j * fourierCoeffQ a q (l - j) * fourierCoeffQ a q (t - l) /
      ((j : ℂ) * ((N : ℂ) - l)))
    (fun k₁ k₂ ↦ fourierCoeffOn ha (fun x ↦ auxG a q 0 x - auxGZero a q 0) k₁ *
      fourierCoeffOn ha (fun x ↦ auxG a q (t - N) x - auxGZero a q (t - N)) k₂ *
      fourierCoeffQ a q (-k₁ - k₂ - (-N)))
    (-c4pi2) fun j hj l hl ↦ by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hnl : N - l ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hl).1.symm
      rw [fourierCoeffOn_auxG_sub_of_ne ha hq 0 hj0, add_zero,
        fourierCoeffOn_auxG_sub_of_ne ha hq (t - N) hnl,
        show N - l + (t - N) = t - l by ring, show -j - (N - l) - (-N) = l - j by ring]
      have hnl_c : ((N - l : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnl
      dsimp [c4pi2]; push_cast at hnl_c ⊢
      field_simp [hpi_c, Complex.I_ne_zero, Int.cast_ne_zero.mpr hj0, hnl_c]
      simp only [Complex.I_sq]; ring
  have hS4 := sum_BK_mul_bij (sum_B_sub K N) (sum_B_rsub K N)
    (fun j l ↦ fourierCoeffQ a q j * fourierCoeffQ a q (l - j) * fourierCoeffQ a q (t - l) /
      (((N : ℂ) - j) * ((N : ℂ) - l)))
    (fun k₁ k₂ ↦ fourierCoeffOn ha (fun x ↦ auxG a q N x - auxGZero a q N) k₁ *
      fourierCoeffOn ha (fun x ↦ auxG a q (t - N) x - auxGZero a q (t - N)) k₂ *
      fourierCoeffQ a q (-k₁ - k₂ - 0))
    c4pi2 fun j hj l hl ↦ by
      have hjn : j - N ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hj).1
      have hnl : N - l ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hl).1.symm
      rw [fourierCoeffOn_auxG_sub_of_ne ha hq N hjn, show (j - N + N : ℤ) = j by ring,
        fourierCoeffOn_auxG_sub_of_ne ha hq (t - N) hnl,
        show N - l + (t - N) = t - l by ring, show -(j - N) - (N - l) - 0 = l - j by ring]
      have hjn_c : ((j - N : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hjn
      have hjN_c : (N : ℂ) - j ≠ 0 :=
        sub_ne_zero.mpr (Int.cast_injective.ne (Finset.mem_erase.mp hj).1.symm)
      have hnl_c : ((N - l : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnl
      dsimp [c4pi2]; push_cast at hjn_c hnl_c ⊢
      field_simp [hpi_c, Complex.I_ne_zero, hjn_c, hjN_c, hnl_c]
      simp only [Complex.I_sq]; ring
  rw [hS1, hS2, hS3, hS4]; ring

private lemma norm_double_zero_sum_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {N : ℤ} (hN : N ≠ 0) {t : ℤ} (ht : t = 0 ∨ t = N)
    (hI1_bd : ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
      (auxG a q 0 x - auxGZero a q 0) * (auxG a q t x - auxGZero a q t) *
        (q x : ℂ) * fourier 0 (x : AddCircle a)‖ ≤
      16 * a⁻¹ * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 * rhoOsc a q N.natAbs)
    (hI3_bd : ‖(a : ℂ)⁻¹ * ∫ x in (0 : ℝ)..a,
      (auxG a q 0 x - auxGZero a q 0) * (auxG a q (t - N) x - auxGZero a q (t - N)) *
        (q x : ℂ) * fourier (-N) (x : AddCircle a)‖ ≤
      16 * a⁻¹ * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 * rhoOsc a q N.natAbs) :
    ‖∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (t - (p.1 + p.2)) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0‖ ≤
    (16 * Real.pi ^ 2 * (16 * a⁻¹ * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 +
      (2 * Real.pi * a)⁻¹ * (4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 +
        (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2 / (2 * Real.pi)) +
      (2 * Real.pi * a)⁻¹ * (4 * (a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|) ^ 2)) + 1) *
      rhoOsc a q N.natAbs / ((N.natAbs : ℝ) ^ 2) := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  have hC : 0 ≤ Mq / (2 * Real.pi) := div_nonneg hMq_nn (by positivity)
  have heq : ∀ M : ℤ, auxG a q M 0 - auxGZero a q M = auxG a q M a - auxGZero a q M := fun M ↦ by
    simp [auxG_zero, auxG_eval_a ha.ne']
  have hL1 := tendsto_erasedBoxSum ha hq (continuousOn_auxG_sub ha hq 0)
    (boundedVariationOn_auxG_sub ha hq 0) (heq 0) (fourierCoeffOn_auxG_sub_zero ha hq 0) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq 0 hj) (continuousOn_auxG_sub ha hq t)
    (boundedVariationOn_auxG_sub ha hq t) (heq t) (fourierCoeffOn_auxG_sub_zero ha hq t) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq t hj) 0 0 0 N (-N) hN (neg_ne_zero.mpr hN)
  have hL2 := tendsto_erasedBoxSum ha hq (continuousOn_auxG_sub ha hq N)
    (boundedVariationOn_auxG_sub ha hq N) (heq N) (fourierCoeffOn_auxG_sub_zero ha hq N) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq N hj) (continuousOn_auxG_sub ha hq t)
    (boundedVariationOn_auxG_sub ha hq t) (heq t) (fourierCoeffOn_auxG_sub_zero ha hq t) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq t hj) (-N) 0 N (-N) (-N)
    (neg_ne_zero.mpr hN) (neg_ne_zero.mpr hN)
  have hL3 := tendsto_erasedBoxSum ha hq (continuousOn_auxG_sub ha hq 0)
    (boundedVariationOn_auxG_sub ha hq 0) (heq 0) (fourierCoeffOn_auxG_sub_zero ha hq 0) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq 0 hj) (continuousOn_auxG_sub ha hq (t - N))
    (boundedVariationOn_auxG_sub ha hq (t - N)) (heq (t - N))
    (fourierCoeffOn_auxG_sub_zero ha hq (t - N)) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq (t - N) hj) 0 N (-N) N N hN hN
  have hL4 := tendsto_erasedBoxSum ha hq (continuousOn_auxG_sub ha hq N)
    (boundedVariationOn_auxG_sub ha hq N) (heq N) (fourierCoeffOn_auxG_sub_zero ha hq N) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq N hj) (continuousOn_auxG_sub ha hq (t - N))
    (boundedVariationOn_auxG_sub ha hq (t - N)) (heq (t - N))
    (fourierCoeffOn_auxG_sub_zero ha hq (t - N)) hC
    (fun _ hj ↦ norm_fourierCoeffOn_auxG_sub_le ha hq (t - N) hj) (-N) N 0 (-N) N
    (neg_ne_zero.mpr hN) hN
  set c4pi2 : ℂ := ((4 * Real.pi ^ 2 : ℝ) : ℂ)
  set F : ℤ × ℤ → ℂ := fun p ↦
    if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
      fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (t - (p.1 + p.2)) /
        ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
    else 0
  have hF_sum : Summable (fun r : ℤ × ℤ ↦ F (boxIndexEquiv.symm r)) :=
    boxIndexEquiv.symm.summable_iff.mpr
      (summable_double_zero_denom ha N (fun p ↦ fourierCoeffQ a q (t - (p.1 + p.2)))
        (fun p ↦ norm_fourierCoeffQ_le ha q _))
  have hbox_lim : Tendsto (fun K : ℕ ↦
      ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K, F (boxIndexEquiv.symm p))
      atTop (𝓝 (∑' p : ℤ × ℤ, F (boxIndexEquiv.symm p))) := tendsto_symmBox_tsum hF_sum
  have hlim_L := ((((hL1.const_mul c4pi2).sub (hL2.const_mul c4pi2)).sub
    (hL3.const_mul c4pi2)).add (hL4.const_mul c4pi2)).const_mul ((N : ℂ)⁻¹ ^ 2)
  have hlim_L' := hlim_L.congr' (eventually_atTop.mpr ⟨N.natAbs + 1, fun K hK ↦
    (sum_symmBox_eq_erased_combo ha hq hq0 hN hK t).symm⟩)
  rw [← Equiv.tsum_eq boxIndexEquiv.symm F, tendsto_nhds_unique hbox_lim hlim_L',
    norm_mul, norm_pow, norm_inv, norm_intCast_eq_natAbs, inv_pow, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h0_N := norm_fourierCoeffOn_auxG_sub_at_mode_le ha hq hq0 0 N N hN (by simp)
  have hN_nN := norm_fourierCoeffOn_auxG_sub_at_mode_le ha hq hq0 N (-N) N
    (neg_ne_zero.mpr hN) (by simp)
  have ht_nN := norm_fourierCoeffOn_auxG_sub_at_mode_le ha hq hq0 t (-N) N
    (neg_ne_zero.mpr hN) (by rcases ht with rfl | rfl <;> simp)
  have htN_N := norm_fourierCoeffOn_auxG_sub_at_mode_le ha hq hq0 (t - N) N N
    hN (by rcases ht with rfl | rfl <;> simp)
  have hL1_le := norm_erasedBoxLimit_le ha hq (C₀ := 16 * a⁻¹ * Mq ^ 2)
    (Cu₁ := (2 * Real.pi * a)⁻¹) (Cv₂ := (2 * Real.pi * a)⁻¹) (by positivity) (by positivity)
    (neg_ne_zero.mpr hN) (continuousOn_auxG_sub ha hq 0) (continuousOn_auxG_sub ha hq t)
    (norm_auxG_sub_le_four_Mq ha hq 0) (norm_auxG_sub_le_four_Mq ha hq t) hI1_bd
    h0_N ht_nN (norm_fourierCoeffOn_auxG_sub_le ha hq t (neg_ne_zero.mpr hN))
  have hL2_le := norm_erasedBoxLimit_le ha hq (C₀ := 16 * a⁻¹ * Mq ^ 2)
    (Cu₁ := (2 * Real.pi * a)⁻¹) (Cv₂ := (2 * Real.pi * a)⁻¹) (by positivity) (by positivity)
    (neg_ne_zero.mpr hN) (continuousOn_auxG_sub ha hq N) (continuousOn_auxG_sub ha hq t)
    (norm_auxG_sub_le_four_Mq ha hq N) (norm_auxG_sub_le_four_Mq ha hq t)
    (norm_integral_mul_auxG_le ha hq N (continuousOn_auxG_sub ha hq N)
      (continuousOn_auxG_sub ha hq t) (fun x hx ↦ norm_auxG_sub_auxGZero_le ha hq N hx)
      (norm_auxG_sub_le_four_Mq ha hq t) N)
    hN_nN ht_nN (norm_fourierCoeffOn_auxG_sub_le ha hq t (neg_ne_zero.mpr hN))
  have hL3_le := norm_erasedBoxLimit_le ha hq (C₀ := 16 * a⁻¹ * Mq ^ 2)
    (Cu₁ := (2 * Real.pi * a)⁻¹) (Cv₂ := (2 * Real.pi * a)⁻¹) (by positivity) (by positivity)
    hN (continuousOn_auxG_sub ha hq 0) (continuousOn_auxG_sub ha hq (t - N))
    (norm_auxG_sub_le_four_Mq ha hq 0) (norm_auxG_sub_le_four_Mq ha hq (t - N)) hI3_bd
    h0_N htN_N (norm_fourierCoeffOn_auxG_sub_le ha hq (t - N) hN)
  have hL4_le := norm_erasedBoxLimit_le ha hq (C₀ := 16 * a⁻¹ * Mq ^ 2)
    (Cu₁ := (2 * Real.pi * a)⁻¹) (Cv₂ := (2 * Real.pi * a)⁻¹) (by positivity) (by positivity)
    hN (continuousOn_auxG_sub ha hq N) (continuousOn_auxG_sub ha hq (t - N))
    (norm_auxG_sub_le_four_Mq ha hq N) (norm_auxG_sub_le_four_Mq ha hq (t - N))
    (norm_integral_mul_auxG_le ha hq N (continuousOn_auxG_sub ha hq N)
      (continuousOn_auxG_sub ha hq (t - N)) (fun x hx ↦ norm_auxG_sub_auxGZero_le ha hq N hx)
      (norm_auxG_sub_le_four_Mq ha hq (t - N)) 0)
    hN_nN htN_N (norm_fourierCoeffOn_auxG_sub_le ha hq (t - N) hN)
  have hc4 : ‖c4pi2‖ = 4 * Real.pi ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set CL : ℝ := 16 * a⁻¹ * Mq ^ 2 + (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2 + Mq ^ 2 / (2 * Real.pi)) +
    (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2)
  refine (norm_sub_sub_add_le _ _ _ _).trans ?_
  simp only [norm_mul, hc4]
  have hc4nn : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
  have h16 : 4 * (4 * Real.pi ^ 2 * (CL * rhoOsc a q N.natAbs)) =
      16 * Real.pi ^ 2 * CL * rhoOsc a q N.natAbs := by ring
  exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL1_le hc4nn)
      (mul_le_mul_of_nonneg_left hL2_le hc4nn)) (mul_le_mul_of_nonneg_left hL3_le hc4nn))
      (mul_le_mul_of_nonneg_left hL4_le hc4nn)).trans
    (by linarith [h16, rhoOsc_nonneg a q N.natAbs])

/-- Zero-potential double-sum bound `‖sumRemSZero a q N‖ ≤ C * ρ(|N|) / |N|^2`
(Eqs. (3.21)–(3.25)). -/
theorem norm_sumRemSZero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ N : ℤ, N ≠ 0 →
      ‖sumRemSZero a q N‖ ≤ C * rhoOsc a q N.natAbs / ((N.natAbs : ℝ) ^ 2) := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  refine ⟨16 * Real.pi ^ 2 * (16 * a⁻¹ * Mq ^ 2 +
      (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2 + Mq ^ 2 / (2 * Real.pi)) +
      (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2)) + 1, by positivity, fun N hN ↦ ?_⟩
  have hS_rew : sumRemSZero a q N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (0 - (p.1 + p.2)) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 := by
    rw [sumRemSZero_def]; refine tsum_congr fun p ↦ ?_
    split_ifs <;> simp [show -p.1 - p.2 = 0 - (p.1 + p.2) by ring]
  rw [hS_rew]
  refine norm_double_zero_sum_le ha hq hq0 hN (Or.inl rfl) (by
    have heq : (∫ x in (0 : ℝ)..a, (auxG a q 0 x - auxGZero a q 0) *
          (auxG a q 0 x - auxGZero a q 0) * (q x : ℂ) * fourier 0 (x : AddCircle a)) =
        ((∫ x in (0 : ℝ)..a, (auxQ a q x - auxQZero a q) ^ 2 * q x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [auxG_zero_sub_eq_auxQ_sub hq0 x, fourier_zero, mul_one]; push_cast; ring
    rw [heq, integral_auxQ_sub_sq_mul_q_eq_zero ha hq hq0, Complex.ofReal_zero, mul_zero,
      norm_zero]
    exact mul_nonneg (by positivity) (rhoOsc_nonneg _ _ _)) (by
    have heq : (∫ x in (0 : ℝ)..a, (auxG a q 0 x - auxGZero a q 0) *
          (auxG a q (0 - N) x - auxGZero a q (0 - N)) * (q x : ℂ) *
            fourier (-N) (x : AddCircle a)) =
        ∫ x in (0 : ℝ)..a, (auxG a q (-N) x - auxGZero a q (-N)) *
          (auxG a q 0 x - auxGZero a q 0) * (q x : ℂ) * fourier (-N) (x : AddCircle a) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [zero_sub]; ring
    rw [heq]
    simpa only [Int.natAbs_neg] using norm_integral_mul_auxG_le ha hq (-N)
      (continuousOn_auxG_sub ha hq (-N)) (continuousOn_auxG_sub ha hq 0)
      (fun x hx ↦ norm_auxG_sub_auxGZero_le ha hq (-N) hx)
      (norm_auxG_sub_le_four_Mq ha hq 0) (-N))

/-- Zero-potential double-sum bound `‖sumRemIZero a q N‖ ≤ C * ρ(|N|) / |N|^2`
(Eqs. (3.21)–(3.25)). -/
theorem norm_sumRemIZero_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ N : ℤ, N ≠ 0 →
      ‖sumRemIZero a q N‖ ≤ C * rhoOsc a q N.natAbs / ((N.natAbs : ℝ) ^ 2) := by
  set Mq : ℝ := a⁻¹ * ∫ t in (0 : ℝ)..a, |q t|
  refine ⟨16 * Real.pi ^ 2 * (16 * a⁻¹ * Mq ^ 2 +
      (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2 + Mq ^ 2 / (2 * Real.pi)) +
      (2 * Real.pi * a)⁻¹ * (4 * Mq ^ 2)) + 1, by positivity, fun N hN ↦ ?_⟩
  have hI_rew : sumRemIZero a q N = ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (N - (p.1 + p.2)) /
          ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2))
      else 0 := by
    rw [sumRemIZero_def]; refine tsum_congr fun p ↦ ?_
    split_ifs <;> simp [show N - p.1 - p.2 = N - (p.1 + p.2) by ring]
  rw [hI_rew]
  refine norm_double_zero_sum_le ha hq hq0 hN (Or.inr rfl) (by
    have heq : (∫ x in (0 : ℝ)..a, (auxG a q 0 x - auxGZero a q 0) *
          (auxG a q N x - auxGZero a q N) * (q x : ℂ) * fourier 0 (x : AddCircle a)) =
        ∫ x in (0 : ℝ)..a, (auxG a q N x - auxGZero a q N) *
          (auxG a q 0 x - auxGZero a q 0) * (q x : ℂ) * fourier 0 (x : AddCircle a) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [heq]
    exact norm_integral_mul_auxG_le ha hq N (continuousOn_auxG_sub ha hq N)
      (continuousOn_auxG_sub ha hq 0) (fun x hx ↦ norm_auxG_sub_auxGZero_le ha hq N hx)
      (norm_auxG_sub_le_four_Mq ha hq 0) 0) (by
    have heq : (∫ x in (0 : ℝ)..a, (auxG a q 0 x - auxGZero a q 0) *
          (auxG a q (N - N) x - auxGZero a q (N - N)) * (q x : ℂ) *
            fourier (-N) (x : AddCircle a)) =
        ∫ x in (0 : ℝ)..a, ((auxQ a q x - auxQZero a q : ℝ) : ℂ) *
          ((auxQ a q x - auxQZero a q : ℝ) : ℂ) * (q x : ℂ) * fourier (-N) (x : AddCircle a) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [sub_self, auxG_zero_sub_eq_auxQ_sub hq0 x]
    rw [heq]
    have h12 := norm_integral_uQ_sq_mul_q_fourier_le ha hq (-N)
    rw [Int.natAbs_neg] at h12
    refine h12.trans ?_
    have hle : 12 * a⁻¹ * Mq ^ 2 ≤ 16 * a⁻¹ * Mq ^ 2 := by
      have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
        (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
      nlinarith [inv_pos.mpr ha, sq_nonneg Mq]
    exact mul_le_mul_of_nonneg_right hle (rhoOsc_nonneg _ _ _))

end DoubleSumZero

end Papers.arxiv_1407_4994
