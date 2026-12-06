module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v1),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.RemainderEstimates

/-!
# Asymptotic Simplicity, Improved Titchmarsh Formulas, and Instability Gaps (`arXiv:1407.4994v1`)

This module completes the proof of **Theorem 2** and **Section 4 Remarks 1–2** of
`arXiv:1407.4994v1` (`main.tex:152–169, 489–568`) under standard Lean axioms (`0` megatheorems):

1. **Reduced perturbation system and quadratic elimination** (`reduced_perturbation_system`,
   `algebraic_perturbation_step`, Eqs. (3.26)–(3.30)): reduces Eq. (2.5) and
   repaired Eq. (2.8) to `Λ u = c_N v + O(ρ(|N|) / |N|)` and
   `Λ v = c_{-N} u + O(ρ(|N|) / |N|)`, deducing `(3/8)|c_N| ≤ |Λ| ≤ (9/4)|c_N|`, `|u|, |v| ≥ 1/6`,
   and `Λ = ±|c_N| + O(ρ(|N|) / |N|)`.
2. **Geometric and algebraic simplicity** (`exists_eigenCoeff_zero_of_two_orthonormal`,
   `innerOn_mul_conj_decomp`, `norm_eigenCoeff_cross_add_le`, `not_same_sign_of_orthog`):
   eliminates multiplicity-two eigenvalues via orthonormal linear combinations (`u = 0`
   contradicting `|u| ≥ 1/6`) and eliminates same-sign splitting via `(y₁, conj y₂) = 0`, pinning
   `-|c_N|` to the lower eigenvalue and `+|c_N|` to the upper eigenvalue.
3. **Main periodic theorem (Theorem 2) and Eqs. (1.6)–(1.7) corollaries**
   (`periodic_eigenvalues_eventually_simple`, `periodic_eigenvalues_titchmarsh_asymptotics`,
   `asympSim_periodic_eigDiff`, `main_theorem_periodic`, `main_theorem_periodic_of_conditionC1`,
   `main_theorem_periodic_of_conditionC2`).
4. **Section 4 Remark 1 (antiperiodic eigenvalues)** (`main_theorem_antiperiodic` and corollaries)
   and **Section 4 Remark 2 (repaired instability-interval widths)**
   (`hillGapLengthOn_even_asymp_of_mainCondition`, `hillGapLengthOn_even_asymp_of_conditionC1`,
   `hillGapLengthOn_even_asymp_of_conditionC2`, and odd-gap counterparts).

## Formalization notes

- In Section 4 Remark 2 (`main.tex:563–566`), the instability-interval widths are printed as
  `ℓ_{2m+2} = c_{2m+2}(1 + o(1))`, `c_{2m+2}(1 + O(m⁻¹))`, and `c_{2m+2}(1 + O(ρ(m)))`, omitting
  both the factor `2` (since `(λ₀ + |c|) - (λ₀ - |c|) = 2|c|`) and the modulus `| · |`. Here we
  prove the sharp repaired formulas `2 ‖c_{2m+2}‖ (1 + ...)`; the literal formulas are refuted in
  `Papers/arxiv_1407_4994/ExplicitPotentials.lean` (see `README.md`).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Reduced Perturbation System and Single-Eigenvalue Algebra (Eqs. (3.26)–(3.30))
-/

section PerturbationAlgebra

/-- Unified reduced perturbation system Eq. (3.26) and Eq. (3.27) (`main.tex:494–499`):
under a first-stage `O(ρ(|N|))` eigenvalue bound, any normalized twisted Hill eigenpair satisfies
`Λ u = c_N v + O(ρ(|N|) / |N|)` and `Λ v = c_{-N} u + O(ρ(|N|) / |N|)`. -/
theorem reduced_perturbation_system {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ N₀ : ℕ, ∃ C₁ > 0, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ‖eigDiff a lam N * eigenCoeff a y N 0 - fourierCoeffQ a q N * eigenCoeff a y N N‖ ≤
          C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ∧
        ‖eigDiff a lam N * eigenCoeff a y N N - fourierCoeffQ a q (-N) * eigenCoeff a y N 0‖ ≤
          C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
  obtain ⟨CA, hCA, hA_bd⟩ := norm_seriesCoeffA_le ha hq hq0
  obtain ⟨CB, hCB, hB_bd⟩ := norm_seriesCoeffB_le ha hq hq0
  obtain ⟨NR, CR, hCR, hNR, hR_bd⟩ := norm_seriesRemR_le ha hq hq0 hC₀
  set C₁ : ℝ := (CA + CB) * (1 + C₀) + CR
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hsingle : ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      NR ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ‖eigDiff a lam N * eigenCoeff a y N 0 - fourierCoeffQ a q N * eigenCoeff a y N N‖ ≤
        C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
    intro N lam y y' hN hlam_ρ hlam_rad hy hnorm
    have hN3 : 3 ≤ N.natAbs := le_trans hNR hN
    have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
    have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
      have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
      have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
      positivity
    obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
    have hu_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N 0
    have hv_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N N
    have hpeq := perturbation_eq_unified ha hq hq0 hN0 hc_nn hlam_rad (by linarith) hy
    have hid : eigDiff a lam N * eigenCoeff a y N 0 - fourierCoeffQ a q N * eigenCoeff a y N N =
        seriesCoeffA a q lam N * eigenCoeff a y N 0 +
          seriesCoeffB a q lam N * eigenCoeff a y N N + seriesRemR a q y lam N := by
      linear_combination hpeq
    have htri1 := norm_add_le
      (seriesCoeffA a q lam N * eigenCoeff a y N 0 + seriesCoeffB a q lam N * eigenCoeff a y N N)
      (seriesRemR a q y lam N)
    have htri2 := norm_add_le
      (seriesCoeffA a q lam N * eigenCoeff a y N 0) (seriesCoeffB a q lam N * eigenCoeff a y N N)
    rw [norm_mul, norm_mul] at htri2
    have hAu : ‖seriesCoeffA a q lam N‖ * ‖eigenCoeff a y N 0‖ ≤ ‖seriesCoeffA a q lam N‖ :=
      (mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)).trans_eq (mul_one _)
    have hBv : ‖seriesCoeffB a q lam N‖ * ‖eigenCoeff a y N N‖ ≤ ‖seriesCoeffB a q lam N‖ :=
      (mul_le_mul_of_nonneg_left hv_le1 (norm_nonneg _)).trans_eq (mul_one _)
    have hA : ‖seriesCoeffA a q lam N‖ ≤ CA * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      have h := hA_bd hN0 hc_nn hlam_rad (by linarith)
      have h2 : CA * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ≤
          CA * (C₀ * rhoOsc a q N.natAbs) / (N.natAbs : ℝ) := by gcongr
      linarith [h, h2,
        show CA * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
            CA * (C₀ * rhoOsc a q N.natAbs) / (N.natAbs : ℝ) =
          CA * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) by ring]
    have hB : ‖seriesCoeffB a q lam N‖ ≤ CB * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      have h := hB_bd hN0 hc_nn hlam_rad (by linarith)
      have h2 : CB * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ≤
          CB * (C₀ * rhoOsc a q N.natAbs) / (N.natAbs : ℝ) := by gcongr
      linarith [h, h2,
        show CB * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
            CB * (C₀ * rhoOsc a q N.natAbs) / (N.natAbs : ℝ) =
          CB * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) by ring]
    have hR := hR_bd hN hlam_ρ hlam_rad hy hnorm
    rw [hid]
    linarith [htri1, htri2, hAu, hBv, hA, hB, hR,
      show CA * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          CB * (1 + C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          CR * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
        C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) by dsimp [C₁]; ring]
  refine ⟨NR, C₁, hC₁, hNR, fun {N lam y y'} hN hlam_ρ hlam_rad hy hnorm ↦ ⟨?_, ?_⟩⟩
  · exact hsingle hN hlam_ρ hlam_rad hy hnorm
  · have hy_neg : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (-N)) y y' := by
      have hpow : (-1 : ℂ) ^ (-N) = (-1 : ℂ) ^ N := by
        rw [zpow_neg, show ((-1 : ℂ) ^ N)⁻¹ = (-1 : ℂ) ^ N by
          have hsq : ((-1 : ℂ) ^ N) * ((-1 : ℂ) ^ N) = 1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
            norm_num
          exact inv_eq_of_mul_eq_one_right hsq]
      rwa [hpow]
    have hsq_neg : (((-N : ℤ) : ℝ) * Real.pi / a) ^ 2 = ((N : ℝ) * Real.pi / a) ^ 2 := by
      push_cast; ring
    have h2 := hsingle (N := -N) (by rw [Int.natAbs_neg]; exact hN)
      (by rw [hsq_neg, Int.natAbs_neg]; exact hlam_ρ)
      (by rw [hsq_neg, Int.natAbs_neg]; exact hlam_rad) hy_neg hnorm
    rwa [eigDiff_neg, eigenCoeff_neg_zero, eigenCoeff_neg_self, Int.natAbs_neg] at h2

private lemma algebraic_bounds_of_u_ge_half {Λ E : ℝ} {c u v : ℂ} (hc : c ≠ 0)
    (hE : E ≤ ‖c‖ / 8) (hv_hi : ‖v‖ ≤ 1) (hu_half : 1 / 2 ≤ ‖u‖)
    (h1 : ‖(Λ : ℂ) * u - c * v‖ ≤ E) (h2 : ‖(Λ : ℂ) * v - star c * u‖ ≤ E) :
    (3 / 8 : ℝ) * ‖c‖ ≤ |Λ| ∧ |Λ| ≤ (9 / 4 : ℝ) * ‖c‖ ∧ (1 / 6 : ℝ) ≤ ‖u‖ ∧ (1 / 6 : ℝ) ≤ ‖v‖ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hΛ_nn : 0 ≤ |Λ| := abs_nonneg Λ
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
  have hΛu : |Λ| * ‖u‖ ≤ E + ‖c‖ * ‖v‖ := by
    have ht := norm_add_le ((Λ : ℂ) * u - c * v) (c * v)
    rw [sub_add_cancel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
    linarith
  have hΛ_hi : |Λ| ≤ (9 / 4 : ℝ) * ‖c‖ := by
    have hle1 : (1 / 2 : ℝ) * |Λ| ≤ |Λ| * ‖u‖ := by nlinarith
    have hle2 : ‖c‖ * ‖v‖ ≤ ‖c‖ := (mul_le_mul_of_nonneg_left hv_hi hc_pos.le).trans_eq (mul_one _)
    linarith
  have hcu : ‖c‖ * ‖u‖ ≤ E + |Λ| * ‖v‖ := by
    have ht := norm_add_le (star c * u - (Λ : ℂ) * v) ((Λ : ℂ) * v)
    rw [sub_add_cancel, norm_sub_rev, norm_mul, norm_star, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at ht
    linarith
  have hprod : (3 / 8 : ℝ) * ‖c‖ ≤ |Λ| * ‖v‖ := by
    have hle1 : (1 / 2 : ℝ) * ‖c‖ ≤ ‖c‖ * ‖u‖ := by nlinarith
    linarith
  have hΛ_lo : (3 / 8 : ℝ) * ‖c‖ ≤ |Λ| :=
    hprod.trans ((mul_le_mul_of_nonneg_left hv_hi hΛ_nn).trans_eq (mul_one _))
  have hv_lo : (1 / 6 : ℝ) ≤ ‖v‖ := by
    have hmul : |Λ| * ‖v‖ ≤ (9 / 4 : ℝ) * ‖c‖ * ‖v‖ := mul_le_mul_of_nonneg_right hΛ_hi hv_nn
    nlinarith
  exact ⟨hΛ_lo, hΛ_hi, by linarith, hv_lo⟩

/-- Pure-algebraic single-eigenvalue perturbation step (Eq. (3.28), Eq. (3.29),
Eq. (3.30), `main.tex:500–516`): from `‖Λ u - c v‖ ≤ E` and `‖Λ v - conj(c) u‖ ≤ E` with
`E ≤ ‖c‖ / 8` and `‖u‖² + ‖v‖² ≥ 1/2`, `‖u‖, ‖v‖ ≤ 1`, one obtains `(3/8)‖c‖ ≤ |Λ| ≤ (9/4)‖c‖`,
`‖u‖, ‖v‖ ≥ 1/6`, and `|Λ - ‖c‖| ≤ 20 E` (if `Λ ≥ 0`) or `|Λ + ‖c‖| ≤ 20 E` (if `Λ < 0`). -/
theorem algebraic_perturbation_step {Λ E : ℝ} {c u v : ℂ} (hc : c ≠ 0) (hE_nn : 0 ≤ E)
    (hE : E ≤ ‖c‖ / 8) (huv_lo : (1 / 2 : ℝ) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2)
    (hu_hi : ‖u‖ ≤ 1) (hv_hi : ‖v‖ ≤ 1)
    (h1 : ‖(Λ : ℂ) * u - c * v‖ ≤ E) (h2 : ‖(Λ : ℂ) * v - star c * u‖ ≤ E) :
    (3 / 8 : ℝ) * ‖c‖ ≤ |Λ| ∧ |Λ| ≤ (9 / 4 : ℝ) * ‖c‖ ∧
      (1 / 6 : ℝ) ≤ ‖u‖ ∧ (1 / 6 : ℝ) ≤ ‖v‖ ∧
      (|Λ - ‖c‖| ≤ 20 * E ∨ |Λ + ‖c‖| ≤ 20 * E) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hor : (1 / 2 : ℝ) ≤ ‖u‖ ∨ (1 / 2 : ℝ) ≤ ‖v‖ := by
    by_contra! hlt
    have hu2 : ‖u‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt.1 (norm_nonneg u) two_ne_zero
    have hv2 : ‖v‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt.2 (norm_nonneg v) two_ne_zero
    linarith
  obtain ⟨hΛ_lo, hΛ_hi, hu_lo, hv_lo⟩ :
      (3 / 8 : ℝ) * ‖c‖ ≤ |Λ| ∧ |Λ| ≤ (9 / 4 : ℝ) * ‖c‖ ∧
        (1 / 6 : ℝ) ≤ ‖u‖ ∧ (1 / 6 : ℝ) ≤ ‖v‖ := by
    rcases hor with hu_half | hv_half
    · exact algebraic_bounds_of_u_ge_half hc hE hv_hi hu_half h1 h2
    · have hsym := algebraic_bounds_of_u_ge_half (c := star c) (star_ne_zero.mpr hc)
        (by rwa [norm_star]) hu_hi hv_half h2 (by rwa [star_star])
      rw [norm_star] at hsym
      exact ⟨hsym.1, hsym.2.1, hsym.2.2.2, hsym.2.2.1⟩
  refine ⟨hΛ_lo, hΛ_hi, hu_lo, hv_lo, ?_⟩
  have hconj : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hid : (((Λ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)) * u =
      (Λ : ℂ) * ((Λ : ℂ) * u - c * v) + c * ((Λ : ℂ) * v - star c * u) := by
    have hring : ((Λ : ℂ) ^ 2 - c * star c) * u =
        (Λ : ℂ) * ((Λ : ℂ) * u - c * v) + c * ((Λ : ℂ) * v - star c * u) := by ring
    rw [hconj] at hring
    exact (by push_cast; rfl : (((Λ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)) * u =
      ((Λ : ℂ) ^ 2 - ((‖c‖ ^ 2 : ℝ) : ℂ)) * u).trans hring
  have hquad : |Λ ^ 2 - ‖c‖ ^ 2| * ‖u‖ ≤ (13 / 4 : ℝ) * ‖c‖ * E := by
    have hn := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    have ht := norm_add_le ((Λ : ℂ) * ((Λ : ℂ) * u - c * v)) (c * ((Λ : ℂ) * v - star c * u))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
    have hm1 : |Λ| * ‖(Λ : ℂ) * u - c * v‖ ≤ ((9 / 4 : ℝ) * ‖c‖) * E :=
      mul_le_mul hΛ_hi h1 (norm_nonneg _) (by positivity)
    have hm2 : ‖c‖ * ‖(Λ : ℂ) * v - star c * u‖ ≤ ‖c‖ * E :=
      mul_le_mul_of_nonneg_left h2 hc_pos.le
    linarith
  have hfac : |Λ - ‖c‖| * |Λ + ‖c‖| * (1 / 6 : ℝ) ≤ (13 / 4 : ℝ) * ‖c‖ * E := by
    have h16 := mul_le_mul_of_nonneg_left hu_lo (abs_nonneg (Λ ^ 2 - ‖c‖ ^ 2))
    rw [show Λ ^ 2 - ‖c‖ ^ 2 = (Λ - ‖c‖) * (Λ + ‖c‖) by ring, abs_mul] at h16 hquad
    exact h16.trans hquad
  rcases le_or_gt 0 Λ with hΛ_ge0 | hΛ_lt0
  · left
    have hsum_ge : ‖c‖ ≤ |Λ + ‖c‖| := by rw [abs_of_pos (by linarith)]; linarith
    have hmul : |Λ - ‖c‖| * ‖c‖ * (1 / 6 : ℝ) ≤ (13 / 4 : ℝ) * ‖c‖ * E :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _))
        (by positivity)).trans hfac
    nlinarith
  · right
    have hdiff_ge : ‖c‖ ≤ |Λ - ‖c‖| := by rw [abs_of_neg (by linarith)]; linarith
    have hmul : ‖c‖ * |Λ + ‖c‖| * (1 / 6 : ℝ) ≤ (13 / 4 : ℝ) * ‖c‖ * E :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_ge (abs_nonneg _))
        (by positivity)).trans hfac
    nlinarith

end PerturbationAlgebra

/-! ### 2. Geometric Simplicity and Cross-Product Orthogonality (`main.tex:517–546`) -/

section SimplicityAndSplitting

/-- Orthonormal linear combination norm identity on `[0, a]`: for `[0, a]`-orthonormal continuous
functions `y₁, y₂`, `innerOn a (c₁ y₁ + c₂ y₂) (c₁ y₁ + c₂ y₂) = ‖c₁‖² + ‖c₂‖²`. -/
private lemma innerOn_linear_comb_self {a : ℝ} (ha : 0 < a) {y₁ y₂ : ℝ → ℂ}
    (hy₁ : ContinuousOn y₁ (Icc 0 a)) (hy₂ : ContinuousOn y₂ (Icc 0 a))
    (hn₁ : innerOn a y₁ y₁ = 1) (hn₂ : innerOn a y₂ y₂ = 1) (horth : innerOn a y₁ y₂ = 0)
    (c₁ c₂ : ℂ) :
    innerOn a (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) =
      ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : ℂ) := by
  have hint : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Icc 0 a) → ContinuousOn g (Icc 0 a) →
      IntervalIntegrable (fun x ↦ f x * star (g x)) volume 0 a := fun hf hg ↦
    (hf.mul (continuous_star.comp_continuousOn hg)).intervalIntegrable_of_Icc ha.le
  have hc₁y₁ : ContinuousOn (fun x ↦ c₁ * y₁ x) (Icc 0 a) := continuousOn_const.mul hy₁
  have hc₂y₂ : ContinuousOn (fun x ↦ c₂ * y₂ x) (Icc 0 a) := continuousOn_const.mul hy₂
  have hsum : ContinuousOn (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) (Icc 0 a) := hc₁y₁.add hc₂y₂
  have horth₂₁ : innerOn a y₂ y₁ = 0 := by rw [innerOn_conj_symm, horth, star_zero]
  rw [innerOn_add_left (hint hc₁y₁ hsum) (hint hc₂y₂ hsum),
    innerOn_add_right (hint hc₁y₁ hc₁y₁) (hint hc₁y₁ hc₂y₂),
    innerOn_add_right (hint hc₂y₂ hc₁y₁) (hint hc₂y₂ hc₂y₂),
    innerOn_const_mul_left, innerOn_const_mul_right,
    innerOn_const_mul_left, innerOn_const_mul_right,
    innerOn_const_mul_left, innerOn_const_mul_right,
    innerOn_const_mul_left, innerOn_const_mul_right,
    hn₁, hn₂, horth, horth₂₁]
  simp only [mul_one, mul_zero, add_zero, zero_add]
  have h1 : c₁ * star c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2 : c₂ * star c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, h2]
  push_cast
  rfl

/-- From two `[0, a]`-orthonormal twisted Hill eigenpairs at `(lam, ε)`, one can construct a
normalized twisted Hill eigenpair `(y, y')` at `(lam, ε)` whose `k = 0` Fourier mode vanishes
(`eigenCoeff a y N 0 = 0`, `main.tex:518–520`). -/
theorem exists_eigenCoeff_zero_of_two_orthonormal {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {lam : ℝ} {ε : ℂ} (N : ℤ)
    {y₁ y₁' y₂ y₂' : ℝ → ℂ}
    (hy₁ : IsTwistedHillEigenpairOn a q (lam : ℂ) ε y₁ y₁')
    (hy₂ : IsTwistedHillEigenpairOn a q (lam : ℂ) ε y₂ y₂')
    (hn₁ : innerOn a y₁ y₁ = 1) (hn₂ : innerOn a y₂ y₂ = 1) (horth : innerOn a y₁ y₂ = 0) :
    ∃ y y', IsTwistedHillEigenpairOn a q (lam : ℂ) ε y y' ∧
      innerOn a y y = 1 ∧ eigenCoeff a y N 0 = 0 := by
  by_cases hu₁ : eigenCoeff a y₁ N 0 = 0
  · exact ⟨y₁, y₁', hy₁, hn₁, hu₁⟩
  · obtain ⟨_, hsol₁, hbcy₁, hbcy₁'⟩ := isTwistedHillEigenpairOn_iff.mp hy₁
    obtain ⟨_, hsol₂, hbcy₂, hbcy₂'⟩ := isTwistedHillEigenpairOn_iff.mp hy₂
    set u₁ : ℂ := eigenCoeff a y₁ N 0
    set u₂ : ℂ := eigenCoeff a y₂ N 0
    set s : ℝ := Real.sqrt (‖u₂‖ ^ 2 + ‖u₁‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
      have : 0 < ‖u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₁)
      positivity)
    set c₁ : ℂ := u₂ / (s : ℂ)
    set c₂ : ℂ := -u₁ / (s : ℂ)
    let y : ℝ → ℂ := fun x ↦ c₁ * y₁ x + c₂ * y₂ x
    let y' : ℝ → ℂ := fun x ↦ c₁ * y₁' x + c₂ * y₂' x
    have hnorm_y : innerOn a y y = 1 := by
      have hcomb := innerOn_linear_comb_self ha hsol₁.continuousOn hsol₂.continuousOn
        hn₁ hn₂ horth c₁ c₂
      have hcsq : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 1 := by
        have hc₁n : ‖c₁‖ = ‖u₂‖ / s := by
          rw [ norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        have hc₂n : ‖c₂‖ = ‖u₁‖ / s := by
          rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        rw [hc₁n, hc₂n, div_pow, div_pow, ← add_div,
          Real.sq_sqrt (by positivity), div_self (by
            have : 0 < ‖u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₁)
            positivity)]
      rw [hcomb, hcsq, Complex.ofReal_one]
    have hnz : ∃ x ∈ Icc (0 : ℝ) a, y x ≠ 0 := by
      by_contra! hall
      have hz : innerOn a y y = 0 := by
        rw [innerOn_def]
        have hint0 : ∫ x in (0 : ℝ)..a, y x * star (y x) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun x hx ↦ by
            rw [uIcc_of_le ha.le] at hx; simp [hall x hx]]
          simp
        rw [hint0, mul_zero]
      rw [hnorm_y] at hz
      exact one_ne_zero hz
    have hsol_y : ODE.IsHillSolOn q (lam : ℂ) y y' 0 a :=
      (hsol₁.const_mul c₁).add (hsol₂.const_mul c₂) hq
    have hbcy : y a = ε * y 0 := by
      dsimp [y]; rw [hbcy₁, hbcy₂]; ring
    have hbcy' : y' a = ε * y' 0 := by
      dsimp [y']; rw [hbcy₁', hbcy₂']; ring
    have hu_zero : eigenCoeff a y N 0 = 0 := by
      have hm_cont : ContinuousOn (fun x ↦ star (halfModeOn a (N - 2 * 0) x)) (Icc 0 a) :=
        continuous_star.comp_continuousOn (continuous_halfModeOn a (N - 2 * 0)).continuousOn
      have hi₁ : IntervalIntegrable
          (fun x ↦ (c₁ * y₁ x) * star (halfModeOn a (N - 2 * 0) x)) volume 0 a :=
        ((continuousOn_const.mul hsol₁.continuousOn).mul hm_cont).intervalIntegrable_of_Icc ha.le
      have hi₂ : IntervalIntegrable
          (fun x ↦ (c₂ * y₂ x) * star (halfModeOn a (N - 2 * 0) x)) volume 0 a :=
        ((continuousOn_const.mul hsol₂.continuousOn).mul hm_cont).intervalIntegrable_of_Icc ha.le
      rw [eigenCoeff_def, innerOn_add_left hi₁ hi₂, innerOn_const_mul_left,
        innerOn_const_mul_left, ← eigenCoeff_def, ← eigenCoeff_def]
      change c₁ * u₁ + c₂ * u₂ = 0
      have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      dsimp [c₁, c₂]
      field_simp [hs_c]
      ring
    exact ⟨y, y', isTwistedHillEigenpairOn_iff.mpr ⟨hnz, hsol_y, hbcy, hbcy'⟩, hnorm_y, hu_zero⟩

/-- Unconjugated bilinear product expansion (`main.tex:538–541`): for any functions `y₁, y₂`
continuous on `[0, a]` and `N ≠ 0`,
`innerOn a y₁ (conj y₂) = u₁ v₂ + u₂ v₁ + innerOn a h₁ (conj h₂)`. -/
theorem innerOn_mul_conj_decomp {a : ℝ} (ha : 0 < a) {y₁ y₂ : ℝ → ℂ}
    (hy₁ : ContinuousOn y₁ (Icc 0 a)) (hy₂ : ContinuousOn y₂ (Icc 0 a)) {N : ℤ} (hN : N ≠ 0) :
    innerOn a y₁ (fun x ↦ star (y₂ x)) =
      eigenCoeff a y₁ N 0 * eigenCoeff a y₂ N N +
        eigenCoeff a y₂ N 0 * eigenCoeff a y₁ N N +
        innerOn a (eigenRemainder a y₁ N) (fun x ↦ star (eigenRemainder a y₂ N x)) := by
  set u₁ := eigenCoeff a y₁ N 0
  set v₁ := eigenCoeff a y₁ N N
  set h₁ := eigenRemainder a y₁ N
  set u₂ := eigenCoeff a y₂ N 0
  set v₂ := eigenCoeff a y₂ N N
  set h₂ := eigenRemainder a y₂ N
  have hh₁_cont : ContinuousOn h₁ (Icc 0 a) := by
    dsimp only [h₁]
    rw [eigenRemainder_def]
    exact (hy₁.sub (continuousOn_const.mul (continuous_halfModeOn a N).continuousOn)).sub
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hh₂_cont : ContinuousOn h₂ (Icc 0 a) := by
    dsimp only [h₂]
    rw [eigenRemainder_def]
    exact (hy₂.sub (continuousOn_const.mul (continuous_halfModeOn a N).continuousOn)).sub
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hint : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Icc 0 a) → ContinuousOn g (Icc 0 a) →
      IntervalIntegrable (fun x ↦ f x * star (g x)) volume 0 a := fun hf hg ↦
    (hf.mul (continuous_star.comp_continuousOn hg)).intervalIntegrable_of_Icc ha.le
  set p₁ : ℝ → ℂ := fun x ↦ u₁ * halfModeOn a N x + v₁ * halfModeOn a (-N) x
  set p₂ : ℝ → ℂ := fun x ↦ u₂ * halfModeOn a N x + v₂ * halfModeOn a (-N) x
  have hp₁_cont : ContinuousOn p₁ (Icc 0 a) :=
    (continuousOn_const.mul (continuous_halfModeOn a N).continuousOn).add
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hp₂_cont : ContinuousOn p₂ (Icc 0 a) :=
    (continuousOn_const.mul (continuous_halfModeOn a N).continuousOn).add
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hy₁_eq : y₁ = fun x ↦ p₁ x + h₁ x := funext fun x ↦ by
    dsimp only [p₁, h₁, u₁, v₁]; rw [eigenRemainder_apply]; ring
  have hy₂_eq : (fun x ↦ star (y₂ x)) = fun x ↦ star (p₂ x) + star (h₂ x) := funext fun x ↦ by
    dsimp only [p₂, h₂, u₂, v₂]; rw [eigenRemainder_apply, ← star_add]; congr 1; ring
  have hsp₂ : ContinuousOn (fun x ↦ star (p₂ x)) (Icc 0 a) :=
    continuous_star.comp_continuousOn hp₂_cont
  have hsh₂ : ContinuousOn (fun x ↦ star (h₂ x)) (Icc 0 a) :=
    continuous_star.comp_continuousOn hh₂_cont
  have hsp₂_add : ContinuousOn (fun x ↦ star (p₂ x) + star (h₂ x)) (Icc 0 a) := hsp₂.add hsh₂
  have hp₁_sh₂ : innerOn a p₁ (fun x ↦ star (h₂ x)) = 0 := by
    have h_conj : innerOn a p₁ (fun x ↦ star (h₂ x)) = innerOn a h₂ (fun x ↦ star (p₁ x)) := by
      rw [innerOn_def, innerOn_def]
      congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [star_star, star_star, mul_comm]
    rw [h_conj]
    have hsp₁_eq : (fun x ↦ star (p₁ x)) =
        fun x ↦ star u₁ * halfModeOn a (-N) x + star v₁ * halfModeOn a N x := funext fun x ↦ by
      dsimp only [p₁]; rw [star_add, star_mul, star_mul, ← halfModeOn_neg, ← halfModeOn_neg,
        neg_neg]; ring
    have hc₁ : ContinuousOn (fun x ↦ star u₁ * halfModeOn a (-N) x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn
    have hc₂ : ContinuousOn (fun x ↦ star v₁ * halfModeOn a N x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a N).continuousOn
    rw [hsp₁_eq, innerOn_add_right (hint hh₂_cont hc₁) (hint hh₂_cont hc₂),
      innerOn_const_mul_right, innerOn_const_mul_right,
      eigenRemainder_innerOn_neg_eq_zero ha hy₂ hN,
      eigenRemainder_innerOn_pos_eq_zero ha hy₂ hN]
    simp
  have hh₁_sp₂ : innerOn a h₁ (fun x ↦ star (p₂ x)) = 0 := by
    have hsp₂_eq : (fun x ↦ star (p₂ x)) =
        fun x ↦ star u₂ * halfModeOn a (-N) x + star v₂ * halfModeOn a N x := funext fun x ↦ by
      dsimp only [p₂]; rw [star_add, star_mul, star_mul, ← halfModeOn_neg, ← halfModeOn_neg,
        neg_neg]; ring
    have hc₁ : ContinuousOn (fun x ↦ star u₂ * halfModeOn a (-N) x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn
    have hc₂ : ContinuousOn (fun x ↦ star v₂ * halfModeOn a N x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a N).continuousOn
    rw [hsp₂_eq, innerOn_add_right (hint hh₁_cont hc₁) (hint hh₁_cont hc₂),
      innerOn_const_mul_right, innerOn_const_mul_right,
      eigenRemainder_innerOn_neg_eq_zero ha hy₁ hN,
      eigenRemainder_innerOn_pos_eq_zero ha hy₁ hN]
    simp
  have hp₁_sp₂ : innerOn a p₁ (fun x ↦ star (p₂ x)) = u₁ * v₂ + u₂ * v₁ := by
    have hsp₂_eq : (fun x ↦ star (p₂ x)) =
        fun x ↦ star u₂ * halfModeOn a (-N) x + star v₂ * halfModeOn a N x := funext fun x ↦ by
      dsimp only [p₂]; rw [star_add, star_mul, star_mul, ← halfModeOn_neg, ← halfModeOn_neg,
        neg_neg]; ring
    have hcN₁ : ContinuousOn (fun x ↦ u₁ * halfModeOn a N x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a N).continuousOn
    have hcN₁' : ContinuousOn (fun x ↦ v₁ * halfModeOn a (-N) x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn
    have hcN₂ : ContinuousOn (fun x ↦ star u₂ * halfModeOn a (-N) x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn
    have hcN₂' : ContinuousOn (fun x ↦ star v₂ * halfModeOn a N x) (Icc 0 a) :=
      continuousOn_const.mul (continuous_halfModeOn a N).continuousOn
    have hcN₂_add : ContinuousOn
        (fun x ↦ star u₂ * halfModeOn a (-N) x + star v₂ * halfModeOn a N x) (Icc 0 a) :=
      hcN₂.add hcN₂'
    have horth_neg : innerOn a (halfModeOn a (-N)) (halfModeOn a N) = 0 := by
      rw [innerOn_conj_symm, innerOn_halfModeOn_neg_eq_zero ha hN, star_zero]
    rw [hsp₂_eq]
    dsimp only [p₁]
    rw [innerOn_add_left (hint hcN₁ hcN₂_add) (hint hcN₁' hcN₂_add),
      innerOn_add_right (hint hcN₁ hcN₂) (hint hcN₁ hcN₂'),
      innerOn_add_right (hint hcN₁' hcN₂) (hint hcN₁' hcN₂'),
      innerOn_const_mul_left, innerOn_const_mul_right,
      innerOn_const_mul_left, innerOn_const_mul_right,
      innerOn_const_mul_left, innerOn_const_mul_right,
      innerOn_const_mul_left, innerOn_const_mul_right,
      innerOn_halfModeOn_neg_eq_zero ha hN, horth_neg,
      innerOn_halfModeOn_self ha, innerOn_halfModeOn_self ha, star_star, star_star]
    ring
  conv_lhs => rw [hy₁_eq, hy₂_eq]
  rw [innerOn_add_left (hint hp₁_cont hsp₂_add) (hint hh₁_cont hsp₂_add),
    innerOn_add_right (hint hp₁_cont hsp₂) (hint hp₁_cont hsh₂),
    innerOn_add_right (hint hh₁_cont hsp₂) (hint hh₁_cont hsh₂),
    hp₁_sp₂, hp₁_sh₂, hh₁_sp₂]
  ring

/-- Cross-product orthogonality bound (`main.tex:537–541`): for normalized twisted eigenpairs at
distinct real eigenvalues `lam₁ ≠ lam₂` with multiplier `(-1)^N`,
`‖u₁ * v₂ + u₂ * v₁‖ ≤ C / |N|²`. -/
theorem norm_eigenCoeff_cross_add_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ∃ N₀ : ℕ, ∃ C > 0, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam₁ lam₂ : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      lam₁ ≠ lam₂ →
      |lam₁ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      |lam₂ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ N) y₁ y₁' →
      IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ N) y₂ y₂' →
      innerOn a y₁ y₁ = 1 →
      innerOn a y₂ y₂ = 1 →
      ‖eigenCoeff a y₁ N 0 * eigenCoeff a y₂ N N +
          eigenCoeff a y₂ N 0 * eigenCoeff a y₁ N N‖ ≤ C / (N.natAbs : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  set Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  set K : ℝ := a ^ 2 / Real.pi ^ 2 * (5 * (a⁻¹ * Q₁))
  set C_sq : ℝ := K ^ 2 * Real.pi ^ 2 + 1
  have hC_sq : 0 < C_sq := by dsimp [C_sq]; positivity
  refine ⟨N₁, C_sq, hC_sq, hN₁,
    fun {N lam₁ lam₂ y₁ y₁' y₂ y₂'} hN hne hlam₁ hlam₂ hy₁ hy₂ hn₁ hn₂ ↦ ?_⟩
  have hN3 : 3 ≤ N.natAbs := le_trans hN₁ hN
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
    have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
    have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
    positivity
  obtain ⟨_, hsol₁, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy₁
  obtain ⟨_, hsol₂, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy₂
  have hε_sq : ((-1 : ℂ) ^ N) * ((-1 : ℂ) ^ N) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  have horth := innerOn_mul_conj_eq_zero ha hq hy₁ hy₂ hne hε_sq
  have hdecomp := innerOn_mul_conj_decomp ha hsol₁.continuousOn hsol₂.continuousOn hN0
  rw [horth] at hdecomp
  have heq : eigenCoeff a y₁ N 0 * eigenCoeff a y₂ N N +
      eigenCoeff a y₂ N 0 * eigenCoeff a y₁ N N =
      -innerOn a (eigenRemainder a y₁ N) (fun x ↦ star (eigenRemainder a y₂ N x)) := by
    linear_combination -hdecomp
  have hh₁_cont : ContinuousOn (eigenRemainder a y₁ N) (Icc 0 a) := by
    rw [eigenRemainder_def]
    exact (hsol₁.continuousOn.sub (continuousOn_const.mul
      (continuous_halfModeOn a N).continuousOn)).sub
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hh₂_cont : ContinuousOn (fun x ↦ star (eigenRemainder a y₂ N x)) (Icc 0 a) := by
    refine continuous_star.comp_continuousOn ?_
    rw [eigenRemainder_def]
    exact (hsol₂.continuousOn.sub (continuousOn_const.mul
      (continuous_halfModeOn a N).continuousOn)).sub
      (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
  have hcs := norm_innerOn_le ha hh₁_cont hh₂_cont
  have hre₂ : (innerOn a (fun x ↦ star (eigenRemainder a y₂ N x))
      (fun x ↦ star (eigenRemainder a y₂ N x))).re =
      (innerOn a (eigenRemainder a y₂ N) (eigenRemainder a y₂ N)).re := by
    rw [innerOn_self_re, innerOn_self_re]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by rw [norm_star]
  have hl2_1 := eigenRemainder_l2_le ha hq hN0 hc_nn hlam₁ (by linarith) hy₁
    (hy_bd hN hlam₁ hy₁ hn₁)
  have hl2_2 := eigenRemainder_l2_le ha hq hN0 hc_nn hlam₂ (by linarith) hy₂
    (hy_bd hN hlam₂ hy₂ hn₂)
  have hbd_target : K ^ 2 * Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 ≤ C_sq / (N.natAbs : ℝ) ^ 2 := by
    dsimp [C_sq]; gcongr; linarith
  have hsr1 : Real.sqrt (innerOn a (eigenRemainder a y₁ N) (eigenRemainder a y₁ N)).re ≤
      Real.sqrt (C_sq / (N.natAbs : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (hl2_1.trans hbd_target)
  have hsr2 : Real.sqrt (innerOn a (eigenRemainder a y₂ N) (eigenRemainder a y₂ N)).re ≤
      Real.sqrt (C_sq / (N.natAbs : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (hl2_2.trans hbd_target)
  rw [heq, norm_neg]
  rw [hre₂] at hcs
  refine hcs.trans ?_
  have hprod := mul_le_mul hsr1 hsr2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (div_nonneg hC_sq.le (sq_nonneg _))] at hprod

/-- Pure-algebraic opposite-sign elimination (Eqs. (3.31)–(3.33),
`main.tex:522–546`): two distinct eigenvalues cannot both lie within `20 E` of the same sign
`σ ‖c‖` (`|σ| = 1`) when `E ≤ ‖c‖ / 3024` and `‖u₁ v₂ + u₂ v₁‖ ≤ 1 / 72`. -/
theorem not_same_sign_of_orthog {Λ₁ Λ₂ σ E : ℝ} {c u₁ v₁ u₂ v₂ : ℂ}
    (hc : c ≠ 0) (hσ : |σ| = 1) (hE_nn : 0 ≤ E) (hE : E ≤ ‖c‖ / 3024)
    (hu₁_lo : (1 / 6 : ℝ) ≤ ‖u₁‖) (hu₁_hi : ‖u₁‖ ≤ 1) (hv₁_hi : ‖v₁‖ ≤ 1)
    (hu₂_hi : ‖u₂‖ ≤ 1) (hv₂_lo : (1 / 6 : ℝ) ≤ ‖v₂‖) (hv₂_hi : ‖v₂‖ ≤ 1)
    (hson₁ : ‖(Λ₁ : ℂ) * u₁ - c * v₁‖ ≤ E)
    (hson₂ : ‖(Λ₂ : ℂ) * u₂ - c * v₂‖ ≤ E)
    (hsign₁ : |Λ₁ - σ * ‖c‖| ≤ 20 * E) (hsign₂ : |Λ₂ - σ * ‖c‖| ≤ 20 * E)
    (hcross : ‖u₁ * v₂ + u₂ * v₁‖ ≤ 1 / 72) : False := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set r₁ : ℂ := ((σ * ‖c‖ : ℝ) : ℂ) * u₁ - c * v₁
  set r₂ : ℂ := ((σ * ‖c‖ : ℝ) : ℂ) * u₂ - c * v₂
  have hr₁ : ‖r₁‖ ≤ 21 * E := by
    have hid : r₁ = (((σ * ‖c‖ - Λ₁ : ℝ) : ℂ)) * u₁ + ((Λ₁ : ℂ) * u₁ - c * v₁) := by
      dsimp [r₁]; push_cast; ring
    rw [hid]
    have ht := norm_add_le ((((σ * ‖c‖ - Λ₁ : ℝ) : ℂ)) * u₁) ((Λ₁ : ℂ) * u₁ - c * v₁)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at ht
    have hm : |Λ₁ - σ * ‖c‖| * ‖u₁‖ ≤ 20 * E :=
      (mul_le_mul hsign₁ hu₁_hi (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    linarith
  have hr₂ : ‖r₂‖ ≤ 21 * E := by
    have hid : r₂ = (((σ * ‖c‖ - Λ₂ : ℝ) : ℂ)) * u₂ + ((Λ₂ : ℂ) * u₂ - c * v₂) := by
      dsimp [r₂]; push_cast; ring
    rw [hid]
    have ht := norm_add_le ((((σ * ‖c‖ - Λ₂ : ℝ) : ℂ)) * u₂) ((Λ₂ : ℂ) * u₂ - c * v₂)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at ht
    have hm : |Λ₂ - σ * ‖c‖| * ‖u₂‖ ≤ 20 * E :=
      (mul_le_mul hsign₂ hu₂_hi (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    linarith
  have hcancel : r₁ * v₂ - r₂ * v₁ = ((σ * ‖c‖ : ℝ) : ℂ) * (u₁ * v₂ - u₂ * v₁) := by
    dsimp [r₁, r₂]; ring
  have hdiff_c : ‖c‖ * ‖u₁ * v₂ - u₂ * v₁‖ ≤ 42 * E := by
    have hn := congrArg norm hcancel
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul,
      abs_of_pos hc_pos] at hn
    have ht := norm_sub_le (r₁ * v₂) (r₂ * v₁)
    rw [norm_mul, norm_mul] at ht
    have hm1 : ‖r₁‖ * ‖v₂‖ ≤ 21 * E :=
      (mul_le_mul hr₁ hv₂_hi (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hm2 : ‖r₂‖ * ‖v₁‖ ≤ 21 * E :=
      (mul_le_mul hr₂ hv₁_hi (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    linarith
  have hdiff_le : ‖u₁ * v₂ - u₂ * v₁‖ ≤ 1 / 72 := by
    have h42 : 42 * E ≤ (1 / 72 : ℝ) * ‖c‖ := by linarith
    nlinarith
  have htwo_uv : 2 * (‖u₁‖ * ‖v₂‖) ≤ ‖u₁ * v₂ - u₂ * v₁‖ + ‖u₁ * v₂ + u₂ * v₁‖ := by
    have hid : (2 : ℂ) * (u₁ * v₂) = (u₁ * v₂ - u₂ * v₁) + (u₁ * v₂ + u₂ * v₁) := by ring
    have hn := congrArg norm hid
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hn
    linarith [norm_add_le (u₁ * v₂ - u₂ * v₁) (u₁ * v₂ + u₂ * v₁)]
  have hlo : (1 / 18 : ℝ) ≤ 2 * (‖u₁‖ * ‖v₂‖) := by nlinarith
  linarith

end SimplicityAndSplitting

/-! ### 3. Interlacing on `[0, a]` and Unified Pair Splitting Engine -/

section PairEngine

/-- Strict periodic pair separation `λ_{2m} < λ_{2m+1}` on `[0, a]` for every `m : ℕ`. -/
theorem hillPeriodicEigOn_even_lt_odd {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillPeriodicEigOn a q (2 * m) < hillPeriodicEigOn a q (2 * m + 1) := by
  have hqs := intervalIntegrable_qScaled ha hq
  rw [hillPeriodicEigOn_def, hillPeriodicEigOn_def]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos ha)
  rcases m with _ | k
  · exact (ODE.hillPeriodicEig_zero_lt_hillAntiperiodicEig_zero hqs).trans_le
      ((ODE.hillAntiperiodicEig_even_le_odd hqs 0).trans
        (ODE.hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hqs 0).le)
  · rw [show 2 * (k + 1) = 2 * k + 2 from rfl]
    exact (ODE.hillPeriodicEig_even_lt_hillAntiperiodicEig_even hqs k).trans_le
      ((ODE.hillAntiperiodicEig_even_le_odd hqs (k + 1)).trans
        (ODE.hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hqs (k + 1)).le)

/-- Strict antiperiodic pair separation `μ_{2m+1} < μ_{2m+2}` on `[0, a]` for every `m : ℕ`. -/
theorem hillAntiperiodicEigOn_odd_lt_even_succ {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (m : ℕ) :
    hillAntiperiodicEigOn a q (2 * m + 1) < hillAntiperiodicEigOn a q (2 * m + 2) := by
  have hqs := intervalIntegrable_qScaled ha hq
  rw [hillAntiperiodicEigOn_def, hillAntiperiodicEigOn_def]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos ha)
  exact (ODE.hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hqs m).trans_le
    ((ODE.hillPeriodicEig_odd_le_even hqs m).trans
      (ODE.hillPeriodicEig_even_lt_hillAntiperiodicEig_even hqs m).le)

/-- Unified mode-`N` (`N > 0`) pair-splitting step: given two ordered real eigenvalues
`lam₁ ≤ lam₂` at multiplier `(-1)^N` satisfying the first-stage `O(ρ(N))` bound and smallness of
`ρ(N) / (N ‖c_N‖)`, neither `lam₁` nor `lam₂` admits two orthonormal eigenpairs, and if
`lam₁ = lam₂ → False` when geometric multiplicity is `1` (from monodromy), then `lam₁ < lam₂`,
`lam₁ = (Nπ/a)² - ‖c_N‖ + O(ρ(N)/N)`, and `lam₂ = (Nπ/a)² + ‖c_N‖ + O(ρ(N)/N)`. -/
private lemma unified_pair_asymptotics_step {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ N₀ : ℕ, ∃ C₁ > 0, 3 ≤ N₀ ∧ ∀ {N : ℕ} {lam₁ lam₂ : ℝ},
      N₀ ≤ N →
      lam₁ ≤ lam₂ →
      fourierCoeffQ a q (N : ℤ) ≠ 0 →
      C₁ * rhoOsc a q N / (N : ℝ) ≤ ‖fourierCoeffQ a q (N : ℤ)‖ / 3024 →
      |lam₁ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N →
      |lam₂ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N →
      |lam₁ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N : ℝ) - 1) / 4 →
      |lam₂ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N : ℝ) - 1) / 4 →
      (∃ y₁ y₁', IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) y₁ y₁' ∧
        innerOn a y₁ y₁ = 1) →
      (∃ y₂ y₂', IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) y₂ y₂' ∧
        innerOn a y₂ y₂ = 1) →
      (lam₁ = lam₂ →
        ∃ z₁ z₁' z₂ z₂',
          IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₁ z₁' ∧
          IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₂ z₂' ∧
          innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0) →
      (¬ ∃ z₁ z₁' z₂ z₂',
          IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₁ z₁' ∧
          IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₂ z₂' ∧
          innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0) ∧
      (¬ ∃ z₁ z₁' z₂ z₂',
          IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₁ z₁' ∧
          IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₂ z₂' ∧
          innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0) ∧
      lam₁ < lam₂ ∧
      |lam₁ - (((N : ℝ) * Real.pi / a) ^ 2 - ‖fourierCoeffQ a q (N : ℤ)‖)| ≤
        20 * C₁ * rhoOsc a q N / (N : ℝ) ∧
      |lam₂ - (((N : ℝ) * Real.pi / a) ^ 2 + ‖fourierCoeffQ a q (N : ℤ)‖)| ≤
        20 * C₁ * rhoOsc a q N / (N : ℝ) ∧
      (3 / 8 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ ≤ |lam₁ - ((N : ℝ) * Real.pi / a) ^ 2| ∧
      |lam₁ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (9 / 4 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ ∧
      (3 / 8 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ ≤ |lam₂ - ((N : ℝ) * Real.pi / a) ^ 2| ∧
      |lam₂ - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (9 / 4 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ := by
  obtain ⟨N_red, C₁, hC₁, hN_red, hred⟩ := reduced_perturbation_system ha hq hq0 hC₀
  obtain ⟨N_bd, hN_bd, hy_bd⟩ := norm_eigenpair_le ha hq
  obtain ⟨N_cr, C_cr, hC_cr, _, hcross_bd⟩ := norm_eigenCoeff_cross_add_le ha hq
  set Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  set C_uv : ℝ := (a ^ 2 / Real.pi ^ 2 * (5 * (a⁻¹ * Q₁))) ^ 2 * Real.pi ^ 2
  set N_uv : ℕ := Nat.ceil (Real.sqrt (2 * C_uv)) + 1
  set N_cr2 : ℕ := Nat.ceil (Real.sqrt (72 * C_cr)) + 1
  set N₀ : ℕ := max (max N_red N_bd) (max N_cr (max N_uv N_cr2))
  have hN₀_ge3 : 3 ≤ N₀ := le_trans hN_red (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨N₀, C₁, hC₁, hN₀_ge3,
    fun {N lam₁ lam₂} hN hle hc_nz hE_small hρ₁ hρ₂ hrad₁ hrad₂ hex₁ hex₂ hdeg ↦ ?_⟩
  have hN_1 : N_red ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_2 : N_bd ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_3 : N_cr ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_4 : N_uv ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN_5 : N_cr2 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN3 : 3 ≤ N := le_trans hN_red hN_1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_int0 : (N : ℤ) ≠ 0 := by omega
  have hna : (N : ℤ).natAbs = N := Int.natAbs_natCast N
  have hcast : (((N : ℤ) : ℝ) * Real.pi / a) ^ 2 = ((N : ℝ) * Real.pi / a) ^ 2 := by
    push_cast; rfl
  set E : ℝ := C₁ * rhoOsc a q N / (N : ℝ)
  have hE_nn : 0 ≤ E := div_nonneg (mul_nonneg hC₁.le (rhoOsc_nonneg a q N)) hN_pos.le
  have hE_div8 : E ≤ ‖fourierCoeffQ a q (N : ℤ)‖ / 8 :=
    hE_small.trans (by linarith [norm_nonneg (fourierCoeffQ a q (N : ℤ))])
  have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N : ℝ) - 1) / 4 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hsub : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
    positivity
  -- Helper applying `algebraic_perturbation_step` to any normalized eigenpair at `lam`.
  have heig_props : ∀ {lam : ℝ} {y y' : ℝ → ℂ},
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (N : ℤ)) y y' →
      innerOn a y y = 1 →
      (3 / 8 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ ≤ |lam - ((N : ℝ) * Real.pi / a) ^ 2| ∧
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (9 / 4 : ℝ) * ‖fourierCoeffQ a q (N : ℤ)‖ ∧
      (1 / 6 : ℝ) ≤ ‖eigenCoeff a y (N : ℤ) 0‖ ∧
      (1 / 6 : ℝ) ≤ ‖eigenCoeff a y (N : ℤ) (N : ℤ)‖ ∧
      ‖(((lam - ((N : ℝ) * Real.pi / a) ^ 2 : ℝ) : ℂ)) * eigenCoeff a y (N : ℤ) 0 -
          fourierCoeffQ a q (N : ℤ) * eigenCoeff a y (N : ℤ) (N : ℤ)‖ ≤ E ∧
      (|(lam - ((N : ℝ) * Real.pi / a) ^ 2) - ‖fourierCoeffQ a q (N : ℤ)‖| ≤ 20 * E ∨
        |(lam - ((N : ℝ) * Real.pi / a) ^ 2) + ‖fourierCoeffQ a q (N : ℤ)‖| ≤ 20 * E) := by
    intro lam y y' hρ hrad hy hnorm
    obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
    have hB5 := hy_bd (N := (N : ℤ)) (by rw [hna]; exact hN_2)
      (by rw [hcast, hna]; exact hrad) hy hnorm
    have huv_norm := norm_sq_eigenCoeff_add_sq_sub_one_le ha hq hN_int0 hc_nn
      (by rw [hcast]; exact hrad) (by rw [hna]; linarith) hy hnorm hB5
    rw [hna] at huv_norm
    have huv_half : (1 / 2 : ℝ) ≤
        ‖eigenCoeff a y (N : ℤ) 0‖ ^ 2 + ‖eigenCoeff a y (N : ℤ) (N : ℤ)‖ ^ 2 := by
      have hgt : Real.sqrt (2 * C_uv) < (N : ℝ) :=
        (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hN_4))
      have hsq_lt : 2 * C_uv < (N : ℝ) ^ 2 := by
        have h0 : 0 ≤ 2 * C_uv := by dsimp [C_uv]; positivity
        exact (Real.sq_sqrt h0).symm.trans_lt
          (pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero)
      have hdiv_lt : C_uv / (N : ℝ) ^ 2 < 1 / 2 := (div_lt_iff₀ (sq_pos_of_pos hN_pos)).mpr
        (by linarith)
      linarith [(abs_le.mp huv_norm).1]
    obtain ⟨hs1, hs2⟩ := hred (N := (N : ℤ)) (by rw [hna]; exact hN_1)
      (by rw [hcast, hna]; exact hρ) (by rw [hcast, hna]; exact hrad) hy hnorm
    rw [hna] at hs1 hs2
    rw [eigDiff_def, hcast] at hs1 hs2
    rw [fourierCoeffQ_neg] at hs2
    have halg := algebraic_perturbation_step hc_nz hE_nn hE_div8 huv_half
      (norm_eigenCoeff_le_one ha hsol.continuousOn hnorm (N : ℤ) 0)
      (norm_eigenCoeff_le_one ha hsol.continuousOn hnorm (N : ℤ) (N : ℤ)) hs1 hs2
    exact ⟨halg.1, halg.2.1, halg.2.2.1, halg.2.2.2.1, hs1, halg.2.2.2.2⟩
  have hno_two₁ : ¬ ∃ z₁ z₁' z₂ z₂',
      IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₁ z₁' ∧
      IsTwistedHillEigenpairOn a q (lam₁ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₂ z₂' ∧
      innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0 := by
    rintro ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, hzn₁, hzn₂, hzorth⟩
    obtain ⟨y, y', hy, hyn, hy0⟩ :=
      exists_eigenCoeff_zero_of_two_orthonormal ha hq (N : ℤ) hz₁ hz₂ hzn₁ hzn₂ hzorth
    have hp := (heig_props hρ₁ hrad₁ hy hyn).2.2.1
    rw [hy0, norm_zero] at hp
    linarith
  have hno_two₂ : ¬ ∃ z₁ z₁' z₂ z₂',
      IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₁ z₁' ∧
      IsTwistedHillEigenpairOn a q (lam₂ : ℂ) ((-1 : ℂ) ^ (N : ℤ)) z₂ z₂' ∧
      innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0 := by
    rintro ⟨z₁, z₁', z₂, z₂', hz₁, hz₂, hzn₁, hzn₂, hzorth⟩
    obtain ⟨y, y', hy, hyn, hy0⟩ :=
      exists_eigenCoeff_zero_of_two_orthonormal ha hq (N : ℤ) hz₁ hz₂ hzn₁ hzn₂ hzorth
    have hp := (heig_props hρ₂ hrad₂ hy hyn).2.2.1
    rw [hy0, norm_zero] at hp
    linarith
  have hlt : lam₁ < lam₂ := lt_of_le_of_ne hle fun heq ↦ hno_two₁ (hdeg heq)
  obtain ⟨y₁, y₁', hy₁, hn₁⟩ := hex₁
  obtain ⟨y₂, y₂', hy₂, hn₂⟩ := hex₂
  obtain ⟨_, hsol₁, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy₁
  obtain ⟨_, hsol₂, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy₂
  obtain ⟨hΛ₁_lo, hΛ₁_hi, hu₁_lo, hv₁_lo, hson₁, hor₁⟩ := heig_props hρ₁ hrad₁ hy₁ hn₁
  obtain ⟨hΛ₂_lo, hΛ₂_hi, hu₂_lo, hv₂_lo, hson₂, hor₂⟩ := heig_props hρ₂ hrad₂ hy₂ hn₂
  have hcross_raw := hcross_bd (N := (N : ℤ)) (by rw [hna]; exact hN_3) hlt.ne
    (by rw [hcast, hna]; exact hrad₁) (by rw [hcast, hna]; exact hrad₂) hy₁ hy₂ hn₁ hn₂
  rw [hna] at hcross_raw
  have hcross_72 : ‖eigenCoeff a y₁ (N : ℤ) 0 * eigenCoeff a y₂ (N : ℤ) (N : ℤ) +
      eigenCoeff a y₂ (N : ℤ) 0 * eigenCoeff a y₁ (N : ℤ) (N : ℤ)‖ ≤ 1 / 72 := by
    have hgt : Real.sqrt (72 * C_cr) < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hN_5))
    have hsq_lt : 72 * C_cr < (N : ℝ) ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt
        (pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero)
    have hdiv : C_cr / (N : ℝ) ^ 2 ≤ 1 / 72 :=
      ((div_lt_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)).le
    exact hcross_raw.trans hdiv
  set Λ₁ : ℝ := lam₁ - ((N : ℝ) * Real.pi / a) ^ 2
  set Λ₂ : ℝ := lam₂ - ((N : ℝ) * Real.pi / a) ^ 2
  have hc_pos : 0 < ‖fourierCoeffQ a q (N : ℤ)‖ := norm_pos_iff.mpr hc_nz
  have hsplit : |Λ₁ + ‖fourierCoeffQ a q (N : ℤ)‖| ≤ 20 * E ∧
      |Λ₂ - ‖fourierCoeffQ a q (N : ℤ)‖| ≤ 20 * E := by
    rcases hor₁ with hp₁ | hm₁ <;> rcases hor₂ with hp₂ | hm₂
    · exfalso
      exact not_same_sign_of_orthog (σ := 1) hc_nz (by norm_num) hE_nn hE_small hu₁_lo
        (norm_eigenCoeff_le_one ha hsol₁.continuousOn hn₁ (N : ℤ) 0)
        (norm_eigenCoeff_le_one ha hsol₁.continuousOn hn₁ (N : ℤ) (N : ℤ))
        (norm_eigenCoeff_le_one ha hsol₂.continuousOn hn₂ (N : ℤ) 0) hv₂_lo
        (norm_eigenCoeff_le_one ha hsol₂.continuousOn hn₂ (N : ℤ) (N : ℤ))
        hson₁ hson₂ (by simpa using hp₁) (by simpa using hp₂) hcross_72
    · exfalso
      have h1 := (abs_le.mp hp₁).1
      have h2 := (abs_le.mp hm₂).2
      have hΛ_lt : Λ₁ < Λ₂ := by dsimp [Λ₁, Λ₂]; linarith
      linarith [hE_small, hc_pos]
    · exact ⟨hm₁, hp₂⟩
    · exfalso
      exact not_same_sign_of_orthog (σ := -1) hc_nz (by norm_num) hE_nn hE_small hu₁_lo
        (norm_eigenCoeff_le_one ha hsol₁.continuousOn hn₁ (N : ℤ) 0)
        (norm_eigenCoeff_le_one ha hsol₁.continuousOn hn₁ (N : ℤ) (N : ℤ))
        (norm_eigenCoeff_le_one ha hsol₂.continuousOn hn₂ (N : ℤ) 0) hv₂_lo
        (norm_eigenCoeff_le_one ha hsol₂.continuousOn hn₂ (N : ℤ) (N : ℤ))
        hson₁ hson₂
        (by simpa [sub_neg_eq_add] using hm₁) (by simpa [sub_neg_eq_add] using hm₂) hcross_72
  refine ⟨hno_two₁, hno_two₂, hlt, ?_, ?_, hΛ₁_lo, hΛ₁_hi, hΛ₂_lo, hΛ₂_hi⟩
  · have heq1 : lam₁ - (((N : ℝ) * Real.pi / a) ^ 2 - ‖fourierCoeffQ a q (N : ℤ)‖) =
        Λ₁ + ‖fourierCoeffQ a q (N : ℤ)‖ := by dsimp [Λ₁]; ring
    rw [heq1]
    exact hsplit.1.trans_eq (by dsimp [E]; ring)
  · have heq2 : lam₂ - (((N : ℝ) * Real.pi / a) ^ 2 + ‖fourierCoeffQ a q (N : ℤ)‖) =
        Λ₂ - ‖fourierCoeffQ a q (N : ℤ)‖ := by dsimp [Λ₂]; ring
    rw [heq2]
    exact hsplit.2.trans_eq (by dsimp [E]; ring)

end PairEngine

/-! ### 4. Main Periodic Theorem (Theorem 2) and Eqs. (1.6)–(1.7) Corollaries -/

section MainPeriodicTheorem

private lemma neg_one_zpow_periodic_nat (m : ℕ) :
    (-1 : ℂ) ^ ((2 * m + 2 : ℕ) : ℤ) = 1 := by
  rw [zpow_natCast, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
  norm_num

/-- Master periodic asymptotic bundle under `HasMainCondition a q`
(**Theorem 2**, Eq. (1.5), `main.tex:152–159, 489–547`). -/
theorem main_theorem_periodic {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      hillPeriodicEigOn a q (2 * m) < hillPeriodicEigOn a q (2 * m + 1) ∧
      hillPeriodicEigOn a q (2 * m + 1) < hillPeriodicEigOn a q (2 * m + 2) ∧
      hillPeriodicEigOn a q (2 * m + 2) < hillPeriodicEigOn a q (2 * m + 3) ∧
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q (2 * m + 1)) 1 ≠ 1 ∧
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q (2 * m + 2)) 1 ≠ 1 ∧
      |hillPeriodicEigOn a q (2 * m + 1) -
          ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 -
            ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
      |hillPeriodicEigOn a q (2 * m + 2) -
          ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 +
            ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
      (3 / 8 : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≤
        |hillPeriodicEigOn a q (2 * m + 1) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ∧
      |hillPeriodicEigOn a q (2 * m + 1) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
        (9 / 4 : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ∧
      (3 / 8 : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≤
        |hillPeriodicEigOn a q (2 * m + 2) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ∧
      |hillPeriodicEigOn a q (2 * m + 2) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
        (9 / 4 : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := by
  obtain ⟨hc_ev, hlim⟩ := hasMainCondition_iff_norm.mp hmain
  obtain ⟨C₀, hC₀, hL1⟩ := hillPeriodicEigOn_sub_le_rhoOsc ha hq hq0
  obtain ⟨N₀, C₁, hC₁, _, hstep⟩ := unified_pair_asymptotics_step ha hq hq0 hC₀
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hsmall := (Metric.tendsto_nhds.mp hlim) (1 / (3024 * C₁)) (by positivity)
  refine ⟨20 * C₁, by positivity, ?_⟩
  filter_upwards [hc_ev, hL1, hodd, heven, hsmall, eventually_ge_atTop (max N₀ 1)]
    with m hcm hm_L1 hm_odd hm_even hm_sm hmN
  rw [Real.dist_eq, sub_zero] at hm_odd hm_even hm_sm
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) hmN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hN_ge : N₀ ≤ 2 * m + 2 := by have := le_trans (le_max_left N₀ 1) hmN; omega
  have hN_pos : (0 : ℝ) < (2 * m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast_z : ((2 * m + 2 : ℕ) : ℤ) = (2 * m + 2 : ℤ) := by push_cast; rfl
  have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := norm_pos_iff.mpr hcm
  have hratio : rhoOsc a q (2 * m + 2) / ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) ≤
      1 / (3024 * C₁) := by
    rw [abs_of_nonneg (div_nonneg (rhoOsc_nonneg a q _) (mul_nonneg hm_pos.le hc_pos.le))] at hm_sm
    exact hm_sm.le
  have hE_small : C₁ * rhoOsc a q (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ≤
      ‖fourierCoeffQ a q ((2 * m + 2 : ℕ) : ℤ)‖ / 3024 := by
    rw [hcast_z]
    have hm_le_N : (m : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : C₁ * rhoOsc a q (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ≤
        C₁ * rhoOsc a q (2 * m + 2) / (m : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hC₁.le (rhoOsc_nonneg a q _)) hm_pos hm_le_N
    have h2 := (div_le_iff₀ (mul_pos hm_pos hc_pos)).mp hratio
    have h3 : C₁ * rhoOsc a q (2 * m + 2) / (m : ℝ) ≤
        ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / 3024 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3024)]
      have hc1_mul := mul_le_mul_of_nonneg_left h2 hC₁.le
      have halg : C₁ * (1 / (3024 * C₁) * ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)) =
          (m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / 3024 := by field_simp [hC₁.ne']
      rw [halg] at hc1_mul
      linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3024)).mp hc1_mul]
    exact h1.trans h3
  have hrad : (Real.pi / a) ^ 2 / 4 ≤
      (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by
    have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
      _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
  have hpow := neg_one_zpow_periodic_nat m
  have hex₁ : ∃ y₁ y₁', IsTwistedHillEigenpairOn a q
      (hillPeriodicEigOn a q (2 * m + 1) : ℂ) ((-1 : ℂ) ^ ((2 * m + 2 : ℕ) : ℤ)) y₁ y₁' ∧
      innerOn a y₁ y₁ = 1 := by
    rw [hpow]; exact exists_normalized_periodic_eigenpairOn ha hq (2 * m + 1)
  have hex₂ : ∃ y₂ y₂', IsTwistedHillEigenpairOn a q
      (hillPeriodicEigOn a q (2 * m + 2) : ℂ) ((-1 : ℂ) ^ ((2 * m + 2 : ℕ) : ℤ)) y₂ y₂' ∧
      innerOn a y₂ y₂ = 1 := by
    rw [hpow]; exact exists_normalized_periodic_eigenpairOn ha hq (2 * m + 2)
  have hdeg : hillPeriodicEigOn a q (2 * m + 1) = hillPeriodicEigOn a q (2 * m + 2) →
      ∃ z₁ z₁' z₂ z₂',
        IsTwistedHillEigenpairOn a q (hillPeriodicEigOn a q (2 * m + 1) : ℂ)
          ((-1 : ℂ) ^ ((2 * m + 2 : ℕ) : ℤ)) z₁ z₁' ∧
        IsTwistedHillEigenpairOn a q (hillPeriodicEigOn a q (2 * m + 1) : ℂ)
          ((-1 : ℂ) ^ ((2 * m + 2 : ℕ) : ℤ)) z₂ z₂' ∧
        innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0 := fun heq ↦ by
    rw [hpow]
    exact (exists_two_orthonormal_periodic_eigenpairsOn_iff ha hq _).mp
      ((hillPeriodicEigOn_odd_eq_even_iff_hillFundMat ha hq m).mp heq)
  obtain ⟨hno₁, hno₂, hlt₁₂, ht₁, ht₂, hb₁, hb₂, hb₃, hb₄⟩ :=
    hstep hN_ge (hillPeriodicEigOn_odd_le_even ha hq m) (by rwa [hcast_z]) hE_small
      hm_L1.1 hm_L1.2 (hm_odd.le.trans hrad) (hm_even.le.trans hrad) hex₁ hex₂ hdeg
  rw [hpow] at hno₁ hno₂
  rw [hcast_z] at ht₁ ht₂ hb₁ hb₂ hb₃ hb₄
  have hdiv_le : 20 * C₁ * rhoOsc a q (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ≤
      20 * C₁ * rhoOsc a q (2 * m + 2) / (m : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by positivity) (rhoOsc_nonneg a q _)) hm_pos
      (by push_cast; linarith)
  exact ⟨hillPeriodicEigOn_even_lt_odd ha hq m, hlt₁₂,
    by simpa [show 2 * (m + 1) = 2 * m + 2 by ring,
      show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using
      hillPeriodicEigOn_even_lt_odd ha hq (m + 1),
    fun hM ↦ hno₁ ((exists_two_orthonormal_periodic_eigenpairsOn_iff ha hq _).mp hM),
    fun hM ↦ hno₂ ((exists_two_orthonormal_periodic_eigenpairsOn_iff ha hq _).mp hM),
    ht₁.trans hdiv_le, ht₂.trans hdiv_le, hb₁, hb₂, hb₃, hb₄⟩

/-- Eventual algebraic and geometric simplicity of the entire periodic eigenvalue sequence `λ_n`
under `HasMainCondition a q` (**Theorem 2**, `main.tex:152–159, 489–547`). -/
theorem periodic_eigenvalues_eventually_simple {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    ∀ᶠ n : ℕ in atTop,
      hillPeriodicEigOn a q n < hillPeriodicEigOn a q (n + 1) ∧
        ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q n) 1 ≠ 1 := by
  obtain ⟨_, _, hmain_ev⟩ := main_theorem_periodic ha hq hq0 hmain
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hmain_ev
  rw [eventually_atTop]
  refine ⟨2 * M₀ + 1, fun n hn ↦ ?_⟩
  rcases n with _ | n'
  · omega
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · have hm : M₀ ≤ m := by omega
      obtain ⟨_, hlt, _, hM1, _, _⟩ := hM₀ m hm
      exact ⟨hlt, hM1⟩
    · have hm : M₀ ≤ m := by omega
      obtain ⟨_, _, hlt, _, hM2, _⟩ := hM₀ m hm
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring]
      exact ⟨hlt, hM2⟩

/-- Improved `O(ρ(m) m⁻¹)` Titchmarsh asymptotics for `λ_{2m+1}, λ_{2m+2}` under
`HasMainCondition a q` (**Theorem 2**, `main.tex:152–159, 489–547`). -/
theorem periodic_eigenvalues_titchmarsh_asymptotics {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillPeriodicEigOn a q (2 * m + 1) -
          ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 -
            ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
      |hillPeriodicEigOn a q (2 * m + 2) -
          ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 +
            ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 2) / (m : ℝ) := by
  obtain ⟨C, hC, hev⟩ := main_theorem_periodic ha hq hq0 hmain
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with m hm
  exact ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩

/-- Asymptotic comparability `Λ_{m,j,m} ~ c_{2m+2}` (Eq. (3.28), `main.tex:502`) under
`HasMainCondition a q`. -/
theorem asympSim_periodic_eigDiff {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    AsympSim
        (fun m : ℕ ↦ eigDiff a (hillPeriodicEigOn a q (2 * m + 1)) (2 * m + 2 : ℤ))
        (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 2 : ℤ)) ∧
      AsympSim
        (fun m : ℕ ↦ eigDiff a (hillPeriodicEigOn a q (2 * m + 2)) (2 * m + 2 : ℤ))
        (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 2 : ℤ)) := by
  obtain ⟨hc_ev, _⟩ := hasMainCondition_iff_norm.mp hmain
  obtain ⟨_, _, hev⟩ := main_theorem_periodic ha hq hq0 hmain
  have hcast : ∀ m : ℕ, (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := fun _ ↦ by push_cast; rfl
  constructor <;> rw [asympSim_def] <;> refine ⟨1 / 4, 3, by norm_num, by norm_num, hc_ev, ?_⟩
  · filter_upwards [hc_ev, hev] with m hcm hm
    have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := norm_pos_iff.mpr hcm
    rw [eigDiff_def, Complex.norm_real, Real.norm_eq_abs, hcast]
    exact ⟨(lt_div_iff₀ hc_pos).mpr (by linarith [hm.2.2.2.2.2.2.2.1]),
      (div_lt_iff₀ hc_pos).mpr (by linarith [hm.2.2.2.2.2.2.2.2.1])⟩
  · filter_upwards [hc_ev, hev] with m hcm hm
    have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := norm_pos_iff.mpr hcm
    rw [eigDiff_def, Complex.norm_real, Real.norm_eq_abs, hcast]
    exact ⟨(lt_div_iff₀ hc_pos).mpr (by linarith [hm.2.2.2.2.2.2.2.2.2.1]),
      (div_lt_iff₀ hc_pos).mpr (by linarith [hm.2.2.2.2.2.2.2.2.2.2])⟩

/-- Corollary of **Theorem 2** under condition Eq. (1.6) (`HasConditionC1 a q`,
`main.tex:160–168`). -/
theorem main_theorem_periodic_of_conditionC1 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc1 : HasConditionC1 a q) :
    (∀ᶠ n : ℕ in atTop,
        hillPeriodicEigOn a q n < hillPeriodicEigOn a q (n + 1) ∧
          ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q n) 1 ≠ 1) ∧
      ∃ C > 0, ∀ᶠ m : ℕ in atTop,
        |hillPeriodicEigOn a q (2 * m + 1) -
            ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 -
              ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
          C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
        |hillPeriodicEigOn a q (2 * m + 2) -
            ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 +
              ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
          C * rhoOsc a q (2 * m + 2) / (m : ℝ) :=
  ⟨periodic_eigenvalues_eventually_simple ha hq hq0 hc1.hasMainCondition,
    periodic_eigenvalues_titchmarsh_asymptotics ha hq hq0 hc1.hasMainCondition⟩

/-- Corollary of **Theorem 2** under condition Eq. (1.7) (`HasConditionC2 a q`,
`main.tex:160–168`). -/
theorem main_theorem_periodic_of_conditionC2 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc2 : HasConditionC2 a q) :
    (∀ᶠ n : ℕ in atTop,
        hillPeriodicEigOn a q n < hillPeriodicEigOn a q (n + 1) ∧
          ODE.hillFundMat (qScaled a q) (a ^ 2 * hillPeriodicEigOn a q n) 1 ≠ 1) ∧
      ∃ C > 0, ∀ᶠ m : ℕ in atTop,
        |hillPeriodicEigOn a q (2 * m + 1) -
            ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 -
              ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
          C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
        |hillPeriodicEigOn a q (2 * m + 2) -
            ((((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 +
              ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)| ≤
          C * rhoOsc a q (2 * m + 2) / (m : ℝ) :=
  ⟨periodic_eigenvalues_eventually_simple ha hq hq0 (hc2.hasMainCondition ha hq),
    periodic_eigenvalues_titchmarsh_asymptotics ha hq hq0 (hc2.hasMainCondition ha hq)⟩

end MainPeriodicTheorem

/-! ### 5. Section 4 Remark 1 (Antiperiodic Eigenvalues) and Remark 2 (Instability Gaps) -/

section RemarksAntiperiodicAndGaps

/-- Antiperiodic counterpart of condition Eq. (1.6): `c_{2m+1} ~ ρ(2m+1)`. -/
def HasAntiperiodicConditionC1 (a : ℝ) (q : ℝ → ℝ) : Prop :=
  AsympSim (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 1 : ℤ))
    (fun m : ℕ ↦ (rhoOsc a q (2 * m + 1) : ℂ))

/-- Definitional unfolding of `HasAntiperiodicConditionC1`. -/
theorem hasAntiperiodicConditionC1_def (a : ℝ) (q : ℝ → ℝ) :
    HasAntiperiodicConditionC1 a q =
      AsympSim (fun m : ℕ ↦ fourierCoeffQ a q (2 * m + 1 : ℤ))
        (fun m : ℕ ↦ (rhoOsc a q (2 * m + 1) : ℂ)) := by
  rw [HasAntiperiodicConditionC1]

/-- Antiperiodic counterpart of condition Eq. (1.7): `|c_{2m+1}| > ε m⁻¹` eventually. -/
def HasAntiperiodicConditionC2 (a : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ε * (m : ℝ)⁻¹ < ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖

/-- Definitional unfolding of `HasAntiperiodicConditionC2`. -/
theorem hasAntiperiodicConditionC2_def (a : ℝ) (q : ℝ → ℝ) :
    HasAntiperiodicConditionC2 a q = (∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ m : ℕ in atTop, ε * (m : ℝ)⁻¹ < ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) := by
  rw [HasAntiperiodicConditionC2]

theorem hasAntiperiodicMainCondition_iff_norm {a : ℝ} {q : ℝ → ℝ} :
    HasAntiperiodicMainCondition a q ↔
      (∀ᶠ m : ℕ in atTop, fourierCoeffQ a q (2 * m + 1 : ℤ) ≠ 0) ∧
        Tendsto (fun m : ℕ ↦ rhoOsc a q (2 * m + 1) /
          ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖)) atTop (𝓝 0) := by
  rw [hasAntiperiodicMainCondition_def]
  refine and_congr_right fun _ ↦ ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_congr fun m ↦ ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _), norm_mul,
    Complex.norm_natCast]

theorem HasAntiperiodicConditionC1.hasAntiperiodicMainCondition {a : ℝ} {q : ℝ → ℝ}
    (h : HasAntiperiodicConditionC1 a q) : HasAntiperiodicMainCondition a q := by
  rw [hasAntiperiodicConditionC1_def, asympSim_def] at h
  obtain ⟨c₁, _, hc₁, _, hv, hbd⟩ := h
  rw [hasAntiperiodicMainCondition_iff_norm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hv, hbd] with m hm hm_bd
    have hr_pos : 0 < rhoOsc a q (2 * m + 1) :=
      lt_of_le_of_ne (rhoOsc_nonneg a q _)
        (fun heq ↦ hm (by simp [← heq]))
    have hnorm_v : ‖(rhoOsc a q (2 * m + 1) : ℂ)‖ = rhoOsc a q (2 * m + 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _)]
    rw [hnorm_v] at hm_bd
    exact norm_ne_zero_iff.mp ((mul_pos hc₁ hr_pos).trans ((lt_div_iff₀ hr_pos).mp hm_bd.1)).ne'
  · refine squeeze_zero' (Eventually.of_forall fun m ↦
        div_nonneg (rhoOsc_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) ?_
      ((tendsto_const_nhds (x := c₁⁻¹)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hv, hbd, eventually_gt_atTop 0] with m hm hm_bd hm0
    have hnorm_v : ‖(rhoOsc a q (2 * m + 1) : ℂ)‖ = rhoOsc a q (2 * m + 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _)]
    rw [hnorm_v] at hm_bd
    have hr_pos : 0 < rhoOsc a q (2 * m + 1) :=
      lt_of_le_of_ne (rhoOsc_nonneg a q _) (fun heq ↦ hm (by simp [← heq]))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hfc_pos : c₁ * rhoOsc a q (2 * m + 1) < ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ :=
      (lt_div_iff₀ hr_pos).mp hm_bd.1
    rw [div_le_div_iff₀ (mul_pos hm_pos ((mul_pos hc₁ hr_pos).trans hfc_pos)) hm_pos]
    calc rhoOsc a q (2 * m + 1) * (m : ℝ)
        ≤ (‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ / c₁) * (m : ℝ) := by
          gcongr; exact ((lt_div_iff₀ hc₁).mpr (by linarith)).le
      _ = c₁⁻¹ * ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) := by ring

theorem HasAntiperiodicConditionC2.hasAntiperiodicMainCondition {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (h : HasAntiperiodicConditionC2 a q) :
    HasAntiperiodicMainCondition a q := by
  rw [hasAntiperiodicConditionC2_def] at h
  obtain ⟨ε, hε, hbd⟩ := h
  rw [hasAntiperiodicMainCondition_iff_norm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hbd, eventually_gt_atTop 0] with m hm hm0
    exact norm_ne_zero_iff.mp ((mul_pos hε (inv_pos.mpr (Nat.cast_pos.mpr hm0))).trans hm).ne'
  · refine squeeze_zero' (Eventually.of_forall fun m ↦
        div_nonneg (rhoOsc_nonneg _ _ _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) ?_
      (by simpa only [zero_div] using (tendsto_rhoOsc_antiperiodic_atTop ha hq).div_const ε)
    filter_upwards [hbd, eventually_gt_atTop 0] with m hm hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hmul : ε < (m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ := by
      have := mul_lt_mul_of_pos_left hm hm_pos
      rwa [mul_left_comm, mul_inv_cancel₀ hm_pos.ne', mul_one] at this
    exact div_le_div_of_nonneg_left (rhoOsc_nonneg a q _) hε hmul.le

private lemma neg_one_zpow_antiperiodic_nat (m : ℕ) :
    (-1 : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ) = -1 := by
  rw [zpow_natCast, pow_add, pow_mul]
  norm_num

/-- **Section 4 Remark 1 (`main.tex:553–558`)**: asymptotic simplicity and `O(ρ(2m+1) m⁻¹)`
Titchmarsh formulas for antiperiodic eigenvalues `μ_{2m}, μ_{2m+1}` under
`HasAntiperiodicMainCondition a q`. -/
theorem main_theorem_antiperiodic {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasAntiperiodicMainCondition a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      hillAntiperiodicEigOn a q (2 * m) < hillAntiperiodicEigOn a q (2 * m + 1) ∧
      hillAntiperiodicEigOn a q (2 * m + 1) < hillAntiperiodicEigOn a q (2 * m + 2) ∧
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillAntiperiodicEigOn a q (2 * m)) 1 ≠ -1 ∧
      ODE.hillFundMat (qScaled a q) (a ^ 2 * hillAntiperiodicEigOn a q (2 * m + 1)) 1 ≠ -1 ∧
      |hillAntiperiodicEigOn a q (2 * m) -
          ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 -
            ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 1) / (m : ℝ) ∧
      |hillAntiperiodicEigOn a q (2 * m + 1) -
          ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 +
            ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖)| ≤
        C * rhoOsc a q (2 * m + 1) / (m : ℝ) := by
  obtain ⟨hc_ev, hlim⟩ := hasAntiperiodicMainCondition_iff_norm.mp hmain
  obtain ⟨C₀, hC₀, hL1⟩ := hillAntiperiodicEigOn_sub_le_rhoOsc ha hq hq0
  obtain ⟨N₀, C₁, hC₁, _, hstep⟩ := unified_pair_asymptotics_step ha hq hq0 hC₀
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hsmall := (Metric.tendsto_nhds.mp hlim) (1 / (3024 * C₁)) (by positivity)
  refine ⟨20 * C₁, by positivity, ?_⟩
  filter_upwards [hc_ev, hL1, heven, hodd, hsmall, eventually_ge_atTop (N₀ + 1)]
    with m hcm hm_L1 hm_even hm_odd hm_sm hmN
  rw [Real.dist_eq, sub_zero] at hm_even hm_odd hm_sm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_ge : N₀ ≤ 2 * m + 1 := by omega
  have hcast_z : ((2 * m + 1 : ℕ) : ℤ) = (2 * m + 1 : ℤ) := by push_cast; rfl
  have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ := norm_pos_iff.mpr hcm
  have hratio : rhoOsc a q (2 * m + 1) / ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) ≤
      1 / (3024 * C₁) := by
    rw [abs_of_nonneg (div_nonneg (rhoOsc_nonneg a q _) (mul_nonneg hm_pos.le hc_pos.le))] at hm_sm
    exact hm_sm.le
  have hE_small : C₁ * rhoOsc a q (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
      ‖fourierCoeffQ a q ((2 * m + 1 : ℕ) : ℤ)‖ / 3024 := by
    rw [hcast_z]
    have h1 : C₁ * rhoOsc a q (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
        C₁ * rhoOsc a q (2 * m + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hC₁.le (rhoOsc_nonneg a q _)) hm_pos
        (by push_cast; linarith)
    have h2 := (div_le_iff₀ (mul_pos hm_pos hc_pos)).mp hratio
    have h3 : C₁ * rhoOsc a q (2 * m + 1) / (m : ℝ) ≤
        ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ / 3024 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3024)]
      have hc1_mul := mul_le_mul_of_nonneg_left h2 hC₁.le
      have halg : C₁ * (1 / (3024 * C₁) * ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖)) =
          (m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ / 3024 := by field_simp [hC₁.ne']
      rw [halg] at hc1_mul
      linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3024)).mp hc1_mul]
    exact h1.trans h3
  have hrad : (Real.pi / a) ^ 2 / 4 ≤
      (Real.pi / a) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / 4 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
    have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
      _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / 4 := by gcongr
  have hpow := neg_one_zpow_antiperiodic_nat m
  have hex₁ : ∃ y₁ y₁', IsTwistedHillEigenpairOn a q
      (hillAntiperiodicEigOn a q (2 * m) : ℂ) ((-1 : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ)) y₁ y₁' ∧
      innerOn a y₁ y₁ = 1 := by
    rw [hpow]; exact exists_normalized_antiperiodic_eigenpairOn ha hq (2 * m)
  have hex₂ : ∃ y₂ y₂', IsTwistedHillEigenpairOn a q
      (hillAntiperiodicEigOn a q (2 * m + 1) : ℂ) ((-1 : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ)) y₂ y₂' ∧
      innerOn a y₂ y₂ = 1 := by
    rw [hpow]; exact exists_normalized_antiperiodic_eigenpairOn ha hq (2 * m + 1)
  have hdeg : hillAntiperiodicEigOn a q (2 * m) = hillAntiperiodicEigOn a q (2 * m + 1) →
      ∃ z₁ z₁' z₂ z₂',
        IsTwistedHillEigenpairOn a q (hillAntiperiodicEigOn a q (2 * m) : ℂ)
          ((-1 : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ)) z₁ z₁' ∧
        IsTwistedHillEigenpairOn a q (hillAntiperiodicEigOn a q (2 * m) : ℂ)
          ((-1 : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ)) z₂ z₂' ∧
        innerOn a z₁ z₁ = 1 ∧ innerOn a z₂ z₂ = 1 ∧ innerOn a z₁ z₂ = 0 := fun heq ↦ by
    rw [hpow]
    exact (exists_two_orthonormal_antiperiodic_eigenpairsOn_iff ha hq _).mp
      ((hillAntiperiodicEigOn_even_eq_odd_iff_hillFundMat ha hq m).mp heq)
  obtain ⟨hno₁, hno₂, hlt₁₂, ht₁, ht₂, _⟩ :=
    hstep hN_ge (hillAntiperiodicEigOn_even_le_odd ha hq m) (by rwa [hcast_z]) hE_small
      hm_L1.1 hm_L1.2 (hm_even.le.trans hrad) (hm_odd.le.trans hrad) hex₁ hex₂ hdeg
  rw [hpow] at hno₁ hno₂
  rw [hcast_z] at ht₁ ht₂
  have hdiv_le : 20 * C₁ * rhoOsc a q (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
      20 * C₁ * rhoOsc a q (2 * m + 1) / (m : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by positivity) (rhoOsc_nonneg a q _)) hm_pos
      (by push_cast; linarith)
  exact ⟨hlt₁₂, hillAntiperiodicEigOn_odd_lt_even_succ ha hq m,
    fun hM ↦ hno₁ ((exists_two_orthonormal_antiperiodic_eigenpairsOn_iff ha hq _).mp hM),
    fun hM ↦ hno₂ ((exists_two_orthonormal_antiperiodic_eigenpairsOn_iff ha hq _).mp hM),
    ht₁.trans hdiv_le, ht₂.trans hdiv_le⟩

/-- Eventual algebraic and geometric simplicity of the entire antiperiodic eigenvalue sequence `μ_n`
under `HasAntiperiodicMainCondition a q` (**Section 4 Remark 1**). -/
theorem antiperiodic_eigenvalues_eventually_simple {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasAntiperiodicMainCondition a q) :
    ∀ᶠ n : ℕ in atTop,
      hillAntiperiodicEigOn a q n < hillAntiperiodicEigOn a q (n + 1) ∧
        ODE.hillFundMat (qScaled a q) (a ^ 2 * hillAntiperiodicEigOn a q n) 1 ≠ -1 := by
  obtain ⟨_, _, hev⟩ := main_theorem_antiperiodic ha hq hq0 hmain
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  rw [eventually_atTop]
  refine ⟨2 * M₀, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨hlt, _, hM1, _⟩ := hM₀ m (by omega)
    exact ⟨hlt, hM1⟩
  · obtain ⟨_, hlt, _, hM2, _⟩ := hM₀ m (by omega)
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    exact ⟨hlt, hM2⟩

/-- Master `O(ρ(m) m⁻¹)` bound on the periodic instability-interval width `ℓ_{2m+2}` under
`HasMainCondition a q`: `|ℓ_{2m+2} - 2 ‖c_{2m+2}‖| ≤ C * ρ(2m+2) / m`. -/
theorem hillGapLengthOn_even_sub_two_norm_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖| ≤
        C * rhoOsc a q (2 * m + 2) / (m : ℝ) := by
  obtain ⟨C, hC, hev⟩ := periodic_eigenvalues_titchmarsh_asymptotics ha hq hq0 hmain
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hev] with m ⟨ht₁, ht₂⟩
  rw [hillGapLengthOn_even]
  set E₀ : ℝ := (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2
  set c : ℝ := ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖
  have hid : hillPeriodicEigOn a q (2 * m + 2) - hillPeriodicEigOn a q (2 * m + 1) - 2 * c =
      (hillPeriodicEigOn a q (2 * m + 2) - (E₀ + c)) -
        (hillPeriodicEigOn a q (2 * m + 1) - (E₀ - c)) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (by
    linarith [ht₁, ht₂, show (2 * C) * rhoOsc a q (2 * m + 2) / (m : ℝ) =
      2 * (C * rhoOsc a q (2 * m + 2) / (m : ℝ)) by ring])

/-- **Section 4 Remark 2 repaired first formula (`main.tex:563`)**: under `HasMainCondition a q`,
`ℓ_{2m+2} = 2 ‖c_{2m+2}‖ (1 + o(1))`, i.e. `ℓ_{2m+2} / ‖c_{2m+2}‖ → 2` and there exists `r_m → 0`
with `ℓ_{2m+2} = 2 ‖c_{2m+2}‖ (1 + r_m)` eventually. -/
theorem hillGapLengthOn_even_asymp_of_mainCondition {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasMainCondition a q) :
    Tendsto (fun m : ℕ ↦
        hillGapLengthOn a q (2 * m + 2) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) atTop (𝓝 2) ∧
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        hillGapLengthOn a q (2 * m + 2) =
          2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ * (1 + r m) := by
  obtain ⟨hc_ev, hlim⟩ := hasMainCondition_iff_norm.mp hmain
  obtain ⟨C, hC, hgap⟩ := hillGapLengthOn_even_sub_two_norm_le ha hq hq0 hmain
  have hdiv_zero : Tendsto (fun m : ℕ ↦
      (hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) /
        ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hlim.const_mul C)
    filter_upwards [hc_ev, hgap, eventually_gt_atTop 0] with m hcm hgm hm0
    have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ := norm_pos_iff.mpr hcm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc_pos]
    calc |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖| /
            ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖
        ≤ (C * rhoOsc a q (2 * m + 2) / (m : ℝ)) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ :=
          div_le_div_of_nonneg_right hgm hc_pos.le
      _ = C * (rhoOsc a q (2 * m + 2) / ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖)) := by
          field_simp [hm_pos.ne', hc_pos.ne']
  have hratio : Tendsto (fun m : ℕ ↦
      hillGapLengthOn a q (2 * m + 2) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) atTop (𝓝 2) := by
    have hadd := hdiv_zero.add (tendsto_const_nhds (x := (2 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hc_ev] with m hcm
    have hc_ne : ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≠ 0 := norm_ne_zero_iff.mpr hcm
    field_simp [hc_ne]
    ring
  refine ⟨hratio, fun m ↦ hillGapLengthOn a q (2 * m + 2) /
      (2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) - 1, ?_, ?_⟩
  · have hhalf : Tendsto (fun m : ℕ ↦
        (hillGapLengthOn a q (2 * m + 2) / ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖) / 2 - 1)
        atTop (𝓝 (2 / 2 - 1)) := (hratio.div_const 2).sub (tendsto_const_nhds (x := 1))
    rw [show (2 : ℝ) / 2 - 1 = 0 by ring] at hhalf
    exact hhalf.congr fun m ↦ by ring
  · filter_upwards [hc_ev] with m hcm
    have hc_ne : 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ ≠ 0 :=
      mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hcm)
    field_simp [hc_ne]
    ring

/-- **Section 4 Remark 2 repaired second formula (`main.tex:564`)**: under condition Eq. (1.6)
(`HasConditionC1 a q`), `ℓ_{2m+2} = 2 ‖c_{2m+2}‖ (1 + O(m⁻¹))`. -/
theorem hillGapLengthOn_even_asymp_of_conditionC1 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc1 : HasConditionC1 a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖| ≤
        C * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / (m : ℝ) := by
  obtain ⟨C₀, hC₀, hgap⟩ := hillGapLengthOn_even_sub_two_norm_le ha hq hq0 hc1.hasMainCondition
  rw [hasConditionC1_def, asympSim_def] at hc1
  obtain ⟨c₁, _, hc₁_pos, _, hv, hbd⟩ := hc1
  refine ⟨C₀ / c₁, by positivity, ?_⟩
  filter_upwards [hgap, hv, hbd, eventually_gt_atTop 0] with m hgm hm hm_bd hm0
  have hnorm_v : ‖(rhoOsc a q (2 * m + 2) : ℂ)‖ = rhoOsc a q (2 * m + 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (rhoOsc_nonneg a q _)]
  rw [hnorm_v] at hm_bd
  have hr_pos : 0 < rhoOsc a q (2 * m + 2) :=
    lt_of_le_of_ne (rhoOsc_nonneg a q _) (fun heq ↦ hm (by simp [← heq]))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hr_le : rhoOsc a q (2 * m + 2) ≤ ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / c₁ :=
    ((lt_div_iff₀ hc₁_pos).mpr (by linarith [(lt_div_iff₀ hr_pos).mp hm_bd.1])).le
  calc |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖|
      ≤ C₀ * rhoOsc a q (2 * m + 2) / (m : ℝ) := hgm
    _ ≤ C₀ * (‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / c₁) / (m : ℝ) := by gcongr
    _ = (C₀ / c₁) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / (m : ℝ) := by ring

/-- **Section 4 Remark 2 repaired third formula (`main.tex:566`)**: under condition Eq. (1.7)
(`HasConditionC2 a q`), `ℓ_{2m+2} = 2 ‖c_{2m+2}‖ (1 + O(ρ(m)))`. -/
theorem hillGapLengthOn_even_asymp_of_conditionC2 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hc2 : HasConditionC2 a q) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖| ≤
        C * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ * rhoOsc a q (2 * m + 2) := by
  obtain ⟨C₀, hC₀, hgap⟩ :=
    hillGapLengthOn_even_sub_two_norm_le ha hq hq0 (hc2.hasMainCondition ha hq)
  rw [hasConditionC2_def] at hc2
  obtain ⟨ε, hε, hbd⟩ := hc2
  refine ⟨C₀ / ε, by positivity, ?_⟩
  filter_upwards [hgap, hbd, eventually_gt_atTop 0] with m hgm hm_bd hm0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hinv_le : (m : ℝ)⁻¹ ≤ ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / ε := by
    rw [le_div_iff₀ hε]
    linarith [hm_bd]
  calc |hillGapLengthOn a q (2 * m + 2) - 2 * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖|
      ≤ C₀ * rhoOsc a q (2 * m + 2) / (m : ℝ) := hgm
    _ = C₀ * rhoOsc a q (2 * m + 2) * (m : ℝ)⁻¹ := by ring
    _ ≤ C₀ * rhoOsc a q (2 * m + 2) * (‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ / ε) := by
        gcongr; exact mul_nonneg hC₀.le (rhoOsc_nonneg a q _)
    _ = (C₀ / ε) * ‖fourierCoeffQ a q (2 * m + 2 : ℤ)‖ * rhoOsc a q (2 * m + 2) := by ring

/-- Odd instability-interval width asymptotics `ℓ_{2m+1} = 2 ‖c_{2m+1}‖ (1 + o(1))` under
`HasAntiperiodicMainCondition a q` (**Section 4 Remarks 1–2**). -/
theorem hillGapLengthOn_odd_asymp_of_antiperiodicMainCondition {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    (hmain : HasAntiperiodicMainCondition a q) :
    Tendsto (fun m : ℕ ↦
        hillGapLengthOn a q (2 * m + 1) / ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) atTop (𝓝 2) ∧
      ∃ C > 0, ∀ᶠ m : ℕ in atTop,
        |hillGapLengthOn a q (2 * m + 1) - 2 * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖| ≤
          C * rhoOsc a q (2 * m + 1) / (m : ℝ) := by
  obtain ⟨hc_ev, hlim⟩ := hasAntiperiodicMainCondition_iff_norm.mp hmain
  obtain ⟨C, hC, hev⟩ := main_theorem_antiperiodic ha hq hq0 hmain
  have hgap : ∀ᶠ m : ℕ in atTop,
      |hillGapLengthOn a q (2 * m + 1) - 2 * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖| ≤
        (2 * C) * rhoOsc a q (2 * m + 1) / (m : ℝ) := by
    filter_upwards [hev] with m hm
    rw [hillGapLengthOn_odd]
    set E₀ : ℝ := (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2
    set c : ℝ := ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖
    have hid : hillAntiperiodicEigOn a q (2 * m + 1) - hillAntiperiodicEigOn a q (2 * m) - 2 * c =
        (hillAntiperiodicEigOn a q (2 * m + 1) - (E₀ + c)) -
          (hillAntiperiodicEigOn a q (2 * m) - (E₀ - c)) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by
      linarith [hm.2.2.2.2.1, hm.2.2.2.2.2, show (2 * C) * rhoOsc a q (2 * m + 1) / (m : ℝ) =
        2 * (C * rhoOsc a q (2 * m + 1) / (m : ℝ)) by ring])
  have hdiv_zero : Tendsto (fun m : ℕ ↦
      (hillGapLengthOn a q (2 * m + 1) - 2 * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) /
        ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hlim.const_mul (2 * C))
    filter_upwards [hc_ev, hgap, eventually_gt_atTop 0] with m hcm hgm hm0
    have hc_pos : 0 < ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ := norm_pos_iff.mpr hcm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc_pos]
    calc |hillGapLengthOn a q (2 * m + 1) - 2 * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖| /
            ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖
        ≤ ((2 * C) * rhoOsc a q (2 * m + 1) / (m : ℝ)) / ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ :=
          div_le_div_of_nonneg_right hgm hc_pos.le
      _ = (2 * C) * (rhoOsc a q (2 * m + 1) /
            ((m : ℝ) * ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖)) := by
          field_simp [hm_pos.ne', hc_pos.ne']
  have hratio : Tendsto (fun m : ℕ ↦
      hillGapLengthOn a q (2 * m + 1) / ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖) atTop (𝓝 2) := by
    have hadd := hdiv_zero.add (tendsto_const_nhds (x := (2 : ℝ)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hc_ev] with m hcm
    have hc_ne : ‖fourierCoeffQ a q (2 * m + 1 : ℤ)‖ ≠ 0 := norm_ne_zero_iff.mpr hcm
    field_simp [hc_ne]
    ring
  exact ⟨hratio, 2 * C, by positivity, hgap⟩

end RemarksAntiperiodicAndGaps

end Papers.arxiv_1407_4994
