module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1406_2233.SubarcNodes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1406_2233.RootDiscrepancy
import Papers.arxiv_1406_2233.SubarcFarRoots
import Papers.arxiv_1406_2233.SubarcNearRoots

/-!
# Subarc Logarithmic Quadrature Sieve (Lemma 3.6)

This module proves Lemma 3.6 from Section 3 of Tamás Erdélyi, *The Mahler measure of the
Rudin-Shapiro polynomials* (`main.tex`, `arXiv:1406.2233v1`,
lines 295–315) by combining the Erdős–Turán subarc root discrepancy estimate (`RootDiscrepancy`)
with the near-root (`SubarcNearRoots`) and far-root (`SubarcFarRoots`) excess bounds across
dyadic angular shells:

- `exists_subarc_log_quadrature_bound`: general `0..μ` subarc logarithmic quadrature sieve with
  the sharp boundary sup-norm term `(θ₁ - ω₁) log ‖P‖_{∂D}` (`subarcWeight`, `subarcSieveError`,
  `meshSubarc`, `θExt`).
- `subarc_log_quadrature_bound_of_circleSupNorm_le_one`: literal Lemma 3.6 for `‖P‖_{∂D} ≤ 1`.
- `subarc_log_quadrature_bound_Icc_one`: unconditional interior-node (`1..μ`) subarc logarithmic
  quadrature sieve for every polynomial `P : ℂ[X]` without assuming `‖P‖_{∂D} ≤ 1`.
- `not_forall_subarc_log_quadrature_Icc_zero`: counterexample showing that the literal `0..μ`
  inequality of Lemma 3.6 fails for polynomials with `‖P‖_{∂D} > 1` when the
  `(θ₁ - ω₁) log ‖P‖_{∂D}` term is omitted.
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

private lemma multiset_sum_le_card_mul (M : Multiset ℂ) (f : ℂ → ℝ) (B : ℝ)
    (hB : ∀ r ∈ M, f r ≤ B) : (M.map f).sum ≤ (M.card : ℝ) * B := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := hB a (Multiset.mem_cons_self _ _)
    have ht := ih fun r hr ↦ hB r (Multiset.mem_cons_of_mem hr)
    linarith

private lemma sum_roots_excess_le {N μ : ℕ} (hN : 1 ≤ N) (hμ : 1 ≤ μ) {ω₁ ω₂ : ℝ}
    (hω₁ : ω₁ < ω₂) {θ : ℕ → ℝ} (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1) (hdeg : Q.natDegree ≤ N)
    (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0) (excess : ℂ → ℝ)
    (hnear : ∀ r ∈ Q.roots,
      distSubarc r.arg ω₁ ω₂ (meshSubarc ω₁ ω₂ θ μ) ≤ 2 * meshSubarc ω₁ ω₂ θ μ →
        excess r ≤ 30 * meshSubarc ω₁ ω₂ θ μ)
    (hfar : ∀ r ∈ Q.roots,
      2 * meshSubarc ω₁ ω₂ θ μ < distSubarc r.arg ω₁ ω₂ (meshSubarc ω₁ ω₂ θ μ) →
        excess r ≤
          12 * (meshSubarc ω₁ ω₂ θ μ ^ 2 / distSubarc r.arg ω₁ ω₂ (meshSubarc ω₁ ω₂ θ μ))) :
    (Q.roots.map excess).sum ≤
      1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
        (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) := by
  set δ := meshSubarc ω₁ ω₂ θ μ
  set L := ω₂ - ω₁
  set R := ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))
  have ⟨hδ0, hδ_L, hδ_half⟩ := meshSubarc_pos_and_le hμ hω₁ hθ hθ_lo hθ_hi hmesh
  have hδ_pi : δ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hR_ge2 : 2 ≤ R := two_le_ratio_of_circleSupNorm_one hN hQ_sup hdeg hcoeff
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hinvδ_ge2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlogδ_ge : 1 / 2 ≤ Real.log (1 / δ) := by
    have h1 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) hinvδ_ge2
    linarith [Real.log_two_gt_d9]
  have hlogδ_pos : 0 < Real.log (1 / δ) := by linarith
  let S : ℕ := Nat.clog 2 (Nat.ceil (Real.pi / δ)) + 1
  have hpi_le_2S : Real.pi ≤ (2 : ℝ) ^ S * δ := by
    have hceil : Real.pi / δ ≤ (Nat.ceil (Real.pi / δ) : ℝ) := Nat.le_ceil _
    have hclog : (Nat.ceil (Real.pi / δ) : ℝ) ≤ (2 : ℝ) ^ S := by
      exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [div_le_iff₀ hδ0] at hceil
    exact hceil.trans (mul_le_mul_of_nonneg_right hclog hδ0.le)
  let shell : ℕ → Multiset ℂ := fun s ↦
    if s = 0 then Q.roots.filter (fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ 2 * δ)
    else Q.roots.filter (fun r ↦ (2 : ℝ) ^ s * δ < distSubarc r.arg ω₁ ω₂ δ ∧
      distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)
  have hsum_shells : (Q.roots.map excess).sum =
      ∑ s ∈ Finset.range (S + 1), ((shell s).map excess).sum := by
    have hpt : ∀ r ∈ Q.roots, excess r = ∑ s ∈ Finset.range (S + 1),
        if (if s = 0 then distSubarc r.arg ω₁ ω₂ δ ≤ 2 * δ
            else (2 : ℝ) ^ s * δ < distSubarc r.arg ω₁ ω₂ δ ∧
              distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)
        then excess r else 0 := by
      intro r _; set dr := distSubarc r.arg ω₁ ω₂ δ
      have hdr0 : 0 ≤ dr := distSubarc_nonneg _ _ _ _
      have hdr_pi : dr ≤ Real.pi := distSubarc_le_pi _ _ _ _ hω₁ hδ0.le
      by_cases h0 : dr ≤ 2 * δ
      · rw [Finset.sum_eq_single 0]
        · simp [h0]
        · intro s _ hs0
          have hp2 : (2 : ℝ) ≤ (2 : ℝ) ^ s :=
            (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
          have hge : 2 * δ ≤ (2 : ℝ) ^ s * δ := mul_le_mul_of_nonneg_right hp2 hδ0.le
          simp [hs0, show ¬ (2 : ℝ) ^ s * δ < dr by linarith]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ S)) hmem
      · push Not at h0
        let T : Finset ℕ := (Finset.Icc 1 S).filter (fun s ↦ (2 : ℝ) ^ s * δ < dr)
        have hT_ne : T.Nonempty := ⟨1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using h0⟩⟩
        obtain ⟨s₀, hs₀T, hs₀_max⟩ := T.exists_max_image id hT_ne
        rcases Finset.mem_filter.mp hs₀T with ⟨hs₀_icc, hs₀_gt⟩
        rcases Finset.mem_Icc.mp hs₀_icc with ⟨hs₀1, hs₀S⟩
        have hs₀_le : dr ≤ (2 : ℝ) ^ (s₀ + 1) * δ := by
          by_cases hs₀_eq : s₀ = S
          · subst hs₀_eq
            have hpow : (2 : ℝ) ^ S * δ ≤ (2 : ℝ) ^ (S + 1) * δ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ S)) hδ0.le
            exact hdr_pi.trans (hpi_le_2S.trans hpow)
          · by_contra hgt; push Not at hgt
            have hmax := hs₀_max (s₀ + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)
            dsimp at hmax; omega
        rw [Finset.sum_eq_single s₀]
        · simp [show s₀ ≠ 0 by omega, hs₀_gt, hs₀_le]
        · intro s _ hss₀; by_cases hs0 : s = 0
          · subst hs0; simp [show ¬ dr ≤ 2 * δ by linarith]
          · simp only [hs0, ↓reduceIte, ite_eq_right_iff]; rintro ⟨hgt, hle⟩
            by_cases hlt : s < s₀
            · have hp : (2 : ℝ) ^ (s + 1) * δ ≤ (2 : ℝ) ^ s₀ * δ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hδ0.le
              linarith
            · have hp : (2 : ℝ) ^ (s₀ + 1) * δ ≤ (2 : ℝ) ^ s * δ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hδ0.le
              linarith
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hmap_sum : ∀ s : ℕ, ((shell s).map excess).sum =
        (Q.roots.map fun r ↦
          if (if s = 0 then distSubarc r.arg ω₁ ω₂ δ ≤ 2 * δ
              else (2 : ℝ) ^ s * δ < distSubarc r.arg ω₁ ω₂ δ ∧
                distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)
          then excess r else 0).sum := fun s ↦ by
      dsimp [shell]; split_ifs with hs0
      · induction Q.roots using Multiset.induction_on with
        | empty => simp
        | cons a t ih => by_cases ha : distSubarc a.arg ω₁ ω₂ δ ≤ 2 * δ <;> simp [ha, ih]
      · induction Q.roots using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          by_cases ha : (2 : ℝ) ^ s * δ < distSubarc a.arg ω₁ ω₂ δ ∧
              distSubarc a.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ <;> simp [ha, ih]
    simp_rw [hmap_sum]
    have hswap_m : ∀ M : Multiset ℂ,
        (M.map fun r ↦ ∑ s ∈ Finset.range (S + 1),
          if (if s = 0 then distSubarc r.arg ω₁ ω₂ δ ≤ 2 * δ
              else (2 : ℝ) ^ s * δ < distSubarc r.arg ω₁ ω₂ δ ∧
                distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)
          then excess r else 0).sum =
        ∑ s ∈ Finset.range (S + 1), (M.map fun r ↦
          if (if s = 0 then distSubarc r.arg ω₁ ω₂ δ ≤ 2 * δ
              else (2 : ℝ) ^ s * δ < distSubarc r.arg ω₁ ω₂ δ ∧
                distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)
          then excess r else 0).sum := by
      intro M; induction M using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, Finset.sum_add_distrib]
    rw [← hswap_m]; exact congrArg Multiset.sum (Multiset.map_congr rfl hpt)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_pos : 0 < L := sub_pos.mpr hω₁
  have hshell0 : ((shell 0).map excess).sum ≤
      30 * L * (N : ℝ) * δ +
        960 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by
    have hsum0 := multiset_sum_le_card_mul (shell 0) excess (30 * δ) fun r hr ↦ by
      dsimp [shell] at hr; simp only [Multiset.mem_filter] at hr
      exact hnear r hr.1 hr.2
    have hcard0 : ((shell 0).card : ℝ) ≤
        ((L + δ + 2 * (2 * δ)) / (2 * Real.pi)) * (N : ℝ) +
          16 * Real.sqrt ((N : ℝ) * Real.log R) := by
      dsimp [shell]
      simpa [L, R] using card_roots_distSubarc_le hN hQ_sup hdeg hcoeff hω₁ hδ0.le (by positivity)
    have hcoef0 : (L + δ + 2 * (2 * δ)) / (2 * Real.pi) ≤ L := by
      rw [div_le_iff₀ Real.two_pi_pos]
      have h6L : 6 * L ≤ L * (2 * Real.pi) := by
        calc 6 * L = L * (2 * 3) := by ring
          _ ≤ L * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
      linarith [show 5 * δ ≤ 5 * L by linarith]
    have h1 : ((shell 0).card : ℝ) * (30 * δ) ≤
        30 * L * (N : ℝ) * δ + 480 * Real.sqrt ((N : ℝ) * Real.log R) * δ := by
      calc ((shell 0).card : ℝ) * (30 * δ)
        _ ≤ (((L + δ + 2 * (2 * δ)) / (2 * Real.pi)) * (N : ℝ) +
              16 * Real.sqrt ((N : ℝ) * Real.log R)) * (30 * δ) :=
          mul_le_mul_of_nonneg_right hcard0 (by positivity)
        _ ≤ (L * (N : ℝ) + 16 * Real.sqrt ((N : ℝ) * Real.log R)) * (30 * δ) :=
          mul_le_mul_of_nonneg_right
            (add_le_add_left (mul_le_mul_of_nonneg_right hcoef0 hN_pos.le) _) (by positivity)
        _ = 30 * L * (N : ℝ) * δ + 480 * Real.sqrt ((N : ℝ) * Real.log R) * δ := by ring
    have h2 : 480 * Real.sqrt ((N : ℝ) * Real.log R) * δ ≤
        960 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by
      have hsq_nn : 0 ≤ Real.sqrt ((N : ℝ) * Real.log R) := Real.sqrt_nonneg _
      calc 480 * Real.sqrt ((N : ℝ) * Real.log R) * δ
        _ = 960 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * (1 / 2)) := by ring
        _ ≤ 960 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogδ_ge hδ0.le) (by positivity)
    linarith
  have hS_le : (S : ℝ) ≤ 14 * Real.log (1 / δ) := by
    have hceil_gt1 : 1 < Nat.ceil (Real.pi / δ) := by
      have h2_le : (2 : ℝ) ≤ Real.pi / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      exact_mod_cast (show (1 : ℝ) < (Nat.ceil (Real.pi / δ) : ℝ) by
        linarith [Nat.le_ceil (Real.pi / δ)])
    have hclog_pos : 1 ≤ Nat.clog 2 (Nat.ceil (Real.pi / δ)) := Nat.clog_pos (by decide) hceil_gt1
    have hpow_lt : (2 : ℝ) ^ (S - 2) < Real.pi / δ + 1 := by
      have h1 : 2 ^ (Nat.clog 2 (Nat.ceil (Real.pi / δ)) - 1) < Nat.ceil (Real.pi / δ) :=
        Nat.pow_pred_clog_lt_self 2 (by omega)
      have h3 : ((2 : ℕ) ^ (Nat.clog 2 (Nat.ceil (Real.pi / δ)) - 1) : ℝ) = (2 : ℝ) ^ (S - 2) := by
        dsimp [S]; push_cast; congr 1
      rw [← h3]
      exact (by exact_mod_cast h1 :
        ((2 : ℕ) ^ (Nat.clog 2 (Nat.ceil (Real.pi / δ)) - 1) : ℝ) <
          (Nat.ceil (Real.pi / δ) : ℝ)).trans
        (Nat.ceil_lt_add_one (by positivity))
    have hpow_le4 : (2 : ℝ) ^ (S - 2) ≤ 4 / δ := by
      have h1 : Real.pi / δ + 1 ≤ 4 / δ := by
        rw [div_add_one hδ0.ne', div_le_div_iff₀ hδ0 hδ0]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hδ0.le
      linarith
    have h2_ge_e : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      by_contra hgt; push Not at hgt
      have hlt4 : 4 < Real.exp (1 / 2 : ℝ) ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ < Real.exp (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hlog_pow : ((S - 2 : ℕ) : ℝ) * (1 / 2) ≤ Real.log 4 + Real.log (1 / δ) := by
      have h1 : Real.exp (((S - 2 : ℕ) : ℝ) * (1 / 2)) ≤ 4 / δ := by
        calc Real.exp (((S - 2 : ℕ) : ℝ) * (1 / 2))
          _ = Real.exp (1 / 2 : ℝ) ^ (S - 2) := by rw [← Real.exp_nat_mul]
          _ ≤ (2 : ℝ) ^ (S - 2) := pow_le_pow_left₀ (Real.exp_pos _).le h2_ge_e (S - 2)
          _ ≤ 4 / δ := hpow_le4
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, Real.log_div (by norm_num) hδ0.ne'] at h2
      have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      dsimp [δ] at hlog_inv h2
      linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        _ = Real.exp 2 := hsq.symm
    have hS2 : ((S - 2 : ℕ) : ℝ) = (S : ℝ) - 2 := Nat.cast_sub (by dsimp [S]; omega)
    rw [hS2] at hlog_pow; linarith
  have hshells_pos : ∑ s ∈ Finset.Icc 1 S, ((shell s).map excess).sum ≤
      6 * L * (N : ℝ) * δ + 336 * (N : ℝ) * δ ^ 2 * Real.log (1 / δ) +
        400 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by
    have hterm_s : ∀ s ∈ Finset.Icc 1 S,
        ((shell s).map excess).sum ≤
          (6 * L * (N : ℝ) * δ * (1 / 2) ^ s + 24 * (N : ℝ) * δ ^ 2) +
          192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * (1 / 2) ^ s := by
      intro s hs; have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hpts : ∀ r ∈ shell s, excess r ≤ 12 * (δ / (2 : ℝ) ^ s) := by
        intro r hr; dsimp [shell] at hr
        simp only [show s ≠ 0 by omega, ↓reduceIte, Multiset.mem_filter] at hr
        have hp2 : (2 : ℝ) ≤ (2 : ℝ) ^ s :=
          (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hs1)
        have hfar_r : 2 * δ < distSubarc r.arg ω₁ ω₂ δ :=
          (mul_le_mul_of_nonneg_right hp2 hδ0.le).trans_lt hr.2.1
        refine (hfar r hr.1 hfar_r).trans ?_
        have hdiv_eq : δ ^ 2 / ((2 : ℝ) ^ s * δ) = δ / (2 : ℝ) ^ s := by
          rw [sq, mul_div_mul_right _ _ hδ0.ne']
        rw [← hdiv_eq]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hr.2.1.le) (by norm_num)
      have hsums := multiset_sum_le_card_mul (shell s) excess (12 * (δ / (2 : ℝ) ^ s)) hpts
      have hdiv_pow : δ / (2 : ℝ) ^ s = δ * (1 / 2) ^ s := by rw [one_div, inv_pow, div_eq_mul_inv]
      have hcards : ((shell s).card : ℝ) ≤
          ((L + δ + 2 * ((2 : ℝ) ^ (s + 1) * δ)) / (2 * Real.pi)) * (N : ℝ) +
            16 * Real.sqrt ((N : ℝ) * Real.log R) := by
        have hc1_nat : (shell s).card ≤
            (Q.roots.filter
              (fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)).card := by
          dsimp [shell]; simp only [show s ≠ 0 by omega, ↓reduceIte]
          refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun r ↦ ?_)
          rw [Multiset.count_filter, Multiset.count_filter]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact False.elim (h2 h1.2)
          · exact Nat.zero_le _
          · exact le_rfl
        have hc1 : ((shell s).card : ℝ) ≤
            ((Q.roots.filter
              (fun r ↦ distSubarc r.arg ω₁ ω₂ δ ≤ (2 : ℝ) ^ (s + 1) * δ)).card : ℝ) := by
          exact_mod_cast hc1_nat
        simpa [L, R] using hc1.trans
          (card_roots_distSubarc_le hN hQ_sup hdeg hcoeff hω₁ hδ0.le (by positivity))
      have h1 : ((L + δ + 2 * ((2 : ℝ) ^ (s + 1) * δ)) / (2 * Real.pi)) * (N : ℝ) *
            (12 * (δ / (2 : ℝ) ^ s)) ≤
          6 * L * (N : ℝ) * δ * (1 / 2) ^ s + 24 * (N : ℝ) * δ ^ 2 := by
        have hid : ((L + δ + 2 * ((2 : ℝ) ^ (s + 1) * δ)) / (2 * Real.pi)) * (N : ℝ) *
              (12 * (δ / (2 : ℝ) ^ s)) =
            ((6 / Real.pi) * (L + δ)) * ((N : ℝ) * δ * (1 / 2) ^ s) +
              (24 / Real.pi) * ((N : ℝ) * δ ^ 2) := by
          rw [pow_succ, hdiv_pow, one_div, inv_pow]; have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, h2s]; ring
        rw [hid]
        have hc1 : (6 / Real.pi) * (L + δ) ≤ 6 * L := by
          rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
          calc 6 * (L + δ) ≤ 6 * (2 * L) := by linarith
            _ = 12 * L := by ring
            _ ≤ 6 * L * Real.pi := by
              calc 12 * L = L * (2 * 6) := by ring
                _ ≤ L * (2 * (3 * Real.pi)) := mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
                _ = 6 * L * Real.pi := by ring
        have hc2 : 24 / Real.pi ≤ 24 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        calc ((6 / Real.pi) * (L + δ)) * ((N : ℝ) * δ * (1 / 2) ^ s) +
              (24 / Real.pi) * ((N : ℝ) * δ ^ 2)
          _ ≤ (6 * L) * ((N : ℝ) * δ * (1 / 2) ^ s) + 24 * ((N : ℝ) * δ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 (by positivity))
              (mul_le_mul_of_nonneg_right hc2 (by positivity))
          _ = 6 * L * (N : ℝ) * δ * (1 / 2) ^ s + 24 * (N : ℝ) * δ ^ 2 := by ring
      have h2 : 16 * Real.sqrt ((N : ℝ) * Real.log R) * (12 * (δ / (2 : ℝ) ^ s)) =
          192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * (1 / 2) ^ s := by rw [hdiv_pow]; ring
      calc ((shell s).map excess).sum
        _ ≤ ((shell s).card : ℝ) * (12 * (δ / (2 : ℝ) ^ s)) := hsums
        _ ≤ (((L + δ + 2 * ((2 : ℝ) ^ (s + 1) * δ)) / (2 * Real.pi)) * (N : ℝ) +
              16 * Real.sqrt ((N : ℝ) * Real.log R)) * (12 * (δ / (2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_right hcards (by positivity)
        _ = ((L + δ + 2 * ((2 : ℝ) ^ (s + 1) * δ)) / (2 * Real.pi)) * (N : ℝ) *
              (12 * (δ / (2 : ℝ) ^ s)) +
            16 * Real.sqrt ((N : ℝ) * Real.log R) * (12 * (δ / (2 : ℝ) ^ s)) := by ring
        _ ≤ (6 * L * (N : ℝ) * δ * (1 / 2) ^ s + 24 * (N : ℝ) * δ ^ 2) +
            192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * (1 / 2) ^ s := add_le_add h1 h2.le
    refine (Finset.sum_le_sum hterm_s).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hgeom1 : ∑ s ∈ Finset.Icc 1 S, ((1 / 2 : ℝ)) ^ s ≤ 1 := by
      have h1 : ∀ k : ℕ, ∑ s ∈ Finset.Icc 1 (1 + k), ((1 / 2 : ℝ)) ^ s =
          1 - (1 / 2 : ℝ) ^ (1 + k) :=
        fun k ↦ by
          induction k with
          | zero => simp; norm_num
          | succ d ih => rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
      have hS_pos : 1 ≤ S := by dsimp [S]; omega
      rw [show S = 1 + (S - 1) from (Nat.add_sub_of_le hS_pos).symm, h1 (S - 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + (S - 1)) by positivity]
    have h3 : (S : ℝ) * (24 * (N : ℝ) * δ ^ 2) ≤ 336 * (N : ℝ) * δ ^ 2 * Real.log (1 / δ) := by
      calc (S : ℝ) * (24 * (N : ℝ) * δ ^ 2)
        _ ≤ (14 * Real.log (1 / δ)) * (24 * (N : ℝ) * δ ^ 2) :=
          mul_le_mul_of_nonneg_right hS_le (by positivity)
        _ = 336 * (N : ℝ) * δ ^ 2 * Real.log (1 / δ) := by ring
    have h4 : 192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * ∑ s ∈ Finset.Icc 1 S, (1 / 2 : ℝ) ^ s ≤
        400 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by
      have hsq_nn : 0 ≤ Real.sqrt ((N : ℝ) * Real.log R) := Real.sqrt_nonneg _
      calc 192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * ∑ s ∈ Finset.Icc 1 S, (1 / 2 : ℝ) ^ s
        _ ≤ 192 * Real.sqrt ((N : ℝ) * Real.log R) * δ * 1 :=
          mul_le_mul_of_nonneg_left hgeom1 (by positivity)
        _ = 384 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * (1 / 2)) := by ring
        _ ≤ 384 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogδ_ge hδ0.le) (by positivity)
        _ ≤ 400 * Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by
          have hnn : 0 ≤ Real.sqrt ((N : ℝ) * Real.log R) * (δ * Real.log (1 / δ)) := by positivity
          linarith
    have hgeom_mul :
        6 * L * (N : ℝ) * δ * ∑ s ∈ Finset.Icc 1 S, (1 / 2 : ℝ) ^ s ≤ 6 * L * (N : ℝ) * δ :=
      (mul_le_mul_of_nonneg_left hgeom1 (by positivity)).trans_eq (mul_one _)
    linarith
  have hrange : ∑ s ∈ Finset.range (S + 1), ((shell s).map excess).sum =
      ((shell 0).map excess).sum + ∑ s ∈ Finset.Icc 1 S, ((shell s).map excess).sum := by
    rw [Finset.range_eq_Ico]
    have h1 : ∀ k : ℕ, ∑ s ∈ Finset.Ico 0 (k + 1), ((shell s).map excess).sum =
        ((shell 0).map excess).sum + ∑ s ∈ Finset.Icc 1 k, ((shell s).map excess).sum := by
      intro k; induction k with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_Ico_succ_top (Nat.zero_le _),
          Finset.sum_Icc_succ_top (by omega), ih, add_assoc]
    exact h1 S
  rw [hsum_shells, hrange]
  dsimp [L, R] at hshell0 hshells_pos ⊢
  have hsq_nn : 0 ≤ Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) :=
    Real.sqrt_nonneg _
  have h1 : 0 ≤ (ω₂ - ω₁) * (N : ℝ) * δ := by positivity
  have h2 : 0 ≤ (N : ℝ) * δ ^ 2 * Real.log (1 / δ) := by positivity
  have h3 : 0 ≤ Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
      (δ * Real.log (1 / δ)) := by positivity
  have hcomb : ((shell 0).map excess).sum + ∑ s ∈ Finset.Icc 1 S, ((shell s).map excess).sum ≤
      36 * ((ω₂ - ω₁) * (N : ℝ) * δ) +
        336 * ((N : ℝ) * δ ^ 2 * Real.log (1 / δ)) +
        1360 * (Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
          (δ * Real.log (1 / δ))) := by
    have ha : 30 * (ω₂ - ω₁) * (N : ℝ) * δ +
        960 * Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
          (δ * Real.log (1 / δ)) +
        (6 * (ω₂ - ω₁) * (N : ℝ) * δ + 336 * (N : ℝ) * δ ^ 2 * Real.log (1 / δ) +
          400 * Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
            (δ * Real.log (1 / δ))) =
        36 * ((ω₂ - ω₁) * (N : ℝ) * δ) +
          336 * ((N : ℝ) * δ ^ 2 * Real.log (1 / δ)) +
          1360 * (Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
            (δ * Real.log (1 / δ))) := by ring
    exact (add_le_add hshell0 hshells_pos).trans_eq ha
  have hexp : 1400 * ((ω₂ - ω₁) * (N : ℝ) * δ + (N : ℝ) * δ ^ 2 * Real.log (1 / δ) +
      Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
        (δ * Real.log (1 / δ) + δ ^ 2 / (ω₂ - ω₁))) =
      1400 * ((ω₂ - ω₁) * (N : ℝ) * δ) +
        1400 * ((N : ℝ) * δ ^ 2 * Real.log (1 / δ)) +
        1400 * (Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
          (δ * Real.log (1 / δ))) +
        1400 * (Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
          (δ ^ 2 / (ω₂ - ω₁))) := by ring
  have h4 : 0 ≤ Real.sqrt ((N : ℝ) * Real.log (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)))) *
      (δ ^ 2 / (ω₂ - ω₁)) := by positivity
  rw [subarcSieveError_def, hexp]
  linarith [hcomb]

private lemma roots_unitExp_hne_of_eval_ne {P : ℂ[X]} {α : ℕ → ℝ} {A B : ℕ}
    (hne : ∀ j ∈ Finset.Icc A B, P.eval (unitExp (α j)) ≠ 0) :
    ∀ r ∈ P.roots, ∀ j ∈ Finset.Icc A B, unitExp (α j) ≠ r := by
  intro r hr j hj heq
  have hevj := congrArg (Polynomial.eval (unitExp (α j))) (IsAlgClosed.splits P).eq_prod_roots
  rw [eval_mul, eval_multiset_prod,
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩,
      by simp [heq]⟩), mul_zero] at hevj
  exact hne j hj hevj

private lemma intervalIntegral_log_eval_factor {N : ℕ} {Q : ℂ[X]}
    (hQ0 : Q ≠ 0) (hN_ne : Q.coeff N ≠ 0) (hnatDeg : Q.natDegree = N) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, Real.log ‖Q.eval (unitExp t)‖ =
      (b - a) * Real.log ‖Q.coeff N‖ +
        (Q.roots.map fun r ↦ ∫ t in a..b, Real.log ‖unitExp t - r‖).sum := by
  have hint_r : ∀ r : ℂ, IntervalIntegrable (fun t : ℝ ↦ Real.log ‖unitExp t - r‖) volume a b :=
    fun r ↦ by
      have h := intervalIntegrable_log_eval_unitExp (X - C r : ℂ[X]) a b
      simpa only [eval_sub, eval_X, eval_C] using h
  have hae : ∫ t in a..b, Real.log ‖Q.eval (unitExp t)‖ =
      ∫ t in a..b, (Real.log ‖Q.coeff N‖ + (Q.roots.map fun r ↦ Real.log ‖unitExp t - r‖).sum) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards
        [compl_mem_ae_iff.mpr ((finite_unitExp_roots hQ0 a b).countable.measure_zero volume)]
      with t ht hmem
    rw [Set.uIoc_of_le hab] at hmem
    exact log_eval_unitExp_eq hN_ne hnatDeg fun hev0 ↦ ht ⟨Set.Ioc_subset_Icc_self hmem, hev0⟩
  have hint_m : ∀ M : Multiset ℂ,
      IntervalIntegrable (fun t : ℝ ↦ (M.map fun r ↦ Real.log ‖unitExp t - r‖).sum) volume a b :=
    fun M ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons x s' ihs => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hint_r x).add ihs
  have hsum_m : ∀ M : Multiset ℂ,
      ∫ t in a..b, (M.map fun r ↦ Real.log ‖unitExp t - r‖).sum =
        (M.map fun r ↦ ∫ t in a..b, Real.log ‖unitExp t - r‖).sum := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x s' ihs =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [intervalIntegral.integral_add (hint_r x) (hint_m s'), ihs]
  rw [hae, intervalIntegral.integral_add intervalIntegrable_const (hint_m Q.roots),
    intervalIntegral.integral_const, smul_eq_mul, hsum_m]

private lemma subarc_log_quadrature_of_circleSupNorm_eq_one {N μ : ℕ} (hN : 1 ≤ N) (hμ : 1 ≤ μ)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ < ω₂) (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) {θ : ℕ → ℝ}
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1) (hdeg : Q.natDegree ≤ N)
    (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 0 μ, Q.eval (unitExp (θExt ω₁ ω₂ θ μ j)) ≠ 0) :
    ∑ j ∈ Finset.Icc 0 μ,
        subarcWeight ω₁ ω₂ θ μ j * Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ ≤
      (∫ t in ω₁..ω₂, Real.log ‖Q.eval (unitExp t)‖) +
        1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
          (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) := by
  have hN_ne : Q.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hN_ne
  have hnatDeg : Q.natDegree = N := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hN_ne)
  have hθ0_le_ω1 : θExt ω₁ ω₂ θ μ 0 ≤ ω₁ := by rw [θExt_zero]; linarith
  have hθ0_le_θμ : θExt ω₁ ω₂ θ μ 0 ≤ θ μ := by
    rw [← θExt_of_mem_Icc (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]
    exact monotoneOn_θExt hμ hθ hθ_lo hθ_hi ⟨le_rfl, by omega⟩ ⟨Nat.zero_le _, by omega⟩
      (Nat.zero_le _)
  have htail_nonpos : ∫ t in (θExt ω₁ ω₂ θ μ 0)..ω₁, Real.log ‖Q.eval (unitExp t)‖ ≤ 0 := by
    have htail_nonneg : 0 ≤ ∫ t in (θExt ω₁ ω₂ θ μ 0)..ω₁, -Real.log ‖Q.eval (unitExp t)‖ := by
      refine intervalIntegral.integral_nonneg hθ0_le_ω1 fun t _ ↦ neg_nonneg.mpr ?_
      have hev_le : ‖Q.eval (unitExp t)‖ ≤ 1 :=
        hQ_sup ▸ Polynomial.norm_eval_le_circleSupNorm_of_norm_eq_one (norm_unitExp t)
      by_cases hev0 : Q.eval (unitExp t) = 0; · simp [hev0]
      · exact Real.log_nonpos (norm_nonneg _) hev_le
    rw [intervalIntegral.integral_neg] at htail_nonneg
    linarith
  have hint_rel : (∫ t in (θExt ω₁ ω₂ θ μ 0)..(θ μ), Real.log ‖Q.eval (unitExp t)‖) +
      (∫ t in (θ μ)..ω₂, Real.log ‖Q.eval (unitExp t)‖) ≤
      ∫ t in ω₁..ω₂, Real.log ‖Q.eval (unitExp t)‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_eval_unitExp Q _ _) (intervalIntegrable_log_eval_unitExp Q _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_eval_unitExp Q (θExt ω₁ ω₂ θ μ 0) ω₁)
        (intervalIntegrable_log_eval_unitExp Q ω₁ ω₂)]
    linarith
  have hdecomp : ∑ j ∈ Finset.Icc 0 μ,
        subarcWeight ω₁ ω₂ θ μ j * Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ -
      ((∫ t in (θExt ω₁ ω₂ θ μ 0)..(θ μ), Real.log ‖Q.eval (unitExp t)‖) +
        (∫ t in (θ μ)..ω₂, Real.log ‖Q.eval (unitExp t)‖)) =
      (Q.roots.map (subarcRootExcess ω₁ ω₂ θ μ)).sum := by
    have hne_μ : Q.eval (unitExp (θ μ)) ≠ 0 := by
      have h := hne μ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
      rwa [θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at h
    rw [sum_subarcWeight_mul hμ,
      Finset.sum_congr rfl fun j hj ↦ by
        have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [log_eval_unitExp_eq hN_ne hnatDeg
            (hne j (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)),
          log_eval_unitExp_eq hN_ne hnatDeg
            (hne (j + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩))],
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩),
      log_eval_unitExp_eq hN_ne hnatDeg hne_μ,
      intervalIntegral_log_eval_factor hQ0 hN_ne hnatDeg hθ0_le_θμ,
      intervalIntegral_log_eval_factor hQ0 hN_ne hnatDeg hθ_hi]
    have htel := sum_Icc_sub_eq (θExt ω₁ ω₂ θ μ) 0 (μ - 1) (Nat.zero_le _)
    rw [Nat.sub_add_cancel hμ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at htel
    have hsplit_s : ∑ j ∈ Finset.Icc 0 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          ((Real.log ‖Q.coeff N‖ +
              (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum) +
            (Real.log ‖Q.coeff N‖ +
              (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum)) =
        (θ μ - θExt ω₁ ω₂ θ μ 0) * Real.log ‖Q.coeff N‖ +
          (Q.roots.map fun r ↦ ∑ j ∈ Finset.Icc 0 (μ - 1),
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖)).sum := by
      have hterm : ∀ j ∈ Finset.Icc 0 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            ((Real.log ‖Q.coeff N‖ +
                (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum) +
              (Real.log ‖Q.coeff N‖ +
                (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum)) =
          (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) * Real.log ‖Q.coeff N‖ +
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              ((Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum) :=
        fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htel]; congr 1
      induction Q.roots using Multiset.induction_on with
      | empty => simp
      | cons a t' ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hterm_m : ∀ j,
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - a‖ +
                (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - a‖ +
                  (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum)) =
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - a‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - a‖) +
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              ((t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum) :=
          fun j ↦ by ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm_m j, Finset.sum_add_distrib, ih]
    rw [hsplit_s]
    have hsub_m : ∀ M : Multiset ℂ,
        ((M.map fun r ↦ ∑ j ∈ Finset.Icc 0 (μ - 1),
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖)).sum -
          (M.map fun r ↦ ∫ t in (θExt ω₁ ω₂ θ μ 0)..(θ μ), Real.log ‖unitExp t - r‖).sum) +
        ((ω₂ - θ μ) * (M.map fun r ↦ Real.log ‖unitExp (θ μ) - r‖).sum -
          (M.map fun r ↦ ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖).sum) =
        (M.map (subarcRootExcess ω₁ ω₂ θ μ)).sum := fun M ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a t' ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢
        rw [subarcRootExcess_def]
        linarith
    have hfin_m := hsub_m Q.roots; linarith
  have ⟨hδ0, _, hδ_half⟩ := meshSubarc_pos_and_le hμ hω₁ hθ hθ_lo hθ_hi hmesh
  have hδ_pi : meshSubarc ω₁ ω₂ θ μ ≤ Real.pi / 2 := by linarith
  have hroots_ne0 := roots_ne_zero (left_ne_zero_of_mul hcoeff)
  have hroots_hne := roots_unitExp_hne_of_eval_ne hne
  have hroots_le := sum_roots_excess_le hN hμ hω₁ hθ hθ_lo hθ_hi hmesh hQ_sup hdeg hcoeff
    (subarcRootExcess ω₁ ω₂ θ μ)
    (fun r hr _ ↦ subarcRootExcess_le_const_mul_delta hμ hω₂ hθ hθ_lo hθ_hi hδ0 hδ_pi le_rfl r
      (hroots_hne r hr))
    (fun r hr hfar_r ↦ subarcRootExcess_le_const_mul_sq_div hμ hω₂ hθ hθ_lo hθ_hi hδ0 le_rfl r
      (hroots_ne0 r hr) (hroots_hne r hr) hfar_r)
  linarith

private lemma subarc_log_quadrature_Icc_one_of_circleSupNorm_eq_one {N μ : ℕ} (hN : 1 ≤ N)
    (hμ : 1 ≤ μ) {ω₁ ω₂ : ℝ} (hω₁ : ω₁ < ω₂) (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) {θ : ℕ → ℝ}
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    {Q : ℂ[X]} (hQ_sup : Q.circleSupNorm = 1) (hdeg : Q.natDegree ≤ N)
    (hcoeff : Q.coeff 0 * Q.coeff N ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 1 μ, Q.eval (unitExp (θ j)) ≠ 0) :
    ∑ j ∈ Finset.Icc 1 μ,
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) *
          Real.log ‖Q.eval (unitExp (θ j))‖ ≤
      (∫ t in ω₁..ω₂, Real.log ‖Q.eval (unitExp t)‖) +
        1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
          (‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ))) := by
  have hN_ne : Q.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hN_ne
  have hnatDeg : Q.natDegree = N := le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hN_ne)
  have h1μ : θ 1 ≤ θ μ := hθ.monotoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ
  have hne1 := hne 1 (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)
  have hneμ := hne μ (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)
  have hint_split : ∫ t in ω₁..ω₂, Real.log ‖Q.eval (unitExp t)‖ =
      (∫ t in ω₁..(θ 1), Real.log ‖Q.eval (unitExp t)‖) +
        (∫ t in (θ 1)..(θ μ), Real.log ‖Q.eval (unitExp t)‖) +
        (∫ t in (θ μ)..ω₂, Real.log ‖Q.eval (unitExp t)‖) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_eval_unitExp Q ω₁ (θ 1))
        (intervalIntegrable_log_eval_unitExp Q (θ 1) (θ μ)),
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_eval_unitExp Q ω₁ (θ μ))
        (intervalIntegrable_log_eval_unitExp Q (θ μ) ω₂)]
  have hdecomp : ∑ j ∈ Finset.Icc 1 μ,
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) *
          Real.log ‖Q.eval (unitExp (θ j))‖ -
      ((∫ t in ω₁..(θ 1), Real.log ‖Q.eval (unitExp t)‖) +
        (∫ t in (θ 1)..(θ μ), Real.log ‖Q.eval (unitExp t)‖) +
        (∫ t in (θ μ)..ω₂, Real.log ‖Q.eval (unitExp t)‖)) =
      (Q.roots.map (subarcRootExcessIcc1 ω₁ ω₂ θ μ)).sum := by
    rw [sum_subarcWeight_Icc_one_mul hμ (f := fun x ↦ Real.log ‖Q.eval (unitExp x)‖),
      log_eval_unitExp_eq hN_ne hnatDeg hne1, log_eval_unitExp_eq hN_ne hnatDeg hneμ,
      intervalIntegral_log_eval_factor hQ0 hN_ne hnatDeg hθ_lo,
      intervalIntegral_log_eval_factor hQ0 hN_ne hnatDeg h1μ,
      intervalIntegral_log_eval_factor hQ0 hN_ne hnatDeg hθ_hi]
    have htel : ∑ j ∈ Finset.Icc 1 (μ - 1),
        (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) = θ μ - θ 1 := by
      rcases eq_or_lt_of_le hμ with rfl | hμ2; · simp
      · have h := sum_Icc_sub_eq (θExt ω₁ ω₂ θ μ) 1 (μ - 1) (by omega)
        rwa [Nat.sub_add_cancel hμ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩),
          θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at h
    have hsum_eq : ∑ j ∈ Finset.Icc 1 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ +
            Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ (j + 1)))‖) =
        (θ μ - θ 1) * Real.log ‖Q.coeff N‖ +
          (Q.roots.map fun r ↦ ∑ j ∈ Finset.Icc 1 (μ - 1),
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖)).sum := by
      have hterm : ∀ j ∈ Finset.Icc 1 (μ - 1),
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
            (Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ +
              Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ (j + 1)))‖) =
          (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) * Real.log ‖Q.coeff N‖ +
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              ((Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (Q.roots.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum) := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ⟩
        have hj_m : j ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
        have hj1_m : j + 1 ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [θExt_of_mem_Icc hj_m, θExt_of_mem_Icc hj1_m,
          log_eval_unitExp_eq hN_ne hnatDeg (hne j hj_m),
          log_eval_unitExp_eq hN_ne hnatDeg (hne (j + 1) hj1_m),
          ← θExt_of_mem_Icc (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) hj_m,
          ← θExt_of_mem_Icc (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) hj1_m]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htel]; congr 1
      induction Q.roots using Multiset.induction_on with
      | empty => simp
      | cons a t' ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have hterm_m : ∀ j,
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - a‖ +
                (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - a‖ +
                  (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum)) =
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - a‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - a‖) +
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              ((t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖).sum +
                (t'.map fun r ↦ Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖).sum) :=
          fun j ↦ by ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm_m j, Finset.sum_add_distrib, ih]
    rw [hsum_eq]
    have hsub_m : ∀ M : Multiset ℂ,
        ((θ 1 - ω₁) * (M.map fun r ↦ Real.log ‖unitExp (θ 1) - r‖).sum -
          (M.map fun r ↦ ∫ t in ω₁..(θ 1), Real.log ‖unitExp t - r‖).sum) +
        ((M.map fun r ↦ ∑ j ∈ Finset.Icc 1 (μ - 1),
            ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
              (Real.log ‖unitExp (θExt ω₁ ω₂ θ μ j) - r‖ +
                Real.log ‖unitExp (θExt ω₁ ω₂ θ μ (j + 1)) - r‖)).sum -
          (M.map fun r ↦ ∫ t in (θ 1)..(θ μ), Real.log ‖unitExp t - r‖).sum) +
        ((ω₂ - θ μ) * (M.map fun r ↦ Real.log ‖unitExp (θ μ) - r‖).sum -
          (M.map fun r ↦ ∫ t in (θ μ)..ω₂, Real.log ‖unitExp t - r‖).sum) =
        (M.map (subarcRootExcessIcc1 ω₁ ω₂ θ μ)).sum := fun M ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a t' ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢
        rw [subarcRootExcessIcc1_def]
        linarith
    have hfin_m := hsub_m Q.roots; linarith
  have ⟨hδ0, _, hδ_half⟩ := meshSubarc_pos_and_le hμ hω₁ hθ hθ_lo hθ_hi hmesh
  have hδ_pi : meshSubarc ω₁ ω₂ θ μ ≤ Real.pi / 2 := by linarith
  have hroots_ne0 := roots_ne_zero (left_ne_zero_of_mul hcoeff)
  have hroots_hne1 := roots_unitExp_hne_of_eval_ne hne
  have hroots_le := sum_roots_excess_le hN hμ hω₁ hθ hθ_lo hθ_hi hmesh hQ_sup hdeg hcoeff
    (subarcRootExcessIcc1 ω₁ ω₂ θ μ)
    (fun r hr _ ↦ subarcRootExcessIcc1_le_const_mul_delta hμ hω₂ hθ hθ_lo hθ_hi hδ0 hδ_pi le_rfl r
      (hroots_hne1 r hr))
    (fun r hr hfar_r ↦ subarcRootExcessIcc1_le_const_mul_sq_div hμ hω₂ hθ hθ_lo hθ_hi hδ0 le_rfl r
      (hroots_ne0 r hr) (hroots_hne1 r hr) hfar_r)
  rw [hint_split]; linarith

private lemma scaled_poly_props {N : ℕ} (hN : 1 ≤ N) (P : ℂ[X]) (hdeg : P.natDegree ≤ N)
    (hcoeff : P.coeff 0 * P.coeff N ≠ 0) :
    let M : ℝ := P.circleSupNorm
    let Q : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * P
    0 < M ∧ Q.circleSupNorm = 1 ∧ Q.natDegree ≤ N ∧ Q.coeff 0 * Q.coeff N ≠ 0 ∧
      ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)) =
        ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * M ∧
      1 ≤ ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * M := by
  have h0_ne : P.coeff 0 ≠ 0 := left_ne_zero_of_mul hcoeff
  have hN_ne : P.coeff N ≠ 0 := right_ne_zero_of_mul hcoeff
  have hM_pos : 0 < P.circleSupNorm :=
    lt_of_lt_of_le (norm_pos_iff.mpr h0_ne) (P.norm_coeff_le_circleSupNorm 0)
  let M : ℝ := P.circleSupNorm
  let Q : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * P
  have hQ_sup : Q.circleSupNorm = 1 := by
    dsimp [Q]; rw [Polynomial.circleSupNorm_C_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), inv_mul_cancel₀ hM_pos.ne']
  have hQ_deg : Q.natDegree ≤ N := (Polynomial.natDegree_C_mul_le _ _).trans hdeg
  have hQ_coeff : Q.coeff 0 * Q.coeff N ≠ 0 := by
    dsimp [Q]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hMinv : ((M⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')
    exact mul_ne_zero (mul_ne_zero hMinv h0_ne) (mul_ne_zero hMinv hN_ne)
  have hR_eq : ‖Q.coeff 0 * Q.coeff N‖ ^ (-(1 / 2 : ℝ)) =
      ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * M := by
    dsimp [Q]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      show ((M⁻¹ : ℝ) : ℂ) * P.coeff 0 * (((M⁻¹ : ℝ) : ℂ) * P.coeff N) =
        (((M⁻¹) ^ 2 : ℝ) : ℂ) * (P.coeff 0 * P.coeff N) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.mul_rpow (sq_nonneg _) (norm_nonneg _), ← Real.rpow_natCast (M⁻¹) 2,
      ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le),
      show (2 : ℕ) * (-(1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, inv_inv, mul_comm]
  have hR_ge2 := two_le_ratio_of_circleSupNorm_one hN hQ_sup hQ_deg hQ_coeff
  exact ⟨hM_pos, hQ_sup, hQ_deg, hQ_coeff, hR_eq, by linarith⟩

private lemma log_eval_scaled_eq {P : ℂ[X]} {M : ℝ} (hM_pos : 0 < M) {t : ℝ}
    (ht : P.eval (unitExp t) ≠ 0) :
    Real.log ‖P.eval (unitExp t)‖ =
      Real.log M + Real.log ‖(C ((M⁻¹ : ℝ) : ℂ) * P).eval (unitExp t)‖ := by
  have h1 : (C ((M⁻¹ : ℝ) : ℂ) * P).eval (unitExp t) = ((M⁻¹ : ℝ) : ℂ) * P.eval (unitExp t) := by
    simp
  have h2 : ‖P.eval (unitExp t)‖ = M * ‖(C ((M⁻¹ : ℝ) : ℂ) * P).eval (unitExp t)‖ := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  have hQ_ne : (C ((M⁻¹ : ℝ) : ℂ) * P).eval (unitExp t) ≠ 0 := by
    rw [h1]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')) ht
  rw [h2, Real.log_mul hM_pos.ne' (norm_ne_zero_iff.mpr hQ_ne)]

private lemma integral_log_eval_scaled_eq {P : ℂ[X]} (hP0 : P ≠ 0) {M : ℝ} (hM_pos : 0 < M)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ ≤ ω₂) :
    ∫ t in ω₁..ω₂, Real.log ‖P.eval (unitExp t)‖ =
      (ω₂ - ω₁) * Real.log M +
        ∫ t in ω₁..ω₂, Real.log ‖(C ((M⁻¹ : ℝ) : ℂ) * P).eval (unitExp t)‖ := by
  let Q : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * P
  have hae : ∫ t in ω₁..ω₂, Real.log ‖P.eval (unitExp t)‖ =
      ∫ t in ω₁..ω₂, (Real.log M + Real.log ‖Q.eval (unitExp t)‖) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards
        [compl_mem_ae_iff.mpr ((finite_unitExp_roots hP0 ω₁ ω₂).countable.measure_zero volume)]
      with t ht hmem
    rw [Set.uIoc_of_le hω₁] at hmem
    exact log_eval_scaled_eq hM_pos fun hev0 ↦ ht ⟨Set.Ioc_subset_Icc_self hmem, hev0⟩
  rw [hae, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_log_eval_unitExp Q ω₁ ω₂),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma subarc_log_quadrature_bound_1400 {N μ : ℕ} (hN : 1 ≤ N) (hμ : 1 ≤ μ)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ < ω₂) (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) {θ : ℕ → ℝ}
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    (P : ℂ[X]) (hdeg : P.natDegree ≤ N) (hcoeff : P.coeff 0 * P.coeff N ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 0 μ, P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j)) ≠ 0) :
    1 ≤ ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm ∧
    ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
      Real.log ‖P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j))‖ ≤
      (∫ t in ω₁..ω₂, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) +
        (θ 1 - ω₁) * Real.log P.circleSupNorm +
        1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
          (‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm) := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hcoeff
  obtain ⟨hM_pos, hQ_sup, hQ_deg, hQ_coeff, hR_eq, hR_ge1⟩ := scaled_poly_props hN P hdeg hcoeff
  let Q : ℂ[X] := C ((P.circleSupNorm⁻¹ : ℝ) : ℂ) * P
  have hne' : ∀ j ∈ Finset.Icc 0 μ, P.eval (unitExp (θExt ω₁ ω₂ θ μ j)) ≠ 0 := by
    simpa only [unitExp_def] using hne
  have hQ_hne : ∀ j ∈ Finset.Icc 0 μ, Q.eval (unitExp (θExt ω₁ ω₂ θ μ j)) ≠ 0 := fun j hj ↦ by
    dsimp [Q]; rw [eval_mul, eval_C]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')) (hne' j hj)
  have hQ_bound := subarc_log_quadrature_of_circleSupNorm_eq_one hN hμ hω₁ hω₂ hθ hθ_lo hθ_hi
    hmesh hQ_sup hQ_deg hQ_coeff hQ_hne
  rw [hR_eq] at hQ_bound
  have hsum_P : ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
      Real.log ‖P.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ =
      ((ω₂ - ω₁) + (θ 1 - ω₁)) * Real.log P.circleSupNorm +
        ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
          Real.log ‖Q.eval (unitExp (θExt ω₁ ω₂ θ μ j))‖ := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [log_eval_scaled_eq hM_pos (hne' j hj), mul_add],
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_subarcWeight_eq hμ]
  have hint_P := integral_log_eval_scaled_eq hP0 hM_pos hω₁.le
  refine ⟨hR_ge1, ?_⟩
  simp_rw [← unitExp_def]
  linarith

/-- **Subarc logarithmic quadrature sieve** (`main.tex`, Lemma 3.6, general normalization):
there exists an absolute constant `c₃ > 0` such that for every polynomial `P : ℂ[X]` of degree at
most `N` with `P.coeff 0 * P.coeff N ≠ 0` and nonvanishing at `θ_0, …, θ_μ`, letting
`R := ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm`, we have `1 ≤ R` and
`∑_{j=0}^μ ((θ_{j+1} - θ_{j-1}) / 2) log |P(e^{iθ_j})| ≤ ∫_{ω₁}^{ω₂} log |P(e^{it})| dt +
(θ₁ - ω₁) log ‖P‖_{∂D} + c₃ E(N, δ, ω₁, ω₂)`. -/
theorem exists_subarc_log_quadrature_bound :
    ∃ c₃ > 0, ∀ {N μ : ℕ}, 1 ≤ N → 1 ≤ μ → ∀ {ω₁ ω₂ : ℝ}, ω₁ < ω₂ → ω₂ ≤ ω₁ + 2 * Real.pi →
      ∀ {θ : ℕ → ℝ}, StrictMonoOn θ (Set.Icc 1 μ) → ω₁ ≤ θ 1 → θ μ ≤ ω₂ →
      meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2) →
      ∀ (P : ℂ[X]), P.natDegree ≤ N → P.coeff 0 * P.coeff N ≠ 0 →
      (∀ j ∈ Finset.Icc 0 μ, P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j)) ≠ 0) →
      1 ≤ ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm ∧
      ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
        Real.log ‖P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j))‖ ≤
        (∫ t in ω₁..ω₂, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) +
          (θ 1 - ω₁) * Real.log P.circleSupNorm +
          c₃ * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
            (‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm) :=
  ⟨1400, by norm_num, fun {N μ} hN hμ {ω₁ ω₂} hω₁ hω₂ {θ} hθ hθ_lo hθ_hi hmesh P hdeg hcoeff hne ↦
    subarc_log_quadrature_bound_1400 hN hμ hω₁ hω₂ hθ hθ_lo hθ_hi hmesh P hdeg hcoeff hne⟩

/-- **Subarc logarithmic quadrature sieve** (`main.tex`, Lemma 3.6) for polynomials normalized by
`P.circleSupNorm ≤ 1`: the boundary-term `(θ₁ - ω₁) log ‖P‖_{∂D}` is nonpositive and drops out. -/
theorem subarc_log_quadrature_bound_of_circleSupNorm_le_one {N μ : ℕ} (hN : 1 ≤ N) (hμ : 1 ≤ μ)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ < ω₂) (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) {θ : ℕ → ℝ}
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    (P : ℂ[X]) (hdeg : P.natDegree ≤ N) (hcoeff : P.coeff 0 * P.coeff N ≠ 0)
    (hsup : P.circleSupNorm ≤ 1)
    (hne : ∀ j ∈ Finset.Icc 0 μ, P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j)) ≠ 0) :
    1 ≤ ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm ∧
    ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
      Real.log ‖P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j))‖ ≤
      (∫ t in ω₁..ω₂, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) +
        1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
          (‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm) := by
  obtain ⟨hR1, hle⟩ := subarc_log_quadrature_bound_1400 hN hμ hω₁ hω₂ hθ hθ_lo hθ_hi hmesh
    P hdeg hcoeff hne
  have hM_pos : 0 < P.circleSupNorm :=
    lt_of_lt_of_le (norm_pos_iff.mpr (left_ne_zero_of_mul hcoeff)) (P.norm_coeff_le_circleSupNorm 0)
  have hterm0 : (θ 1 - ω₁) * Real.log P.circleSupNorm ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos hM_pos.le hsup)
  exact ⟨hR1, by linarith⟩

/-- **Interior-node subarc logarithmic quadrature sieve** (`j ∈ Finset.Icc 1 μ`): summing over
`j = 1, …, μ` with weights `(θ_{j+1} - θ_{j-1}) / 2` eliminates the `j = 0` boundary node and holds
uniformly for every polynomial `P : ℂ[X]` without assuming `P.circleSupNorm ≤ 1`. -/
theorem subarc_log_quadrature_bound_Icc_one {N μ : ℕ} (hN : 1 ≤ N) (hμ : 1 ≤ μ)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ < ω₂) (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) {θ : ℕ → ℝ}
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2))
    (P : ℂ[X]) (hdeg : P.natDegree ≤ N) (hcoeff : P.coeff 0 * P.coeff N ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 1 μ, P.eval (Complex.exp (Complex.I * θ j)) ≠ 0) :
    1 ≤ ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm ∧
    ∑ j ∈ Finset.Icc 1 μ,
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) *
        Real.log ‖P.eval (Complex.exp (Complex.I * θ j))‖ ≤
      (∫ t in ω₁..ω₂, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) +
        1400 * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
          (‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm) := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hcoeff
  obtain ⟨hM_pos, hQ_sup, hQ_deg, hQ_coeff, hR_eq, hR_ge1⟩ := scaled_poly_props hN P hdeg hcoeff
  let Q : ℂ[X] := C ((P.circleSupNorm⁻¹ : ℝ) : ℂ) * P
  have hne' : ∀ j ∈ Finset.Icc 1 μ, P.eval (unitExp (θ j)) ≠ 0 := by
    simpa only [unitExp_def] using hne
  have hQ_hne : ∀ j ∈ Finset.Icc 1 μ, Q.eval (unitExp (θ j)) ≠ 0 := fun j hj ↦ by
    dsimp [Q]; rw [eval_mul, eval_C]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hM_pos.ne')) (hne' j hj)
  have hQ_bound := subarc_log_quadrature_Icc_one_of_circleSupNorm_eq_one hN hμ hω₁ hω₂ hθ
    hθ_lo hθ_hi hmesh hQ_sup hQ_deg hQ_coeff hQ_hne
  rw [hR_eq] at hQ_bound
  have hsum_P : ∑ j ∈ Finset.Icc 1 μ,
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) *
        Real.log ‖P.eval (unitExp (θ j))‖ =
      (ω₂ - ω₁) * Real.log P.circleSupNorm +
        ∑ j ∈ Finset.Icc 1 μ,
          ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) *
            Real.log ‖Q.eval (unitExp (θ j))‖ := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [log_eval_scaled_eq hM_pos (hne' j hj), mul_add],
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_subarcWeight_Icc_one_eq hμ]
  have hint_P := integral_log_eval_scaled_eq hP0 hM_pos hω₁.le
  refine ⟨hR_ge1, ?_⟩
  simp_rw [← unitExp_def]
  linarith

/-- Counterexample showing that the literal `0..μ` statement of Lemma 3.6 (`main.tex`, lines
298–312) fails without subtracting `(θ₁ - ω₁) log ‖P‖_{∂D}` or assuming `‖P‖_{∂D} ≤ 1`:
on `[0, 2]` with uniform mesh `δ = 1 / 4` (`μ = 8`) and `P(z) = M (z - 2)`, `R = 3 / √2` is
independent of `M`, while the `j = 0` weight `θ₁ - ω₁ = 1 / 8` contributes `(1 / 8) log M` more to
the quadrature sum than to `∫_0^2 log |P(e^{it})| dt`. -/
theorem not_forall_subarc_log_quadrature_Icc_zero :
    ¬ ∃ c₃ > 0, ∀ {N μ : ℕ}, 1 ≤ N → 1 ≤ μ → ∀ {ω₁ ω₂ : ℝ},
      ω₁ < ω₂ → ω₂ ≤ ω₁ + 2 * Real.pi →
      ∀ {θ : ℕ → ℝ}, StrictMonoOn θ (Set.Icc 1 μ) → ω₁ ≤ θ 1 → θ μ ≤ ω₂ →
      meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2) →
      ∀ (P : ℂ[X]), P.natDegree ≤ N → P.coeff 0 * P.coeff N ≠ 0 →
      (∀ j ∈ Finset.Icc 0 μ, P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j)) ≠ 0) →
      ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j *
        Real.log ‖P.eval (Complex.exp (Complex.I * θExt ω₁ ω₂ θ μ j))‖ ≤
        (∫ t in ω₁..ω₂, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) +
          c₃ * subarcSieveError N (meshSubarc ω₁ ω₂ θ μ) ω₁ ω₂
            (‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm) := by
  rintro ⟨c₃, _, hfor⟩
  let θ : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - 1) / 8
  have hθ_mono : StrictMonoOn θ (Set.Icc 1 8) := fun a _ b _ hab ↦ by
    dsimp [θ]; have : (a : ℝ) < b := Nat.cast_lt.mpr hab; linarith
  have hθ_lo : (0 : ℝ) ≤ θ 1 := by norm_num [θ]
  have hθ_hi : θ 8 ≤ (2 : ℝ) := by norm_num [θ]
  have hstep_eq : ∀ j ∈ Finset.Icc 1 9, θExt 0 2 θ 8 j - θExt 0 2 θ 8 (j - 1) = 1 / 4 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj9⟩
    interval_cases j <;> simp only [θExt_def] <;> norm_num [θ]
  have hmesh_eq : meshSubarc 0 2 θ 8 = 1 / 4 := by
    rw [meshSubarc_eq_sup' (by norm_num)]
    refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ (hstep_eq j hj).le) ?_
    have h1 := Finset.le_sup' (fun j ↦ θExt 0 2 θ 8 j - θExt 0 2 θ 8 (j - 1))
      (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩ : 2 ∈ Finset.Icc 1 (8 + 1))
    rw [hstep_eq 2 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)] at h1
    exact h1
  have hmesh_sin : meshSubarc 0 2 θ 8 ≤ (1 / 2) * Real.sin ((2 - 0 : ℝ) / 2) := by
    rw [hmesh_eq, show ((2 - 0 : ℝ) / 2) = 1 by norm_num]
    have hjor : (2 / Real.pi) * 1 ≤ Real.sin 1 :=
      Real.mul_le_sin (by norm_num) (by linarith [Real.two_le_pi])
    have hpi4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    have hinv : 1 / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4.le
    linarith [show (2 / Real.pi) * 1 = 2 * (1 / Real.pi) by ring]
  let E₀ : ℝ := subarcSieveError 1 (meshSubarc 0 2 θ 8) 0 2 (3 / Real.sqrt 2)
  let M : ℝ := Real.exp (8 * (max 0 (c₃ * E₀) + 2 * Real.log 3 + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  let P : ℂ[X] := C (M : ℂ) * (X - C 2)
  have hP_deg : P.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp
  have hP_c0 : P.coeff 0 = -(2 * (M : ℂ)) := by
    dsimp [P]; rw [Polynomial.coeff_C_mul]; simp; ring
  have hP_c1 : P.coeff 1 = (M : ℂ) := by
    dsimp [P]; rw [Polynomial.coeff_C_mul]; simp
  have hP_coeff : P.coeff 0 * P.coeff 1 ≠ 0 := by
    rw [hP_c0, hP_c1]
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hMc)) hMc
  have hX2_sup : (X - C (2 : ℂ)).circleSupNorm = 3 := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.circleSupNorm_le_iff.mpr fun z hz ↦ ?_
      simp only [eval_sub, eval_X, eval_C]
      calc ‖z - 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_sub_le z 2
        _ = 3 := by rw [hz]; norm_num
    · have h1 := Polynomial.norm_eval_le_circleSupNorm_of_norm_eq_one (p := X - C (2 : ℂ))
        (z := -1) (by simp)
      simpa [show (-1 : ℂ) - 2 = -3 by ring] using h1
  have hP_sup : P.circleSupNorm = 3 * M := by
    dsimp [P]; rw [Polynomial.circleSupNorm_C_mul, hX2_sup, Complex.norm_real,
      Real.norm_of_nonneg hM_pos.le]; ring
  have hR_eq : ‖P.coeff 0 * P.coeff 1‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm = 3 / Real.sqrt 2 := by
    rw [hP_c0, hP_c1, hP_sup, show -(2 * (M : ℂ)) * (M : ℂ) = -(((2 * M ^ 2 : ℝ) : ℂ)) by
        push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_pos.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2, hM_pos.ne']
  have hunit_bounds : ∀ t : ℝ, 1 ≤ ‖unitExp t - 2‖ ∧ ‖unitExp t - 2‖ ≤ 3 := fun t ↦ by
    constructor
    · have htri : ‖(2 : ℂ)‖ - ‖unitExp t‖ ≤ ‖unitExp t - 2‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (2 : ℂ) (unitExp t)
      rw [norm_unitExp] at htri; norm_num at htri ⊢; linarith
    · calc ‖unitExp t - 2‖ ≤ ‖unitExp t‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = 3 := by rw [norm_unitExp]; norm_num
  have hP_hne : ∀ j ∈ Finset.Icc 0 8,
      P.eval (Complex.exp (Complex.I * θExt 0 2 θ 8 j)) ≠ 0 := fun j _ ↦ by
    rw [← unitExp_def]; dsimp [P]; rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]
    have hge1 := (hunit_bounds (θExt 0 2 θ 8 j)).1
    have hne_sub : unitExp (θExt 0 2 θ 8 j) - 2 ≠ 0 := norm_pos_iff.mp (by linarith)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne') hne_sub
  have hspec := hfor le_rfl (by norm_num : 1 ≤ 8) (by norm_num : (0 : ℝ) < 2)
    (by linarith [Real.two_le_pi]) hθ_mono hθ_lo hθ_hi hmesh_sin P hP_deg hP_coeff hP_hne
  rw [hR_eq] at hspec
  have hw_nn : ∀ j ∈ Finset.Icc 0 8, 0 ≤ subarcWeight 0 2 θ 8 j := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨_, hj8⟩
    rw [subarcWeight_def]; split_ifs with hj0
    · subst hj0; linarith [hstep_eq 1 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    · have hmono := monotoneOn_θExt (by norm_num : 1 ≤ 8) hθ_mono hθ_lo hθ_hi
        (a := j - 1) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
      linarith
  have hlog_pt_bounds : ∀ t : ℝ,
      Real.log M ≤ Real.log ‖P.eval (unitExp t)‖ ∧
        Real.log ‖P.eval (unitExp t)‖ ≤ Real.log M + Real.log 3 := fun t ↦ by
    obtain ⟨h1, h3⟩ := hunit_bounds t
    have hP_ev : ‖P.eval (unitExp t)‖ = M * ‖unitExp t - 2‖ := by
      dsimp [P]; rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    rw [hP_ev, Real.log_mul hM_pos.ne' (by linarith)]
    exact ⟨by linarith [Real.log_nonneg h1],
      by linarith [Real.log_le_log (by linarith) h3]⟩
  have hlhs_ge : (2 + 1 / 8 : ℝ) * Real.log M ≤
      ∑ j ∈ Finset.Icc 0 8, subarcWeight 0 2 θ 8 j *
        Real.log ‖P.eval (Complex.exp (Complex.I * θExt 0 2 θ 8 j))‖ := by
    have hsum_w : ∑ j ∈ Finset.Icc 0 8, subarcWeight 0 2 θ 8 j = 2 + 1 / 8 := by
      rw [sum_subarcWeight_eq (by norm_num)]; norm_num [θ]
    simp_rw [← unitExp_def]
    calc (2 + 1 / 8 : ℝ) * Real.log M
      _ = ∑ j ∈ Finset.Icc 0 8, subarcWeight 0 2 θ 8 j * Real.log M := by
          rw [← Finset.sum_mul, hsum_w]
      _ ≤ ∑ j ∈ Finset.Icc 0 8, subarcWeight 0 2 θ 8 j *
            Real.log ‖P.eval (unitExp (θExt 0 2 θ 8 j))‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_left (hlog_pt_bounds _).1 (hw_nn j hj)
  have hrhs_le : (∫ t in (0 : ℝ)..2, Real.log ‖P.eval (Complex.exp (Complex.I * t))‖) ≤
      2 * Real.log M + 2 * Real.log 3 := by
    simp_rw [← unitExp_def]
    have hint_P : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖P.eval (unitExp t)‖) volume 0 2 :=
      intervalIntegrable_log_eval_unitExp P 0 2
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) hint_P
      intervalIntegrable_const fun t _ ↦ (hlog_pt_bounds t).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hlogM_eq : Real.log M = 8 * (max 0 (c₃ * E₀) + 2 * Real.log 3 + 1) := by
    dsimp [M]; rw [Real.log_exp]
  have hmax : c₃ * E₀ ≤ max 0 (c₃ * E₀) := le_max_right _ _
  change _ ≤ _ + c₃ * E₀ at hspec
  linarith

end Papers.arxiv_1406_2233
