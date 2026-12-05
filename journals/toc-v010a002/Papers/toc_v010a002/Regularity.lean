module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import Papers.toc_v010a002.RegularityLemmas
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Lemma for Low-Degree Polynomial Threshold Functions (Sections 3.2–3.3 & Theorem 1.1)

Completes Section 3 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`) on top of
`Papers.toc_v010a002.RegularityLemmas`, strictly under standard Lean axioms:

* `Papers.toc_v010a002.lemma_3_10`, `claim_3_12`, `claim_3_13`, `lemma_3_11`, `lemma_3_9`:
  Section 3.2 (small critical index case).
* `Papers.toc_v010a002.lemma_3_14`: Section 3.3 trichotomy.
* `Papers.toc_v010a002.theorem_1_1`: Theorem 1.1 (regularity lemma for degree-`d` PTFs).
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section SmallCriticalIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The amplified regularity parameter `τ' = (200 * d * (log(1/τ) + 1))^d * τ` for Lemma 3.9. -/
@[expose] noncomputable def tauPrime (d : ℕ) (τ : ℝ) : ℝ :=
  (200 * (d : ℝ) * (Real.log (1 / τ) + 1)) ^ d * τ

/-- **Lemma 3.10** (`paper.md:341`): the tail total influence does not drop below its expectation
with probability at least `C^{-d}` over a random restriction fixing `H`. -/
theorem lemma_3_10 {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) (H : Finset ι) :
    constC⁻¹ ^ d ≤
      (dens ({ρ : ι → Bool | ∑ l ∈ Hᶜ, influence l p ≤
        ∑ l ∈ Hᶜ, influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) := by
  classical
  let A : (ι → Bool) → ℝ := fun ρ ↦ ∑ l ∈ Hᶜ, influence l (restrictPoly p H ρ)
  have hAdeg : A ∈ lowDegree ℝ ι (2 * d) := by
    have heq : A = ∑ l ∈ Hᶜ, ∑ S with l ∈ S,
        (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S) ^ 2 := by
      funext ρ
      simp only [A, Finset.sum_apply, Pi.pow_apply, influence_eq_sum_fourierCoeff_sq]
    rw [heq]
    refine sum_mem_lowDegree _ fun l _ ↦ sum_mem_lowDegree _ fun S _ ↦ ?_
    exact pow_mem_lowDegree (fourierCoeff_restrictPoly_mem_lowDegree hp H S) 2
  have hEA : 𝔼 ρ : ι → Bool, A ρ = ∑ l ∈ Hᶜ, influence l p := by
    dsimp [A]
    rw [expect_sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ lemma_3_3 p H (Finset.mem_compl.1 hl)
  let A' : (ι → Bool) → ℝ := fun ρ ↦ A ρ - 𝔼 σ, A σ
  by_cases hA'0 : A' = 0
  · have hall : (Finset.univ.filter fun ρ : ι → Bool ↦
        ∑ l ∈ Hᶜ, influence l p ≤ A ρ) = Finset.univ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h0 : A ρ - 𝔼 σ, A σ = 0 := congrFun hA'0 ρ
      linarith
    rw [hall]
    simp only [dens_univ, NNRat.cast_one]
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_lt_constC.le)
  · have hA'deg : A' ∈ lowDegree ℝ ι (2 * d) :=
      Submodule.sub_mem _ hAdeg (const_mem_lowDegree _ _)
    have hA'mean : 𝔼 ρ, A' ρ = 0 := by
      simp only [A', expect_sub_distrib, Fintype.expect_const, sub_self]
    have h23 := theorem_2_3 hA'deg hA'0 hA'mean
    have hpow : constC0⁻¹ ^ (2 * d) = constC⁻¹ ^ d := by
      rw [constC_eq_sq, inv_pow, inv_pow, pow_mul]
    rw [hpow] at h23
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦
          constC⁻¹ ^ d * lpNorm 2 A' < A' ρ) ⊆
        Finset.univ.filter fun ρ : ι → Bool ↦ ∑ l ∈ Hᶜ, influence l p ≤ A ρ := by
      intro ρ hρ
      have hlt : constC⁻¹ ^ d * lpNorm 2 A' < A ρ - 𝔼 σ, A σ := (Finset.mem_filter.1 hρ).2
      have hnn : 0 ≤ constC⁻¹ ^ d * lpNorm 2 A' :=
        mul_nonneg (pow_nonneg (inv_nonneg.2 (lt_trans zero_lt_one one_lt_constC).le) _)
          (lpNorm_nonneg 2 A')
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      linarith
    have hmono : (dens ({ρ : ι → Bool | constC⁻¹ ^ d * lpNorm 2 A' < A' ρ} :
          Finset (ι → Bool)) : ℝ) ≤
        (dens ({ρ : ι → Bool | ∑ l ∈ Hᶜ, influence l p ≤ A ρ} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    exact h23.le.trans hmono

/-- Equation (3.5) in Claim 3.12: `‖Inf_ℓ(p_ρ)‖_2 ≤ 3^d * Inf_ℓ(p)` for `ℓ ∉ H`. -/
theorem lpNorm_two_influence_restrictPoly_le {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (H : Finset ι) {l : ι} (hl : l ∉ H) :
    lpNorm 2 (fun ρ ↦ influence l (restrictPoly p H ρ)) ≤ 3 ^ d * influence l p := by
  have heq : (fun ρ ↦ influence l (restrictPoly p H ρ)) =
      fun ρ ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
        fourierCoeff (restrictPoly p H ρ) S ^ 2 :=
    funext fun ρ ↦ influence_eq_sum_fourierCoeff_sq _ _
  rw [heq]
  calc lpNorm 2 (fun ρ ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          fourierCoeff (restrictPoly p H ρ) S ^ 2)
      ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          lpNorm 2 (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S ^ 2) :=
        lpNorm_two_sum_le _ _
    _ ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset ι ↦ l ∈ S),
          3 ^ d * 𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 :=
        Finset.sum_le_sum fun S _ ↦
          lpNorm_two_sq_le_three_pow_mul_expect_sq (fourierCoeff_restrictPoly_mem_lowDegree hp H S)
    _ = 3 ^ d * ∑ S with l ∈ S, 𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 ^ d * 𝔼 ρ : ι → Bool, influence l (restrictPoly p H ρ) := by
        rw [← expect_sum_comm]
        congr 1
        refine expect_congr rfl fun ρ _ ↦ (influence_eq_sum_fourierCoeff_sq _ _).symm
    _ = 3 ^ d * influence l p := by rw [lemma_3_3 p H hl]

/-- **Claim 3.12** (`paper.md:357`): for any `ℓ ∉ H` and `t ≥ (2 e)^d` (in particular any
`t > e^{2d}`), `Pr_ρ[Inf_ℓ(p_ρ) > 3^d * t * Inf_ℓ(p)] ≤ exp(-(d / e) * t^{1/d})`. -/
theorem claim_3_12 {d : ℕ} (hd : 1 ≤ d) {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (H : Finset ι) {l : ι} (hl : l ∉ H) {t : ℝ} (ht : (2 * Real.exp 1) ^ d ≤ t) :
    (dens ({ρ : ι → Bool | 3 ^ d * t * influence l p <
        influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
      Real.exp (-((d : ℝ) / Real.exp 1 * t ^ (1 / (d : ℝ)))) := by
  classical
  let g : (ι → Bool) → ℝ := fun ρ ↦ influence l (restrictPoly p H ρ)
  have hgdeg : g ∈ lowDegree ℝ ι (2 * d) := by
    have heq : g = ∑ S with l ∈ S, (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S) ^ 2 := by
      funext ρ
      simp only [g, influence_eq_sum_fourierCoeff_sq, Finset.sum_apply, Pi.pow_apply]
    rw [heq]
    refine sum_mem_lowDegree _ fun S _ ↦
      pow_mem_lowDegree (fourierCoeff_restrictPoly_mem_lowDegree hp H S) 2
  have hgnorm : lpNorm 2 g ≤ 3 ^ d * influence l p :=
    lpNorm_two_influence_restrictPoly_le hp H hl
  rcases (lpNorm_nonneg 2 g).eq_or_lt with hg0 | hgpos
  · have hzero : ∀ ρ, g ρ = 0 := by
      have hsq : 𝔼 ρ, g ρ ^ 2 = 0 := by rw [← lpNorm_two_sq, ← hg0]; norm_num
      have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 hsq
      intro ρ; simpa using congrFun h0 ρ
    have hempty : (Finset.univ.filter fun ρ : ι → Bool ↦ 3 ^ d * t * influence l p < g ρ) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hzero, Finset.notMem_empty,
        iff_false, not_lt]
      have htpos : 0 ≤ t := le_trans (by positivity) ht
      exact mul_nonneg (mul_nonneg (by positivity) htpos) (influence_nonneg l p)
    rw [hempty]
    simp only [dens_empty, NNRat.cast_zero]
    exact (Real.exp_pos _).le
  · have ht_ge : √(2 * Real.exp 1) ^ (2 * d) ≤ t := by
      rwa [pow_mul, Real.sq_sqrt (by positivity)]
    have htail := lowDegree_tail_bound hgdeg hgpos ht_ge
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦ 3 ^ d * t * influence l p < g ρ) ⊆
        Finset.univ.filter fun ρ : ι → Bool ↦ t * lpNorm 2 g ≤ |g ρ| := by
      intro ρ hρ
      have hlt : 3 ^ d * t * influence l p < g ρ := (Finset.mem_filter.1 hρ).2
      have htpos : 0 ≤ t := le_trans (by positivity) ht
      have hmul : t * lpNorm 2 g ≤ 3 ^ d * t * influence l p := by
        calc t * lpNorm 2 g ≤ t * (3 ^ d * influence l p) :=
              mul_le_mul_of_nonneg_left hgnorm htpos
          _ = 3 ^ d * t * influence l p := by ring
      refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, ?_⟩
      rw [abs_of_nonneg (influence_nonneg l _)]
      exact hmul.trans hlt.le
    have hmono : (dens ({ρ : ι → Bool | 3 ^ d * t * influence l p < g ρ} : Finset (ι → Bool)) : ℝ) ≤
        (dens ({ρ : ι → Bool | t * lpNorm 2 g ≤ |g ρ|} : Finset (ι → Bool)) : ℝ) := by
      exact_mod_cast dens_le_dens hsub
    have hsimp : ((2 * d : ℕ) : ℝ) / (2 * Real.exp 1) * t ^ (2 / ((2 * d : ℕ) : ℝ)) =
        (d : ℝ) / Real.exp 1 * t ^ (1 / (d : ℝ)) := by
      push_cast
      have h2 : (2 : ℝ) / (2 * (d : ℝ)) = 1 / (d : ℝ) := by
        have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
      rw [h2]
      have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp
    rw [hsimp] at htail
    exact hmono.trans htail

/-- The `i`-th influence bucket of unrestricted variables `l ∈ Hᶜ` from Section 3.2:
`τ / 2^(i+1) * T < Inf_l(p) ≤ τ / 2^i * T`. -/
noncomputable def influenceBucket (p : (ι → Bool) → ℝ) (H : Finset ι) (τ : ℝ) (i : ℕ) :
    Finset ι := by
  classical
  let T : ℝ := ∑ j ∈ Hᶜ, influence j p
  exact Hᶜ.filter fun l ↦
    τ / 2 ^ (i + 1) * T < influence l p ∧ influence l p ≤ τ / 2 ^ i * T

/-- **Claim 3.13** (`paper.md:399`): for each bucket `i`, the probability that some variable in
bucket `i` violates `Inf_l(p_ρ) ≤ tauPrime d τ * T` is at most `2^{-(i+2)} * C^{-d}`. -/
theorem claim_3_13 {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) (H : Finset ι) (i : ℕ) :
    let T : ℝ := ∑ j ∈ Hᶜ, influence j p
    (dens ({ρ : ι → Bool | ∃ l ∈ influenceBucket p H τ i,
        tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
      (2 : ℝ)⁻¹ ^ (i + 2) * constC⁻¹ ^ d := by
  classical
  intro T
  let B : Finset ι := influenceBucket p H τ i
  by_cases hT0 : T = 0
  · have hBempty : B = ∅ := by
      ext l
      simp only [B, influenceBucket, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hl h1 h2
      change τ / 2 ^ (i + 1) * T < influence l p at h1
      change influence l p ≤ τ / 2 ^ i * T at h2
      rw [hT0, mul_zero] at h1 h2
      linarith
    have hempty : (Finset.univ.filter fun ρ : ι → Bool ↦
        ∃ l ∈ B, tauPrime d τ * T < influence l (restrictPoly p H ρ)) = ∅ := by
      ext ρ; simp [hBempty]
    rw [hempty]
    simp only [dens_empty, NNRat.cast_zero]
    positivity [one_lt_constC]
  · have hTpos : 0 < T :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ influence_nonneg _ _) (Ne.symm hT0)
    -- Bucket cardinality bound: `#B ≤ 2^(i+1) / τ`.
    have hcardB : (#B : ℝ) ≤ 2 ^ (i + 1) / τ := by
      have hsumB : (#B : ℝ) * (τ / 2 ^ (i + 1) * T) ≤ T := by
        calc (#B : ℝ) * (τ / 2 ^ (i + 1) * T)
            = ∑ _l ∈ B, (τ / 2 ^ (i + 1) * T) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ l ∈ B, influence l p := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              exact (Finset.mem_filter.1 hl).2.1.le
          _ ≤ ∑ l ∈ Hᶜ, influence l p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ influence_nonneg _ _
      rw [le_div_iff₀ hτ0]
      have hpos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
      have h1 : (#B : ℝ) * τ * T ≤ 2 ^ (i + 1) * T := by
        have h2 := mul_le_mul_of_nonneg_right hsumB hpos.le
        have h3 : (#B : ℝ) * (τ / 2 ^ (i + 1) * T) * 2 ^ (i + 1) = (#B : ℝ) * τ * T := by
          field_simp
        linarith
      nlinarith
    -- Pick `t_i = (e * (log(C^d * 4^(i+2) / τ) + 2))^d`.
    let L : ℝ := Real.log (constC ^ d * 4 ^ (i + 2) / τ)
    have hL_nn : 0 ≤ L := by
      refine Real.log_nonneg ?_
      rw [one_le_div hτ0]
      have hC1 : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
      have h41 : (1 : ℝ) ≤ 4 ^ (i + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    let ti : ℝ := (Real.exp 1 * (L + 2)) ^ d
    have hti_ge : (2 * Real.exp 1) ^ d ≤ ti :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_pos 1]) d
    -- Key inequality (3.6): `3^d * ti * (τ / 2^i) ≤ tauPrime d τ`.
    have h36 : 3 ^ d * ti * (τ / 2 ^ i) ≤ tauPrime d τ := by
      unfold tauPrime
      have hpow_lhs : 3 ^ d * ti * (τ / 2 ^ i) =
          (3 * Real.exp 1 * (L + 2) / (2 : ℝ) ^ ((i : ℝ) / (d : ℝ))) ^ d * τ := by
        dsimp [ti]
        have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2pow : ((2 : ℝ) ^ ((i : ℝ) / (d : ℝ))) ^ d = (2 : ℝ) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            div_mul_cancel₀ _ hdne, Real.rpow_natCast]
        rw [div_pow, h2pow, mul_pow, mul_pow]
        ring
      rw [hpow_lhs]
      refine mul_le_mul_of_nonneg_right ?_ hτ0.le
      refine pow_le_pow_left₀ (by positivity) ?_ d
      -- Show `3 e (L + 2) ≤ 200 * d * (log (1/τ) + 1) * 2^(i/d)`.
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have h2rpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hi_le : (i : ℝ) ≤ 2 * (d : ℝ) * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
        have hx : (0 : ℝ) ≤ (i : ℝ) / (d : ℝ) := by positivity
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h2gt : Real.exp (1 / 2 : ℝ) < 2 := by
            have h := Real.exp_one_lt_d9
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
              rw [sq, ← Real.exp_add]; norm_num; linarith
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.le_log_iff_exp_le (by norm_num)).2 h2gt.le
        have hexp : ((i : ℝ) / (d : ℝ)) * Real.log 2 ≤ (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have := Real.add_one_le_exp (Real.log 2 * ((i : ℝ) / (d : ℝ)))
          linarith
        have hdiv : (i : ℝ) / (d : ℝ) ≤ 2 * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by nlinarith
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
        have := (div_le_iff₀ hdpos).1 hdiv
        linarith
      have hL_le : L ≤ 10 * (d : ℝ) + 2 * ((i : ℝ) + 2) + Real.log (1 / τ) := by
        dsimp [L]
        have hC_pos : 0 < constC ^ d := by positivity [one_lt_constC]
        have h4_pos : (0 : ℝ) < 4 ^ (i + 2) := by positivity
        rw [div_eq_mul_inv, mul_assoc, Real.log_mul hC_pos.ne' (by positivity),
          Real.log_mul h4_pos.ne' (inv_pos.2 hτ0).ne', Real.log_pow, Real.log_pow,
          ← one_div]
        have hlogC : Real.log constC ≤ 10 := by
          have hCval : constC = 14400 := constC_eq
          rw [hCval]
          refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
          have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          calc (14400 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
            _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h27.le 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        have hlog4 : Real.log 4 ≤ 2 := by
          refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
          have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27.le 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h1 : (d : ℝ) * Real.log constC ≤ 10 * (d : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        have h2 : ((i + 2 : ℕ) : ℝ) * Real.log 4 ≤ 2 * ((i : ℝ) + 2) := by
          push_cast; nlinarith
        linarith
      have hlogτ_nn : 0 ≤ Real.log (1 / τ) :=
        Real.log_nonneg (by rw [one_le_div hτ0]; exact hτ1)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hL2 : L + 2 ≤ 22 * (d : ℝ) * (Real.log (1 / τ) + 1) * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
        have h10d : 10 * (d : ℝ) ≤ 10 * (d : ℝ) * (Real.log (1 / τ) + 1) *
            (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
          have : (1 : ℝ) ≤ (Real.log (1 / τ) + 1) * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by nlinarith
          nlinarith
        have h2i : 2 * ((i : ℝ) + 2) ≤ 8 * (d : ℝ) * (Real.log (1 / τ) + 1) *
            (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
          have : (i : ℝ) + 2 ≤ 4 * (d : ℝ) * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by nlinarith
          nlinarith
        have hlog2 : Real.log (1 / τ) + 2 ≤ 4 * (d : ℝ) * (Real.log (1 / τ) + 1) *
            (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by
          have : Real.log (1 / τ) + 2 ≤ 2 * (Real.log (1 / τ) + 1) := by linarith
          have h1d : (1 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ ((i : ℝ) / (d : ℝ)) := by nlinarith
          nlinarith
        linarith
      nlinarith [Real.exp_pos 1]
    -- Per-variable failure bound using Claim 3.12.
    have hper : ∀ l ∈ B,
        (dens ({ρ : ι → Bool | tauPrime d τ * T <
          influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
        τ / (constC ^ d * 4 ^ (i + 2)) := by
      intro l hl
      have hlHc : l ∈ Hᶜ := (Finset.mem_filter.1 hl).1
      have hlU : influence l p ≤ τ / 2 ^ i * T := (Finset.mem_filter.1 hl).2.2
      have hthr : 3 ^ d * ti * influence l p ≤ tauPrime d τ * T := by
        calc 3 ^ d * ti * influence l p
            ≤ 3 ^ d * ti * (τ / 2 ^ i * T) :=
              mul_le_mul_of_nonneg_left hlU (by positivity)
          _ = (3 ^ d * ti * (τ / 2 ^ i)) * T := by ring
          _ ≤ tauPrime d τ * T := mul_le_mul_of_nonneg_right h36 hTpos.le
      have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦
            tauPrime d τ * T < influence l (restrictPoly p H ρ)) ⊆
          Finset.univ.filter fun ρ : ι → Bool ↦
            3 ^ d * ti * influence l p < influence l (restrictPoly p H ρ) := by
        intro ρ hρ
        exact Finset.mem_filter.2 ⟨Finset.mem_univ ρ,
          lt_of_le_of_lt hthr (Finset.mem_filter.1 hρ).2⟩
      have hmono : (dens ({ρ : ι → Bool | tauPrime d τ * T <
            influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
          (dens ({ρ : ι → Bool | 3 ^ d * ti * influence l p <
            influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) := by
        exact_mod_cast dens_le_dens hsub
      have h312 := claim_3_12 hd hp H (Finset.mem_compl.1 hlHc) hti_ge
      have hti_rpow : ti ^ (1 / (d : ℝ)) = Real.exp 1 * (L + 2) := by
        dsimp [ti]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [mul_one_div_cancel hdne, Real.rpow_one]
      rw [hti_rpow] at h312
      have hexp_le : Real.exp (-((d : ℝ) / Real.exp 1 * (Real.exp 1 * (L + 2)))) ≤
          τ / (constC ^ d * 4 ^ (i + 2)) := by
        have hsimp : (d : ℝ) / Real.exp 1 * (Real.exp 1 * (L + 2)) = (d : ℝ) * (L + 2) := by
          have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp
        rw [hsimp]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        have hLle : L ≤ (d : ℝ) * (L + 2) := by nlinarith
        calc Real.exp (-((d : ℝ) * (L + 2)))
            ≤ Real.exp (-L) := Real.exp_le_exp.2 (neg_le_neg hLle)
          _ = τ / (constC ^ d * 4 ^ (i + 2)) := by
              dsimp [L]
              rw [Real.exp_neg, Real.exp_log (by positivity [one_lt_constC]), inv_div]
      exact hmono.trans (h312.trans hexp_le)
    -- Union bound over `l ∈ B`.
    have hunion : (dens ({ρ : ι → Bool | ∃ l ∈ B,
          tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
        ∑ l ∈ B, (dens ({ρ : ι → Bool | tauPrime d τ * T <
          influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) := by
      have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦
            ∃ l ∈ B, tauPrime d τ * T < influence l (restrictPoly p H ρ)) ⊆
          B.biUnion fun l ↦ Finset.univ.filter fun ρ : ι → Bool ↦
            tauPrime d τ * T < influence l (restrictPoly p H ρ) := by
        intro ρ hρ
        obtain ⟨l, hl, hlt⟩ := (Finset.mem_filter.1 hρ).2
        exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨Finset.mem_univ ρ, hlt⟩⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hcard
    calc (dens ({ρ : ι → Bool | ∃ l ∈ B,
            tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ)
        ≤ ∑ l ∈ B, (dens ({ρ : ι → Bool | tauPrime d τ * T <
            influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) := hunion
      _ ≤ ∑ _l ∈ B, (τ / (constC ^ d * 4 ^ (i + 2))) := Finset.sum_le_sum hper
      _ = (#B : ℝ) * (τ / (constC ^ d * 4 ^ (i + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ (i + 1) / τ) * (τ / (constC ^ d * 4 ^ (i + 2))) :=
          mul_le_mul_of_nonneg_right hcardB (by positivity [one_lt_constC])
      _ ≤ (2 : ℝ)⁻¹ ^ (i + 2) * constC⁻¹ ^ d := by
          have h4 : (4 : ℝ) ^ (i + 2) = 2 ^ (i + 2) * 2 ^ (i + 2) := by
            rw [← mul_pow]; norm_num
          rw [h4, inv_pow, inv_pow]
          have hCpos : 0 < constC ^ d := by positivity [one_lt_constC]
          have hsimp : (2 : ℝ) ^ (i + 1) / τ * (τ / (constC ^ d * (2 ^ (i + 2) * 2 ^ (i + 2)))) =
              1 / (2 * 2 ^ (i + 2) * constC ^ d) := by
            have hpow : (2 : ℝ) ^ (i + 2) = 2 * 2 ^ (i + 1) := by rw [pow_succ]; ring
            rw [hpow]
            field_simp
          rw [hsimp]
          have hrhs : ((2 : ℝ) ^ (i + 2))⁻¹ * (constC ^ d)⁻¹ = 1 / (2 ^ (i + 2) * constC ^ d) := by
            field_simp
          rw [hrhs]
          have hpos2 : (0 : ℝ) < 2 ^ (i + 2) * constC ^ d := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos2]
          linarith

/-- **Lemma 3.11** (`paper.md:355`): if every unrestricted coordinate `l ∈ Hᶜ` satisfies
`Inf_l(p) ≤ τ * ∑_{j ∈ Hᶜ} Inf_j(p)`, then the probability that some `l ∈ Hᶜ` satisfies
`Inf_l(p_ρ) > tauPrime d τ * ∑_{j ∈ Hᶜ} Inf_j(p)` is at most `(1 / 2) * C^{-d}`. -/
theorem lemma_3_11 {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d) {H : Finset ι}
    (hreg : ∀ l ∈ Hᶜ, influence l p ≤ τ * ∑ j ∈ Hᶜ, influence j p) :
    let T : ℝ := ∑ j ∈ Hᶜ, influence j p
    (dens ({ρ : ι → Bool | ∃ l ∈ Hᶜ,
        tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
      (1 / 2 : ℝ) * constC⁻¹ ^ d := by
  classical
  intro T
  -- Every `l ∈ Hᶜ` with `Inf_l(p) = 0` also has `Inf_l(p_ρ) = 0` for every `ρ`.
  have hzero_stay : ∀ l ∈ Hᶜ, influence l p = 0 →
      ∀ ρ, influence l (restrictPoly p H ρ) = 0 := by
    intro l hl h0 ρ
    have hexp : 𝔼 σ : ι → Bool, influence l (restrictPoly p H σ) = 0 := by
      rw [lemma_3_3 p H (Finset.mem_compl.1 hl), h0]
    have hfun := (Fintype.expect_eq_zero_iff_of_nonneg fun σ ↦ influence_nonneg l _).1 hexp
    exact congrFun hfun ρ
  -- Collect all `l ∈ Hᶜ` with positive influence; each lies in some bucket `i`.
  let P : Finset ι := Hᶜ.filter fun l ↦ 0 < influence l p
  by_cases hPempty : P = ∅
  · have hempty : (Finset.univ.filter fun ρ : ι → Bool ↦
        ∃ l ∈ Hᶜ, tauPrime d τ * T < influence l (restrictPoly p H ρ)) = ∅ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_exists, not_and, not_lt]
      intro l hl
      have hl0 : influence l p = 0 := by
        by_contra hne
        have hpos : 0 < influence l p := lt_of_le_of_ne (influence_nonneg l p) (Ne.symm hne)
        have : l ∈ P := Finset.mem_filter.2 ⟨hl, hpos⟩
        simp [hPempty] at this
      rw [hzero_stay l hl hl0 ρ]
      have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ influence_nonneg _ _
      have htp_nn : 0 ≤ tauPrime d τ := by
        unfold tauPrime
        have hlog : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by rw [one_le_div hτ0]; exact hτ1)
        positivity
      exact mul_nonneg htp_nn hTnn
    rw [hempty]
    simp only [dens_empty, NNRat.cast_zero]
    positivity [one_lt_constC]
  · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.2 hPempty
    have hTpos : 0 < T := by
      obtain ⟨l, hl⟩ := hPne
      have hl1 := Finset.mem_filter.1 hl
      exact lt_of_lt_of_le hl1.2
        (Finset.single_le_sum (f := fun j ↦ influence j p) (fun _ _ ↦ influence_nonneg _ _) hl1.1)
    -- Every `l ∈ P` belongs to `influenceBucket p H τ i` for some `i : ℕ`.
    have hex_bucket : ∀ l ∈ P, ∃ i : ℕ, l ∈ influenceBucket p H τ i := by
      intro l hl
      have hl1 := Finset.mem_filter.1 hl
      have hpos : 0 < influence l p := hl1.2
      have hle : influence l p ≤ τ * T := hreg l hl1.1
      -- Pick the least `i` with `τ / 2^(i+1) * T < influence l p`.
      have hex : ∃ m : ℕ, τ / 2 ^ (m + 1) * T < influence l p := by
        obtain ⟨m, hm⟩ := exists_nat_gt (τ * T / influence l p)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
          have : m < 2 ^ (m + 1) :=
            lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
          exact_mod_cast this
        have h1 : τ * T / influence l p < (2 : ℝ) ^ (m + 1) := hm.trans h2m
        have h2 : τ * T < (2 : ℝ) ^ (m + 1) * influence l p := (div_lt_iff₀ hpos).1 h1
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith
      let i : ℕ := Nat.find hex
      have hi_lt : τ / 2 ^ (i + 1) * T < influence l p := Nat.find_spec hex
      have hi_le : influence l p ≤ τ / 2 ^ i * T := by
        cases hi_eq : i with
        | zero => simpa [hi_eq] using hle
        | succ m =>
          have hlt : m < Nat.find hex := by change m < i; omega
          exact not_lt.1 (Nat.find_min hex hlt)
      exact ⟨i, Finset.mem_filter.2 ⟨hl1.1, hi_lt, hi_le⟩⟩
    -- Take `M` exceeding the bucket index of every `l ∈ P`.
    choose bucketIdx hbucketIdx using hex_bucket
    let M : ℕ := (P.attach.sup fun x ↦ bucketIdx x.1 x.2) + 1
    have hsub : (Finset.univ.filter fun ρ : ι → Bool ↦
          ∃ l ∈ Hᶜ, tauPrime d τ * T < influence l (restrictPoly p H ρ)) ⊆
        (Finset.range M).biUnion fun i ↦
          Finset.univ.filter fun ρ : ι → Bool ↦
            ∃ l ∈ influenceBucket p H τ i, tauPrime d τ * T < influence l (restrictPoly p H ρ) := by
      intro ρ hρ
      obtain ⟨l, hlHc, hlt⟩ := (Finset.mem_filter.1 hρ).2
      have hlP : l ∈ P := by
        refine Finset.mem_filter.2 ⟨hlHc, ?_⟩
        by_contra hnp
        have hl0 : influence l p = 0 := le_antisymm (not_lt.1 hnp) (influence_nonneg l p)
        rw [hzero_stay l hlHc hl0 ρ] at hlt
        have htp_nn : 0 ≤ tauPrime d τ := by
          unfold tauPrime
          have hlog : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by rw [one_le_div hτ0]; exact hτ1)
          positivity
        linarith [mul_nonneg htp_nn hTpos.le]
      let i := bucketIdx l hlP
      have hiM : i ∈ Finset.range M := by
        rw [Finset.mem_range]
        have hle : i ≤ P.attach.sup fun x ↦ bucketIdx x.1 x.2 :=
          Finset.le_sup (f :=
            fun x : {x // x ∈ P} ↦ bucketIdx x.1 x.2) (Finset.mem_attach P ⟨l, hlP⟩)
        omega
      exact Finset.mem_biUnion.2 ⟨i, hiM, Finset.mem_filter.2 ⟨Finset.mem_univ ρ, l,
        hbucketIdx l hlP, hlt⟩⟩
    have hunion : (dens ({ρ : ι → Bool | ∃ l ∈ Hᶜ,
          tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) ≤
        ∑ i ∈ Finset.range M, (dens ({ρ : ι → Bool | ∃ l ∈ influenceBucket p H τ i,
          tauPrime d τ * T < influence l (restrictPoly p H ρ)} : Finset (ι → Bool)) : ℝ) := by
      have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hcard
    have hgeom : ∑ i ∈ Finset.range M, ((2 : ℝ)⁻¹ ^ (i + 2) * constC⁻¹ ^ d) ≤
        (1 / 2 : ℝ) * constC⁻¹ ^ d := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity [one_lt_constC])
      have hfact : ∑ i ∈ Finset.range M, (2 : ℝ)⁻¹ ^ (i + 2) =
          (1 / 4 : ℝ) * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]; norm_num; ring
      rw [hfact, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hsub : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
      rw [hsub]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith
    exact hunion.trans ((Finset.sum_le_sum fun i _ ↦ claim_3_13 hd hτ0 hτ1 hp H i).trans hgeom)

/-- **Lemma 3.9** (`paper.md:318`, small critical index case): if `p` is a degree-`d` polynomial
(`d ≥ 1`) with `τ`-critical index `k : ℕ` (`k ≤ n`) under an antitone influence ordering `e`, then
with probability at least `1 / (2 C^d)` over a random restriction fixing the first `k` variables,
`p_ρ` is `tauPrime d τ`-regular. -/
theorem lemma_3_9 {n d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (e : Fin n ≃ ι) {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hanti : Antitone fun i ↦ influence (e i) p) {k : ℕ}
    (hcrit : criticalIndex e τ p = (k : ℕ∞)) :
    let H : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).val < k
    1 / (2 * constC ^ d) ≤
      cubeProb fun ρ : ι → Bool ↦ IsRegular (tauPrime d τ) (restrictPoly p H ρ) := by
  classical
  intro H
  obtain ⟨hk_lt_n, hk_cond⟩ := criticalIndex_eq_spec e hcrit
  have htail_eq : ∑ j ∈ Hᶜ, influence j p = tailInfluence e p k := by
    rw [tailInfluence_eq_sum]
    refine Finset.sum_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun i hi ↦ ?_) (fun x _ ↦ by simp)
    · have hx' : ¬ (e.symm x).val < k := by simpa [H] using Finset.mem_compl.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_not_lt hx'⟩
    · refine ⟨e i, Finset.mem_compl.2 ?_, by simp⟩
      have hik : k ≤ i.val := (Finset.mem_filter.1 hi).2
      simp [H, not_lt.2 hik]
  have hreg : ∀ l ∈ Hᶜ, influence l p ≤ τ * ∑ j ∈ Hᶜ, influence j p := by
    intro l hl
    rw [htail_eq]
    have hle : k ≤ (e.symm l).val := by
      have : ¬ (e.symm l).val < k := by simpa [H] using Finset.mem_compl.1 hl
      exact Nat.le_of_not_lt this
    have hinf_le : influence l p ≤ influence (e ⟨k, hk_lt_n⟩) p := by
      have := hanti (show (⟨k, hk_lt_n⟩ : Fin n) ≤ e.symm l from hle)
      simpa [Equiv.apply_symm_apply] using this
    exact hinf_le.trans hk_cond
  have h310 := lemma_3_10 hp H
  have h311 := lemma_3_11 hd hτ0 hτ1 hp hreg
  let T : ℝ := ∑ j ∈ Hᶜ, influence j p
  let E : Finset (ι → Bool) :=
    Finset.univ.filter fun ρ ↦ T ≤ ∑ l ∈ Hᶜ, influence l (restrictPoly p H ρ)
  let J : Finset (ι → Bool) :=
    Finset.univ.filter fun ρ ↦ ∃ l ∈ Hᶜ, tauPrime d τ * T < influence l (restrictPoly p H ρ)
  let R : Finset (ι → Bool) :=
    Finset.univ.filter fun ρ ↦ IsRegular (tauPrime d τ) (restrictPoly p H ρ)
  have hsub : E \ J ⊆ R := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ ρ, fun l ↦ ?_⟩
    have htot_eq : totalInfluence (restrictPoly p H ρ) =
        ∑ j ∈ Hᶜ, influence j (restrictPoly p H ρ) := by
      unfold totalInfluence
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      exact influence_restrictPoly_of_mem (by simpa using hj) ρ
    have htp_nn : 0 ≤ tauPrime d τ := by
      unfold tauPrime
      have hlog : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by rw [one_le_div hτ0]; exact hτ1)
      positivity
    by_cases hlH : l ∈ H
    · rw [influence_restrictPoly_of_mem hlH ρ]
      exact mul_nonneg htp_nn (totalInfluence_nonneg _)
    · have hlHc : l ∈ Hᶜ := Finset.mem_compl.2 hlH
      have hnotJ : ¬ tauPrime d τ * T < influence l (restrictPoly p H ρ) := fun hlt ↦
        hρ.2 (Finset.mem_filter.2 ⟨Finset.mem_univ ρ, l, hlHc, hlt⟩)
      have hE : T ≤ ∑ j ∈ Hᶜ, influence j (restrictPoly p H ρ) := (Finset.mem_filter.1 hρ.1).2
      rw [htot_eq]
      calc influence l (restrictPoly p H ρ) ≤ tauPrime d τ * T := not_lt.1 hnotJ
        _ ≤ tauPrime d τ * ∑ j ∈ Hᶜ, influence j (restrictPoly p H ρ) :=
            mul_le_mul_of_nonneg_left hE htp_nn
  have hcard_sdiff : (#E : ℝ) - (#J : ℝ) ≤ (#R : ℝ) := by
    have h1 : #E ≤ #(E \ J) + #J := by
      calc #E ≤ #(E \ J ∪ J) :=
        Finset.card_le_card (by intro x hx; by_cases h : x ∈ J <;> simp [hx, h])
        _ ≤ #(E \ J) + #J := Finset.card_union_le _ _
    have h2 : #(E \ J) ≤ #R := Finset.card_le_card hsub
    have h3 : (#E : ℝ) ≤ (#R : ℝ) + (#J : ℝ) := by exact_mod_cast (h1.trans (by omega))
    linarith
  have hdens_sdiff : (dens E : ℝ) - (dens J : ℝ) ≤ (dens R : ℝ) := by
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hcard_sdiff (by positivity)
  have hCeq : constC⁻¹ ^ d - (1 / 2 : ℝ) * constC⁻¹ ^ d = 1 / (2 * constC ^ d) := by
    rw [inv_pow]; ring
  rw [cubeProb_eq_dens]
  linarith

end SmallCriticalIndex

section MainRegularityLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 3.14** (`paper.md:439`, trichotomy): for any degree-`d` polynomial `p` (`d ≥ 1`,
`Var[p] = 1`) representing `f` and any `0 < τ̃, β < 1/2`, with coordinates ordered in antitone
order of influence `e`, letting `K = ⌈alphaLarge d β / τ̃⌉`, one of the following holds:
1. `p` is `τ̃`-regular;
2. with probability at least `1 / (2 C^d)` over a random restriction fixing the first `min K n`
   variables, `f_ρ` is `β`-close to a constant;
3. there exists `k ≤ K` such that with probability at least `1 / (2 C^d)` over a random
   restriction fixing the first `k` variables, `p_ρ` is `tauPrime d τ̃`-regular. -/
theorem lemma_3_14 {n d : ℕ} (hd : 1 ≤ d) {τtilde β : ℝ}
    (hτ0 : 0 < τtilde) (hτ1 : τtilde < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (e : Fin n ≃ ι) {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hvar : variance p = 1) (hrep : RepresentsPTF p f)
    (hanti : Antitone fun i ↦ influence (e i) p) :
    let K : ℕ := Nat.ceil (alphaLarge d β / τtilde)
    IsRegular τtilde p ∨
      1 / (2 * constC ^ d) ≤
        cubeProb (fun ρ : ι → Bool ↦
          IsCloseToConst β (restrictBool f (Finset.univ.filter fun x ↦ (e.symm x).val < K) ρ)) ∨
      ∃ k : ℕ, k ≤ K ∧
        1 / (2 * constC ^ d) ≤
          cubeProb (fun ρ : ι → Bool ↦
            IsRegular (tauPrime d τtilde)
              (restrictPoly p (Finset.univ.filter fun x ↦ (e.symm x).val < k) ρ)) := by
  intro K
  cases hcrit : criticalIndex e τtilde p with
  | top =>
    right; left
    exact lemma_3_5 hd hτ0 hβ0 (by linarith) e hp hvar hrep (Nat.le_ceil _)
      (by rw [hcrit]; exact le_top)
  | coe l =>
    by_cases hl0 : l = 0
    · left
      subst hl0
      exact isRegular_of_criticalIndex_eq_zero e hanti hcrit
    · by_cases hlK : l ≤ K
      · right; right
        exact ⟨l, hlK, lemma_3_9 hd hτ0 (by linarith) e hp hanti hcrit⟩
      · right; left
        have hKl : (K : ℕ∞) ≤ criticalIndex e τtilde p := by
          rw [hcrit]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hlK))
        exact lemma_3_5 hd hτ0 hβ0 (by linarith) e hp hvar hrep (Nat.le_ceil _) hKl

/-- Leaf data of a PTF decision tree: the set of variables fixed along the path together with the
restricted polynomial `p_ρ` at that leaf. -/
structure PTFLeaf (ι : Type*) where
  /-- Variables fixed along the root-to-leaf path. -/
  fixedVars : Finset ι
  /-- Restricted polynomial `p_ρ` at the leaf. -/
  poly : (ι → Bool) → ℝ
  /-- Restricted Boolean function `f_ρ` at the leaf. -/
  func : (ι → Bool) → Bool

/-- Good-leaf predicate for Theorem 1.1: either `p_ρ` is `τ`-regular or `f_ρ` is `τ`-close to a
constant function. -/
@[expose] def IsGoodLeaf (τ : ℝ) (L : PTFLeaf ι) : Prop :=
  IsRegular τ L.poly ∨ IsCloseToConst τ L.func

/-- Validity invariant for a PTF decision tree relative to `(p, f)` starting from an already-fixed
set `S` and assignment `ρ`: no duplicate queries, leaf polynomials match restrictions of `p`, and
leaf functions match restrictions of `f`. -/
@[expose] def ValidPTFTreeFrom (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool)
    (S : Finset ι) (ρ : ι → Bool) : DecisionTree ι (PTFLeaf ι) → Prop
  | .leaf L => L.fixedVars = S ∧ L.poly = restrictPoly p S ρ ∧ L.func = restrictBool f S ρ
  | .node i t₀ t₁ =>
      i ∉ S ∧
      ValidPTFTreeFrom p f (insert i S) (Function.update ρ i false) t₀ ∧
      ValidPTFTreeFrom p f (insert i S) (Function.update ρ i true) t₁

/-- Validity of a PTF decision tree from the root (`S = ∅`). -/
@[expose] def ValidPTFTree (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool)
    (t : DecisionTree ι (PTFLeaf ι)) : Prop :=
  ValidPTFTreeFrom p f ∅ (fun _ ↦ false) t

/-- A valid PTF tree has no duplicate variable queries along any path. -/
theorem ValidPTFTreeFrom.noDupPathFrom {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    {S : Finset ι} {ρ : ι → Bool} {t : DecisionTree ι (PTFLeaf ι)}
    (hv : ValidPTFTreeFrom p f S ρ t) : NoDupPathFrom S t := by
  induction t generalizing S ρ with
  | leaf L => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi, h0, h1⟩ := hv
    exact ⟨hi, ih₀ h0, ih₁ h1⟩

/-- Every leaf polynomial of a valid PTF tree has degree at most `d` and represents its leaf
function, and evaluating the tree at `x` reproduces `p x` and `f x`. -/
theorem ValidPTFTreeFrom.eval_spec {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    {S : Finset ι} {ρ : ι → Bool} {t : DecisionTree ι (PTFLeaf ι)}
    (hv : ValidPTFTreeFrom p f S ρ t) (x : ι → Bool) :
    (t.eval (Sᶜ.piecewise x ρ)).poly (Sᶜ.piecewise x ρ) = p (Sᶜ.piecewise x ρ) ∧
    (t.eval (Sᶜ.piecewise x ρ)).func (Sᶜ.piecewise x ρ) = f (Sᶜ.piecewise x ρ) := by
  induction t generalizing S ρ with
  | leaf L =>
    obtain ⟨_, hLpoly, hLfunc⟩ := hv
    simp only [DecisionTree.eval_leaf, hLpoly, hLfunc, restrictPoly_apply, restrictBool_apply]
    have hidem : Sᶜ.piecewise (Sᶜ.piecewise x ρ) ρ = Sᶜ.piecewise x ρ := by
      funext j; by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj]
    rw [hidem]
    exact ⟨rfl, rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi, h0, h1⟩ := hv
    have hiSc : i ∈ Sᶜ := Finset.mem_compl.2 hi
    simp only [DecisionTree.eval_node]
    have hval : (Sᶜ.piecewise x ρ) i = x i := by simp [Finset.piecewise, hiSc]
    rw [hval]
    cases hx : x i
    · simp only [Bool.cond_false]
      have hpw : Sᶜ.piecewise x ρ = (insert i S)ᶜ.piecewise x (Function.update ρ i false) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [Finset.piecewise, hiSc, hx]
        · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
      rw [hpw]
      exact ih₀ h0
    · simp only [Bool.cond_true]
      have hpw : Sᶜ.piecewise x ρ = (insert i S)ᶜ.piecewise x (Function.update ρ i true) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [Finset.piecewise, hiSc, hx]
        · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
      rw [hpw]
      exact ih₁ h1

/-- Evaluating a valid PTF decision tree at any `x` agrees with `f x`. -/
theorem ValidPTFTree.computes {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    {t : DecisionTree ι (PTFLeaf ι)} (hv : ValidPTFTree p f t) (x : ι → Bool) :
    (t.eval x).func x = f x := by
  have h := hv.eval_spec x
  have hpw : (∅ : Finset ι)ᶜ.piecewise x (fun _ ↦ false) = x := by
    funext j; simp [Finset.piecewise]
  rw [hpw] at h
  exact h.2

/-- Every leaf polynomial of a valid PTF tree has degree at most `d` when `p` has degree at most
`d`, and represents its leaf function. -/
@[expose] def AllLeavesLowDegree (d : ℕ) : DecisionTree ι (PTFLeaf ι) → Prop
  | .leaf L => L.poly ∈ lowDegree ℝ ι d ∧ RepresentsPTF L.poly L.func
  | .node _ t₀ t₁ => AllLeavesLowDegree d t₀ ∧ AllLeavesLowDegree d t₁

/-- Validity implies `AllLeavesLowDegree d t` whenever `p ∈ lowDegree ℝ ι d` and
`RepresentsPTF p f`. -/
theorem ValidPTFTreeFrom.allLeavesLowDegree {d : ℕ} {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : RepresentsPTF p f)
    {S : Finset ι} {ρ : ι → Bool} {t : DecisionTree ι (PTFLeaf ι)}
    (hv : ValidPTFTreeFrom p f S ρ t) : AllLeavesLowDegree d t := by
  induction t generalizing S ρ with
  | leaf L =>
    obtain ⟨_, hLpoly, hLfunc⟩ := hv
    refine ⟨hLpoly ▸ restrictPoly_mem_lowDegree hp S ρ, fun x ↦ ?_⟩
    rw [hLpoly, hLfunc, signRound_restrictPoly, restrictBool_apply, restrictBool_apply]
    exact hrep (Sᶜ.piecewise x ρ)
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨_, h0, h1⟩ := hv
    exact ⟨ih₀ h0, ih₁ h1⟩

/-- Helper: build a complete binary decision tree querying a list of distinct variables `vars`
disjoint from `S`, placing restricted `(p, f)` leaves at the bottom. -/
private def queryListTree (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool) :
    List ι → Finset ι → (ι → Bool) → DecisionTree ι (PTFLeaf ι)
  | [], S, ρ => .leaf ⟨S, restrictPoly p S ρ, restrictBool f S ρ⟩
  | i :: l, S, ρ =>
      .node i (queryListTree p f l (insert i S) (Function.update ρ i false))
        (queryListTree p f l (insert i S) (Function.update ρ i true))

private theorem depth_queryListTree (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool)
    (l : List ι) (S : Finset ι) (ρ : ι → Bool) :
    (queryListTree p f l S ρ).depth = l.length := by
  induction l generalizing S ρ with
  | nil => rfl
  | cons i l ih =>
    simp [queryListTree, ih]

private theorem valid_queryListTree (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool)
    (l : List ι) (S : Finset ι) (ρ : ι → Bool)
    (hnd : l.Nodup) (hdisj : ∀ i ∈ l, i ∉ S) :
    ValidPTFTreeFrom p f S ρ (queryListTree p f l S ρ) := by
  induction l generalizing S ρ with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    refine ⟨hdisj i (List.mem_cons_self ..), ?_, ?_⟩
    · refine ih (insert i S) (Function.update ρ i false) hnd.2 fun j hj hmem ↦ ?_
      rcases Finset.mem_insert.1 hmem with rfl | hjS
      · exact hnd.1 hj
      · exact hdisj j (List.mem_cons_of_mem i hj) hjS
    · refine ih (insert i S) (Function.update ρ i true) hnd.2 fun j hj hmem ↦ ?_
      rcases Finset.mem_insert.1 hmem with rfl | hjS
      · exact hnd.1 hj
      · exact hdisj j (List.mem_cons_of_mem i hj) hjS

private theorem eval_queryListTree (p : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool)
    (l : List ι) (S : Finset ι) (ρ x : ι → Bool)
    (hnd : l.Nodup) (hdisj : ∀ a ∈ l, a ∉ S) :
    (queryListTree p f l S ρ).eval (Sᶜ.piecewise x ρ) =
      ⟨S ∪ l.toFinset,
        restrictPoly p (S ∪ l.toFinset) (Sᶜ.piecewise x ρ),
        restrictBool f (S ∪ l.toFinset) (Sᶜ.piecewise x ρ)⟩ := by
  induction l generalizing S ρ with
  | nil =>
    simp only [queryListTree, DecisionTree.eval_leaf, List.toFinset_nil, Finset.union_empty]
    congr 1
    · funext y; rw [restrictPoly_apply, restrictPoly_apply]; congr 1; funext j
      by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj]
    · funext y; rw [restrictBool_apply, restrictBool_apply]; congr 1; funext j
      by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have haS : a ∉ S := hdisj a (List.mem_cons_self ..)
    have haSc : a ∈ Sᶜ := Finset.mem_compl.2 haS
    simp only [queryListTree, DecisionTree.eval_node]
    have hval : (Sᶜ.piecewise x ρ) a = x a := by simp [Finset.piecewise, haSc]
    rw [hval]
    have hpw : Sᶜ.piecewise x ρ =
        (insert a S)ᶜ.piecewise x (Function.update ρ a (x a)) := by
      funext j
      by_cases hja : j = a
      · subst hja; simp [Finset.piecewise, haSc]
      · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hja]
    have hdisj' : ∀ b ∈ rest, b ∉ insert a S := fun b hb hmem ↦ by
      rcases Finset.mem_insert.1 hmem with rfl | hbS
      · exact hnd.1 hb
      · exact hdisj b (List.mem_cons_of_mem a hb) hbS
    have hunion : insert a S ∪ rest.toFinset = S ∪ (a :: rest).toFinset := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    cases hxa : x a
    · simp only [Bool.cond_false]
      rw [hpw, hxa, ih (insert a S) (Function.update ρ a false) hnd.2 hdisj', hunion,
        ← hxa, ← hpw]
    · simp only [Bool.cond_true]
      rw [hpw, hxa, ih (insert a S) (Function.update ρ a true) hnd.2 hdisj', hunion,
        ← hxa, ← hpw]

/-- One-stage refinement step: given a restricted subfunction `(p_S, f_S)` on `Sᶜ`, construct a
valid subtree of depth at most `K` whose bad-leaf probability is at most `1 - 1 / (2 C^d)`. -/
private theorem single_stage_step {d : ℕ} (hd : 1 ≤ d) {τ τtilde : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hτt0 : 0 < τtilde) (hτt_le : τtilde ≤ τ)
    (htp_le : tauPrime d τtilde ≤ τ)
    {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : RepresentsPTF p f)
    (S : Finset ι) (ρ : ι → Bool) :
    let K : ℕ := Nat.ceil (alphaLarge d τ / τtilde)
    ∃ t : DecisionTree ι (PTFLeaf ι),
      ValidPTFTreeFrom p f S ρ t ∧
      t.depth ≤ K ∧
      leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t ≤ 1 - 1 / (2 * constC ^ d) := by
  classical
  intro K
  let pS : (ι → Bool) → ℝ := restrictPoly p S ρ
  let fS : (ι → Bool) → Bool := restrictBool f S ρ
  have hpS : pS ∈ lowDegree ℝ ι d := restrictPoly_mem_lowDegree hp S ρ
  have hrepS : RepresentsPTF pS fS := fun x ↦ by
    change signRound (restrictPoly p S ρ) x = restrictBool f S ρ x
    rw [signRound_restrictPoly, restrictBool_apply, restrictBool_apply]
    exact hrep (Sᶜ.piecewise x ρ)
  by_cases hvar0 : variance pS = 0
  · -- `pS` is constant, so `fS` is constant, hence a single good leaf!
    refine ⟨.leaf ⟨S, pS, fS⟩, ⟨rfl, rfl, rfl⟩, Nat.zero_le K, ?_⟩
    have hconst : ∀ x, pS x = 𝔼 y, pS y := (variance_eq_zero_iff pS).1 hvar0
    have hgood : IsGoodLeaf τ ⟨S, pS, fS⟩ := by
      right
      refine ⟨fS (fun _ ↦ false), ?_⟩
      have hfconst : fS = fun _ ↦ fS (fun _ ↦ false) := by
        funext x
        rw [← hrepS x, ← hrepS (fun _ ↦ false), signRound_apply, signRound_apply,
          hconst x, hconst (fun _ ↦ false)]
      rw [hfconst, ptfDist_self]
      exact hτ0.le
    rw [leafProb_leaf_of_neg (P := fun L ↦ ¬ IsGoodLeaf τ L) (not_not.2 hgood)]
    have hC : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
    have hle : 1 / (2 * constC ^ d) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  · have hvar_pos : 0 < variance pS := lt_of_le_of_ne (variance_nonneg pS) (Ne.symm hvar0)
    -- Normalize `pS` to unit variance `pN := (√Var[pS])⁻¹ * pS`.
    let s : ℝ := √(variance pS)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hvar_pos
    let pN : (ι → Bool) → ℝ := fun x ↦ s⁻¹ * pS x
    have hpN : pN ∈ lowDegree ℝ ι d := Submodule.smul_mem _ s⁻¹ hpS
    have hvarN : variance pN = 1 := by
      dsimp [pN]
      rw [variance_const_mul, inv_pow, Real.sq_sqrt hvar_pos.le, inv_mul_cancel₀ hvar_pos.ne']
    have hrepN : RepresentsPTF pN fS := fun x ↦ by
      rw [← hrepS x, signRound_apply, signRound_apply]
      have : pN x < 0 ↔ pS x < 0 := by
        dsimp [pN]
        exact mul_neg_iff.trans (by simp [inv_pos.2 hs_pos, not_lt.2 (inv_pos.2 hs_pos).le])
      simp [this]
    -- Apply Lemma 3.14 to `(pN, fS)` with an antitone influence ordering `e`.
    obtain ⟨e, hanti⟩ := exists_antitone_influence_equiv pN
    have h314 := lemma_3_14 hd hτt0 (lt_of_le_of_lt hτt_le hτ1) hτ0 hτ1 e hpN hvarN hrepN hanti
    rcases h314 with hreg | hclose | ⟨k, hkK, hsmall⟩
    · -- Case 1: `pN` (hence `pS`) is already `τ̃`-regular, hence `τ`-regular.
      refine ⟨.leaf ⟨S, pS, fS⟩, ⟨rfl, rfl, rfl⟩, Nat.zero_le K, ?_⟩
      have hregS : IsRegular τ pS :=
        ((isRegular_const_mul (inv_ne_zero hs_pos.ne')).1 hreg).mono hτt_le
      have hgood : IsGoodLeaf τ ⟨S, pS, fS⟩ := Or.inl hregS
      rw [leafProb_leaf_of_neg (P := fun L ↦ ¬ IsGoodLeaf τ L) (not_not.2 hgood)]
      have hC : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
      have hle : 1 / (2 * constC ^ d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · -- Case 2: Query the unrestricted coordinates among `H = {x | e.symm x < K}`.
      let H : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).val < K
      let Qset : Finset ι := H \ S
      let l : List ι := Qset.toList
      let t := queryListTree p f l S ρ
      have hv : ValidPTFTreeFrom p f S ρ t :=
        valid_queryListTree p f l S ρ (Finset.nodup_toList _) fun i hi ↦
          (Finset.mem_sdiff.1 (Finset.mem_toList.1 hi)).2
      have hdepth : t.depth ≤ K := by
        rw [depth_queryListTree, Finset.length_toList]
        have h1 : #Qset ≤ #H := Finset.card_le_card Finset.sdiff_subset
        have h2 : #H ≤ K := by
          have hinj : H.image (fun x ↦ (e.symm x).val) ⊆ Finset.range K := by
            intro m hm
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
            exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
          calc #H = #(H.image fun x ↦ (e.symm x).val) :=
                (Finset.card_image_of_injective _ fun a b hab ↦
                  e.symm.injective (Fin.ext hab)).symm
            _ ≤ #(Finset.range K) := Finset.card_le_card hinj
            _ = K := Finset.card_range K
        exact h1.trans h2
      -- Relate `leafProb` to the density in `hclose`.
      refine ⟨t, hv, hdepth, ?_⟩
      have hcomp := leafProb_add_leafProb_not (IsGoodLeaf τ) t
      -- Show `1 / (2 C^d) ≤ leafProb (IsGoodLeaf τ) t`.
      have hgood_lb : 1 / (2 * constC ^ d) ≤ leafProb (IsGoodLeaf τ) t := by
        rw [leafProb_eq_expect_of_noDupPathFrom _ S ρ t hv.noDupPathFrom]
        -- For every `x`, the leaf reached by `Sᶜ.piecewise x ρ` fixes `S ∪ Qset = S ∪ H`,
        -- and `restrictBool f (S ∪ H) (Sᶜ.piecewise x ρ) = restrictBool fS H x`!
        have hleaf_eq : ∀ x : ι → Bool,
            (t.eval (Sᶜ.piecewise x ρ)).func = restrictBool fS H x := by
          intro x
          have hev := eval_queryListTree p f l S ρ x (Finset.nodup_toList _) fun i hi ↦
            (Finset.mem_sdiff.1 (Finset.mem_toList.1 hi)).2
          rw [hev]
          funext y
          dsimp [fS]
          rw [restrictBool_apply, restrictBool_apply, restrictBool_apply]
          congr 1
          funext j
          have hunion : S ∪ l.toFinset = S ∪ H := by
            ext z; simp [l, Qset]
          rw [hunion]
          by_cases hjS : j ∈ S <;> by_cases hjH : j ∈ H <;> simp [Finset.piecewise, hjS, hjH]
        calc 1 / (2 * constC ^ d)
            ≤ cubeProb (fun x : ι → Bool ↦ IsCloseToConst τ (restrictBool fS H x)) := hclose
          _ = 𝔼 x : ι → Bool, (if IsCloseToConst τ (restrictBool fS H x) then (1 : ℝ) else 0) :=
              cubeProb_eq_expect _
          _ ≤ 𝔼 x : ι → Bool,
            (if IsGoodLeaf τ (t.eval (Sᶜ.piecewise x ρ)) then (1 : ℝ) else 0) := by
              refine expect_le_expect fun x _ ↦ ?_
              by_cases h : IsCloseToConst τ (restrictBool fS H x)
              · have hgood : IsGoodLeaf τ (t.eval (Sᶜ.piecewise x ρ)) :=
                  Or.inr (by rwa [hleaf_eq x])
                simp [h, hgood]
              · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    · -- Case 3: Query the unrestricted coordinates among `H = {x | e.symm x < k}`.
      let H : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).val < k
      let Qset : Finset ι := H \ S
      let l : List ι := Qset.toList
      let t := queryListTree p f l S ρ
      have hv : ValidPTFTreeFrom p f S ρ t :=
        valid_queryListTree p f l S ρ (Finset.nodup_toList _) fun i hi ↦
          (Finset.mem_sdiff.1 (Finset.mem_toList.1 hi)).2
      have hdepth : t.depth ≤ K := by
        rw [depth_queryListTree, Finset.length_toList]
        have h1 : #Qset ≤ #H := Finset.card_le_card Finset.sdiff_subset
        have h2 : #H ≤ k := by
          have hinj : H.image (fun x ↦ (e.symm x).val) ⊆ Finset.range k := by
            intro m hm
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
            exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
          calc #H = #(H.image fun x ↦ (e.symm x).val) :=
                (Finset.card_image_of_injective _ fun a b hab ↦
                  e.symm.injective (Fin.ext hab)).symm
            _ ≤ #(Finset.range k) := Finset.card_le_card hinj
            _ = k := Finset.card_range k
        exact h1.trans (h2.trans hkK)
      refine ⟨t, hv, hdepth, ?_⟩
      have hcomp := leafProb_add_leafProb_not (IsGoodLeaf τ) t
      have hgood_lb : 1 / (2 * constC ^ d) ≤ leafProb (IsGoodLeaf τ) t := by
        rw [leafProb_eq_expect_of_noDupPathFrom _ S ρ t hv.noDupPathFrom]
        have hleaf_poly : ∀ x : ι → Bool,
            (t.eval (Sᶜ.piecewise x ρ)).poly = restrictPoly pS H x := by
          intro x
          have hev := eval_queryListTree p f l S ρ x (Finset.nodup_toList _) fun i hi ↦
            (Finset.mem_sdiff.1 (Finset.mem_toList.1 hi)).2
          rw [hev]
          funext y
          dsimp [pS]
          rw [restrictPoly_apply, restrictPoly_apply, restrictPoly_apply]
          congr 1
          funext j
          have hunion : S ∪ l.toFinset = S ∪ H := by
            ext z; simp [l, Qset]
          rw [hunion]
          by_cases hjS : j ∈ S <;> by_cases hjH : j ∈ H <;> simp [Finset.piecewise, hjS, hjH]
        calc 1 / (2 * constC ^ d)
            ≤ cubeProb (fun x : ι → Bool ↦ IsRegular (tauPrime d τtilde) (restrictPoly pN H x)) :=
              hsmall
          _ = 𝔼 x : ι → Bool,
                (if IsRegular (tauPrime d τtilde) (restrictPoly pN H x) then (1 : ℝ) else 0) :=
              cubeProb_eq_expect _
          _ ≤ 𝔼 x : ι → Bool,
            (if IsGoodLeaf τ (t.eval (Sᶜ.piecewise x ρ)) then (1 : ℝ) else 0) := by
              refine expect_le_expect fun x _ ↦ ?_
              by_cases h : IsRegular (tauPrime d τtilde) (restrictPoly pN H x)
              · have hregS : IsRegular τ (t.eval (Sᶜ.piecewise x ρ)).poly := by
                  rw [hleaf_poly x]
                  have hscale : restrictPoly pN H x = fun y ↦ s⁻¹ * restrictPoly pS H x y := rfl
                  rw [hscale] at h
                  exact ((isRegular_const_mul (inv_ne_zero hs_pos.ne')).1 h).mono htp_le
                have hgood : IsGoodLeaf τ (t.eval (Sᶜ.piecewise x ρ)) := Or.inl hregS
                simp [h, hgood]
              · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
      linarith

/-- Iterate `single_stage_step` for `m` stages, growing the tree at every bad leaf. -/
private theorem iterate_stages {d : ℕ} (hd : 1 ≤ d) {τ τtilde : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hτt0 : 0 < τtilde) (hτt_le : τtilde ≤ τ)
    (htp_le : tauPrime d τtilde ≤ τ)
    {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : RepresentsPTF p f)
    (m : ℕ) (S : Finset ι) (ρ : ι → Bool) :
    let K : ℕ := Nat.ceil (alphaLarge d τ / τtilde)
    ∃ t : DecisionTree ι (PTFLeaf ι),
      ValidPTFTreeFrom p f S ρ t ∧
      t.depth ≤ m * K ∧
      leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t ≤ (1 - 1 / (2 * constC ^ d)) ^ m := by
  intro K
  induction m generalizing S ρ with
  | zero =>
    refine ⟨.leaf ⟨S, restrictPoly p S ρ, restrictBool f S ρ⟩, ⟨rfl, rfl, rfl⟩, by simp, ?_⟩
    rw [pow_zero]
    exact leafProb_le_one _ _
  | succ m ih =>
    obtain ⟨t₁, hv₁, hd₁, hbad₁⟩ := single_stage_step hd hτ0 hτ1 hτt0 hτt_le htp_le hp hrep S ρ
    -- Helper: replace every bad leaf of `t` with a valid depth-`≤ m * K` subtree from `ih`.
    have hgrow : ∀ (t : DecisionTree ι (PTFLeaf ι)) (U : Finset ι) (σ : ι → Bool),
        ValidPTFTreeFrom p f U σ t →
        ∃ t' : DecisionTree ι (PTFLeaf ι),
          ValidPTFTreeFrom p f U σ t' ∧
          t'.depth ≤ t.depth + m * K ∧
          leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t' ≤
            leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t * (1 - 1 / (2 * constC ^ d)) ^ m := by
      intro t
      induction t with
      | leaf L =>
        intro U σ hv
        classical
        by_cases hgood : IsGoodLeaf τ L
        · refine ⟨.leaf L, hv, Nat.le_add_right _ _, ?_⟩
          rw [leafProb_leaf_of_neg (P := fun L ↦ ¬ IsGoodLeaf τ L) (not_not.2 hgood), zero_mul]
        · obtain ⟨sub, hsubv, hsubd, hsubbad⟩ := ih U σ
          refine ⟨sub, hsubv, by simpa using hsubd, ?_⟩
          rwa [leafProb_leaf_of_pos (P := fun L ↦ ¬ IsGoodLeaf τ L) hgood, one_mul]
      | node i t₀ t₁ ih₀ ih₁ =>
        intro U σ hv
        obtain ⟨hi, h0, h1⟩ := hv
        obtain ⟨t₀', h0', hd₀', hb₀'⟩ := ih₀ (insert i U) (Function.update σ i false) h0
        obtain ⟨t₁', h1', hd₁', hb₁'⟩ := ih₁ (insert i U) (Function.update σ i true) h1
        refine ⟨.node i t₀' t₁', ⟨hi, h0', h1'⟩, ?_, ?_⟩
        · simp only [DecisionTree.depth_node]
          omega
        · rw [leafProb_node, leafProb_node]
          linarith
    obtain ⟨t₂, hv₂, hd₂, hbad₂⟩ := hgrow t₁ S ρ hv₁
    refine ⟨t₂, hv₂, ?_, ?_⟩
    · calc t₂.depth ≤ t₁.depth + m * K := hd₂
        _ ≤ K + m * K := Nat.add_le_add_right hd₁ _
        _ = (m + 1) * K := by ring
    · have hnn : 0 ≤ (1 - 1 / (2 * constC ^ d)) ^ m := by
        refine pow_nonneg ?_ m
        have hC : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
        have hle : 1 / (2 * constC ^ d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      calc leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t₂
          ≤ leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t₁ * (1 - 1 / (2 * constC ^ d)) ^ m := hbad₂
        _ ≤ (1 - 1 / (2 * constC ^ d)) * (1 - 1 / (2 * constC ^ d)) ^ m :=
            mul_le_mul_of_nonneg_right hbad₁ hnn
        _ = (1 - 1 / (2 * constC ^ d)) ^ (m + 1) := by ring

/-- Explicit depth function for Theorem 1.1:
`depthBound d τ = ⌈(1 / τ) * (2000 * d * (log(1/τ) + 2)) ^ (10 * d)⌉`. -/
@[expose] noncomputable def depthBound (d : ℕ) (τ : ℝ) : ℕ :=
  Nat.ceil ((1 / τ) * (2000 * (d : ℝ) * (Real.log (1 / τ) + 2)) ^ (10 * d))

/-- **Theorem 1.1** (`paper.md:41`, Regularity Lemma for low-degree PTFs):
For any degree-`d` PTF `f = sign(p)` (`d ≥ 1`) and any `τ > 0`, there is a decision tree `T`
of depth at most `depthBound d τ = (1 / τ) * (d * log(1 / τ))^{O(d)}` (for `0 < τ < 1/2`, and
depth `0` for `τ ≥ 1/2`) with variables at the internal nodes (no repeated queries along any path)
and degree-`d` PTF restrictions `(p_ρ, f_ρ)` at the leaves computing `f`, such that a uniform
random root-to-leaf path reaches a leaf where either `p_ρ` is `τ`-regular or `f_ρ` is `τ`-close
to a constant function with probability at least `1 - τ`. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {p : (ι → Bool) → ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ lowDegree ℝ ι d) (hrep : RepresentsPTF p f) :
    ∃ T : DecisionTree ι (PTFLeaf ι),
      ValidPTFTree p f T ∧
      AllLeavesLowDegree d T ∧
      T.depth ≤ depthBound d τ ∧
      1 - τ ≤ leafProb (IsGoodLeaf τ) T := by
  by_cases hτhalf : 1 / 2 ≤ τ
  · -- If `τ ≥ 1/2`, every Boolean function is already `1/2`-close (hence `τ`-close) to constant!
    let T : DecisionTree ι (PTFLeaf ι) := .leaf ⟨∅, restrictPoly p ∅ (fun _ ↦ false),
      restrictBool f ∅ (fun _ ↦ false)⟩
    have hv : ValidPTFTree p f T := ⟨rfl, rfl, rfl⟩
    refine ⟨T, hv, hv.allLeavesLowDegree hp hrep, Nat.zero_le _, ?_⟩
    have hgood : IsGoodLeaf τ ⟨∅, restrictPoly p ∅ (fun _ ↦ false),
        restrictBool f ∅ (fun _ ↦ false)⟩ :=
      Or.inr ((isCloseToConst_half _).mono hτhalf)
    dsimp only [T]
    rw [leafProb_leaf_of_pos hgood]
    linarith
  · have hτ1 : τ < 1 / 2 := lt_of_not_ge hτhalf
    have hlogτ : Real.log 2 < Real.log (1 / τ) :=
      Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hτ]; linarith)
    have hlogτ_pos : 0 < Real.log (1 / τ) := lt_trans (Real.log_pos (by norm_num)) hlogτ
    -- Set `M = (1000 * d * (log(1/τ) + 2))^(3 d)` and `τ̃ = τ / M`.
    let B : ℝ := 1000 * (d : ℝ) * (Real.log (1 / τ) + 2)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have hB_ge : (2000 : ℝ) ≤ B := by nlinarith
    have hB_pos : 0 < B := by linarith
    let M : ℝ := B ^ (3 * d)
    have hM_ge1 : 1 ≤ M := one_le_pow₀ (by linarith)
    have hM_pos : 0 < M := by positivity
    let τtilde : ℝ := τ / M
    have hτt0 : 0 < τtilde := div_pos hτ hM_pos
    have hτt_le : τtilde ≤ τ := div_le_self hτ.le hM_ge1
    -- Verify `tauPrime d τtilde ≤ τ`.
    have htp_le : tauPrime d τtilde ≤ τ := by
      unfold tauPrime
      have hdiv : (200 * (d : ℝ) * (Real.log (1 / τtilde) + 1)) ^ d * (τ / M) =
          ((200 * (d : ℝ) * (Real.log (1 / τtilde) + 1)) ^ d / M) * τ := by ring
      rw [hdiv]
      refine mul_le_of_le_one_left hτ.le ?_
      rw [div_le_one hM_pos]
      have hM_eq : M = (B ^ 3) ^ d := by dsimp [M]; rw [← pow_mul, mul_comm 3 d]
      rw [hM_eq]
      have hlog_τt_nn : 0 ≤ Real.log (1 / τtilde) :=
        Real.log_nonneg (by rw [one_le_div hτt0]; linarith)
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have hlog_inv : Real.log (1 / τtilde) = Real.log (1 / τ) + 3 * (d : ℝ) * Real.log B := by
        dsimp [τtilde, M]
        have h1 : 1 / (τ / B ^ (3 * d)) = (1 / τ) * B ^ (3 * d) := by field_simp
        rw [h1, Real.log_mul (div_pos one_pos hτ).ne' (pow_pos hB_pos _).ne', Real.log_pow]
        push_cast; ring
      rw [hlog_inv]
      have hlogB_le : Real.log B ≤ B := (Real.log_le_sub_one_of_pos hB_pos).trans (by linarith)
      have h1 : Real.log (1 / τ) + 3 * (d : ℝ) * Real.log B + 1 ≤ 4 * (d : ℝ) * B := by
        have hlt1 : Real.log (1 / τ) + 1 ≤ B := by nlinarith
        nlinarith
      have h2 : 800 * (d : ℝ) ^ 2 ≤ B ^ 2 := by
        have hBd : 1000 * (d : ℝ) ≤ B := by nlinarith
        nlinarith
      nlinarith
    -- Pick number of stages `m = Nat.ceil (2 * constC ^ d * Real.log (1 / τ))`.
    let m : ℕ := Nat.ceil (2 * constC ^ d * Real.log (1 / τ))
    obtain ⟨T, hv, hdT, hbad⟩ :=
      iterate_stages hd hτ hτ1 hτt0 hτt_le htp_le hp hrep m ∅ (fun _ ↦ false)
    refine ⟨T, hv, hv.allLeavesLowDegree hp hrep, ?_, ?_⟩
    · -- Depth bound: `m * K ≤ depthBound d τ`.
      refine hdT.trans ?_
      unfold depthBound
      suffices hreal : ((m * Nat.ceil (alphaLarge d τ / τtilde) : ℕ) : ℝ) ≤
          (1 / τ) * (2000 * (d : ℝ) * (Real.log (1 / τ) + 2)) ^ (10 * d) by
        exact_mod_cast hreal.trans (Nat.le_ceil _)
      push_cast
      let B2 : ℝ := 2000 * (d : ℝ) * (Real.log (1 / τ) + 2)
      have hB2_ge : (4000 : ℝ) ≤ B2 := by nlinarith
      have hB_le_B2 : B ≤ B2 := by nlinarith
      have hm_le : (m : ℝ) ≤ 3 * constC ^ d * (Real.log (1 / τ) + 2) := by
        have hceil := Nat.ceil_lt_add_one
          (show 0 ≤ 2 * constC ^ d * Real.log (1 / τ) by positivity [one_lt_constC])
        have hC1 : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
        nlinarith
      have hK_le : ((Nat.ceil (alphaLarge d τ / τtilde) : ℕ) : ℝ) ≤
          (alphaLarge d τ + 1) * M / τ := by
        have halpha_nn : 0 ≤ alphaLarge d τ := alphaLarge_nonneg d hτ (by linarith)
        have hceil := Nat.ceil_lt_add_one (div_nonneg halpha_nn hτt0.le)
        have hdiv : alphaLarge d τ / τtilde = alphaLarge d τ * M / τ := by
          dsimp [τtilde]; rw [div_div_eq_mul_div]
        rw [hdiv] at hceil ⊢
        have h1_le : 1 ≤ M / τ := by rw [one_le_div hτ]; linarith
        have hadd : alphaLarge d τ * M / τ + 1 ≤ (alphaLarge d τ + 1) * M / τ := by
          have : (alphaLarge d τ + 1) * M / τ = alphaLarge d τ * M / τ + M / τ := by ring
          linarith
        linarith
      have halpha1 : alphaLarge d τ + 1 ≤ B2 ^ 2 := alphaLarge_add_one_le hd hτ (by linarith)
      have hC_le_B2 : constC ^ d ≤ B2 ^ (2 * d) := by
        rw [pow_mul]
        refine pow_le_pow_left₀ (by positivity [one_lt_constC]) ?_ d
        rw [constC_eq]
        nlinarith
      have hM_le_B2 : M ≤ B2 ^ (3 * d) := pow_le_pow_left₀ hB_pos.le hB_le_B2 (3 * d)
      have h3log : 3 * (Real.log (1 / τ) + 2) ≤ B2 := by dsimp [B2]; nlinarith
      have hC_pos : 0 < constC ^ d := by positivity [one_lt_constC]
      have halpha_nn : 0 ≤ alphaLarge d τ := alphaLarge_nonneg d hτ (by linarith)
      calc (m : ℝ) * ((Nat.ceil (alphaLarge d τ / τtilde) : ℕ) : ℝ)
          ≤ (3 * constC ^ d * (Real.log (1 / τ) + 2)) * ((alphaLarge d τ + 1) * M / τ) := by
            gcongr
        _ = (1 / τ) * ((3 * (Real.log (1 / τ) + 2)) * constC ^ d * (alphaLarge d τ + 1) * M) := by
            ring
        _ ≤ (1 / τ) * (B2 * B2 ^ (2 * d) * B2 ^ 2 * B2 ^ (3 * d)) := by
            gcongr
        _ = (1 / τ) * B2 ^ (5 * d + 3) := by
            congr 1; ring
        _ ≤ (1 / τ) * B2 ^ (10 * d) := by
            gcongr
            · linarith
            · omega
    · -- Bad-leaf probability `≤ (1 - 1/(2 C^d))^m ≤ exp(-m/(2 C^d)) ≤ τ`.
      have hcomp := leafProb_add_leafProb_not (IsGoodLeaf τ) T
      have hle_τ : (1 - 1 / (2 * constC ^ d)) ^ m ≤ τ := by
        have hbase : 1 - 1 / (2 * constC ^ d) ≤ Real.exp (-(1 / (2 * constC ^ d))) := by
          linarith [Real.add_one_le_exp (-(1 / (2 * constC ^ d)))]
        have hnn : 0 ≤ 1 - 1 / (2 * constC ^ d) := by
          have hC : 1 ≤ constC ^ d := one_le_pow₀ one_lt_constC.le
          have hle : 1 / (2 * constC ^ d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        calc (1 - 1 / (2 * constC ^ d)) ^ m
            ≤ (Real.exp (-(1 / (2 * constC ^ d)))) ^ m := pow_le_pow_left₀ hnn hbase m
          _ = Real.exp (-((m : ℝ) / (2 * constC ^ d))) := by
              rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-Real.log (1 / τ)) := by
              refine Real.exp_le_exp.2 (neg_le_neg ?_)
              rw [le_div_iff₀ (by positivity [one_lt_constC])]
              have hm := Nat.le_ceil (2 * constC ^ d * Real.log (1 / τ))
              linarith
          _ = τ := by
              rw [Real.exp_neg, Real.exp_log (div_pos one_pos hτ), one_div, inv_inv]
      linarith

end MainRegularityLemma

end Papers.toc_v010a002
