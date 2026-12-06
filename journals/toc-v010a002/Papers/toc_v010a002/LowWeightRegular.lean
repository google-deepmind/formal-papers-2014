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

public import Papers.toc_v010a002.CarberyWright
import Papers.toc_v010a002.Background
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
# Low-Weight Approximators for Low-Degree Polynomial Threshold Functions (Sections 4.1–4.2)

Formalizes Sections 4.1 and 4.2 and Theorem 1.2 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`)
strictly under standard Lean axioms:

* `Papers.toc_v010a002.claim_4_2`: Claim 4.2 (anti-concentration of `τ`-regular degree-`d`
  polynomials with unit variance).
* `Papers.toc_v010a002.lemma_4_1`: Lemma 4.1 (degree-`d` low-weight integer approximators for
  sufficiently regular PTFs, preserving support outside empty set).
* `Papers.toc_v010a002.theorem_1_2`: Theorem 1.2 (every degree-`d` PTF has an `ε`-approximating
  integer-weight PTF of degree `≤ d + depthBound d τ` and weight
  `≤ 2 ^ (4 * depthBound d τ) * (max n 1) ^ d * (constW12 * d / ε) ^ (18 * d)`).
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

section RegularAntiConcentration

/-! ### Section 4.1: Claim 4.2 and Lemma 4.1 -/

/-- Explicit universal constant for Claim 4.2. -/
@[expose] def constC42 : ℝ := 4 * constMOO + 2 * constCW

/-- Regularity threshold `τ(d, ε) = (ε / (4 * constC42 * d)) ^ (8 * d)` used in Lemma 4.1. -/
@[expose] noncomputable def tau41 (d : ℕ) (ε : ℝ) : ℝ :=
  (ε / (4 * constC42 * (d : ℝ))) ^ (8 * d)

/-- Explicit universal base constant for the weight bound in Lemma 4.1. -/
@[expose] def constW41 : ℝ := 84 * 72 ^ 2 * (4 * constC42) ^ 16

theorem constC42_ge_one : 1 ≤ constC42 := by
  unfold constC42
  linarith [one_le_constMOO, one_le_constCW]

theorem constW41_ge_one : 1 ≤ constW41 := by
  unfold constW41
  have h1 : (1 : ℝ) ≤ (4 * constC42) ^ 16 :=
    one_le_pow₀ (by linarith [constC42_ge_one])
  nlinarith

theorem tau41_pos {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) : 0 < tau41 d ε := by
  unfold tau41
  have hc : 0 < constC42 := lt_of_lt_of_le zero_lt_one constC42_ge_one
  positivity

theorem tau41_le_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    tau41 d ε ≤ 1 := by
  unfold tau41
  have hc : 1 ≤ constC42 := constC42_ge_one
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_one (by positivity)]
  nlinarith

/-- For `d ≥ 1` and `ε ∈ (0, 1]`, `tau41 d ε ≤ ε`. -/
theorem tau41_le_self {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    tau41 d ε ≤ ε := by
  unfold tau41
  have hc : 1 ≤ constC42 := constC42_ge_one
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have h4 : (1 : ℝ) ≤ 4 * constC42 * (d : ℝ) := by nlinarith
  have hbase : ε / (4 * constC42 * (d : ℝ)) ≤ ε := div_le_self hε0.le h4
  have hpow : (ε / (4 * constC42 * (d : ℝ))) ^ (8 * d) ≤
      (ε / (4 * constC42 * (d : ℝ))) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
  rw [pow_one] at hpow
  exact hpow.trans hbase

private theorem tau41_rpow_eq {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    tau41 d ε ^ (1 / (8 * (d : ℝ))) = ε / (4 * constC42 * (d : ℝ)) := by
  unfold tau41
  have hc : 0 < constC42 := lt_of_lt_of_le zero_lt_one constC42_ge_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hexp : ((8 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) = 1 := by
    push_cast
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  rw [hexp, Real.rpow_one]

private theorem lemma_4_1_weight_algebra {n d : ℕ} (hd : 1 ≤ d) {ε Ke : ℝ}
    (hε0 : 0 < ε) (hKe_pos : 0 < Ke) (hKe_ub : Ke ≤ 72 / ε) :
    42 * Ke ^ d / (tau41 d ε ^ 2 / (2 * (n : ℝ) * Ke) ^ d) ≤
      (n : ℝ) ^ d * (constW41 * (d : ℝ) / ε) ^ (18 * d) := by
  have hc_pos : 0 < constC42 := lt_of_lt_of_le zero_lt_one constC42_ge_one
  have hw_pos : 0 < constW41 := lt_of_lt_of_le zero_lt_one constW41_ge_one
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have h42_pow : (42 : ℝ) * 2 ^ d ≤ 84 ^ d := by
    calc (42 : ℝ) * 2 ^ d ≤ 42 ^ d * 2 ^ d := by
          gcongr; exact le_self_pow₀ (by norm_num) (by omega)
      _ = 84 ^ d := by rw [← mul_pow]; norm_num
  have hτ_inv : 1 / tau41 d ε ^ 2 = (4 * constC42 * (d : ℝ) / ε) ^ (16 * d) := by
    unfold tau41
    rw [← pow_mul, show 8 * d * 2 = 16 * d by ring, one_div, ← inv_pow, inv_div]
  have hbase : (2 * (n : ℝ) * Ke) ^ d = 2 ^ d * (n : ℝ) ^ d * Ke ^ d := by
    rw [mul_pow, mul_pow]
  rw [div_div_eq_mul_div, hbase]
  calc 42 * Ke ^ d * (2 ^ d * (n : ℝ) ^ d * Ke ^ d) / tau41 d ε ^ 2
      = (n : ℝ) ^ d * (42 * 2 ^ d) * (Ke ^ 2) ^ d * (1 / tau41 d ε ^ 2) := by
        rw [← pow_mul, mul_comm 2 d, pow_mul]; ring
    _ ≤ (n : ℝ) ^ d * 84 ^ d * ((72 / ε) ^ 2) ^ d * (4 * constC42 * (d : ℝ) / ε) ^ (16 * d) := by
        rw [hτ_inv]
        gcongr
    _ = (n : ℝ) ^ d * (84 * 72 ^ 2 * (4 * constC42) ^ 16 * (d : ℝ) ^ 16 / ε ^ 18) ^ d := by
        have h16 : (4 * constC42 * (d : ℝ) / ε) ^ (16 * d) =
            ((4 * constC42) ^ 16 * (d : ℝ) ^ 16 / ε ^ 16) ^ d := by
          rw [pow_mul, div_pow, mul_pow]
        rw [h16]
        have hdiv2 : ((72 / ε) ^ 2) ^ d = (72 ^ 2 / ε ^ 2) ^ d := by rw [div_pow]
        rw [hdiv2, mul_assoc ((n : ℝ) ^ d), mul_assoc ((n : ℝ) ^ d), ← mul_pow, ← mul_pow]
        congr 2
        field_simp
    _ ≤ (n : ℝ) ^ d * (constW41 * (d : ℝ) / ε) ^ (18 * d) := by
        have hd16 : (d : ℝ) ^ 16 ≤ (d : ℝ) ^ 18 := pow_le_pow_right₀ hd1 (by norm_num)
        have hw18 : constW41 ≤ constW41 ^ 18 := le_self_pow₀ constW41_ge_one (by norm_num)
        rw [pow_mul]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
        rw [div_pow, mul_pow constW41 (d : ℝ) 18]
        have hconst_eq : (84 : ℝ) * 72 ^ 2 * (4 * constC42) ^ 16 = constW41 := rfl
        rw [hconst_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul hw18 hd16 (by positivity) (by positivity))
          (by positivity)

/-- Elementary bound `d ^ (1 / (8 * d)) ≤ 2` for all `d ≥ 1`. -/
private theorem nat_rpow_inv_eight_le_two {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ (1 / (8 * (d : ℝ))) ≤ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hle : (d : ℝ) ≤ (2 : ℝ) ^ (8 * d) := by
    have hnat : d ≤ 2 ^ (8 * d) := by
      calc d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ (8 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have h1 := Real.rpow_le_rpow hd_pos.le hle (by positivity : (0 : ℝ) ≤ 1 / (8 * (d : ℝ)))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  have hexp : ((8 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) = 1 := by
    push_cast
    have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp
  rwa [hexp, Real.rpow_one] at h1

/-- **Claim 4.2** (`paper.md:508`): if `p : (Fin n → Bool) → ℝ` is a `τ`-regular degree-`d`
polynomial with `variance p = 1`, then
`Pr_x[|p(x)| ≤ τ] ≤ constC42 * d * τ ^ (1 / (8 * d))`. -/
theorem claim_4_2 {n d : ℕ} {τ : ℝ}
    {p : (Fin n → Bool) → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) d) (hvar : variance p = 1)
    (hreg : IsRegular τ p) :
    (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ) ≤
      constC42 * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by
  classical
  -- `variance p = 1` implies `1 ≤ d`, `1 ≤ n`, and `0 < τ`.
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hv0 : variance p = 0 := by
      rw [variance_eq_sum_fourierCoeff_sq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hpos : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hp hpos]; ring
    linarith
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hv0 : variance p = 0 := by
      rw [variance_eq_sum_fourierCoeff_sq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exfalso
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.2 hne
      exact Fin.elim0 x
    linarith
  have htot_ge : 1 ≤ totalInfluence p := by linarith [variance_le_totalInfluence p]
  have hτ0 : 0 < τ := by
    have h0le : 0 ≤ influence ⟨0, hn1⟩ p := influence_nonneg _ _
    have hreg0 : influence ⟨0, hn1⟩ p ≤ τ * totalInfluence p := hreg ⟨0, hn1⟩
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have : τ * totalInfluence p < 0 := mul_neg_of_neg_of_pos hlt (by linarith)
      linarith
    · have hall0 : ∀ i : Fin n, influence i p ≤ 0 := fun i ↦ by
        have := hreg i
        rwa [heq, zero_mul] at this
      have htot_le : totalInfluence p ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall0 i
      linarith
  by_cases hτ1 : 1 < τ
  · have hdens_le1 : (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ) ≤ 1 := by
      exact_mod_cast dens_le_one
    have hrpow : 1 ≤ τ ^ (1 / (8 * (d : ℝ))) := Real.one_le_rpow hτ1.le (by positivity)
    have hc42 : 1 ≤ constC42 := constC42_ge_one
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
    have h1 : 1 ≤ constC42 * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc42 hd1) hrpow
    exact hdens_le1.trans h1
  · push Not at hτ1
    have hinf : ∀ i : Fin n, influence i p ≤ (d : ℝ) * τ := by
      intro i
      have htot : totalInfluence p ≤ (d : ℝ) := by
        have h := totalInfluence_le_deg_mul_variance hp
        rwa [hvar, mul_one] at h
      calc influence i p ≤ τ * totalInfluence p := hreg i
        _ ≤ τ * (d : ℝ) := mul_le_mul_of_nonneg_left htot hτ0.le
        _ = (d : ℝ) * τ := mul_comm _ _
    have hd_rpow := nat_rpow_inv_eight_le_two hd
    by_cases hdτ : 1 < (d : ℝ) * τ
    · -- Trivial case `d * τ > 1`: `constC42 * d * τ^{1/(8d)} ≥ 1`.
      have hτ_lb : (d : ℝ)⁻¹ < τ := by
        have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
        rw [inv_lt_iff_one_lt_mul₀' hdpos]
        exact hdτ
      have hprod_ge1 : (1 : ℝ) ≤ ((d : ℝ) * τ) ^ (1 / (8 * (d : ℝ))) :=
        Real.one_le_rpow hdτ.le (by positivity)
      rw [Real.mul_rpow (Nat.cast_nonneg d) hτ0.le] at hprod_ge1
      have hτ_rpow_ge : 1 / 2 ≤ τ ^ (1 / (8 * (d : ℝ))) := by
        have hpos : 0 ≤ τ ^ (1 / (8 * (d : ℝ))) := by positivity
        nlinarith
      have hdens_le1 :
          (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ) ≤ 1 := by
        exact_mod_cast dens_le_one
      have hc42 : 2 ≤ constC42 := by
        unfold constC42
        linarith [one_le_constMOO, one_le_constCW]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      have hcd : (2 : ℝ) ≤ constC42 * (d : ℝ) := by nlinarith
      have h1 : (1 : ℝ) ≤ constC42 * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by nlinarith
      exact hdens_le1.trans h1
    · push Not at hdτ
      let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
      -- Pick a threshold `s ∈ [-2 * τ, -τ)` separating `{x | p x < -τ}` from `{x | -τ ≤ p x}`.
      let Neg : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ p x < -τ
      have hex_s : ∃ s : ℝ, -2 * τ ≤ s ∧ s < -τ ∧
          (Finset.univ.filter fun x : Fin n → Bool ↦ p x < -τ) =
            Finset.univ.filter fun x : Fin n → Bool ↦ p x ≤ s := by
        by_cases hne : Neg.Nonempty
        · let m : ℝ := Neg.sup' hne p
          have hm_lt : m < -τ := (Finset.sup'_lt_iff hne).2 fun x hx ↦ (Finset.mem_filter.1 hx).2
          refine ⟨max (-2 * τ) ((m +
            (-τ)) / 2), le_max_left _ _, max_lt (by linarith) (by linarith), ?_⟩
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx
            have hxm : p x ≤ m := Finset.le_sup' p (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
            exact le_trans (by linarith) (le_max_right _ _)
          · intro hx
            have hmax_lt : max (-2 * τ) ((m + (-τ)) / 2) < -τ :=
              max_lt (by linarith) (by linarith)
            linarith
        · refine ⟨-2 * τ, le_rfl, by linarith, ?_⟩
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx; exfalso
            have : x ∈ Neg := Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
            simp [hne] at this
          · intro hx; linarith
      obtain ⟨s, hs_ge, hs_lt, hs_eq⟩ := hex_s
      -- Express `dens {|p x| ≤ τ} = dens {p x ≤ τ} - dens {p x ≤ s}`.
      have hdiff_dens : (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ) =
          (dens ({x : Fin n → Bool | p x ≤ τ} : Finset (Fin n → Bool)) : ℝ) -
          (dens ({x : Fin n → Bool | p x ≤ s} : Finset (Fin n → Bool)) : ℝ) := by
        let A : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ p x ≤ τ
        let B : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ p x ≤ s
        let E : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ |p x| ≤ τ
        have hBA : B ⊆ A := fun x hx ↦
          Finset.mem_filter.2 ⟨Finset.mem_univ x, by linarith [(Finset.mem_filter.1 hx).2]⟩
        have hEsdiff : E = A \ B := by
          ext x
          simp only [E, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            abs_le]
          have hiff : p x ≤ s ↔ p x < -τ := by
            have := Finset.ext_iff.1 hs_eq x
            simpa using this.symm
          rw [hiff, not_lt]
          tauto
        rw [show ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) = E from rfl, hEsdiff]
        have hcard : #(A \ B) + #B = #A := Finset.card_sdiff_add_card_eq_card hBA
        have hcast : (#(A \ B) : ℝ) = (#A : ℝ) - (#B : ℝ) := by
          have : (#(A \ B) : ℝ) + (#B : ℝ) = (#A : ℝ) := by exact_mod_cast hcard
          linarith
        simp only [dens, NNRat.cast_div, NNRat.cast_natCast, hcast, sub_div]
        rfl
      -- Apply Theorem 2.5 at `t = τ` and `t = s`, and Theorem 2.4 at `t = 0, ε = 2 * τ`.
      have h25_hi := (abs_le.1 (theorem_2_5 hp hvar hinf τ)).2
      have h25_lo := (abs_le.1 (theorem_2_5 hp hvar hinf s)).1
      have h24 := theorem_2_4 hp (by linarith) 0 (ε := 2 * τ) (by positivity)
      rw [hvar, Real.sqrt_one, mul_one] at h24
      have hgauss_diff : μ.real {G | multilinearEval (fourierCoeff p) G ≤ τ} -
          μ.real {G | multilinearEval (fourierCoeff p) G ≤ s} ≤
          μ.real {G | |multilinearEval (fourierCoeff p) G - 0| ≤ 2 * τ} := by
        have hsub : {G : Fin n → ℝ | multilinearEval (fourierCoeff p) G ≤ τ} ⊆
            {G | multilinearEval (fourierCoeff p) G ≤ s} ∪
            {G | |multilinearEval (fourierCoeff p) G - 0| ≤ 2 * τ} := by
          intro G hG
          change multilinearEval (fourierCoeff p) G ≤ τ at hG
          rcases le_or_gt (multilinearEval (fourierCoeff p) G) s with hle | hgt
          · exact Or.inl hle
          · exact Or.inr (show |multilinearEval (fourierCoeff p) G - 0| ≤ 2 * τ by
              rw [sub_zero, abs_le]; constructor <;> linarith)
        have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
        linarith
      have h2τ_rpow : (2 * τ) ^ (1 / (d : ℝ)) ≤ 2 * τ ^ (1 / (8 * (d : ℝ))) := by
        rw [Real.mul_rpow (by norm_num) hτ0.le]
        have h1d : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 hd) (by positivity)
        have h2le : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d
            _ = 2 := Real.rpow_one _
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        have hτle : τ ^ (1 / (d : ℝ)) ≤ τ ^ (1 / (8 * (d : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1
            (one_div_le_one_div_of_le (by positivity) (by nlinarith))
        exact mul_le_mul h2le hτle (by positivity) (by norm_num)
      have hdτ_rpow : ((d : ℝ) * τ) ^ (1 / (8 * (d : ℝ))) ≤ 2 * τ ^ (1 / (8 * (d : ℝ))) := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) hτ0.le]
        exact mul_le_mul_of_nonneg_right hd_rpow (by positivity)
      have hmoo_nn : 0 ≤ constMOO := constMOO_nonneg
      have hcw_nn : 0 ≤ constCW := constCW_nonneg
      calc (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ)
          ≤ (μ.real {G | multilinearEval (fourierCoeff p) G ≤ τ} -
              μ.real {G | multilinearEval (fourierCoeff p) G ≤ s}) +
              2 * (constMOO * (d : ℝ) * ((d : ℝ) * τ) ^ (1 / (8 * (d : ℝ)))) := by linarith
        _ ≤ constCW * (d : ℝ) * (2 * τ) ^ (1 / (d : ℝ)) +
              2 * (constMOO * (d : ℝ) * (2 * τ ^ (1 / (8 * (d : ℝ))))) := by
            have h1 := hgauss_diff.trans h24
            have h2 : 2 * (constMOO * (d : ℝ) * ((d : ℝ) * τ) ^ (1 / (8 * (d : ℝ)))) ≤
                2 * (constMOO * (d : ℝ) * (2 * τ ^ (1 / (8 * (d : ℝ))))) := by gcongr
            linarith
        _ ≤ constCW * (d : ℝ) * (2 * τ ^ (1 / (8 * (d : ℝ)))) +
              2 * (constMOO * (d : ℝ) * (2 * τ ^ (1 / (8 * (d : ℝ))))) := by gcongr
        _ = constC42 * (d : ℝ) * τ ^ (1 / (8 * (d : ℝ))) := by unfold constC42; ring

/-- Elementary rounding bound: `|(round u : ℝ)| ≤ 2 * |u|` for all `u : ℝ`. -/
private theorem abs_round_le_two_mul_abs (u : ℝ) : |(round u : ℝ)| ≤ 2 * |u| := by
  by_cases h : |u| < 1 / 2
  · have h1 := abs_lt.1 h
    have hfl : round u = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      exact ⟨by linarith, by linarith⟩
    rw [hfl, Int.cast_zero, abs_zero]
    positivity
  · push Not at h
    have hdist : |u - (round u : ℝ)| ≤ 1 / 2 := abs_sub_round u
    have htri : |(round u : ℝ)| - |u| ≤ |u - (round u : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (round u : ℝ) u
      rw [abs_sub_comm] at this
      exact this
    linarith

/-- **Lemma 4.1** (`paper.md:504`): given `d ≥ 1` and `ε ∈ (0, 1]`, let `τ = tau41 d ε`. For any
`τ`-regular degree-`d` polynomial `p : (Fin n → Bool) → ℝ` with `variance p = 1`, there exists a
degree-`d` integer-coefficient polynomial `q` (`StrictlyRepresentsPTF q (signRound q)`) that
preserves zero non-constant Fourier coefficients, has weight
`polyWeight q ≤ (n : ℝ) ^ d * (constW41 * d / ε) ^ (18 * d)`, and satisfies
`ptfDist (signRound p) (signRound q) ≤ ε`. -/
theorem lemma_4_1 {n d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p : (Fin n → Bool) → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) d) (hvar : variance p = 1)
    (hreg : IsRegular (tau41 d ε) p) :
    ∃ q : (Fin n → Bool) → ℝ,
      q ∈ lowDegree ℝ (Fin n) d ∧
      HasIntCoeffs q ∧
      StrictlyRepresentsPTF q (signRound q) ∧
      (∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff p S = 0 → fourierCoeff q S = 0) ∧
      polyWeight q ≤ (n : ℝ) ^ d * (constW41 * (d : ℝ) / ε) ^ (18 * d) ∧
      ptfDist (signRound p) (signRound q) ≤ ε := by
  classical
  -- From `variance p = 1`, necessarily `1 ≤ n`.
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hv0 : variance p = 0 := by
      rw [variance_eq_sum_fourierCoeff_sq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      exfalso
      obtain ⟨i, _⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hS).2
      exact Fin.elim0 i
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
  have h1_le_w : (1 : ℝ) ≤ (n : ℝ) ^ d * (constW41 * (d : ℝ) / ε) ^ (18 * d) := by
    have hbase : (1 : ℝ) ≤ constW41 * (d : ℝ) / ε := by
      rw [one_le_div hε0]
      nlinarith [constW41_ge_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hn1))
      (one_le_pow₀ hbase)
  let Ke : ℝ := 4 * Real.exp 1 * (Real.log (4 / ε) + 2)
  have hlog4_nn : 0 ≤ Real.log (4 / ε) :=
    Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hKe_ge : 8 * Real.exp 1 ≤ Ke := by dsimp [Ke]; nlinarith [Real.exp_pos 1]
  have hKe_pos : 0 < Ke := lt_of_lt_of_le (by positivity) hKe_ge
  let M0 : ℝ := Ke ^ ((d : ℝ) / 2)
  have hM0_pos : 0 < M0 := Real.rpow_pos_of_pos hKe_pos _
  -- Case 1: Large constant term `M0 < |p̂(∅)|`.
  by_cases hconst_big : M0 < |fourierCoeff p ∅|
  · let q : (Fin n → Bool) → ℝ := fun _ ↦ if 0 ≤ fourierCoeff p ∅ then 1 else -1
    refine ⟨q, const_mem_lowDegree _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro S
      by_cases hS : S = ∅
      · subst hS
        refine ⟨if 0 ≤ fourierCoeff p ∅ then 1 else -1, ?_⟩
        dsimp [q]; rw [fourierCoeff_const, ite_eq_left rfl]; split_ifs <;> simp
      · refine ⟨0, ?_⟩
        dsimp [q]; rw [fourierCoeff_const, ite_eq_right hS]; simp
    · intro x
      dsimp [q]
      split_ifs <;> (unfold signVal; norm_num)
    · intro S hS _
      dsimp [q]; rw [fourierCoeff_const, ite_eq_right hS]
    · have hw1 : polyWeight q = 1 := by
        dsimp [q]
        rw [polyWeight_const]
        split_ifs <;> norm_num
      rw [hw1]; exact h1_le_w
    · -- Tail bound on `p' x := p x - p̂(∅)` (`‖p'‖_2 = 1`).
      let p' : (Fin n → Bool) → ℝ := fun x ↦ p x - fourierCoeff p ∅
      have hp'deg : p' ∈ lowDegree ℝ (Fin n) d :=
        Submodule.sub_mem _ hp (const_mem_lowDegree _ _)
      have hp'norm : lpNorm 2 p' = 1 := by
        rw [lpNorm_two]
        have hsq : 𝔼 x, p' x ^ 2 = variance p := by
          rw [variance_eq_expect_sq_sub]
          have hEp : 𝔼 y, p y = fourierCoeff p ∅ := by simp [fourierCoeff, chi_empty]
          refine expect_congr rfl fun x _ ↦ by dsimp [p']; rw [hEp]
        rw [hsq, hvar, Real.sqrt_one]
      have hM0_ge : √(2 * Real.exp 1) ^ d ≤ M0 := by
        dsimp [M0]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have h1 : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_pos 1]) (by positivity)
      have htail := lowDegree_tail_bound hp'deg (by linarith : 0 < lpNorm 2 p') hM0_ge
      rw [hp'norm, mul_one] at htail
      have hsub : (Finset.univ.filter fun x : Fin n → Bool ↦ signRound p x ≠ signRound q x) ⊆
          Finset.univ.filter fun x : Fin n → Bool ↦ M0 ≤ |p' x| := by
        intro x hx
        have hne := (Finset.mem_filter.1 hx).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
        by_contra hlt
        push Not at hlt
        have hp_eq : p x = fourierCoeff p ∅ + p' x := by dsimp [p']; ring
        have hlt_abs : |p' x| < |fourierCoeff p ∅| := hlt.trans hconst_big
        have hbd := abs_lt.1 hlt_abs
        by_cases hpos : 0 ≤ fourierCoeff p ∅
        · rw [abs_of_nonneg hpos] at hbd
          have hpx : 0 < p x := by linarith
          have hqx : q x = 1 := by dsimp [q]; rw [ite_eq_left hpos]
          simp [signRound_apply, hqx, not_lt.2 hpx.le] at hne
        · push Not at hpos
          rw [abs_of_neg hpos] at hbd
          have hpx : p x < 0 := by linarith
          have hqx : q x = -1 := by dsimp [q]; rw [ite_eq_right (not_le.2 hpos)]
          simp [signRound_apply, hqx, hpx] at hne
      rw [ptfDist_eq_dens]
      have hmono : (dens ({x : Fin n → Bool | signRound p x ≠ signRound q x} :
            Finset (Fin n → Bool)) : ℝ) ≤
          (dens ({x : Fin n → Bool | M0 ≤ |p' x|} : Finset (Fin n → Bool)) : ℝ) := by
        exact_mod_cast dens_le_dens hsub
      have hexp_le : Real.exp (-((d : ℝ) / (2 * Real.exp 1) * M0 ^ (2 / (d : ℝ)))) ≤ ε := by
        have hM0_pow : M0 ^ (2 / (d : ℝ)) = Ke := by
          dsimp [M0]
          rw [← Real.rpow_mul hKe_pos.le]
          have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
          have h1 : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp
          rw [h1, Real.rpow_one]
        rw [hM0_pow]
        have hsimp : (d : ℝ) / (2 * Real.exp 1) * Ke = 2 * (d : ℝ) * (Real.log (4 / ε) + 2) := by
          dsimp [Ke]
          have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp; ring
        rw [hsimp]
        have hlog_le : Real.log (4 / ε) ≤ 2 * (d : ℝ) * (Real.log (4 / ε) + 2) := by nlinarith
        calc Real.exp (-(2 * (d : ℝ) * (Real.log (4 / ε) + 2)))
            ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.2 (neg_le_neg hlog_le)
          _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          _ ≤ ε := by linarith
      exact hmono.trans (htail.trans hexp_le)
  · -- Case 2: Bounded constant term `|p̂(∅)| ≤ M0`.
    push Not at hconst_big
    let τ : ℝ := tau41 d ε
    have hτ0 : 0 < τ := tau41_pos hd hε0
    have hτ1 : τ ≤ 1 := tau41_le_one hd hε0 hε1
    let α : ℝ := τ / (2 * (n : ℝ) * Ke) ^ ((d : ℝ) / 2)
    have hα_pos : 0 < α := by positivity
    have hα_sq : α ^ 2 = τ ^ 2 / (2 * (n : ℝ) * Ke) ^ d := by
      dsimp [α]
      have hden : ((2 * (n : ℝ) * Ke) ^ ((d : ℝ) / 2)) ^ 2 = (2 * (n : ℝ) * Ke) ^ d := by
        rw [← Real.rpow_natCast ((2 * (n : ℝ) * Ke) ^ ((d : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        have h1 : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
        rw [h1, Real.rpow_natCast]
      rw [div_pow, hden]
    let z : Finset (Fin n) → ℤ := fun S ↦
      if S = ∅ then 0 else round (fourierCoeff p S / α)
    let z0 : ℤ := 2 * Int.floor (fourierCoeff p ∅ / α) + 1
    let qReal : (Fin n → Bool) → ℝ := fun x ↦
      fourierCoeff p ∅ + ∑ S : Finset (Fin n) with S ≠ ∅, ((z S : ℝ) * α) * chi ℝ S x
    let q : (Fin n → Bool) → ℝ := fun x ↦
      (z0 : ℝ) + ∑ S : Finset (Fin n) with S ≠ ∅, ((2 * z S : ℤ) : ℝ) * chi ℝ S x
    -- Fourier coefficients of `q` and `qReal`.
    have hcoeff_q : ∀ S : Finset (Fin n),
        fourierCoeff q S = if S = ∅ then (z0 : ℝ) else ((2 * z S : ℤ) : ℝ) := by
      intro S
      have hq_exp : q = fun x ↦ ∑ T : Finset (Fin n),
          (if T = ∅ then (z0 : ℝ) else ((2 * z T : ℤ) : ℝ)) * chi ℝ T x := by
        funext x
        dsimp [q]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp only [↓reduceIte, chi_empty, mul_one]
        congr 1
        have herase : Finset.univ.erase (∅ : Finset (Fin n)) =
            Finset.univ.filter fun T : Finset (Fin n) ↦ T ≠ ∅ := by ext T; simp
        rw [herase]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [ite_eq_right (Finset.mem_filter.1 hT).2]
      rw [hq_exp, fourierCoeff_sum_mul_chi]
    have hcoeff_qReal : ∀ S : Finset (Fin n),
        fourierCoeff qReal S = if S = ∅ then fourierCoeff p ∅ else (z S : ℝ) * α := by
      intro S
      have hq_exp : qReal = fun x ↦ ∑ T : Finset (Fin n),
          (if T = ∅ then fourierCoeff p ∅ else (z T : ℝ) * α) * chi ℝ T x := by
        funext x
        dsimp [qReal]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp only [↓reduceIte, chi_empty, mul_one]
        congr 1
        have herase : Finset.univ.erase (∅ : Finset (Fin n)) =
            Finset.univ.filter fun T : Finset (Fin n) ↦ T ≠ ∅ := by ext T; simp
        rw [herase]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [ite_eq_right (Finset.mem_filter.1 hT).2]
      rw [hq_exp, fourierCoeff_sum_mul_chi]
    have hq_pres_zero : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff p S = 0 →
      fourierCoeff q S = 0 := by
      intro S hS h0
      rw [hcoeff_q S, ite_eq_right hS]
      simp [z, hS, h0]
    have hq_deg : q ∈ lowDegree ℝ (Fin n) d := by
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
      intro S hS
      have hne : S ≠ ∅ := by intro h0; subst h0; simp at hS
      exact hq_pres_zero S hne (fourierCoeff_eq_zero_of_mem_lowDegree hp hS)
    have hq_int : HasIntCoeffs q := by
      intro S
      rw [hcoeff_q S]
      split_ifs
      · exact ⟨z0, rfl⟩
      · exact ⟨2 * z S, rfl⟩
    -- Non-vanishing of `q` and exact sign agreement with `qReal` whenever `qReal x ≠ 0`.
    have hchi_int : ∀ (S : Finset (Fin n)) (x : Fin n → Bool),
        ∃ k : ℤ, chi ℝ S x = (k : ℝ) := fun S x ↦ by
      unfold chi
      refine ⟨∏ i ∈ S, (if x i then (-1 : ℤ) else 1), ?_⟩
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> simp
    have hq_strict_and_sign : ∀ x : Fin n → Bool,
        q x ≠ 0 ∧ (0 < qReal x → 0 < q x) ∧ (qReal x < 0 → q x < 0) := by
      intro x
      choose chiZ hchiZ using fun S ↦ hchi_int S x
      let K : ℤ := ∑ S : Finset (Fin n) with S ≠ ∅, z S * chiZ S
      have hqReal_eq : qReal x / α = fourierCoeff p ∅ / α + (K : ℝ) := by
        dsimp [qReal, K]
        rw [add_div, Int.cast_sum, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Int.cast_mul, ← hchiZ S]
        have hαne : α ≠ 0 := hα_pos.ne'
        field_simp
      have hq_eq : q x = ((2 * (Int.floor (fourierCoeff p ∅ / α) + K) + 1 : ℤ) : ℝ) := by
        dsimp [q, z0, K]
        push_cast
        have hsum : ∑ S with S ≠ ∅, (2 : ℝ) * (z S : ℝ) * chi ℝ S x =
            2 * ∑ S with S ≠ ∅, (z S : ℝ) * (chiZ S : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ by rw [hchiZ S]; ring
        rw [hsum]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hq_eq]
        have hodd : 2 * (Int.floor (fourierCoeff p ∅ / α) + K) + 1 ≠ 0 := by omega
        exact_mod_cast hodd
      · intro hpos
        have hdiv : 0 < qReal x / α := div_pos hpos hα_pos
        rw [hqReal_eq] at hdiv
        have hlt : fourierCoeff p ∅ / α < (Int.floor (fourierCoeff p ∅ / α) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hge0 : (0 : ℤ) ≤ Int.floor (fourierCoeff p ∅ / α) + K := by
          have h1 : (0 : ℝ) < ((Int.floor (fourierCoeff p ∅ / α) + K : ℤ) : ℝ) + 1 := by
            push_cast; linarith
          have h2 : (-1 : ℤ) < Int.floor (fourierCoeff p ∅ / α) + K := by
            have : ((-1 : ℤ) : ℝ) < ((Int.floor (fourierCoeff p ∅ / α) + K : ℤ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          omega
        rw [hq_eq]
        exact_mod_cast (show (0 : ℤ) < 2 * (Int.floor (fourierCoeff p ∅ / α) + K) + 1 by omega)
      · intro hneg
        have hdiv : qReal x / α < 0 := div_neg_of_neg_of_pos hneg hα_pos
        rw [hqReal_eq] at hdiv
        have hle : (Int.floor (fourierCoeff p ∅ / α) : ℝ) ≤ fourierCoeff p ∅ / α := Int.floor_le _
        have hlt0 : Int.floor (fourierCoeff p ∅ / α) + K < 0 := by
          have : ((Int.floor (fourierCoeff p ∅ / α) + K : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this
        rw [hq_eq]
        exact_mod_cast (show 2 * (Int.floor (fourierCoeff p ∅ / α) + K) + 1 < 0 by omega)
    -- Bound the weight `polyWeight q`.
    have hweight : polyWeight q ≤ (n : ℝ) ^ d * (constW41 * (d : ℝ) / ε) ^ (18 * d) := by
      rw [polyWeight_eq_sum_fourierCoeff_sq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      have h0 : fourierCoeff q ∅ ^ 2 ≤ 8 * M0 ^ 2 / α ^ 2 + 18 := by
        rw [hcoeff_q ∅, ite_eq_left rfl]
        have hfl_abs : |(Int.floor (fourierCoeff p ∅ / α) : ℝ)| ≤ |fourierCoeff p ∅| / α + 1 := by
          have h1 : (Int.floor (fourierCoeff p ∅ / α) : ℝ) ≤ fourierCoeff p ∅ / α := Int.floor_le _
          have h2 : fourierCoeff p ∅ / α - 1 < (Int.floor (fourierCoeff p ∅ / α) : ℝ) := by
            linarith [Int.lt_floor_add_one (fourierCoeff p ∅ / α)]
          rw [abs_le]
          have habs : |fourierCoeff p ∅ / α| = |fourierCoeff p ∅| / α := by
            rw [abs_div, abs_of_pos hα_pos]
          have h3 := abs_le.1 (le_of_eq habs)
          constructor <;> linarith
        have hz0_abs : |(z0 : ℝ)| ≤ 2 * (|fourierCoeff p ∅| / α) + 3 := by
          dsimp [z0]; push_cast
          calc |2 * (Int.floor (fourierCoeff p ∅ / α) : ℝ) + 1|
              ≤ |2 * (Int.floor (fourierCoeff p ∅ / α) : ℝ)| + |1| := abs_add_le _ _
            _ = 2 * |(Int.floor (fourierCoeff p ∅ / α) : ℝ)| + 1 := by simp [abs_mul]
            _ ≤ 2 * (|fourierCoeff p ∅| / α + 1) + 1 := by linarith
            _ = 2 * (|fourierCoeff p ∅| / α) + 3 := by ring
        have hsq1 : (z0 : ℝ) ^ 2 ≤ (2 * (|fourierCoeff p ∅| / α) + 3) ^ 2 := by
          rw [← sq_abs (z0 : ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) hz0_abs 2
        have hsq2 : (2 * (|fourierCoeff p ∅| / α) + 3) ^ 2 ≤
          8 * (|fourierCoeff p ∅| / α) ^ 2 + 18 := by
          nlinarith [sq_nonneg (2 * (|fourierCoeff p ∅| / α) - 3)]
        have hM2 : (|fourierCoeff p ∅| / α) ^ 2 ≤ M0 ^ 2 / α ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hconst_big 2)
            (sq_nonneg α)
        have h8 : 8 * (|fourierCoeff p ∅| / α) ^ 2 ≤ 8 * M0 ^ 2 / α ^ 2 := by
          rw [mul_div_assoc]; linarith
        linarith
      have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff q S ^ 2 ≤
        16 / α ^ 2 := by
        have hterm : ∀ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
            fourierCoeff q S ^ 2 ≤ 16 / α ^ 2 * fourierCoeff p S ^ 2 := by
          intro S hS
          have hne : S ≠ ∅ := (Finset.mem_erase.1 hS).1
          rw [hcoeff_q S, ite_eq_right hne]
          push_cast
          have hzr : |(z S : ℝ)| ≤ 2 * |fourierCoeff p S / α| := by
            dsimp [z]; rw [ite_eq_right hne]; exact abs_round_le_two_mul_abs _
          have hsq : (z S : ℝ) ^ 2 ≤ 4 * (fourierCoeff p S ^ 2 / α ^ 2) := by
            rw [← sq_abs (z S : ℝ)]
            calc |(z S : ℝ)| ^ 2 ≤ (2 * |fourierCoeff p S / α|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hzr 2
              _ = 4 * (fourierCoeff p S / α) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
              _ = 4 * (fourierCoeff p S ^ 2 / α ^ 2) := by rw [div_pow]
          calc (2 * (z S : ℝ)) ^ 2 = 4 * (z S : ℝ) ^ 2 := by ring
            _ ≤ 4 * (4 * (fourierCoeff p S ^ 2 / α ^ 2)) := by linarith
            _ = 16 / α ^ 2 * fourierCoeff p S ^ 2 := by ring
        calc ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff q S ^ 2
            ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), (16 / α ^ 2 * fourierCoeff p S ^ 2) :=
              Finset.sum_le_sum hterm
          _ = 16 / α ^ 2 * ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff p S ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ = 16 / α ^ 2 * variance p := by
              rw [variance_eq_sum_fourierCoeff_sq]
              congr 1
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext S; simp
          _ = 16 / α ^ 2 := by rw [hvar, mul_one]
      have hM0_sq : M0 ^ 2 = Ke ^ d := by
        dsimp [M0]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hKe_pos.le]
        have h1 : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
        rw [h1, Real.rpow_natCast]
      have hα_le1 : α ^ 2 ≤ 1 := by
        rw [hα_sq]
        refine div_le_one_of_le₀ ?_ (by positivity)
        have hτsq : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
        have hbase : 1 ≤ 2 * (n : ℝ) * Ke := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith [Real.exp_pos 1, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
        exact hτsq.trans (one_le_pow₀ hbase)
      have h18_le : (18 : ℝ) ≤ 18 / α ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hα_pos)]; nlinarith
      have hKe_d1 : (1 : ℝ) ≤ Ke ^ d :=
        one_le_pow₀ (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)])
      have htot_le : fourierCoeff q ∅ ^ 2 +
            ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff q S ^ 2 ≤
          42 * Ke ^ d / α ^ 2 := by
        have h1 : 8 * M0 ^ 2 / α ^ 2 + 18 + 16 / α ^ 2 ≤ (8 * Ke ^ d + 34) / α ^ 2 := by
          rw [hM0_sq]
          have : 8 * Ke ^ d / α ^ 2 + 18 / α ^ 2 + 16 / α ^ 2 = (8 * Ke ^ d + 34) / α ^ 2 := by ring
          linarith
        have h2 : (8 * Ke ^ d + 34) / α ^ 2 ≤ 42 * Ke ^ d / α ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
        linarith
      -- Bound `Ke ≤ 72 / ε`.
      have hKe_ub : Ke ≤ 72 / ε := by
        dsimp [Ke]
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlog_le : Real.log (4 / ε) ≤ 4 / ε :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have h2_le : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
        calc 4 * Real.exp 1 * (Real.log (4 / ε) + 2)
            ≤ 4 * 3 * (4 / ε + 2 / ε) := by gcongr
          _ = 72 / ε := by ring
      refine htot_le.trans ?_
      rw [hα_sq]
      exact lemma_4_1_weight_algebra hd hε0 hKe_pos hKe_ub
    -- Bound the approximation error `ptfDist (signRound p) (signRound q) ≤ ε`.
    have hdist : ptfDist (signRound p) (signRound q) ≤ ε := by
      let e : (Fin n → Bool) → ℝ := fun x ↦ p x - qReal x
      have he_deg : e ∈ lowDegree ℝ (Fin n) d := by
        refine Submodule.sub_mem _ hp ?_
        rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
        intro S hS
        have hne : S ≠ ∅ := by intro h0; subst h0; simp at hS
        rw [hcoeff_qReal S, ite_eq_right hne]
        have h0 := fourierCoeff_eq_zero_of_mem_lowDegree hp hS
        simp [z, hne, h0]
      -- Bound `‖e‖_2 ≤ τ / (2 * Ke ^ (d / 2))`.
      have he_norm : lpNorm 2 e ≤ τ / (2 * Ke ^ ((d : ℝ) / 2)) := by
        have hsq : lpNorm 2 e ^ 2 ≤ (τ / (2 * Ke ^ ((d : ℝ) / 2))) ^ 2 := by
          rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq e]
          let Tdeg : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ d
          have hsum_eq : ∑ S : Finset (Fin n), fourierCoeff e S ^ 2 =
              ∑ S ∈ Tdeg, fourierCoeff e S ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Tdeg) fun S _ hS ↦ ?_
            have hgt : d < #S := by
              simp only [Tdeg, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS; exact hS
            rw [fourierCoeff_eq_zero_of_mem_lowDegree he_deg hgt, zero_pow two_ne_zero]
          rw [hsum_eq]
          have hterm : ∀ S ∈ Tdeg, fourierCoeff e S ^ 2 ≤ α ^ 2 / 4 := by
            intro S _
            have hce : fourierCoeff e S = fourierCoeff p S - fourierCoeff qReal S := by
              dsimp [e]; exact fourierCoeff_sub p qReal S
            rw [hce, hcoeff_qReal S]
            by_cases hS : S = ∅
            · subst hS; rw [ite_eq_left rfl, sub_self, zero_pow two_ne_zero]; positivity
            · rw [ite_eq_right hS]
              dsimp [z]; rw [ite_eq_right hS]
              have habs : |fourierCoeff p S - (round (fourierCoeff p S / α) : ℝ) * α| ≤ α / 2 := by
                have h1 : fourierCoeff p S - (round (fourierCoeff p S / α) : ℝ) * α =
                    α * (fourierCoeff p S / α - (round (fourierCoeff p S / α) : ℝ)) := by
                  have hαne : α ≠ 0 := hα_pos.ne'
                  field_simp
                rw [h1, abs_mul, abs_of_pos hα_pos]
                have h2 := abs_sub_round (fourierCoeff p S / α)
                calc α * |fourierCoeff p S / α - (round (fourierCoeff p S / α) : ℝ)|
                    ≤ α * (1 / 2) := mul_le_mul_of_nonneg_left h2 hα_pos.le
                  _ = α / 2 := by ring
              calc (fourierCoeff p S - (round (fourierCoeff p S / α) : ℝ) * α) ^ 2
                  = |fourierCoeff p S - (round (fourierCoeff p S / α) : ℝ) * α| ^ 2 :=
                    (sq_abs _).symm
                _ ≤ (α / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
                _ = α ^ 2 / 4 := by ring
          have hcardT : (#Tdeg : ℝ) ≤ (2 * (n : ℝ)) ^ d := by
            have h1 : #Tdeg ≤ (n + 1) ^ d := by
              simpa [Tdeg] using card_filter_card_le_le_pow (ι := Fin n) d
            have h2 : n + 1 ≤ 2 * n := by omega
            have h3 : #Tdeg ≤ (2 * n) ^ d := h1.trans (Nat.pow_le_pow_left h2 d)
            exact_mod_cast h3
          calc ∑ S ∈ Tdeg, fourierCoeff e S ^ 2
              ≤ ∑ _S ∈ Tdeg, (α ^ 2 / 4) := Finset.sum_le_sum hterm
            _ = (#Tdeg : ℝ) * (α ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (n : ℝ)) ^ d * (α ^ 2 / 4) := by gcongr
            _ = τ ^ 2 / (4 * Ke ^ d) := by
                have hpow : (2 * (n : ℝ) * Ke) ^ d = (2 * (n : ℝ)) ^ d * Ke ^ d := mul_pow _ _ d
                rw [hα_sq, hpow]
                have hne : (2 * (n : ℝ)) ^ d ≠ 0 := by positivity
                field_simp
            _ = (τ / (2 * Ke ^ ((d : ℝ) / 2))) ^ 2 := by
                have hKe_sq : (Ke ^ ((d : ℝ) / 2)) ^ 2 = Ke ^ d := by
                  rw [← Real.rpow_natCast (Ke ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hKe_pos.le]
                  have h1 : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
                  rw [h1, Real.rpow_natCast]
                rw [div_pow τ, mul_pow (2 : ℝ) (Ke ^ ((d : ℝ) / 2)) 2, hKe_sq]; norm_num
        rw [← abs_of_nonneg (lpNorm_nonneg 2 e),
          ← abs_of_nonneg (by positivity : 0 ≤ τ / (2 * Ke ^ ((d : ℝ) / 2)))]
        exact sq_le_sq.1 hsq
      -- Probability of error event (i): `dens {τ ≤ |e x|} ≤ ε / 2`.
      have herr_prob : (dens ({x : Fin n → Bool | τ ≤ |e x|} : Finset (Fin n →
        Bool)) : ℝ) ≤ ε / 2 := by
        rcases (lpNorm_nonneg 2 e).eq_or_lt with he0 | hepos
        · have he_zero : ∀ x, e x = 0 := by
            have hsq : 𝔼 x, e x ^ 2 = 0 := by rw [← lpNorm_two_sq, ← he0]; norm_num
            have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 hsq
            intro x; simpa using congrFun h0 x
          have hempty : (Finset.univ.filter fun x : Fin n → Bool ↦ τ ≤ |e x|) = ∅ := by
            ext x; simp [he_zero x, not_le.2 hτ0]
          rw [hempty, dens_empty, NNRat.cast_zero]; positivity
        · let te : ℝ := τ / lpNorm 2 e
          have hte_lb : 2 * Ke ^ ((d : ℝ) / 2) ≤ te := by
            dsimp [te]
            rw [le_div_iff₀ hepos]
            have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Ke ^ ((d : ℝ) / 2))).1 he_norm
            linarith
          have hte_ge : √(2 * Real.exp 1) ^ d ≤ te := by
            have h1 : √(2 * Real.exp 1) ^ d ≤ Ke ^ ((d : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              have hhalf : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
              rw [hhalf]
              exact Real.rpow_le_rpow (by positivity) (by linarith [Real.exp_pos 1]) (by positivity)
            linarith [Real.rpow_pos_of_pos hKe_pos ((d : ℝ) / 2)]
          have htail := lowDegree_tail_bound he_deg hepos hte_ge
          have hte_mul : te * lpNorm 2 e = τ := div_mul_cancel₀ τ hepos.ne'
          rw [hte_mul] at htail
          refine htail.trans ?_
          have hte_rpow : Ke ≤ te ^ (2 / (d : ℝ)) := by
            have hle : Ke ^ ((d : ℝ) / 2) ≤ te := by
              linarith [Real.rpow_pos_of_pos hKe_pos ((d : ℝ) / 2)]
            have h1 := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
            rw [← Real.rpow_mul hKe_pos.le] at h1
            have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
            have h2 : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp
            rwa [h2, Real.rpow_one] at h1
          have hsimp : (d : ℝ) / (2 * Real.exp 1) * Ke = 2 * (d : ℝ) * (Real.log (4 / ε) + 2) := by
            dsimp [Ke]
            have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp; ring
          have hlog_le : Real.log (4 / ε) ≤ (d : ℝ) / (2 * Real.exp 1) * te ^ (2 / (d : ℝ)) := by
            calc Real.log (4 / ε) ≤ 2 * (d : ℝ) * (Real.log (4 / ε) + 2) := by nlinarith
              _ = (d : ℝ) / (2 * Real.exp 1) * Ke := hsimp.symm
              _ ≤ (d : ℝ) / (2 * Real.exp 1) * te ^ (2 / (d : ℝ)) :=
                  mul_le_mul_of_nonneg_left hte_rpow (by positivity)
          calc Real.exp (-((d : ℝ) / (2 * Real.exp 1) * te ^ (2 / (d : ℝ))))
              ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.2 (neg_le_neg hlog_le)
            _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            _ ≤ ε / 2 := by linarith
      -- Probability of anti-concentration event (ii): `dens {|p x| ≤ τ} ≤ ε / 2`.
      have hanti_prob : (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n →
        Bool)) : ℝ) ≤ ε / 2 := by
        have h42 := claim_4_2 hp hvar hreg
        refine h42.trans ?_
        rw [show τ ^ (1 / (8 * (d : ℝ))) = ε / (4 * constC42 * (d : ℝ)) from tau41_rpow_eq hd hε0]
        have hcne : constC42 ≠ 0 := (lt_of_lt_of_le zero_lt_one constC42_ge_one).ne'
        have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hsimp : constC42 * (d : ℝ) * (ε / (4 * constC42 * (d : ℝ))) = ε / 4 := by field_simp
        linarith
      -- Combine (i) and (ii) via union bound.
      have hsub : (Finset.univ.filter fun x : Fin n → Bool ↦ signRound p x ≠ signRound q x) ⊆
          (Finset.univ.filter fun x : Fin n → Bool ↦ |p x| ≤ τ) ∪
          (Finset.univ.filter fun x : Fin n → Bool ↦ τ ≤ |e x|) := by
        intro x hx
        have hne := (Finset.mem_filter.1 hx).2
        rw [Finset.mem_union]
        by_contra hboth
        push Not at hboth
        have hp_big : τ < |p x| := by
          simpa [not_le] using (Finset.mem_filter.not.1 hboth.1)
        have he_small : |e x| < τ := by
          simpa [not_le] using (Finset.mem_filter.not.1 hboth.2)
        have hqReal_eq : qReal x = p x - e x := by dsimp [e]; ring
        have he_bd := abs_lt.1 he_small
        rcases lt_or_ge (p x) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hp_big
          have hqR_neg : qReal x < 0 := by linarith
          have hq_neg : q x < 0 := (hq_strict_and_sign x).2.2 hqR_neg
          simp [signRound_apply, hneg, hq_neg] at hne
        · rw [abs_of_nonneg hnn] at hp_big
          have hqR_pos : 0 < qReal x := by linarith
          have hq_pos : 0 < q x := (hq_strict_and_sign x).2.1 hqR_pos
          simp [signRound_apply, not_lt.2 hnn, not_lt.2 hq_pos.le] at hne
      rw [ptfDist_eq_dens]
      have hunion : (dens ({x : Fin n → Bool | signRound p x ≠ signRound q x} :
            Finset (Fin n → Bool)) : ℝ) ≤
          (dens ({x : Fin n → Bool | |p x| ≤ τ} : Finset (Fin n → Bool)) : ℝ) +
          (dens ({x : Fin n → Bool | τ ≤ |e x|} : Finset (Fin n → Bool)) : ℝ) := by
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        simp only [dens, NNRat.cast_div, NNRat.cast_natCast]
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard
      linarith
    exact ⟨q, hq_deg, hq_int, fun x ↦ by
      rcases lt_or_gt_of_ne (hq_strict_and_sign x).1 with h | h
      · simp [signRound_apply, h, signVal_true]
      · simp [signRound_apply, not_lt.2 h.le, signVal_false, h],
      hq_pres_zero, hweight, hdist⟩

end RegularAntiConcentration

end Papers.toc_v010a002
