module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Baker, Karma Dajani, Kan Jiang, "On
   univoque points for self-similar sets", arXiv:1406.3263 (v2), https://arxiv.org/abs/1406.3263.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_3263.BetaSubshift

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generic $\beta$ Subshift Corollary and Core/Endpoint Witnesses

This module formalizes the Lebesgue-measure-zero theorem for uniqueness of $1$, the generic
$\beta$ subshift-of-finite-type corollary (Corollary 4.8 of `arXiv:1406.3263v2`), and the
remaining Section 4 boundary and formula counterexamples under standard Lean axioms:
1. **Measure zero for uniqueness of $1$**: `uniqueOneBaseSet` and
   `volume_uniqueOneBaseSet_eq_zero`.
2. **Generic $\beta$ SFT corollary**: `ae_beta_mainTheorem1_hypotheses`.
3. **Core and closed-endpoint witnesses**: `errata_preprint_coreInterval_three_halves` and
   `errata_uniquecodings_closed_endpoint_one`.

## Main declarations

- `Papers.arxiv_1406_3263.uniqueOneBaseSet`,
  `Papers.arxiv_1406_3263.volume_uniqueOneBaseSet_eq_zero`,
  `Papers.arxiv_1406_3263.ae_beta_mainTheorem1_hypotheses`.
- `Papers.arxiv_1406_3263.errata_preprint_coreInterval_three_halves`,
  `Papers.arxiv_1406_3263.errata_uniquecodings_closed_endpoint_one`.

## Source correspondence

- `univoquecoding.tex`, Section 4 (lines 432–440):
  - Measure zero of $A = \{\beta > 1 : 1 \in U\}$: `uniqueOneBaseSet`,
    `volume_uniqueOneBaseSet_eq_zero`.
  - Generic SFT corollary: `ae_beta_mainTheorem1_hypotheses`.

## Formalization notes

- Line 388 and Theorem 4.5 of `arXiv:1406.3263v2` write
  $(\lceil \beta \rceil - 1 - \beta) / (\beta - 1)$ instead of
  $d_\beta - 1 = (\lceil \beta \rceil - \beta) / (\beta - 1)$
  (`errata_preprint_coreInterval_three_halves`).
- Theorem 4.5 states strict lexicographic inequalities on $[d_\beta - 1, 1]$ rather than
  $(d_\beta - 1, 1)$, failing at $x = 1$ when $1 \in U_\beta$
  (`errata_uniquecodings_closed_endpoint_one`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set SymbolicDynamics.FullShift TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_3263

/-! ### Section 1: Lebesgue Measure Zero for Uniqueness of $1$ and Generic $\beta$ Corollary -/

section GenericBetaCorollary

/-- Set $A = \{\beta > 1 : 1 \in U\}$ of bases for which $1$ has a unique $\beta$-expansion. -/
noncomputable def uniqueOneBaseSet : Set ℝ := {β : ℝ | 1 < β ∧ 1 ∈ betaUnivoqueSet β}
/-- Definitional unfolding of `uniqueOneBaseSet`. -/
lemma uniqueOneBaseSet_def :
    uniqueOneBaseSet = {β : ℝ | 1 < β ∧ 1 ∈ betaUnivoqueSet β} := rfl
/-- Membership characterization for `uniqueOneBaseSet`. -/
@[simp, grind =] lemma mem_uniqueOneBaseSet_iff {β : ℝ} :
    β ∈ uniqueOneBaseSet ↔ 1 < β ∧ 1 ∈ betaUnivoqueSet β := Iff.rfl

private lemma two_le_ceil_of_one_lt'' {β : ℝ} (hβ : 1 < β) : 2 ≤ ⌈β⌉₊ :=
  Nat.lt_ceil.mpr (by exact_mod_cast hβ)

private lemma ceil_sub_one_lt_self'' {β : ℝ} (hβ : 1 < β) : (⌈β⌉₊ : ℝ) - 1 < β := by
  linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hβ).le]

private lemma hasInfiniteGreedyOne_of_one_mem_betaUnivoqueSet {β : ℝ} (hβ : 1 < β)
    (h1U : 1 ∈ betaUnivoqueSet β) : HasInfiniteGreedyOne β := by
  classical
  have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h1I : (1 : ℝ) ∈ betaInterval β := ⟨zero_le_one, one_le_betaMax hβ⟩
  by_contra hnot
  rw [hasInfiniteGreedyOne_def] at hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  have hal : ∀ n ≥ N, betaGreedyDigitNat β ((betaGreedyMap β)^[n] 1) = 0 := hN
  have hg0 : (betaGreedyMap β)^[N] 1 = 0 := by
    have hsub : ∀ k : ℕ, (betaGreedyMap β)^[N + k] 1 = β ^ k * (betaGreedyMap β)^[N] 1 :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', betaGreedyMap_def,
            hal (N + k) (by omega), Nat.cast_zero, sub_zero, ih, pow_succ']; ring
    have hub : ∀ k : ℕ, β ^ k * (betaGreedyMap β)^[N] 1 ≤ betaMax β := fun k ↦ by
      rw [← hsub k]; exact ((mapsTo_betaGreedyMap_betaInterval hβ).iterate (N + k) h1I).2
    have hnn := ((mapsTo_betaGreedyMap_betaInterval hβ).iterate N h1I).1
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exact h0.symm
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (betaMax β / (betaGreedyMap β)^[N] 1) hβ
      exfalso; linarith [(div_lt_iff₀ hpos).mp hk, hub k]
  let hex0 : ∃ k : ℕ, (betaGreedyMap β)^[k] 1 = 0 := ⟨N, hg0⟩
  set k₀ := Nat.find hex0
  have hk₀_spec : (betaGreedyMap β)^[k₀] 1 = 0 := Nat.find_spec hex0
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by
    have h0' := hk₀_spec; rw [h0, Function.iterate_zero_apply] at h0'; norm_num at h0'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
  set u := (betaGreedyMap β)^[m] 1
  have hu_ne : u ≠ 0 := Nat.find_min hex0 (by omega)
  have huU : u ∈ betaUnivoqueSet β := (mapsTo_betaGreedyMap_betaUnivoqueSet hβ).iterate m h1U
  have huI := (mapsTo_betaGreedyMap_betaInterval hβ).iterate m h1I
  have hnext0 : betaGreedyMap β u = 0 := by
    simpa [u, hm, Function.iterate_succ_apply'] using hk₀_spec
  rw [betaGreedyMap_def] at hnext0
  set d := betaGreedyDigitNat β u
  have hd_pos : 1 ≤ d := by
    by_contra! hd0; have hdz : d = 0 := by omega
    rw [hdz, Nat.cast_zero, sub_zero] at hnext0
    exact hu_ne ((mul_eq_zero.mp hnext0).resolve_left hβ0.ne')
  have hd_lt : d < ⌈β⌉₊ := betaGreedyDigitNat_lt_ceil β u
  have hu_eq : u = (d : ℝ) / β := (eq_div_iff hβ0.ne').mpr (by linarith)
  have hu_sw : u ∈ betaSwitchRegion β d := by
    rw [betaSwitchRegion_def, hu_eq]
    refine ⟨le_rfl, ?_⟩
    have := one_le_betaMax hβ; rw [div_le_iff₀ hβ0]
    field_simp [hβ0.ne']; linarith
  exact ((betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion hβ huI).mpr
    ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩, hu_sw⟩)
    (betaGreedyMap_eq_betaLazyMap_of_mem_univoque hβ huU)

private lemma betaCoreLeft_lt_one_of_one_mem_univoque {β : ℝ} (hβ : 1 < β)
    (h1U : 1 ∈ betaUnivoqueSet β) : betaCoreLeft β < 1 := by
  by_contra! hc_ge1
  have hd_ge2 : 2 ≤ betaMax β := by rw [betaCoreLeft_eq_betaMax_sub_one hβ] at hc_ge1; linarith
  have hβ_le2 : β ≤ 2 := by
    by_contra! hβ_gt2
    have hk3 : 3 ≤ ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ_gt2)
    have hk3r : (3 : ℝ) ≤ (⌈β⌉₊ : ℝ) := by exact_mod_cast hk3
    have hd_lt2 : betaMax β < 2 := by
      rw [betaMax_def, div_lt_iff₀ (sub_pos.mpr hβ)]; linarith [ceil_sub_one_lt_self'' hβ]
    linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h1_sw : (1 : ℝ) ∈ betaSwitchRegion β 1 := by
    rw [betaSwitchRegion_def, Nat.cast_one, sub_self, zero_div, add_zero]
    exact ⟨(div_le_one hβ0).mpr hβ.le, (one_le_div hβ0).mpr (hβ_le2.trans hd_ge2)⟩
  have hl1 : 1 ∈ Finset.Icc 1 (⌈β⌉₊ - 1) := by
    have := two_le_ceil_of_one_lt'' hβ; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  exact ((betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion hβ
    ⟨zero_le_one, one_le_betaMax hβ⟩).mpr ⟨1, hl1, h1_sw⟩)
    (betaGreedyMap_eq_betaLazyMap_of_mem_univoque hβ h1U)

private noncomputable def parryP (d : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => t * parryP d n t - (d n : ℝ)

private noncomputable def parryQ (d : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => 1 - ∑ i ∈ Finset.range (n + 1), (d i : ℝ) / t ^ (i + 1)

private lemma parryP_eq_pow_mul_parryQ (d : ℕ → ℕ) (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    parryP d n t = t ^ n * parryQ d n t := by
  induction n with
  | zero => simp [parryP, parryQ]
  | succ n ih =>
    rw [parryP, ih, parryQ, Finset.sum_range_succ, mul_sub, mul_one, mul_add]
    have hsum : t ^ (n + 1) * ∑ i ∈ Finset.range n, (d i : ℝ) / t ^ (i + 1) =
        t * (t ^ n * ∑ i ∈ Finset.range n, (d i : ℝ) / t ^ (i + 1)) := by
      rw [pow_succ', mul_assoc]
    have hlast : t ^ (n + 1) * ((d n : ℝ) / t ^ (n + 1)) = (d n : ℝ) :=
      mul_div_cancel₀ _ (pow_ne_zero _ ht)
    rw [hsum, hlast]
    rcases n with _ | n
    · simp [parryQ]
    · simp only [parryQ]; ring

private lemma continuous_parryP (d : ℕ → ℕ) (n : ℕ) : Continuous (parryP d n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_id.mul ih).sub continuous_const

private lemma parryQ_le_of_le (d : ℕ → ℕ) (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    parryQ d n x ≤ parryQ d n y := by
  rcases n with _ | n
  · simp [parryQ]
  · simp only [parryQ]; refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) 1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hx _)
      (pow_le_pow_left₀ hx.le hxy _)

private lemma parryQ_sub_lower (d : ℕ → ℕ) (hd0 : 1 ≤ d 0) {n : ℕ} (hn : 1 ≤ n)
    {x y b' : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyb : y ≤ b') :
    (d 0 : ℝ) / b' ^ 2 * (y - x) ≤ parryQ d n y - parryQ d n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [parryQ]
  have hsub : (1 - ∑ i ∈ Finset.range (m + 1), (d i : ℝ) / y ^ (i + 1)) -
      (1 - ∑ i ∈ Finset.range (m + 1), (d i : ℝ) / x ^ (i + 1)) =
      ∑ i ∈ Finset.range (m + 1), ((d i : ℝ) / x ^ (i + 1) - (d i : ℝ) / y ^ (i + 1)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub, Finset.sum_range_succ']
  have h0_le :
      (d 0 : ℝ) / b' ^ 2 * (y - x) ≤ (d 0 : ℝ) / x ^ (0 + 1) - (d 0 : ℝ) / y ^ (0 + 1) := by
    have hy0 : 0 < y := hx.trans_le hxy
    have hxy_prod : x * y ≤ b' ^ 2 := by nlinarith
    have hd0r : (0 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_nonneg _
    have hid : (d 0 : ℝ) / x ^ (0 + 1) - (d 0 : ℝ) / y ^ (0 + 1) =
        (d 0 : ℝ) * (y - x) / (x * y) := by
      rw [zero_add, pow_one]; field_simp [hx.ne', hy0.ne']
    rw [hid, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hd0r (sub_nonneg.mpr hxy)) (mul_pos hx hy0) hxy_prod
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.range m,
      ((d (i + 1) : ℝ) / x ^ ((i + 1) + 1) - (d (i + 1) : ℝ) / y ^ ((i + 1) + 1)) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _))
  linarith

private lemma inv_pow_sub_inv_pow_le {a' x y : ℝ} (ha' : 0 < a') (hax : a' ≤ x) (hxy : x ≤ y)
    (m : ℕ) : 1 / x ^ (m + 1) - 1 / y ^ (m + 1) ≤ (m + 1 : ℝ) / a' ^ (m + 2) * (y - x) := by
  have hx : 0 < x := ha'.trans_le hax
  have hy : 0 < y := hx.trans_le hxy
  induction m with
  | zero =>
    have h1 : 1 / x ^ 1 - 1 / y ^ 1 = (y - x) / (x * y) := by
      rw [pow_one]; field_simp [hx.ne', hy.ne']
    have h2 : a' ^ 2 ≤ x * y := by nlinarith
    rw [h1, Nat.cast_zero, zero_add, pow_two]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (pow_pos ha' 2) h2).trans_eq (by ring)
  | succ m ih =>
    have hstep : 1 / x ^ (m + 2) - 1 / y ^ (m + 2) =
        (1 / x) * (1 / x ^ (m + 1) - 1 / y ^ (m + 1)) +
          (1 / y ^ (m + 1)) * (1 / x - 1 / y) := by ring
    have hterm1 : (1 / x) * (1 / x ^ (m + 1) - 1 / y ^ (m + 1)) ≤
        (1 / a') * ((m + 1 : ℝ) / a' ^ (m + 2) * (y - x)) := by
      refine mul_le_mul (one_div_le_one_div_of_le ha' hax) ih ?_ (one_div_nonneg.mpr ha'.le)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _))
    have hterm2 : (1 / y ^ (m + 1)) * (1 / x - 1 / y) ≤
        (1 / a' ^ (m + 1)) * ((1 / a' ^ 2) * (y - x)) := by
      have hxy1 : 1 / x - 1 / y ≤ (1 / a' ^ 2) * (y - x) := by
        have h1 : 1 / x - 1 / y = (y - x) / (x * y) := by field_simp [hx.ne', hy.ne']
        have h2 : a' ^ 2 ≤ x * y := by nlinarith
        rw [h1]; exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (pow_pos ha' 2) h2).trans_eq
          (by ring)
      refine mul_le_mul (one_div_le_one_div_of_le (pow_pos ha' _) (pow_le_pow_left₀ ha'.le
        (hax.trans hxy) _)) hxy1 ?_ (one_div_nonneg.mpr (pow_nonneg ha'.le _))
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
    have hcomb : (1 / a') * ((m + 1 : ℝ) / a' ^ (m + 2) * (y - x)) +
        (1 / a' ^ (m + 1)) * ((1 / a' ^ 2) * (y - x)) =
        (((m + 1 : ℕ) : ℝ) + 1) / a' ^ (m + 1 + 2) * (y - x) := by
      have hpow : a' ^ (m + 1 + 2) = a' * a' ^ (m + 2) := by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']
      have hpow2 : a' ^ (m + 1) * a' ^ 2 = a' ^ (m + 1 + 2) := (pow_add a' (m + 1) 2).symm
      push_cast; rw [hpow]; field_simp [ha'.ne']; ring
    linarith

private lemma nat_add_one_le_pow_div {s : ℝ} (hs : 1 < s) (i : ℕ) :
    (i + 1 : ℝ) ≤ s ^ (i + 1) / (s - 1) := by
  have hs0 : 0 < s - 1 := sub_pos.mpr hs
  rw [le_div_iff₀ hs0]
  induction i with
  | zero => simp
  | succ i ih =>
    have hs_pow : 1 ≤ s ^ (i + 1) := one_le_pow₀ hs.le
    calc ((i + 1 : ℕ) + 1 : ℝ) * (s - 1)
        = (i + 1 : ℝ) * (s - 1) + (s - 1) := by push_cast; ring
      _ ≤ s ^ (i + 1) + (s - 1) := by linarith
      _ ≤ s ^ (i + 1) * s := by nlinarith
      _ = s ^ (i + 2) := (pow_succ s (i + 1)).symm

private lemma parryQ_sub_upper (d : ℕ → ℕ) (k : ℕ) (hd_ub : ∀ j : ℕ, d j ≤ k)
    {a' x y : ℝ} (ha' : 1 < a') (hax : a' ≤ x) (hxy : x ≤ y) (n : ℕ) :
    parryQ d n y - parryQ d n x ≤
      ((k : ℝ) / ((Real.sqrt a' - 1) * Real.sqrt a' * (1 - (Real.sqrt a')⁻¹))) * (y - x) := by
  set s := Real.sqrt a'
  have hs1 : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by simpa using ha')
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hs_sq : s ^ 2 = a' := Real.sq_sqrt (zero_lt_one.trans ha').le
  rcases n with _ | n
  · simp only [parryQ, sub_self]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (sub_pos.mpr hs1).le hs0.le)
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs1)).le)) (sub_nonneg.mpr hxy)
  · simp only [parryQ]
    have hsub : (1 - ∑ i ∈ Finset.range (n + 1), (d i : ℝ) / y ^ (i + 1)) -
        (1 - ∑ i ∈ Finset.range (n + 1), (d i : ℝ) / x ^ (i + 1)) =
        ∑ i ∈ Finset.range (n + 1), (d i : ℝ) * (1 / x ^ (i + 1) - 1 / y ^ (i + 1)) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsub]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (d i : ℝ) * (1 / x ^ (i + 1) - 1 / y ^ (i + 1)) ≤
          ((k : ℝ) / ((s - 1) * s) * (y - x)) * (s⁻¹) ^ i := fun i _ ↦ by
      have h1 : (d i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_ub i
      have h2 := inv_pow_sub_inv_pow_le (zero_lt_one.trans ha') hax hxy i
      have h3 := nat_add_one_le_pow_div hs1 i
      have ha_eq : a' ^ (i + 2) = s ^ (2 * i + 4) := by
        rw [← hs_sq, ← pow_mul]; ring_nf
      have hbd : (i + 1 : ℝ) / a' ^ (i + 2) ≤ (1 / ((s - 1) * s)) * (s⁻¹) ^ i := by
        calc (i + 1 : ℝ) / a' ^ (i + 2)
            = (i + 1 : ℝ) / s ^ (2 * i + 4) := by rw [ha_eq]
          _ ≤ (s ^ (i + 1) / (s - 1)) / s ^ (2 * i + 4) :=
              div_le_div_of_nonneg_right h3 (pow_nonneg hs0.le _)
          _ = (1 / ((s - 1) * s)) * (s⁻¹) ^ (i + 2) := by
              rw [inv_pow]; field_simp [hs0.ne', (sub_pos.mpr hs1).ne']
              have h1 : s ^ (i + 1) * s = s ^ (i + 2) := (pow_succ s (i + 1)).symm
              rw [h1, ← pow_add]; congr 1; omega
          _ ≤ (1 / ((s - 1) * s)) * (s⁻¹) ^ i :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (inv_nonneg.mpr hs0.le)
                  (inv_lt_one_of_one_lt₀ hs1).le (by omega))
                (by positivity)
      have hinv_nn : 0 ≤ 1 / x ^ (i + 1) - 1 / y ^ (i + 1) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos ((zero_lt_one.trans ha').trans_le hax) _)
          (pow_le_pow_left₀ ((zero_lt_one.trans ha').le.trans hax) hxy _))
      calc (d i : ℝ) * (1 / x ^ (i + 1) - 1 / y ^ (i + 1))
          ≤ (k : ℝ) * ((i + 1 : ℝ) / a' ^ (i + 2) * (y - x)) :=
            mul_le_mul h1 h2 hinv_nn (Nat.cast_nonneg _)
        _ ≤ (k : ℝ) * ((1 / ((s - 1) * s) * (s⁻¹) ^ i) * (y - x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (sub_nonneg.mpr hxy))
              (Nat.cast_nonneg _)
        _ = ((k : ℝ) / ((s - 1) * s) * (y - x)) * (s⁻¹) ^ i := by ring
    have hsum_le : ∑ i ∈ Finset.range (n + 1), (d i : ℝ) * (1 / x ^ (i + 1) - 1 / y ^ (i + 1)) ≤
        ((k : ℝ) / ((s - 1) * s) * (y - x)) * ∑ i ∈ Finset.range (n + 1), (s⁻¹) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hgeom : ∑ i ∈ Finset.range (n + 1), (s⁻¹) ^ i ≤ 1 / (1 - s⁻¹) := by
      have hs_inv1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
      have hpos : 0 < 1 - s⁻¹ := sub_pos.mpr hs_inv1
      rw [le_div_iff₀ hpos, geom_sum_mul_neg]
      linarith [pow_nonneg (inv_nonneg.mpr hs0.le) (n + 1)]
    refine hsum_le.trans ?_
    have hpref_nn : 0 ≤ (k : ℝ) / ((s - 1) * s) * (y - x) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_pos.mpr hs1).le hs0.le))
        (sub_nonneg.mpr hxy)
    calc ((k : ℝ) / ((s - 1) * s) * (y - x)) * ∑ i ∈ Finset.range (n + 1), (s⁻¹) ^ i
        ≤ ((k : ℝ) / ((s - 1) * s) * (y - x)) * (1 / (1 - s⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom hpref_nn
      _ = ((k : ℝ) / ((s - 1) * s * (1 - s⁻¹))) * (y - x) := by
          field_simp [(sub_pos.mpr hs1).ne', hs0.ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs1)).ne']

private lemma volume_uniqueOneBaseSet_inter_Ioo_eq_zero (k : ℕ) (hk : 2 ≤ k) {a b : ℝ}
    (ha : (k : ℝ) - 1 < a) (hb : b < (k : ℝ)) :
    volume (uniqueOneBaseSet ∩ Set.Ioo a b) = 0 := by
  classical
  set B := uniqueOneBaseSet ∩ Set.Ioo a b
  by_contra hB_nz
  have hdens : ∀ᵐ x ∂volume.restrict B,
      Tendsto (fun r ↦ volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1) :=
    Besicovitch.ae_tendsto_measure_inter_div volume B
  have hnot_set_null : volume (B ∩ {x : ℝ | ¬ Tendsto (fun r ↦
      volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)}) = 0 := by
    have hle : volume (B ∩ {x : ℝ | ¬ Tendsto (fun r ↦
        volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)}) ≤
        volume.restrict B {x : ℝ | ¬ Tendsto (fun r ↦
          volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)} := by
      rw [inter_comm]; exact Measure.le_restrict_apply B _
    exact measure_mono_null (fun x hx ↦ hx) (le_antisymm (hle.trans_eq (ae_iff.mp hdens)) bot_le)
  have hex_dens : ∃ β₀ ∈ B,
      Tendsto (fun r ↦ volume (B ∩ closedBall β₀ r) / volume (closedBall β₀ r)) (𝓝[>] 0) (𝓝 1) := by
    by_contra! hall
    have hsub : B ⊆ B ∩ {x : ℝ | ¬ Tendsto (fun r ↦
        volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)} :=
      fun x hx ↦ ⟨hx, hall x hx⟩
    exact hB_nz (measure_mono_null hsub hnot_set_null)
  obtain ⟨β₀, ⟨⟨hβ₀_gt1, h1U₀⟩, hβ₀_a, hβ₀_b⟩, hβ₀_dens⟩ := hex_dens
  have _ : NeZero ⌈β₀⌉₊ := neZero_ceil_of_one_lt hβ₀_gt1
  have hceil₀ : ⌈β₀⌉₊ = k := by
    refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
    · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
    · linarith
  have hinf₀ : HasInfiniteGreedyOne β₀ :=
    hasInfiniteGreedyOne_of_one_mem_betaUnivoqueSet hβ₀_gt1 h1U₀
  set d : ℕ → ℕ := fun n ↦ (alphaSeq β₀ n : ℕ)
  have hd0_eq : d 0 = k - 1 := by
    simp only [d, alphaSeq_def, betaGreedyCoding_apply, Function.iterate_zero_apply,
      coe_betaGreedyDigit, betaGreedyDigitNat_def, hceil₀, show ¬ ((1 : ℝ) < 1) from lt_irrefl 1,
      ite_false]
  have hd0_ge1 : 1 ≤ d 0 := by omega
  have hd_ub : ∀ j : ℕ, d j ≤ k := fun j ↦ by
    have hlt := (alphaSeq β₀ j).2; exact (Nat.lt_of_lt_of_le hlt hceil₀.le).le
  have hβ₀_iter_ico : ∀ {j : ℕ}, 1 ≤ j →
      (betaGreedyMap β₀)^[j] 1 ∈ Set.Ico 0 1 := fun {j} hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have h1_lt : betaGreedyMap β₀ 1 < 1 := by
      rw [betaGreedyMap_of_one_le hβ₀_gt1 le_rfl, hceil₀]; linarith [hβ₀_b.trans hb]
    have h1_nn :=
      (mapsTo_betaGreedyMap_betaInterval hβ₀_gt1 ⟨zero_le_one, one_le_betaMax hβ₀_gt1⟩).1
    rw [Nat.succ_eq_add_one, Function.iterate_add_apply, Function.iterate_one]
    exact (mapsTo_betaGreedyMap_Ico (zero_lt_one.trans hβ₀_gt1)).iterate m ⟨h1_nn, h1_lt⟩
  have hP₀_iter : ∀ j : ℕ, parryP d j β₀ = (betaGreedyMap β₀)^[j] 1 := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [parryP, ih, Function.iterate_succ_apply', betaGreedyMap_def]
      rfl
  have hP₀_pos : ∀ {j : ℕ}, 1 ≤ j → 0 < parryP d j β₀ ∧ parryP d j β₀ < 1 := fun {j} hj ↦ by
    rw [hP₀_iter j]
    exact ⟨iterate_betaGreedyMap_one_pos hβ₀_gt1 hinf₀ j, (hβ₀_iter_ico hj).2⟩
  let a' : ℝ := (a + β₀) / 2
  let b' : ℝ := (β₀ + b) / 2
  have ha'_lo : (k : ℝ) - 1 < a' := by dsimp [a']; linarith
  have ha'_lt : a' < β₀ := by dsimp [a']; linarith
  have hb'_gt : β₀ < b' := by dsimp [b']; linarith
  have hb'_hi : b' < (k : ℝ) := by dsimp [b']; linarith
  have ha'_gt1 : 1 < a' := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ha'_pos : 0 < a' := zero_lt_one.trans ha'_gt1
  have hb'_pos : 0 < b' := ha'_pos.trans (ha'_lt.trans hb'_gt)
  set c₁ : ℝ := (d 0 : ℝ) / b' ^ 2
  have hc₁_pos : 0 < c₁ := div_pos (by exact_mod_cast hd0_ge1) (pow_pos hb'_pos 2)
  set s : ℝ := Real.sqrt a'
  have hs1 : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by simpa using ha'_gt1)
  have hs0 : 0 < s := zero_lt_one.trans hs1
  set C₂ : ℝ := (k : ℝ) / ((s - 1) * s * (1 - s⁻¹))
  have hC₂_pos : 0 < C₂ := div_pos (by exact_mod_cast (by omega : 0 < k))
    (mul_pos (mul_pos (sub_pos.mpr hs1) hs0) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs1)))
  set η : ℝ := ((k : ℝ) - b') / (b' - 1)
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  let I : ℕ → Set ℝ := fun n ↦
    {t ∈ Set.Icc a' b' | ∀ j ∈ Finset.Ico 1 (n + 1), 0 ≤ parryP d j t ∧ parryP d j t < 1}
  have hI_mem₀ : ∀ n : ℕ, β₀ ∈ I n := fun n ↦
    ⟨⟨ha'_lt.le, hb'_gt.le⟩, fun j hj ↦
      ⟨(hP₀_pos (Finset.mem_Ico.mp hj).1).1.le, (hP₀_pos (Finset.mem_Ico.mp hj).1).2⟩⟩
  have hI_ord : ∀ n : ℕ, (I n).OrdConnected := fun n ↦ ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ by
    refine ⟨⟨ht₁.1.1.trans ht.1, ht.2.trans ht₂.1.2⟩, fun j hj ↦ ?_⟩
    have ht₁_pos : 0 < t₁ := ha'_pos.trans_le ht₁.1.1
    have ht_pos : 0 < t := ht₁_pos.trans_le ht.1
    have ht₂_pos : 0 < t₂ := ht_pos.trans_le ht.2
    have hq₁ : 0 ≤ parryQ d j t₁ := by
      have := (ht₁.2 j hj).1; rw [parryP_eq_pow_mul_parryQ d j ht₁_pos.ne'] at this
      exact nonneg_of_mul_nonneg_right this (pow_pos ht₁_pos j)
    have hq₂ : parryQ d j t₂ < 1 / t₂ ^ j := by
      have := (ht₂.2 j hj).2; rw [parryP_eq_pow_mul_parryQ d j ht₂_pos.ne'] at this
      exact (lt_div_iff₀' (pow_pos ht₂_pos j)).mpr this
    have hq_lo : 0 ≤ parryQ d j t := hq₁.trans (parryQ_le_of_le d j ht₁_pos ht.1)
    have hq_hi : parryQ d j t < 1 / t ^ j :=
      (parryQ_le_of_le d j ht_pos ht.2).trans_lt
        (hq₂.trans_le
          (one_div_le_one_div_of_le (pow_pos ht_pos j) (pow_le_pow_left₀ ht_pos.le ht.2 j)))
    rw [parryP_eq_pow_mul_parryQ d j ht_pos.ne']
    exact ⟨mul_nonneg (pow_nonneg ht_pos.le j) hq_lo, (lt_div_iff₀' (pow_pos ht_pos j)).mp hq_hi⟩⟩
  have hI_bound : ∀ {n : ℕ}, 1 ≤ n → ∀ t ∈ I n, |t - β₀| ≤ 1 / (c₁ * a' ^ n) := by
    intro n hn t ht
    have ht_pos : 0 < t := ha'_pos.trans_le ht.1.1
    have hβ₀_pos : 0 < β₀ := ha'_pos.trans ha'_lt
    have hn_mem : n ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨hn, Nat.lt_add_one n⟩
    have hq_t0 : 0 ≤ parryQ d n t := by
      have := (ht.2 n hn_mem).1; rw [parryP_eq_pow_mul_parryQ d n ht_pos.ne'] at this
      exact nonneg_of_mul_nonneg_right this (pow_pos ht_pos n)
    have hq_β0 : 0 ≤ parryQ d n β₀ := by
      have := (hI_mem₀ n).2 n hn_mem; rw [parryP_eq_pow_mul_parryQ d n hβ₀_pos.ne'] at this
      exact nonneg_of_mul_nonneg_right this.1 (pow_pos hβ₀_pos n)
    have hq_t1 : parryQ d n t < 1 / a' ^ n := by
      have := (ht.2 n hn_mem).2; rw [parryP_eq_pow_mul_parryQ d n ht_pos.ne'] at this
      exact ((lt_div_iff₀' (pow_pos ht_pos n)).mpr this).trans_le
        (one_div_le_one_div_of_le (pow_pos ha'_pos n) (pow_le_pow_left₀ ha'_pos.le ht.1.1 n))
    have hq_β1 : parryQ d n β₀ < 1 / a' ^ n := by
      have := ((hI_mem₀ n).2 n hn_mem).2; rw [parryP_eq_pow_mul_parryQ d n hβ₀_pos.ne'] at this
      exact ((lt_div_iff₀' (pow_pos hβ₀_pos n)).mpr this).trans_le
        (one_div_le_one_div_of_le (pow_pos ha'_pos n) (pow_le_pow_left₀ ha'_pos.le ha'_lt.le n))
    rw [abs_le]; constructor
    · by_cases htb : t ≤ β₀
      · have hsub := parryQ_sub_lower d hd0_ge1 hn ht_pos htb hb'_gt.le
        have hle : c₁ * (β₀ - t) ≤ 1 / a' ^ n := by linarith
        have h1 : β₀ - t ≤ 1 / (c₁ * a' ^ n) := by
          rw [le_div_iff₀ (mul_pos hc₁_pos (pow_pos ha'_pos n))]
          have := (le_div_iff₀' (pow_pos ha'_pos n)).mp hle; linarith
        linarith
      · linarith [div_pos one_pos (mul_pos hc₁_pos (pow_pos ha'_pos n))]
    · by_cases hbt : β₀ ≤ t
      · have hsub := parryQ_sub_lower d hd0_ge1 hn hβ₀_pos hbt ht.1.2
        have hle : c₁ * (t - β₀) ≤ 1 / a' ^ n := by linarith
        rw [le_div_iff₀ (mul_pos hc₁_pos (pow_pos ha'_pos n))]
        have := (le_div_iff₀' (pow_pos ha'_pos n)).mp hle; linarith
      · linarith [div_pos one_pos (mul_pos hc₁_pos (pow_pos ha'_pos n))]
  have hI_iter : ∀ {n : ℕ} {t : ℝ}, t ∈ I n → (betaGreedyMap t)^[n] 1 = parryP d n t := by
    intro n t ht
    have ht_lo : (k : ℝ) - 1 < t := ha'_lo.trans_le ht.1.1
    have ht_hi : t < (k : ℝ) := ht.1.2.trans_lt hb'_hi
    have ht_gt1 : 1 < t := ha'_gt1.trans_le ht.1.1
    have hceil_t : ⌈t⌉₊ = k := (Nat.ceil_eq_iff (by omega)).mpr ⟨by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; exact ht_lo, ht_hi.le⟩
    have hstep1 : (betaGreedyMap t)^[1] 1 = parryP d 1 t := by
      rw [Function.iterate_one, betaGreedyMap_of_one_le ht_gt1 le_rfl, hceil_t, parryP, parryP,
        hd0_eq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hstep1
      · have hprev_mem : t ∈ I n := ⟨ht.1, fun j hj ↦
          ht.2 j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)⟩
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hPn := ht.2 n (Finset.mem_Ico.mpr ⟨hn1, by omega⟩)
        have hPn1 := ht.2 (n + 1) (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_add_one (n + 1)⟩)
        have hfl : ⌊t * parryP d n t⌋₊ = d n := by
          rw [parryP] at hPn1
          exact (Nat.floor_eq_iff (mul_nonneg (zero_lt_one.trans ht_gt1).le hPn.1)).mpr
            ⟨by linarith, by linarith⟩
        rw [Function.iterate_succ_apply', ih hprev_mem, betaGreedyMap_def, betaGreedyDigitNat_def,
          ite_eq_left hPn.2, hfl, parryP]
  have hlim0 : Tendsto (fun n : ℕ ↦ 1 / (c₁ * a' ^ n)) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ 1 / (c₁ * a' ^ n)) = fun n ↦ (1 / c₁) * (a'⁻¹) ^ n := by
      ext n; rw [inv_pow]; ring
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr ha'_pos.le)
      (inv_lt_one_of_one_lt₀ ha'_gt1)).const_mul (1 / c₁)
  have hev_small : ∀ᶠ n in atTop,
      1 / (c₁ * a' ^ n) < min (min (β₀ - a') (b' - β₀)) (min (β₀ - a) (b - β₀)) :=
    hlim0.eventually (gt_mem_nhds (lt_min (lt_min (sub_pos.mpr ha'_lt) (sub_pos.mpr hb'_gt))
      (lt_min (sub_pos.mpr hβ₀_a) (sub_pos.mpr hβ₀_b))))
  set θ : ℝ := min (1 / 2) (η * c₁ / C₂)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (mul_pos hη_pos hc₁_pos) hC₂_pos)
  have hθ_le : θ ≤ η * c₁ / C₂ := min_le_right _ _
  let rSeq : ℕ → ℝ := fun n ↦ sSup (I n) - sInf (I n)
  have hr_spec : ∀ᶠ n in atTop,
      0 < rSeq n ∧
      (∀ t ∈ B ∩ closedBall β₀ (rSeq n),
        t ∉ Set.Ioo (sInf (I n)) (sInf (I n) + θ * rSeq n)) ∧
      Set.Ioo (sInf (I n)) (sInf (I n) + θ * rSeq n) ⊆ closedBall β₀ (rSeq n) ∧
      rSeq n ≤ 2 / (c₁ * a' ^ n) := by
    filter_upwards [hev_small, eventually_ge_atTop 1] with n hn_sm hn1
    set u := sInf (I n); set v := sSup (I n)
    have hI_ne : (I n).Nonempty := ⟨β₀, hI_mem₀ n⟩
    have hI_bdd_lo : BddBelow (I n) := ⟨a', fun _ ht ↦ ht.1.1⟩
    have hI_bdd_hi : BddAbove (I n) := ⟨b', fun _ ht ↦ ht.1.2⟩
    have hau : a' < u := by
      have hle : β₀ - 1 / (c₁ * a' ^ n) ≤ u :=
        le_csInf hI_ne fun t ht ↦ by linarith [(abs_le.mp (hI_bound hn1 t ht)).1]
      linarith [lt_of_lt_of_le hn_sm (min_le_left _ _), min_le_left (β₀ - a') (b' - β₀)]
    have hvb : v < b' := by
      have hle : v ≤ β₀ + 1 / (c₁ * a' ^ n) :=
        csSup_le hI_ne fun t ht ↦ by linarith [(abs_le.mp (hI_bound hn1 t ht)).2]
      linarith [lt_of_lt_of_le hn_sm (min_le_left _ _), min_le_right (β₀ - a') (b' - β₀)]
    have hopen_β₀ : ∃ δ > 0, Set.Icc (β₀ - δ) (β₀ + δ) ⊆ I n := by
      have hcont : ∀ j : ℕ, j ∈ Finset.Ico 1 (n + 1) →
          ∃ δ > 0, ∀ t ∈ Set.Icc (β₀ - δ) (β₀ + δ), 0 < parryP d j t ∧ parryP d j t < 1 := by
        intro j hj
        have hP := hP₀_pos (Finset.mem_Ico.mp hj).1
        have hev : ∀ᶠ t in 𝓝 β₀, 0 < parryP d j t ∧ parryP d j t < 1 :=
          ((continuous_parryP d j).continuousAt.eventually (Ioo_mem_nhds hP.1 hP.2))
        obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        exact ⟨δ / 2, half_pos hδ0, fun t ht ↦ hδ (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])⟩
      let δ_fn : ℕ → ℝ := fun j ↦
        if hj : j ∈ Finset.Ico 1 (n + 1) then Classical.choose (hcont j hj) else 1
      have hδ_pos : ∀ j ∈ Finset.Ico 1 (n + 1), 0 < δ_fn j := fun j hj ↦ by
        simp only [δ_fn, dite_eq_left hj]; exact (Classical.choose_spec (hcont j hj)).1
      have hδ_prop : ∀ j ∈ Finset.Ico 1 (n + 1),
          ∀ t ∈ Set.Icc (β₀ - δ_fn j) (β₀ + δ_fn j), 0 < parryP d j t ∧ parryP d j t < 1 :=
        fun j hj ↦ by
          simp only [δ_fn, dite_eq_left hj]; exact (Classical.choose_spec (hcont j hj)).2
      have hS_ne : (Finset.Ico 1 (n + 1)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let δ₀ := min (min (β₀ - a') (b' - β₀)) ((Finset.Ico 1 (n + 1)).inf' hS_ne δ_fn)
      have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (sub_pos.mpr ha'_lt) (sub_pos.mpr hb'_gt))
        ((Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ hδ_pos j hj)
      refine ⟨δ₀, hδ₀_pos, fun t ht ↦ ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩⟩
      · have hle : δ₀ ≤ β₀ - a' := (min_le_left _ _).trans (min_le_left _ _)
        linarith [ht.1]
      · have hle : δ₀ ≤ b' - β₀ := (min_le_left _ _).trans (min_le_right _ _)
        linarith [ht.2]
      · have hle : δ₀ ≤ δ_fn j := (min_le_right _ _).trans (Finset.inf'_le δ_fn hj)
        have hm := hδ_prop j hj t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact ⟨hm.1.le, hm.2⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hopen_β₀
    have hu_le : u ≤ β₀ - δ := csInf_le hI_bdd_lo (hδ_sub ⟨le_rfl, by linarith⟩)
    have hu_lt_β₀ : u < β₀ := by linarith
    have hv_ge : β₀ + δ ≤ v := le_csSup hI_bdd_hi (hδ_sub ⟨by linarith, le_rfl⟩)
    have hβ₀_lt_v : β₀ < v := by linarith
    have hu_lt_v : u < v := hu_lt_β₀.trans hβ₀_lt_v
    have hIoo_sub : Set.Ioo u v ⊆ I n := fun t ⟨hut, htv⟩ ↦ by
      obtain ⟨t₁, ht₁I, ht₁⟩ := exists_lt_of_csInf_lt hI_ne hut
      obtain ⟨t₂, ht₂I, ht₂⟩ := exists_lt_of_lt_csSup hI_ne htv
      exact (hI_ord n).out ht₁I ht₂I ⟨ht₁.le, ht₂.le⟩
    have hP_u_ge0 : ∀ j ∈ Finset.Ico 1 (n + 1), 0 ≤ parryP d j u := fun j hj ↦ by
      have hcl : u ∈ closure (Set.Ioo u v) := by
        rw [closure_Ioo hu_lt_v.ne]; exact ⟨le_rfl, hu_lt_v.le⟩
      have hmaps : Set.MapsTo (parryP d j) (Set.Ioo u v) (Set.Ici 0) :=
        fun t ht ↦ ((hIoo_sub ht).2 j hj).1
      have hmem := ((continuous_parryP d j).continuousWithinAt).mem_closure hcl hmaps
      rwa [isClosed_Ici.closure_eq] at hmem
    have hP_u_lt1 : ∀ j ∈ Finset.Ico 1 (n + 1), parryP d j u < 1 := fun j hj ↦ by
      have hu_pos : 0 < u := ha'_pos.trans hau
      have hβ₀_pos : 0 < β₀ := ha'_pos.trans ha'_lt
      have hq_sub :=
        parryQ_sub_lower d hd0_ge1 (Finset.mem_Ico.mp hj).1 hu_pos hu_lt_β₀.le hb'_gt.le
      have hc0_pos : 0 < (d 0 : ℝ) / b' ^ 2 * (β₀ - u) :=
        mul_pos (div_pos (by exact_mod_cast hd0_ge1) (pow_pos hb'_pos 2)) (sub_pos.mpr hu_lt_β₀)
      have hq_lt : parryQ d j u < parryQ d j β₀ := by linarith
      have hu_pow_lt : u ^ j < β₀ ^ j :=
        pow_lt_pow_left₀ hu_lt_β₀ hu_pos.le (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1)
      have hq_β_pos : 0 < parryQ d j β₀ := by
        have hP := (hP₀_pos (Finset.mem_Ico.mp hj).1).1
        rw [parryP_eq_pow_mul_parryQ d j hβ₀_pos.ne',
          mul_pos_iff_of_pos_left (pow_pos hβ₀_pos j)] at hP
        exact hP
      rw [parryP_eq_pow_mul_parryQ d j hu_pos.ne']
      calc u ^ j * parryQ d j u < u ^ j * parryQ d j β₀ :=
            mul_lt_mul_of_pos_left hq_lt (pow_pos hu_pos j)
        _ < β₀ ^ j * parryQ d j β₀ := mul_lt_mul_of_pos_right hu_pow_lt hq_β_pos
        _ = parryP d j β₀ := (parryP_eq_pow_mul_parryQ d j hβ₀_pos.ne').symm
        _ < 1 := (hP₀_pos (Finset.mem_Ico.mp hj).1).2
    have hex_zero : ∃ j ∈ Finset.Ico 1 (n + 1), parryP d j u = 0 := by
      by_contra! hall_ne
      have hpos_j : ∀ j ∈ Finset.Ico 1 (n + 1), 0 < parryP d j u ∧ parryP d j u < 1 := fun j hj ↦
        ⟨lt_of_le_of_ne (hP_u_ge0 j hj) (hall_ne j hj).symm, hP_u_lt1 j hj⟩
      have hcont : ∀ j : ℕ, j ∈ Finset.Ico 1 (n + 1) →
          ∃ δ > 0, ∀ t ∈ Set.Icc (u - δ) (u + δ), 0 < parryP d j t ∧ parryP d j t < 1 := by
        intro j hj
        have hev : ∀ᶠ t in 𝓝 u, 0 < parryP d j t ∧ parryP d j t < 1 :=
          (continuous_parryP d j).continuousAt.eventually (Ioo_mem_nhds (hpos_j j hj).1
            (hpos_j j hj).2)
        obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        exact ⟨δ / 2, half_pos hδ0, fun t ht ↦ hδ (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])⟩
      let δ_fn : ℕ → ℝ := fun j ↦
        if hj : j ∈ Finset.Ico 1 (n + 1) then Classical.choose (hcont j hj) else 1
      have hδ_pos : ∀ j ∈ Finset.Ico 1 (n + 1), 0 < δ_fn j := fun j hj ↦ by
        simp only [δ_fn, dite_eq_left hj]; exact (Classical.choose_spec (hcont j hj)).1
      have hδ_prop : ∀ j ∈ Finset.Ico 1 (n + 1),
          ∀ t ∈ Set.Icc (u - δ_fn j) (u + δ_fn j), 0 < parryP d j t ∧ parryP d j t < 1 :=
        fun j hj ↦ by
          simp only [δ_fn, dite_eq_left hj]; exact (Classical.choose_spec (hcont j hj)).2
      have hS_ne : (Finset.Ico 1 (n + 1)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let δ₁ := min (min (u - a') (b' - u)) ((Finset.Ico 1 (n + 1)).inf' hS_ne δ_fn)
      have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (sub_pos.mpr hau) (sub_pos.mpr (hu_lt_v.trans hvb)))
        ((Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ hδ_pos j hj)
      have hleft_mem : u - δ₁ ∈ I n := by
        refine ⟨⟨?_, ?_⟩, fun j hj ↦ ?_⟩
        · have hle : δ₁ ≤ u - a' := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        · linarith [hu_lt_v.trans hvb]
        · have hle : δ₁ ≤ δ_fn j := (min_le_right _ _).trans (Finset.inf'_le δ_fn hj)
          have hm := hδ_prop j hj (u - δ₁) ⟨by linarith, by linarith⟩
          exact ⟨hm.1.le, hm.2⟩
      linarith [csInf_le hI_bdd_lo hleft_mem]
    have hP_u_zero : parryP d n u = 0 := by
      obtain ⟨j₀, hj₀, hPj₀⟩ := hex_zero
      obtain ⟨hj₀_ge1, hj₀_lt⟩ := Finset.mem_Ico.mp hj₀
      have hstep_z : ∀ m : ℕ, j₀ + m ≤ n → parryP d (j₀ + m) u = 0 := fun m hm ↦ by
        induction m with
        | zero => simpa using hPj₀
        | succ m ih =>
          have hge0 := hP_u_ge0 (j₀ + m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hprev := ih (by omega)
          rw [show j₀ + (m + 1) = j₀ + m + 1 by omega]
          rw [parryP, hprev] at hge0 ⊢
          have hd_nn : (0 : ℝ) ≤ (d (j₀ + m) : ℝ) := Nat.cast_nonneg _
          linarith
      simpa [Nat.add_sub_of_le (Nat.le_of_lt_succ hj₀_lt)] using hstep_z (n - j₀) (by omega)
    have hP_v_le1 : parryP d n v ≤ 1 := by
      have hcl : v ∈ closure (Set.Ioo u v) := by
        rw [closure_Ioo hu_lt_v.ne]; exact ⟨hu_lt_v.le, le_rfl⟩
      have hmaps : Set.MapsTo (parryP d n) (Set.Ioo u v) (Set.Iic 1) :=
        fun t ht ↦ ((hIoo_sub ht).2 n (Finset.mem_Ico.mpr ⟨hn1, Nat.lt_add_one n⟩)).2.le
      have hmem := ((continuous_parryP d n).continuousWithinAt).mem_closure hcl hmaps
      rwa [isClosed_Iic.closure_eq] at hmem
    have hr_eq : rSeq n = v - u := rfl
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_r_le : θ * rSeq n ≤ 1 / 2 * (v - u) := by
      rw [hr_eq]; exact mul_le_mul_of_nonneg_right hθ_half (sub_nonneg.mpr hu_lt_v.le)
    refine ⟨sub_pos.mpr hu_lt_v, ?_, ?_, ?_⟩
    · intro t ⟨htB, _⟩ h_in_G
      have ht_in_uv : t ∈ Set.Ioo u v := ⟨h_in_G.1, by linarith [h_in_G.2]⟩
      have ht_in_I : t ∈ I n := hIoo_sub ht_in_uv
      have ht_pos : 0 < t := ha'_pos.trans (hau.trans ht_in_uv.1)
      have hv_pos : 0 < v := ht_pos.trans ht_in_uv.2
      have h1U_t : 1 ∈ betaUnivoqueSet t := htB.1.2
      have ht_gt1 : 1 < t := htB.1.1
      have hc_lt1_t : betaCoreLeft t < 1 := betaCoreLeft_lt_one_of_one_mem_univoque ht_gt1 h1U_t
      have h1_core_t : (1 : ℝ) ∈ betaCoreUnivoqueSet t :=
        ⟨h1U_t, hc_lt1_t.le, le_rfl⟩
      have hiter_core := (mapsTo_betaGreedyMap_betaCoreUnivoqueSet ht_gt1).iterate n h1_core_t
      have hceil_t : ⌈t⌉₊ = k := (Nat.ceil_eq_iff (by omega)).mpr ⟨by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; exact ha'_lo.trans_le ht_in_I.1.1,
        (ht_in_I.1.2.trans_lt hb'_hi).le⟩
      have hη_le_core : η ≤ betaCoreLeft t := by
        rw [betaCoreLeft_def, hceil_t]
        exact div_le_div₀ (by linarith [ht_in_I.1.2.trans_lt hb'_hi]) (by linarith [ht_in_I.1.2])
          (sub_pos.mpr ht_gt1) (by linarith [ht_in_I.1.2])
      have hP_ge_η : η ≤ parryP d n t := by
        rw [← hI_iter ht_in_I]; exact hη_le_core.trans hiter_core.2.1
      have hu_pos : 0 < u := ha'_pos.trans hau
      have hq_u0 : parryQ d n u = 0 := by
        have hP := hP_u_zero; rw [parryP_eq_pow_mul_parryQ d n hu_pos.ne'] at hP
        exact (mul_eq_zero.mp hP).resolve_left (pow_ne_zero n hu_pos.ne')
      have hq_t_lb : η / t ^ n ≤ parryQ d n t := by
        rw [div_le_iff₀' (pow_pos ht_pos n), ← parryP_eq_pow_mul_parryQ d n ht_pos.ne']
        exact hP_ge_η
      have hq_up := parryQ_sub_upper d k hd_ub ha'_gt1 hau.le ht_in_uv.1.le n
      have ht_u_lb : η / (C₂ * t ^ n) ≤ t - u := by
        have h1 : η / t ^ n ≤ C₂ * (t - u) := by linarith
        rw [div_le_iff₀ (mul_pos hC₂_pos (pow_pos ht_pos n))]
        have := (div_le_iff₀' (pow_pos ht_pos n)).mp h1; linarith
      have hq_v_ub : parryQ d n v ≤ 1 / t ^ n := by
        have h1 : parryQ d n v ≤ 1 / v ^ n := by
          rw [le_div_iff₀' (pow_pos hv_pos n), ← parryP_eq_pow_mul_parryQ d n hv_pos.ne']
          exact hP_v_le1
        exact h1.trans (one_div_le_one_div_of_le (pow_pos ht_pos n)
          (pow_le_pow_left₀ ht_pos.le ht_in_uv.2.le n))
      have hq_lo := parryQ_sub_lower d hd0_ge1 hn1 hu_pos hu_lt_v.le hvb.le
      have hv_u_ub : v - u ≤ 1 / (c₁ * t ^ n) := by
        have h1 : c₁ * (v - u) ≤ 1 / t ^ n := by linarith
        rw [le_div_iff₀ (mul_pos hc₁_pos (pow_pos ht_pos n))]
        have := (le_div_iff₀' (pow_pos ht_pos n)).mp h1; linarith
      have hgap_le : θ * rSeq n ≤ t - u := by
        rw [hr_eq]
        calc θ * (v - u) ≤ (η * c₁ / C₂) * (1 / (c₁ * t ^ n)) :=
              mul_le_mul hθ_le hv_u_ub (sub_pos.mpr hu_lt_v).le
                (div_nonneg (mul_nonneg hη_pos.le hc₁_pos.le) hC₂_pos.le)
          _ = η / (C₂ * t ^ n) := by field_simp [hc₁_pos.ne', hC₂_pos.ne', (pow_pos ht_pos n).ne']
          _ ≤ t - u := ht_u_lb
      linarith [h_in_G.2]
    · rw [Real.closedBall_eq_Icc]
      intro t ⟨ht1, ht2⟩
      exact ⟨by linarith [hu_lt_β₀], by linarith [hβ₀_lt_v]⟩
    · have hle_u : β₀ - 1 / (c₁ * a' ^ n) ≤ u :=
        le_csInf hI_ne fun t ht ↦ by linarith [(abs_le.mp (hI_bound hn1 t ht)).1]
      have hle_v : v ≤ β₀ + 1 / (c₁ * a' ^ n) :=
        csSup_le hI_ne fun t ht ↦ by linarith [(abs_le.mp (hI_bound hn1 t ht)).2]
      rw [hr_eq]
      linarith [show 2 / (c₁ * a' ^ n) = 1 / (c₁ * a' ^ n) + 1 / (c₁ * a' ^ n) by ring]
  have hr_tendsto : Tendsto rSeq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_div_assoc] using hlim0.const_mul 2) ?_ ?_
      · filter_upwards [hr_spec] with n hn; exact hn.1.le
      · filter_upwards [hr_spec] with n hn; simpa [div_eq_mul_inv] using hn.2.2.2
    · filter_upwards [hr_spec] with n hn; exact hn.1
  have hlim_one : Tendsto (fun n : ℕ ↦ volume (B ∩ closedBall β₀ (rSeq n)) /
      volume (closedBall β₀ (rSeq n))) atTop (𝓝 1) := hβ₀_dens.comp hr_tendsto
  have hlim_le : ∀ᶠ n in atTop,
      volume (B ∩ closedBall β₀ (rSeq n)) / volume (closedBall β₀ (rSeq n)) ≤
        ENNReal.ofReal (1 - θ / 2) := by
    filter_upwards [hr_spec] with n ⟨hr_pos, hdisj, hsub_ball, _⟩
    set G := Set.Ioo (sInf (I n)) (sInf (I n) + θ * rSeq n)
    have hsplit : B ∩ closedBall β₀ (rSeq n) ⊆ closedBall β₀ (rSeq n) \ G := fun t ⟨htB, htb⟩ ↦
      ⟨htb, hdisj t ⟨htB, htb⟩⟩
    have hG_meas : MeasurableSet G := measurableSet_Ioo
    have hball_fin : volume (closedBall β₀ (rSeq n)) ≠ ⊤ := by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
    have hvol_le : volume (B ∩ closedBall β₀ (rSeq n)) ≤
        volume (closedBall β₀ (rSeq n)) - volume G := by
      calc volume (B ∩ closedBall β₀ (rSeq n))
          ≤ volume (closedBall β₀ (rSeq n) \ G) := measure_mono hsplit
        _ = volume (closedBall β₀ (rSeq n)) - volume G :=
            measure_sdiff hsub_ball hG_meas.nullMeasurableSet
              ((measure_mono hsub_ball).trans_lt hball_fin.lt_top).ne
    have hG_vol : volume G = ENNReal.ofReal (θ * rSeq n) := by
      rw [Real.volume_Ioo]; ring_nf
    have hball_vol : volume (closedBall β₀ (rSeq n)) = ENNReal.ofReal (2 * rSeq n) :=
      Real.volume_closedBall β₀ (rSeq n)
    have hdiff_vol : volume (closedBall β₀ (rSeq n)) - volume G =
        ENNReal.ofReal ((2 - θ) * rSeq n) := by
      rw [hball_vol, hG_vol, ← ENNReal.ofReal_sub _ (mul_nonneg hθ_pos.le hr_pos.le)]
      congr 1; ring
    rw [hdiff_vol] at hvol_le
    calc volume (B ∩ closedBall β₀ (rSeq n)) / volume (closedBall β₀ (rSeq n))
        ≤ ENNReal.ofReal ((2 - θ) * rSeq n) / ENNReal.ofReal (2 * rSeq n) := by
          rw [hball_vol]; exact ENNReal.div_le_div_right hvol_le _
      _ = ENNReal.ofReal (((2 - θ) * rSeq n) / (2 * rSeq n)) :=
          (ENNReal.ofReal_div_of_pos (by positivity)).symm
      _ = ENNReal.ofReal (1 - θ / 2) := by
          congr 1; field_simp [hr_pos.ne']
  have hle_one := le_of_tendsto hlim_one hlim_le
  have hlt1 : ENNReal.ofReal (1 - θ / 2) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; linarith
  exact absurd (hlt1.trans_le hle_one) (lt_irrefl _)

private lemma countable_nonZeroIntPolyRoots :
    ({x : ℝ | ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.eval₂ (Int.castRingHom ℝ) x = 0}).Countable := by
  let poly : (n : ℕ) × (Fin (n + 1) → ℤ) → Polynomial ℝ := fun ⟨n, c⟩ ↦
    ∑ i : Fin (n + 1), Polynomial.C ((c i : ℤ) : ℝ) * Polynomial.X ^ (i : ℕ)
  let R : Set ℝ :=
    ⋃ (s : (n : ℕ) × (Fin (n + 1) → ℤ)) (_ : poly s ≠ 0), ((poly s).roots.toFinset : Set ℝ)
  have hR_cnt : R.Countable := Set.countable_iUnion fun s ↦ Set.countable_iUnion fun _ ↦
    Finset.countable_toSet _
  refine Set.Countable.mono (fun x ⟨P, hP0, hx⟩ ↦ ?_) hR_cnt
  let s : (n : ℕ) × (Fin (n + 1) → ℤ) := ⟨P.natDegree, fun i ↦ P.coeff (i : ℕ)⟩
  have hpoly_eq : poly s = P.map (Int.castRingHom ℝ) := by
    simp only [poly, s]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C ((P.coeff i : ℤ) : ℝ) * Polynomial.X ^ i)]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_X, Polynomial.map_mul, Polynomial.map_pow]
  have hs0 : poly s ≠ 0 := by
    rw [hpoly_eq]; exact (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hP0
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs0, ?_⟩⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hs0, Polynomial.IsRoot, hpoly_eq,
    Polynomial.eval_map]
  exact hx

/-- **Lebesgue measure zero of $A$**: $\lambda(\{\beta > 1 : 1 \in U\}) = 0$. -/
theorem volume_uniqueOneBaseSet_eq_zero : volume uniqueOneBaseSet = 0 := by
  have hrat_cov : ∀ k : ℕ, 2 ≤ k →
      Set.Ioo ((k : ℝ) - 1) (k : ℝ) ⊆
        ⋃ p : {q : ℚ × ℚ // (k : ℝ) - 1 < (q.1 : ℝ) ∧ (q.1 : ℝ) < (q.2 : ℝ) ∧
          (q.2 : ℝ) < (k : ℝ)}, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    intro k _ x ⟨hx1, hx2⟩
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hx1
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hx2
    exact Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_lo, hq₁_hi.trans hq₂_lo, hq₂_hi⟩, hq₁_hi, hq₂_lo⟩
  have hsub : uniqueOneBaseSet ⊆ (⋃ n : ℕ, {(n : ℝ)}) ∪
      ⋃ k : {m : ℕ // 2 ≤ m}, ⋃ p : {q : ℚ × ℚ // ((k.1 : ℝ) - 1 < (q.1 : ℝ) ∧
          (q.1 : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) < (k.1 : ℝ))},
        uniqueOneBaseSet ∩ Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    intro β hβ
    by_cases hint : ∃ n : ℕ, (n : ℝ) = β
    · obtain ⟨n, hn⟩ := hint; exact Or.inl (Set.mem_iUnion.mpr ⟨n, hn.symm⟩)
    · right
      have hk2 : 2 ≤ ⌈β⌉₊ := two_le_ceil_of_one_lt'' hβ.1
      have hlt_k : β < (⌈β⌉₊ : ℝ) := lt_of_le_of_ne (Nat.le_ceil β) fun h ↦ hint ⟨⌈β⌉₊, h.symm⟩
      have hk_lt : (⌈β⌉₊ : ℝ) - 1 < β := ceil_sub_one_lt_self'' hβ.1
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hrat_cov ⌈β⌉₊ hk2 ⟨hk_lt, hlt_k⟩)
      exact Set.mem_iUnion.mpr ⟨⟨⌈β⌉₊, hk2⟩, Set.mem_iUnion.mpr ⟨p, hβ, hp⟩⟩
  have hnat_zero : volume (⋃ n : ℕ, ({(n : ℝ)} : Set ℝ)) = 0 :=
    (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).measure_zero volume
  have hrat_zero : volume (⋃ k : {m : ℕ // 2 ≤ m},
      ⋃ p : {q : ℚ × ℚ // ((k.1 : ℝ) - 1 < (q.1 : ℝ) ∧ (q.1 : ℝ) < (q.2 : ℝ) ∧
          (q.2 : ℝ) < (k.1 : ℝ))},
        uniqueOneBaseSet ∩ Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) = 0 :=
    measure_iUnion_null fun k ↦ measure_iUnion_null fun p ↦
      volume_uniqueOneBaseSet_inter_Ioo_eq_zero k.1 k.2 p.2.1 p.2.2.2
  exact measure_mono_null hsub (measure_union_null hnat_zero hrat_zero)

private lemma mem_uniqueOneBaseSet_of_forall_shift_lexLt {β : ℝ} [NeZero ⌈β⌉₊] (hβ : 1 < β)
    (hinf : HasInfiniteGreedyOne β)
    (hlex : ∀ M : ℕ, LexLt (shift M (epsSeq β)) (alphaSeq β)) :
    β ∈ uniqueOneBaseSet := by
  have hsim_lt : ∀ k : ℕ, simProj (betaRatio β) (betaTrans β) (shift k (epsSeq β)) < 1 :=
    fun k ↦ simProj_lt_one_of_forall_shift_lexLt_alphaSeq β hβ hinf fun m ↦ by
      rw [← shift_add]; exact hlex (k + m)
  have heps_proj : simProj (betaRatio β) (betaTrans β) (epsSeq β) = betaCoreLeft β := by
    change simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (alphaSeq β n)) = _
    rw [simProj_comp_betaCompDigit hβ, alphaSeq_def,
      simProj_betaGreedyCoding β hβ ⟨zero_le_one, one_le_betaMax hβ⟩,
      betaCoreLeft_eq_betaMax_sub_one hβ]
  have hc_lt1 : betaCoreLeft β < 1 := by
    rw [← heps_proj]; simpa using hsim_lt 0
  have hcI : betaCoreLeft β ∈ betaInterval β :=
    ⟨betaCoreLeft_nonneg hβ, hc_lt1.le.trans (one_le_betaMax hβ)⟩
  have heps_greedy : epsSeq β = betaGreedyCoding β (betaCoreLeft β) := by
    have h := eq_betaGreedyCoding_of_forall_shift_lt_one β hβ (epsSeq β) hsim_lt
    rw [heps_proj] at h; exact h
  have heps_lazy : betaLazyCoding β (betaCoreLeft β) = epsSeq β := by
    ext n; rw [betaLazyCoding_eq_comp_greedy, betaCoreLeft_eq_betaMax_sub_one hβ,
      sub_sub_cancel, ← alphaSeq_def, epsSeq_def]
  have hcU : betaCoreLeft β ∈ betaUnivoqueSet β :=
    (mem_betaUnivoqueSet_iff_greedy_eq_lazy β hβ hcI).mpr (heps_greedy.symm.trans heps_lazy.symm)
  have h1U := reflect_mem_betaUnivoqueSet hβ hcU
  rw [betaCoreLeft_eq_betaMax_sub_one hβ, sub_sub_cancel] at h1U
  exact ⟨hβ, h1U⟩

/-- **Generic $\beta$ corollary**: for Lebesgue almost every $\beta \in (1, \infty)$, the greedy
expansion of $1$ has infinitely many nonzero digits, $\alpha <_{\mathrm{lex}} \sigma^M(\varepsilon)$
for some $M \in \mathbb{N}$, and $\widetilde{U}_\beta$ is a subshift of finite type. -/
theorem ae_beta_mainTheorem1_hypotheses :
    ∀ᵐ β ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      HasInfiniteGreedyOne β ∧
      ∃ M : ℕ, ∀ [NeZero ⌈β⌉₊],
        LexLt (alphaSeq β) (shift M (epsSeq β)) ∧
        (let _ : Inhabited (Fin ⌈β⌉₊) := ⟨⟨0, NeZero.pos ⌈β⌉₊⟩⟩
         IsSFTSet (betaCoreUniqueCodingSet β)) := by
  let R : Set ℝ := {x : ℝ | ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.eval₂ (Int.castRingHom ℝ) x = 0}
  have hR_zero : volume R = 0 := countable_nonZeroIntPolyRoots.measure_zero volume
  have hbad_sub : {β : ℝ | 1 < β ∧ ¬ (HasInfiniteGreedyOne β ∧
      ∃ M : ℕ, ∀ [NeZero ⌈β⌉₊], LexLt (alphaSeq β) (shift M (epsSeq β)) ∧
        (let _ : Inhabited (Fin ⌈β⌉₊) := ⟨⟨0, NeZero.pos ⌈β⌉₊⟩⟩
         IsSFTSet (betaCoreUniqueCodingSet β)))} ⊆ uniqueOneBaseSet ∪ R := by
    rintro β ⟨hβ, hnot⟩
    have _ : NeZero ⌈β⌉₊ := neZero_ceil_of_one_lt hβ
    by_cases hinf : HasInfiniteGreedyOne β
    · by_cases hlex : ∀ M : ℕ, LexLt (shift M (epsSeq β)) (alphaSeq β)
      · exact Or.inl (mem_uniqueOneBaseSet_of_forall_shift_lexLt hβ hinf hlex)
      · push Not at hlex; obtain ⟨M, hM⟩ := hlex
        rcases lexLt_trichotomy (alphaSeq β) (shift M (epsSeq β)) with hlt | heq | hgt
        · exfalso; refine hnot ⟨hinf, M, fun [NeZero ⌈β⌉₊] ↦ ⟨?_, ?_⟩⟩
          · exact hlt
          · exact (betaCoreUniqueCodingSet_sft β hβ hinf hlt).2
        · right
          have heq_proj : simProj (betaRatio β) (betaTrans β) (shift M (epsSeq β)) = 1 := by
            rw [← heq, alphaSeq_def,
              simProj_betaGreedyCoding β hβ ⟨zero_le_one, one_le_betaMax hβ⟩]
          have hdecomp : simProj (betaRatio β) (betaTrans β) (epsSeq β) =
              (∑ i ∈ Finset.range M, (epsSeq β i : ℝ) / β ^ (i + 1)) + 1 / β ^ M := by
            have hser : ∀ m : ℕ, simProj (betaRatio β) (betaTrans β) (epsSeq β) =
                (∑ i ∈ Finset.range m, (epsSeq β i : ℝ) / β ^ (i + 1)) +
                  simProj (betaRatio β) (betaTrans β) (shift m (epsSeq β)) / β ^ m := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih =>
                have hstep := simProj_shift_step β hβ (epsSeq β) m
                rw [Finset.sum_range_succ, ih, hstep, pow_succ']
                field_simp [(zero_lt_one.trans hβ).ne']; ring
            simpa [heq_proj] using hser M
          have heps_proj : simProj (betaRatio β) (betaTrans β) (epsSeq β) = betaCoreLeft β := by
            change simProj (betaRatio β) (betaTrans β) (fun n ↦ betaCompDigit (alphaSeq β n)) = _
            rw [simProj_comp_betaCompDigit hβ, alphaSeq_def,
              simProj_betaGreedyCoding β hβ ⟨zero_le_one, one_le_betaMax hβ⟩,
              betaCoreLeft_eq_betaMax_sub_one hβ]
          rw [heps_proj, betaCoreLeft_def] at hdecomp
          let P : Polynomial ℤ :=
            (Polynomial.C (⌈β⌉₊ : ℤ) - Polynomial.X) * Polynomial.X ^ M -
            (Polynomial.X - 1) *
              (∑ i ∈ Finset.range M, Polynomial.C ((epsSeq β i : ℕ) : ℤ) *
                Polynomial.X ^ (M - 1 - i)) -
            (Polynomial.X - 1)
          refine ⟨P, fun hP0 ↦ ?_, ?_⟩
          · have hev0 : P.eval 0 =
                if M = 0 then (⌈β⌉₊ : ℤ) + 1 else ((epsSeq β (M - 1) : ℕ) : ℤ) + 1 := by
              simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one,
                Polynomial.eval_finsetSum]
              rcases M with _ | M
              · simp
              · have hsum0 : ∑ i ∈ Finset.range (M + 1),
                    ((epsSeq β i : ℕ) : ℤ) * (0 : ℤ) ^ (M + 1 - 1 - i) =
                    ((epsSeq β M : ℕ) : ℤ) := by
                  rw [Finset.sum_range_succ]
                  have hz : ∑ i ∈ Finset.range M,
                      ((epsSeq β i : ℕ) : ℤ) * (0 : ℤ) ^ (M + 1 - 1 - i) = 0 :=
                    Finset.sum_eq_zero fun i hi ↦ by
                      have hiM : i < M := Finset.mem_range.mp hi
                      rw [zero_pow (by omega : M + 1 - 1 - i ≠ 0), mul_zero]
                  rw [hz, zero_add, show M + 1 - 1 - M = 0 by omega, pow_zero, mul_one]
                rw [zero_pow (Nat.succ_ne_zero M), hsum0]; simp
            rw [hP0, Polynomial.eval_zero] at hev0
            split_ifs at hev0 <;> omega
          · have hβ0 : 0 < β := zero_lt_one.trans hβ
            have hsub0 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
            have hmul := congr_arg (fun z ↦ z * (β ^ M * (β - 1))) hdecomp
            have hsum_rew : (∑ i ∈ Finset.range M, (epsSeq β i : ℝ) / β ^ (i + 1)) *
                (β ^ M * (β - 1)) =
                (β - 1) * ∑ i ∈ Finset.range M, ((epsSeq β i : ℕ) : ℝ) * β ^ (M - 1 - i) := by
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hiM : i < M := Finset.mem_range.mp hi
              have hpow : β ^ M = β ^ (i + 1) * β ^ (M - 1 - i) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; field_simp [hβ0.ne']
            simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_one,
              Polynomial.eval₂_finsetSum, Int.coe_castRingHom]
            rw [add_mul, hsum_rew] at hmul
            have h1 : ((⌈β⌉₊ : ℝ) - β) / (β - 1) * (β ^ M * (β - 1)) =
                ((⌈β⌉₊ : ℝ) - β) * β ^ M := by field_simp [hsub0]
            have h2 : 1 / β ^ M * (β ^ M * (β - 1)) = β - 1 := by field_simp [hβ0.ne']
            norm_cast at *
            linarith
        · exact absurd hgt hM
    · right
      rw [hasInfiniteGreedyOne_def] at hinf; push Not at hinf; obtain ⟨N, hN⟩ := hinf
      have hal : ∀ n ≥ N, (alphaSeq β n : ℕ) = 0 := hN
      have h1_sum : (1 : ℝ) = ∑ i ∈ Finset.range N, (alphaSeq β i : ℝ) / β ^ (i + 1) := by
        have hproj := simProj_betaGreedyCoding β hβ ⟨zero_le_one, one_le_betaMax hβ⟩
        rw [← alphaSeq_def, simProj_betaIFS_eq_tsum hβ] at hproj
        rw [← hproj, ← (summable_betaIFS_series hβ (alphaSeq β)).sum_add_tsum_nat_add N]
        have htail : (∑' k : ℕ, (alphaSeq β (k + N) : ℝ) / β ^ (k + N + 1)) = 0 := by
          simp_rw [fun k ↦ hal (k + N) (by omega), Nat.cast_zero, zero_div, tsum_zero]
        rw [htail, add_zero]
      let Q : Polynomial ℤ :=
        Polynomial.X ^ N -
          ∑ i ∈ Finset.range N, Polynomial.C ((alphaSeq β i : ℕ) : ℤ) *
            Polynomial.X ^ (N - 1 - i)
      refine ⟨Q, fun hQ0 ↦ ?_, ?_⟩
      · have hcoeff : Q.coeff N = 1 := by
          simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte]
          have h0 : ∀ s : Finset ℕ, (∀ i ∈ s, i < N) →
              (∑ i ∈ s, Polynomial.C ((alphaSeq β i : ℕ) : ℤ) *
                Polynomial.X ^ (N - 1 - i)).coeff N = 0 := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              have haN : a < N := hs a (Finset.mem_insert_self a s)
              rw [Finset.sum_insert ha, Polynomial.coeff_add,
                ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi), add_zero,
                Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
          rw [h0 _ fun _ hi ↦ Finset.mem_range.mp hi, sub_zero]
        rw [hQ0, Polynomial.coeff_zero] at hcoeff; omega
      · have hβ0 : 0 < β := zero_lt_one.trans hβ
        have hmul := congr_arg (fun z ↦ z * β ^ N) h1_sum
        have hsum_rew : (∑ i ∈ Finset.range N, (alphaSeq β i : ℝ) / β ^ (i + 1)) * β ^ N =
            ∑ i ∈ Finset.range N, ((alphaSeq β i : ℕ) : ℝ) * β ^ (N - 1 - i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiN : i < N := Finset.mem_range.mp hi
          have hpow : β ^ N = β ^ (i + 1) * β ^ (N - 1 - i) := by rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hβ0.ne']
        simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Int.coe_castRingHom]
        norm_cast at *; linarith
  have hbad_null : volume {β : ℝ | 1 < β ∧ ¬ (HasInfiniteGreedyOne β ∧
      ∃ M : ℕ, ∀ [NeZero ⌈β⌉₊], LexLt (alphaSeq β) (shift M (epsSeq β)) ∧
        (let _ : Inhabited (Fin ⌈β⌉₊) := ⟨⟨0, NeZero.pos ⌈β⌉₊⟩⟩
         IsSFTSet (betaCoreUniqueCodingSet β)))} = 0 :=
    measure_mono_null hbad_sub (measure_union_null volume_uniqueOneBaseSet_eq_zero hR_zero)
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  convert hbad_null using 2; ext β; simp [not_imp]

end GenericBetaCorollary

/-! ### Section 2: Core and Endpoint Counterexamples -/

section CoreAndEndpointErrata

/-- **Witness for the core left endpoint formula**: at $\beta = 3 / 2$,
`betaCoreLeft (3 / 2) = 1`, whereas the literal preprint formula
$(\lceil \beta \rceil_+ - 1 - \beta) / (\beta - 1) = -1 \notin \mathcal{A}_{3 / 2} = [0, 2]$. -/
theorem errata_preprint_coreInterval_three_halves :
    ⌈(3 / 2 : ℝ)⌉₊ = 2 ∧ betaMax (3 / 2) = 2 ∧ betaCoreLeft (3 / 2) = 1 ∧
      ((⌈(3 / 2 : ℝ)⌉₊ : ℝ) - 1 - (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1) = -1 ∧
      (-1 : ℝ) ∉ betaInterval (3 / 2) := by
  have hc32 : ⌈(3 / 2 : ℝ)⌉₊ = 2 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hd32 : betaMax (3 / 2) = 2 := by rw [betaMax_def, hc32]; norm_num
  refine ⟨hc32, hd32, by rw [betaCoreLeft_def, hc32]; norm_num, by rw [hc32]; norm_num, ?_⟩
  rw [betaInterval_def, hd32]; norm_num

/-- **Witness for the closed-interval endpoint in `mem_betaCoreUniqueCodingSet_iff_lexLt`**:
there exists $\beta_0 \in (1, 2)$ (the root of $t^4 - t^3 - 2t^2 + 1 = 0$ in $(1.9, 1.91)$) such
that `HasInfiniteGreedyOne β₀`, $1 \in U_{\beta_0}$ (`alphaSeq β₀ ∈ betaCoreUniqueCodingSet β₀`
with $\pi(\alpha) = 1 \in [c_{\beta_0}, 1]$), yet the strict lexicographic condition fails at
$k = 0$ since $\neg(\alpha <_{\mathrm{lex}} \alpha)$. -/
theorem errata_uniquecodings_closed_endpoint_one :
    ∃ β₀ : ℝ, ∃ hβ₀ : 1 < β₀,
      HasInfiniteGreedyOne β₀ ∧
      let _ : NeZero ⌈β₀⌉₊ := neZero_ceil_of_one_lt hβ₀
      (1 : ℝ) ∈ betaCoreUnivoqueSet β₀ ∧
      alphaSeq β₀ ∈ betaCoreUniqueCodingSet β₀ ∧
      simProj (betaRatio β₀) (betaTrans β₀) (alphaSeq β₀) = 1 ∧
      (1 : ℝ) ∈ betaCoreInterval β₀ ∧
      ¬ ∀ k : ℕ, LexLt (epsSeq β₀) (shift k (alphaSeq β₀)) ∧
          LexLt (shift k (alphaSeq β₀)) (alphaSeq β₀) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 4 - t ^ 3 - 2 * t ^ 2 + 1
  have hf_cont : ContinuousOn f (Set.Icc (19 / 10 : ℝ) (191 / 100)) := by fun_prop
  have hf_lo : f (19 / 10) ≤ 0 := by simp [f]; norm_num
  have hf_hi : 0 ≤ f (191 / 100) := by simp [f]; norm_num
  obtain ⟨β₀, ⟨hlo, hhi⟩, hf0⟩ :=
    intermediate_value_Icc (by norm_num : (19 / 10 : ℝ) ≤ 191 / 100) hf_cont ⟨hf_lo, hf_hi⟩
  have hf_eq : β₀ ^ 4 - β₀ ^ 3 - 2 * β₀ ^ 2 + 1 = 0 := hf0
  have hβ₀_gt1 : 1 < β₀ := by linarith
  have hceil : ⌈β₀⌉₊ = 2 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩
  have _ : NeZero ⌈β₀⌉₊ := neZero_ceil_of_one_lt hβ₀_gt1
  have hβ0 : 0 < β₀ := zero_lt_one.trans hβ₀_gt1
  have hmax : betaMax β₀ = 1 / (β₀ - 1) := by
    rw [betaMax_def, hceil]; norm_num
  have hc_lt1 : betaCoreLeft β₀ < 1 := by
    rw [betaCoreLeft_def, hceil, div_lt_one (sub_pos.mpr hβ₀_gt1)]; norm_num; linarith
  have hy1 : betaGreedyMap β₀ 1 = β₀ - 1 := by
    rw [betaGreedyMap_of_one_le hβ₀_gt1 le_rfl, hceil]; norm_num
  have hdig1 : betaGreedyDigitNat β₀ (β₀ - 1) = 1 := by
    rw [betaGreedyDigitNat_def, ite_eq_left (by linarith)]
    exact (Nat.floor_eq_iff (by nlinarith)).mpr ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  have hy2 : betaGreedyMap β₀ (β₀ - 1) = β₀ ^ 2 - β₀ - 1 := by
    rw [betaGreedyMap_def, hdig1]; norm_num; ring
  have hdig2 : betaGreedyDigitNat β₀ (β₀ ^ 2 - β₀ - 1) = 1 := by
    rw [betaGreedyDigitNat_def, ite_eq_left (by nlinarith)]
    exact (Nat.floor_eq_iff (by nlinarith)).mpr ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  have hy3 : betaGreedyMap β₀ (β₀ ^ 2 - β₀ - 1) = β₀ ^ 3 - β₀ ^ 2 - β₀ - 1 := by
    rw [betaGreedyMap_def, hdig2]; norm_num; ring
  have hdig3 : betaGreedyDigitNat β₀ (β₀ ^ 3 - β₀ ^ 2 - β₀ - 1) = 0 := by
    rw [betaGreedyDigitNat_def, ite_eq_left (by nlinarith)]
    refine (Nat.floor_eq_iff (by nlinarith)).mpr ⟨by norm_num; nlinarith, ?_⟩
    have hmul : β₀ * (β₀ ^ 3 - β₀ ^ 2 - β₀ - 1) = β₀ ^ 2 - β₀ - 1 := by linarith
    rw [hmul]; norm_num; nlinarith
  have hy4 : betaGreedyMap β₀ (β₀ ^ 3 - β₀ ^ 2 - β₀ - 1) = β₀ ^ 2 - β₀ - 1 := by
    rw [betaGreedyMap_def, hdig3]; norm_num; linarith
  have horbit : ∀ n : ℕ, (betaGreedyMap β₀)^[n] 1 ∈
      ({1, β₀ - 1, β₀ ^ 2 - β₀ - 1, β₀ ^ 3 - β₀ ^ 2 - β₀ - 1} : Set ℝ) := fun n ↦ by
    rcases n with _ | _ | n
    · simp
    · simp [hy1]
    · induction n with
      | zero => simp [hy1, hy2]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h | h | h
        · rw [h, hy1]; simp
        · rw [h, hy2]; simp
        · rw [h, hy3]; simp
        · rw [h, hy4]; simp
  have hnot_sw : ∀ x ∈ ({1, β₀ - 1, β₀ ^ 2 - β₀ - 1, β₀ ^ 3 - β₀ ^ 2 - β₀ - 1} : Set ℝ),
      ¬ ∃ l ∈ Finset.Icc 1 (⌈β₀⌉₊ - 1), x ∈ betaSwitchRegion β₀ l := by
    intro x hx ⟨l, hl, hxS⟩
    rw [hceil] at hl
    have hl1 : l = 1 := by have := Finset.mem_Icc.mp hl; omega
    subst hl1
    rw [betaSwitchRegion_def, Nat.cast_one, sub_self, zero_div, add_zero, hmax] at hxS
    have hlo_sw : 1 / β₀ ≤ x := hxS.1
    have hhi_sw : x ≤ 1 / (β₀ * (β₀ - 1)) := by
      have : 1 / (β₀ - 1) / β₀ = 1 / (β₀ * (β₀ - 1)) := by
        rw [div_div, mul_comm (β₀ - 1) β₀]
      linarith [hxS.2]
    have h2_lt : 1 / (β₀ * (β₀ - 1)) < 59 / 100 :=
      (div_lt_iff₀ (mul_pos hβ0 (sub_pos.mpr hβ₀_gt1))).mpr (by nlinarith)
    have hlo_gt : 52 / 100 < 1 / β₀ := (lt_div_iff₀ hβ0).mpr (by linarith)
    rcases hx with rfl | rfl | rfl | rfl <;> nlinarith
  have h1I : (1 : ℝ) ∈ betaInterval β₀ := ⟨zero_le_one, one_le_betaMax hβ₀_gt1⟩
  have hiter_I : ∀ n : ℕ, (betaGreedyMap β₀)^[n] 1 ∈ betaInterval β₀ :=
    fun n ↦ (mapsTo_betaGreedyMap_betaInterval hβ₀_gt1).iterate n h1I
  have hgl_eq : ∀ n : ℕ, (betaLazyMap β₀)^[n] 1 = (betaGreedyMap β₀)^[n] 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      symm
      by_contra hne
      exact hnot_sw _ (horbit n) ((betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion
        hβ₀_gt1 (hiter_I n)).mp hne)
  have hcoding_eq : betaGreedyCoding β₀ 1 = betaLazyCoding β₀ 1 := by
    ext n; rw [betaGreedyCoding_apply, betaLazyCoding_apply, hgl_eq n]
    have hmap_eq : betaGreedyMap β₀ ((betaGreedyMap β₀)^[n] 1) =
        betaLazyMap β₀ ((betaGreedyMap β₀)^[n] 1) := by
      by_contra hne
      exact hnot_sw _ (horbit n) ((betaGreedyMap_ne_betaLazyMap_iff_mem_betaSwitchRegion
        hβ₀_gt1 (hiter_I n)).mp hne)
    rw [betaGreedyMap_eq_sub_digit, betaLazyMap_eq_sub_digit β₀ hβ₀_gt1] at hmap_eq
    have heq_real : ((betaGreedyDigit β₀ ((betaGreedyMap β₀)^[n] 1) : ℕ) : ℝ) =
        ((betaLazyDigit β₀ ((betaGreedyMap β₀)^[n] 1) : ℕ) : ℝ) := by linarith
    exact_mod_cast heq_real
  have h1U : (1 : ℝ) ∈ betaUnivoqueSet β₀ :=
    (mem_betaUnivoqueSet_iff_greedy_eq_lazy β₀ hβ₀_gt1 h1I).mpr hcoding_eq
  have hinf : HasInfiniteGreedyOne β₀ := by
    intro N
    have hper : ∀ m : ℕ, (betaGreedyMap β₀)^[2 + 2 * m] 1 = β₀ ^ 2 - β₀ - 1 := fun m ↦ by
      induction m with
      | zero => simp [hy1, hy2]
      | succ m ih =>
        rw [show 2 + 2 * (m + 1) = (2 + 2 * m) + 1 + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hy3, hy4]
    refine ⟨2 + 2 * N, by omega, ?_⟩
    rw [hper N, hdig2]; norm_num
  have h1_core : (1 : ℝ) ∈ betaCoreUnivoqueSet β₀ := ⟨h1U, hc_lt1.le, le_rfl⟩
  have hα_proj : simProj (betaRatio β₀) (betaTrans β₀) (alphaSeq β₀) = 1 := by
    rw [alphaSeq_def, simProj_betaGreedyCoding β₀ hβ₀_gt1 h1I]
  have hα_mem : alphaSeq β₀ ∈ betaCoreUniqueCodingSet β₀ := by
    rw [betaCoreUniqueCodingSet_def, mem_preimage, hα_proj]; exact h1_core
  refine ⟨β₀, hβ₀_gt1, hinf, h1_core, hα_mem, hα_proj, ⟨hc_lt1.le, le_rfl⟩, fun h ↦ ?_⟩
  exact lexLt_irrefl (alphaSeq β₀) (by simpa using (h 0).2)

end CoreAndEndpointErrata

end Papers.arxiv_1406_3263
