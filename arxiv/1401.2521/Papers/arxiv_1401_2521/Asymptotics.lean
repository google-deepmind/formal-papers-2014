module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic and Binomial-Ratio Estimates for Random Trees

Self-contained algebraic and analytic estimates supporting the degree-distribution, maximum-degree,
subgraph-moment, and local-limit arguments in Attila Deák, *Limits of Random Trees*
(`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».forestBinomFactor`: the core factorial-and-binomial ratio appearing in
  the forest occurrence probability and conditional forest probability.
- `Papers.«arxiv-1401.2521».forestLinearCoeff`: the exact `1/n` Laurent coefficient in the
  expansion of `forestBinomFactor`.
- `Papers.«arxiv-1401.2521».forestBinomFactor_eq_prod`: finite-product representation of
  `forestBinomFactor`.
- `Papers.«arxiv-1401.2521».forestBinomFactor_asymptotic_two_terms`: two-term `1/n` asymptotic
  expansion of `forestBinomFactor` with `O(n^{c - m - 2})` remainder.
- `Papers.«arxiv-1401.2521».forestBinomFactor_isBigO` and
  `Papers.«arxiv-1401.2521».forestBinomFactor_cond_sub_isBigO`: asymptotic order and
  conditional-minus-unconditional difference estimates.
- `Papers.«arxiv-1401.2521».forestBinomFactor_fourth_centered_isBigO`: exact cancellation of both
  leading and `1/n` terms in the disjoint fourth centered moment combination.
- `Papers.«arxiv-1401.2521».forestBinomFactor_tendsto_tree`: limit of the tree binomial ratio used
  in the local limit evaluation.
- `Papers.«arxiv-1401.2521».choose_deg_singleton_le` and
  `Papers.«arxiv-1401.2521».choose_deg_singleton_lt_of_delta`: uniform-in-degree single-vertex
  binomial ratio bounds.
- `Papers.«arxiv-1401.2521».tendsto_pow_div_choose_sqrt` and
  `Papers.«arxiv-1401.2521».exists_const_mul_sqrt_ge_pow_div_choose`: Stirling asymptotics and
  global lower bound for `Nat.choose (3 * n - 3) (n - 2)`.
- `Papers.«arxiv-1401.2521».sum_mul_inv_three_pow`,
  `Papers.«arxiv-1401.2521».sum_mul_inv_three_pow_le`,
  `Papers.«arxiv-1401.2521».hasSum_mul_inv_three_pow_tail`,
  `Papers.«arxiv-1401.2521».hasSum_succ_div_three_pow`,
  `Papers.«arxiv-1401.2521».hasSum_mul_succ_div_three_pow`,
  `Papers.«arxiv-1401.2521».hasSum_succ_div_three_pow_succ`,
  `Papers.«arxiv-1401.2521».hasSum_succ_mul_add_two_div_three_pow_succ`: geometric-series identities
  and tails for degree-distribution sums.

## Source correspondence

Corresponds to the analytic and binomial-ratio steps in `arXiv:1401.2521v1`:
- Lemma 3 (`lemma_maximum_also_becsles`) and Lemma 4 (`lemma_maximum_felso_becsles`),
- Remark 4 (`expected_value_as_polynom`, `cond_exp_order`, `cond_exp_diff_order`) and Case I of
  Lemma 5 (`4th_moment_bound`),
- Equation (32) (`negdens`) in Section 5.

## Formalization notes

In `arXiv:1401.2521v1`, Section 5 (Eqs. (30)–(31), `neigh_stat` and `labsubg_neigh`) writes the
remainder-degree summation index starting at `r_i = 1`, whereas the exact identity yielding
Eq. (32) (`negdens`) sums over `r_i ≥ 0` using `∑_{r ≥ 0} (r + 1) / 3^r = 9 / 4` and
`∑_{r ≥ 0} r (r + 1) / 3^r = 9 / 4`.
-/

@[expose] public section

namespace Papers.arxiv_1401_2521

open Filter Topology Asymptotics
open scoped Nat

/-! ### 1. Master Binomial-Ratio Identity and `1/n` Laurent Expansion -/

/-- The core factorial-and-binomial ratio arising in the probability that a labeled forest on `m`
vertices with `c` connected components and total remainder degree `R` occurs in a random tree on
`n` vertices. Additions are placed before subtractions in `ℕ` to avoid premature truncation. -/
noncomputable def forestBinomFactor (n m c R : ℕ) : ℝ :=
  ((n + c - m - 2)! : ℝ) / ((n - 2)! : ℝ) *
    ((Nat.choose (3 * n + 2 * c - R - 3 * m - 3) (n + 2 * c - R - m - 2) : ℝ) /
      (Nat.choose (3 * n - 3) (n - 2) : ℝ))

/-- The exact coefficient of `1 / n` in the normalized Laurent expansion of
`forestBinomFactor n m c R` as `n → ∞`. -/
noncomputable def forestLinearCoeff (m c R : ℕ) : ℝ :=
  let a : ℝ := (R : ℝ) + 3 * (m : ℝ) - 2 * (c : ℝ)
  let b : ℝ := (R : ℝ) + (m : ℝ) - 2 * (c : ℝ)
  let d : ℝ := (m : ℝ) - (c : ℝ)
  a * (a + 5) / 6 + d * (d + 3) / 2 - b * (b + 3) / 2 - (m : ℝ) * (2 * (m : ℝ) + 1) / 2

/-- Unfolding identity for `forestBinomFactor`. -/
theorem forestBinomFactor_def (n m c R : ℕ) :
    forestBinomFactor n m c R =
      ((n + c - m - 2)! : ℝ) / ((n - 2)! : ℝ) *
        ((Nat.choose (3 * n + 2 * c - R - 3 * m - 3) (n + 2 * c - R - m - 2) : ℝ) /
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)) :=
  rfl

/-- Unfolding identity for `forestLinearCoeff`. -/
theorem forestLinearCoeff_def (m c R : ℕ) :
    forestLinearCoeff m c R =
      ((R : ℝ) + 3 * m - 2 * c) * ((R : ℝ) + 3 * m - 2 * c + 5) / 6 +
        ((m : ℝ) - c) * ((m : ℝ) - c + 3) / 2 -
        ((R : ℝ) + m - 2 * c) * ((R : ℝ) + m - 2 * c + 3) / 2 -
        (m : ℝ) * (2 * m + 1) / 2 :=
  rfl

private lemma factorial_div_factorial_eq_prod {M k : ℕ} (hk : k ≤ M) :
    ((M ! : ℝ) / ((M - k)! : ℝ)) = ∏ j ∈ Finset.range k, ((M - j : ℕ) : ℝ) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    have hfac : (M - k)! = (M - k) * (M - (k + 1))! := by
      have hsub : M - k = (M - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    rw [Finset.prod_range_succ, ← ih hk']
    have hne0 : ((M - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - k ≠ 0)
    have hne1 : (((M - k)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hne2 : (((M - (k + 1))! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hfacR : ((M - k)! : ℝ) = ((M - k : ℕ) : ℝ) * ((M - (k + 1))! : ℝ) := by
      exact_mod_cast hfac
    rw [hfacR]
    field_simp

private lemma choose_cast_eq_factorial_div {a b : ℕ} (h : b ≤ a) :
    (Nat.choose a b : ℝ) = (a ! : ℝ) / ((b ! : ℝ) * ((a - b)! : ℝ)) := by
  have hnat : a.choose b * (b ! * (a - b)!) = a ! := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial h
  have hmul : (Nat.choose a b : ℝ) * ((b ! : ℝ) * ((a - b)! : ℝ)) = (a ! : ℝ) := by
    exact_mod_cast hnat
  exact eq_div_of_mul_eq (by positivity) hmul

/-- Exact finite-product representation of `forestBinomFactor n m c R` for `n` large enough that
none of the natural-number subtractions truncate. -/
theorem forestBinomFactor_eq_prod {n m c R : ℕ} (hcm : c ≤ m) (hRmc : 2 * c ≤ R + m)
    (hn1 : R + m + 2 ≤ n + 2 * c) (hn2 : 2 * m + 1 ≤ 2 * n) :
    forestBinomFactor n m c R =
      ((∏ j ∈ Finset.range (R + m - 2 * c), ((n - 2 - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range (2 * m), ((2 * n - 1 - j : ℕ) : ℝ))) /
      ((∏ j ∈ Finset.range (m - c), ((n - 2 - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range (R + 3 * m - 2 * c), ((3 * n - 3 - j : ℕ) : ℝ))) := by
  have hle1 : n - 2 ≤ 3 * n - 3 := by omega
  have hsub1 : 3 * n - 3 - (n - 2) = 2 * n - 1 := by omega
  have ha_eq : 3 * n + 2 * c - R - 3 * m - 3 = (3 * n - 3) - (R + 3 * m - 2 * c) := by omega
  have hb_eq : n + 2 * c - R - m - 2 = (n - 2) - (R + m - 2 * c) := by omega
  have hd_eq : n + c - m - 2 = (n - 2) - (m - c) := by omega
  have hle2 : n + 2 * c - R - m - 2 ≤ 3 * n + 2 * c - R - 3 * m - 3 := by omega
  have hsub2 : (3 * n + 2 * c - R - 3 * m - 3) - (n + 2 * c - R - m - 2) =
      (2 * n - 1) - 2 * m := by omega
  rw [forestBinomFactor_def, choose_cast_eq_factorial_div hle2, choose_cast_eq_factorial_div hle1,
    hsub1, hsub2, ha_eq, hb_eq, hd_eq]
  have h1 := factorial_div_factorial_eq_prod (M := n - 2) (k := R + m - 2 * c) (by omega)
  have h2 := factorial_div_factorial_eq_prod (M := 2 * n - 1) (k := 2 * m) (by omega)
  have h3 := factorial_div_factorial_eq_prod (M := n - 2) (k := m - c) (by omega)
  have h4 := factorial_div_factorial_eq_prod (M := 3 * n - 3) (k := R + 3 * m - 2 * c) (by omega)
  have hfac_ne : ∀ k : ℕ, ((k ! : ℕ) : ℝ) ≠ 0 := fun k ↦ by
    exact_mod_cast Nat.factorial_ne_zero k
  rw [← h1, ← h2, ← h3, ← h4]
  field_simp [hfac_ne]

private lemma isBigO_one_add_div_one (c : ℝ) :
    (fun n : ℕ ↦ 1 + c / (n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  refine isBigO_iff.mpr ⟨1 + |c|, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  calc |1 + c / (n : ℝ)|
      ≤ |1| + |c / (n : ℝ)| := abs_add_le _ _
    _ = 1 + |c| / (n : ℝ) := by rw [abs_one, abs_div, abs_of_pos hn0]
    _ ≤ 1 + |c| / 1 := by gcongr
    _ = 1 + |c| := by rw [div_one]

private lemma prod_one_sub_div_asymptotic (k : ℕ) (α : ℕ → ℝ) :
    (fun n : ℕ ↦ (∏ j ∈ Finset.range k, (1 - α j / (n : ℝ))) -
      (1 + (-(∑ j ∈ Finset.range k, α j)) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, neg_zero, zero_div,
      add_zero, sub_self]
    exact isBigO_zero _ _
  | succ k ih =>
    set P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range k, (1 - α j / (n : ℝ))
    set S : ℝ := ∑ j ∈ Finset.range k, α j
    have hsplit : ∀ n : ℕ,
        (∏ j ∈ Finset.range (k + 1), (1 - α j / (n : ℝ))) -
          (1 + (-(∑ j ∈ Finset.range (k + 1), α j)) / (n : ℝ)) =
        (P n - (1 + (-S) / (n : ℝ))) * (1 + (-α k) / (n : ℝ)) +
          (S * α k) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      intro n
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      change P n * (1 - α k / (n : ℝ)) - (1 + (-(S + α k)) / (n : ℝ)) = _
      ring
    have hterm1 : (fun n : ℕ ↦ (P n - (1 + (-S) / (n : ℝ))) * (1 + (-α k) / (n : ℝ))) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      simpa only [mul_one] using ih.mul (isBigO_one_add_div_one (-α k))
    have hterm2 : (fun n : ℕ ↦ (S * α k) * ((n : ℝ) ^ (2 : ℕ))⁻¹) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
      isBigO_const_mul_self (S * α k) _ _
    exact (hterm1.add hterm2).congr' (Eventually.of_forall fun n ↦ (hsplit n).symm)
      (Eventually.of_forall fun _ ↦ rfl)

private lemma sum_range_nat_add (k a : ℕ) :
    ∑ j ∈ Finset.range k, ((a + j : ℕ) : ℝ) = (k : ℝ) * (2 * (a : ℝ) + (k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma tendsto_one_of_one_add_inv_asymptotic {u : ℕ → ℝ} {c : ℝ}
    (hu : (fun n ↦ u n - (1 + c / (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :
    Tendsto u atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv.pow 2
  have hlin : Tendsto (fun n : ℕ ↦ 1 + c / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  simpa using (hu.trans_tendsto hsq).add hlin

private lemma div_one_add_inv_asymptotic {u v : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hu : (fun n ↦ u n - (1 + c₁ / (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹)
    (hv : (fun n ↦ v n - (1 + c₂ / (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :
    (fun n ↦ u n / v n - (1 + (c₁ - c₂) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  have hv_ge_half : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ v n :=
    (tendsto_one_of_one_add_inv_asymptotic hv).eventually (Ici_mem_nhds (by norm_num))
  have hnum : (fun n ↦ u n - v n * (1 + (c₁ - c₂) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hid : ∀ n : ℕ, u n - v n * (1 + (c₁ - c₂) / (n : ℝ)) =
        (u n - (1 + c₁ / (n : ℝ))) -
          (v n - (1 + c₂ / (n : ℝ))) * (1 + (c₁ - c₂) / (n : ℝ)) -
          (c₂ * (c₁ - c₂)) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := fun n ↦ by ring
    have h2 : (fun n ↦ (v n - (1 + c₂ / (n : ℝ))) * (1 + (c₁ - c₂) / (n : ℝ))) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      simpa only [mul_one] using hv.mul (isBigO_one_add_div_one (c₁ - c₂))
    have h3 : (fun n : ℕ ↦ (c₂ * (c₁ - c₂)) * ((n : ℝ) ^ (2 : ℕ))⁻¹) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
      isBigO_const_mul_self _ _ _
    exact ((hu.sub h2).sub h3).congr' (Eventually.of_forall fun n ↦ (hid n).symm)
      (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨C, hC⟩ := isBigO_iff.mp hnum
  refine isBigO_iff.mpr ⟨2 * |C| + 1, ?_⟩
  filter_upwards [hC, hv_ge_half] with n hn hv_pos
  have hv_ne : v n ≠ 0 := by linarith
  have hsub : u n / v n - (1 + (c₁ - c₂) / (n : ℝ)) =
      (u n - v n * (1 + (c₁ - c₂) / (n : ℝ))) / v n := by field_simp
  rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < v n), Real.norm_eq_abs]
  have hnum_le : |u n - v n * (1 + (c₁ - c₂) / (n : ℝ))| ≤ C * |((n : ℝ) ^ (2 : ℕ))⁻¹| := by
    simpa [Real.norm_eq_abs] using hn
  calc |u n - v n * (1 + (c₁ - c₂) / (n : ℝ))| / v n
      ≤ (C * |((n : ℝ) ^ (2 : ℕ))⁻¹|) / (1 / 2) :=
        div_le_div₀ (by linarith [abs_nonneg (u n - v n * (1 + (c₁ - c₂) / (n : ℝ)))])
          hnum_le (by norm_num) hv_pos
    _ = (2 * C) * |((n : ℝ) ^ (2 : ℕ))⁻¹| := by ring
    _ ≤ (2 * |C| + 1) * |((n : ℝ) ^ (2 : ℕ))⁻¹| := by gcongr; linarith [le_abs_self C]

private lemma mul_one_add_inv_asymptotic {u v : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hu : (fun n ↦ u n - (1 + c₁ / (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹)
    (hv : (fun n ↦ v n - (1 + c₂ / (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) :
    (fun n ↦ u n * v n - (1 + (c₁ + c₂) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  have hu_bdd : u =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [(tendsto_one_of_one_add_inv_asymptotic hu).eventually
      (Metric.ball_mem_nhds (1 : ℝ) one_pos)] with n hn
    change dist (u n) 1 < 1 at hn
    rw [Real.dist_eq] at hn
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    linarith [(abs_sub_abs_le_abs_sub (u n) 1).trans_lt hn, abs_one (α := ℝ)]
  have hid : ∀ n : ℕ, u n * v n - (1 + (c₁ + c₂) / (n : ℝ)) =
      u n * (v n - (1 + c₂ / (n : ℝ))) +
        (u n - (1 + c₁ / (n : ℝ))) * (1 + c₂ / (n : ℝ)) +
        (c₁ * c₂) * ((n : ℝ) ^ (2 : ℕ))⁻¹ := fun n ↦ by ring
  have h1 : (fun n ↦ u n * (v n - (1 + c₂ / (n : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    simpa only [one_mul] using hu_bdd.mul hv
  have h2 : (fun n ↦ (u n - (1 + c₁ / (n : ℝ))) * (1 + c₂ / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    simpa only [mul_one] using hu.mul (isBigO_one_add_div_one c₂)
  have h3 : (fun n : ℕ ↦ (c₁ * c₂) * ((n : ℝ) ^ (2 : ℕ))⁻¹) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
    isBigO_const_mul_self _ _ _
  exact ((h1.add h2).add h3).congr' (Eventually.of_forall fun n ↦ (hid n).symm)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma prod_nat_sub_eq_pow_mul {n s t k : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hle : t + k ≤ s * n) :
    ∏ j ∈ Finset.range k, ((s * n - t - j : ℕ) : ℝ) =
      ((s : ℝ) * (n : ℝ)) ^ k *
        ∏ j ∈ Finset.range k, (1 - (((t + j : ℕ) : ℝ) / (s : ℝ)) / (n : ℝ)) := by
  have hsn : (s : ℝ) * (n : ℝ) ≠ 0 := by positivity
  calc ∏ j ∈ Finset.range k, ((s * n - t - j : ℕ) : ℝ)
      = ∏ j ∈ Finset.range k,
          (((s : ℝ) * (n : ℝ)) * (1 - (((t + j : ℕ) : ℝ) / (s : ℝ)) / (n : ℝ))) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj' : j < k := Finset.mem_range.mp hj
        have hsub : s * n - t - j = s * n - (t + j) := by omega
        rw [hsub, Nat.cast_sub (by omega : t + j ≤ s * n)]
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
    _ = (∏ _j ∈ Finset.range k, ((s : ℝ) * (n : ℝ))) *
          ∏ j ∈ Finset.range k, (1 - (((t + j : ℕ) : ℝ) / (s : ℝ)) / (n : ℝ)) :=
        Finset.prod_mul_distrib
    _ = ((s : ℝ) * (n : ℝ)) ^ k *
          ∏ j ∈ Finset.range k, (1 - (((t + j : ℕ) : ℝ) / (s : ℝ)) / (n : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]

private lemma forestBinomFactor_normalized_asymptotic {m c R : ℕ}
    (hcm : c ≤ m) (hRmc : 2 * c ≤ R + m) :
    (fun n : ℕ ↦
      forestBinomFactor n m c R /
        ((4 : ℝ) ^ m / (3 : ℝ) ^ (R + 3 * m - 2 * c) * (n : ℝ) ^ ((c : ℤ) - (m : ℤ))) -
      (1 + forestLinearCoeff m c R / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
  set a := R + 3 * m - 2 * c
  set b := R + m - 2 * c
  set d := m - c
  let p₁ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range b, (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ))
  let p₂ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range (2 * m), (1 - (((1 + j : ℕ) : ℝ) / 2) / (n : ℝ))
  let q₁ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range d, (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ))
  let q₂ : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range a, (1 - (((3 + j : ℕ) : ℝ) / 3) / (n : ℝ))
  have h_eq : ∀ᶠ n in atTop,
      forestBinomFactor n m c R /
        ((4 : ℝ) ^ m / (3 : ℝ) ^ a * (n : ℝ) ^ ((c : ℤ) - (m : ℤ))) =
      (p₁ n * p₂ n) / (q₁ n * q₂ n) := by
    refine eventually_atTop.mpr ⟨R + 3 * m + 4, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [forestBinomFactor_eq_prod (n := n) hcm hRmc (by omega) (by omega)]
    have hp1 : ∏ j ∈ Finset.range b, ((n - 2 - j : ℕ) : ℝ) = (n : ℝ) ^ b * p₁ n := by
      simpa [p₁] using prod_nat_sub_eq_pow_mul (n := n) (s := 1) (t := 2) (k := b)
        le_rfl hn1 (by omega)
    have hp2 : ∏ j ∈ Finset.range (2 * m), ((2 * n - 1 - j : ℕ) : ℝ) =
        (2 * (n : ℝ)) ^ (2 * m) * p₂ n := by
      simpa [p₂] using prod_nat_sub_eq_pow_mul (n := n) (s := 2) (t := 1) (k := 2 * m)
        (by omega) hn1 (by omega)
    have hq1 : ∏ j ∈ Finset.range d, ((n - 2 - j : ℕ) : ℝ) = (n : ℝ) ^ d * q₁ n := by
      simpa [q₁] using prod_nat_sub_eq_pow_mul (n := n) (s := 1) (t := 2) (k := d)
        le_rfl hn1 (by omega)
    have hq2 : ∏ j ∈ Finset.range a, ((3 * n - 3 - j : ℕ) : ℝ) =
        (3 * (n : ℝ)) ^ a * q₂ n := by
      simpa [q₂] using prod_nat_sub_eq_pow_mul (n := n) (s := 3) (t := 3) (k := a)
        (by omega) hn1 (by omega)
    rw [hp1, hp2, hq1, hq2, mul_pow, mul_pow]
    have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have hzpow : (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) = ((n : ℝ) ^ d)⁻¹ := by
      have hcd : (c : ℤ) - (m : ℤ) = -((d : ℕ) : ℤ) := by omega
      rw [hcd, zpow_neg, zpow_natCast]
    have hnpow : (n : ℝ) ^ b * (n : ℝ) ^ (2 * m) = (n : ℝ) ^ a := by
      rw [← pow_add, show b + 2 * m = a by omega]
    rw [h2pow, hzpow]
    have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have h3ne : (3 : ℝ) ^ a ≠ 0 := by positivity
    have hndne : (n : ℝ) ^ d ≠ 0 := by positivity
    have hnane : (n : ℝ) ^ a ≠ 0 := by positivity
    calc
      ((n : ℝ) ^ b * p₁ n * ((4 : ℝ) ^ m * (n : ℝ) ^ (2 * m) * p₂ n)) /
          ((n : ℝ) ^ d * q₁ n * ((3 : ℝ) ^ a * (n : ℝ) ^ a * q₂ n)) /
          ((4 : ℝ) ^ m / (3 : ℝ) ^ a * ((n : ℝ) ^ d)⁻¹)
        = (((n : ℝ) ^ b * (n : ℝ) ^ (2 * m)) * (4 : ℝ) ^ m * (p₁ n * p₂ n)) /
          ((n : ℝ) ^ a * (3 : ℝ) ^ a * (n : ℝ) ^ d * (q₁ n * q₂ n)) /
          ((4 : ℝ) ^ m / (3 : ℝ) ^ a * ((n : ℝ) ^ d)⁻¹) := by ring
      _ = ((n : ℝ) ^ a * (4 : ℝ) ^ m * (p₁ n * p₂ n)) /
          ((n : ℝ) ^ a * (3 : ℝ) ^ a * (n : ℝ) ^ d * (q₁ n * q₂ n)) /
          ((4 : ℝ) ^ m / (3 : ℝ) ^ a * ((n : ℝ) ^ d)⁻¹) := by rw [hnpow]
      _ = (p₁ n * p₂ n) / (q₁ n * q₂ n) := by field_simp
  have hp1_asy : (fun n : ℕ ↦ p₁ n - (1 + (-(b : ℝ) * ((b : ℝ) + 3) / 2) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hs : -(∑ j ∈ Finset.range b, (((2 + j : ℕ) : ℝ) / 1)) =
        -(b : ℝ) * ((b : ℝ) + 3) / 2 := by
      simp only [div_one, sum_range_nat_add]; push_cast; ring
    have h := prod_one_sub_div_asymptotic b (fun j ↦ ((2 + j : ℕ) : ℝ) / 1)
    rwa [hs] at h
  have hp2_asy : (fun n : ℕ ↦ p₂ n - (1 + (-(m : ℝ) * (2 * (m : ℝ) + 1) / 2) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hs : -(∑ j ∈ Finset.range (2 * m), (((1 + j : ℕ) : ℝ) / 2)) =
        -(m : ℝ) * (2 * (m : ℝ) + 1) / 2 := by
      rw [← Finset.sum_div, sum_range_nat_add]; push_cast; ring
    have h := prod_one_sub_div_asymptotic (2 * m) (fun j ↦ ((1 + j : ℕ) : ℝ) / 2)
    rwa [hs] at h
  have hq1_asy : (fun n : ℕ ↦ q₁ n - (1 + (-(d : ℝ) * ((d : ℝ) + 3) / 2) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hs : -(∑ j ∈ Finset.range d, (((2 + j : ℕ) : ℝ) / 1)) =
        -(d : ℝ) * ((d : ℝ) + 3) / 2 := by
      simp only [div_one, sum_range_nat_add]; push_cast; ring
    have h := prod_one_sub_div_asymptotic d (fun j ↦ ((2 + j : ℕ) : ℝ) / 1)
    rwa [hs] at h
  have hq2_asy : (fun n : ℕ ↦ q₂ n - (1 + (-(a : ℝ) * ((a : ℝ) + 5) / 6) / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hs : -(∑ j ∈ Finset.range a, (((3 + j : ℕ) : ℝ) / 3)) =
        -(a : ℝ) * ((a : ℝ) + 5) / 6 := by
      rw [← Finset.sum_div, sum_range_nat_add]; push_cast; ring
    have h := prod_one_sub_div_asymptotic a (fun j ↦ ((3 + j : ℕ) : ℝ) / 3)
    rwa [hs] at h
  have hrat := div_one_add_inv_asymptotic
    (mul_one_add_inv_asymptotic hp1_asy hp2_asy)
    (mul_one_add_inv_asymptotic hq1_asy hq2_asy)
  have hcoeff : (-(b : ℝ) * ((b : ℝ) + 3) / 2 + -(m : ℝ) * (2 * (m : ℝ) + 1) / 2) -
      (-(d : ℝ) * ((d : ℝ) + 3) / 2 + -(a : ℝ) * ((a : ℝ) + 5) / 6) =
      forestLinearCoeff m c R := by
    have haR : (a : ℝ) = (R : ℝ) + 3 * (m : ℝ) - 2 * (c : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sub (by omega : 2 * c ≤ R + 3 * m)]; push_cast; ring
    have hbR : (b : ℝ) = (R : ℝ) + (m : ℝ) - 2 * (c : ℝ) := by
      dsimp only [b]; rw [Nat.cast_sub hRmc]; push_cast; ring
    have hdR : (d : ℝ) = (m : ℝ) - (c : ℝ) := by
      dsimp only [d]; rw [Nat.cast_sub hcm]
    rw [forestLinearCoeff_def, haR, hbR, hdR]
    ring
  rw [hcoeff] at hrat
  exact hrat.congr' (h_eq.mono fun n hn ↦ by dsimp only; rw [hn])
    (Eventually.of_forall fun _ ↦ rfl)

/-- Two-term `1/n` asymptotic expansion of `forestBinomFactor n m c R`:
for fixed `m, c, R` with `c ≤ m` and `2 * c ≤ R + m`, there exist `C` and `N` such that for all
`n ≥ N`, the remainder after the `1/n` term is bounded by `C * n^(c - m - 2)`. -/
theorem forestBinomFactor_asymptotic_two_terms {m c R : ℕ}
    (hcm : c ≤ m) (hRmc : 2 * c ≤ R + m) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      |forestBinomFactor n m c R -
          (4 : ℝ) ^ m / (3 : ℝ) ^ (R + 3 * m - 2 * c) * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) *
            (1 + forestLinearCoeff m c R / (n : ℝ))| ≤
        C * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) := by
  set L : ℝ := (4 : ℝ) ^ m / (3 : ℝ) ^ (R + 3 * m - 2 * c)
  have hLpos : 0 < L := by positivity
  obtain ⟨C, hC⟩ := isBigO_iff.mp (forestBinomFactor_normalized_asymptotic hcm hRmc)
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  refine ⟨|C| * L, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbound := hN n (le_trans (le_max_left _ _) hn)
  simp only [Real.norm_eq_abs] at hbound
  set S : ℝ := L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ))
  have hSpos : 0 < S := by positivity
  have hmul : |forestBinomFactor n m c R - S * (1 + forestLinearCoeff m c R / (n : ℝ))| =
      |forestBinomFactor n m c R / S - (1 + forestLinearCoeff m c R / (n : ℝ))| * S := by
    have hrew : forestBinomFactor n m c R - S * (1 + forestLinearCoeff m c R / (n : ℝ)) =
        (forestBinomFactor n m c R / S - (1 + forestLinearCoeff m c R / (n : ℝ))) * S := by
      field_simp [hSpos.ne']
    rw [hrew, abs_mul, abs_of_pos hSpos]
  have hpow : |((n : ℝ) ^ (2 : ℕ))⁻¹| * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) =
      (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) := by
    rw [abs_of_pos (by positivity : 0 < ((n : ℝ) ^ (2 : ℕ))⁻¹),
      ← zpow_natCast (n : ℝ) 2, ← zpow_neg, ← zpow_add₀ hnpos.ne']
    congr 1
    ring
  calc |forestBinomFactor n m c R - S * (1 + forestLinearCoeff m c R / (n : ℝ))|
      = |forestBinomFactor n m c R / S - (1 + forestLinearCoeff m c R / (n : ℝ))| * S := hmul
    _ ≤ (C * |((n : ℝ) ^ (2 : ℕ))⁻¹|) * S := by gcongr
    _ = C * L * (|((n : ℝ) ^ (2 : ℕ))⁻¹| * (n : ℝ) ^ ((c : ℤ) - (m : ℤ))) := by
        dsimp only [S]; ring
    _ = C * L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) := by rw [hpow]
    _ ≤ |C| * L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) := by gcongr; exact le_abs_self C

/-- Big-O order estimate for `forestBinomFactor n m c R`: it is `O(n^(c - m))`. -/
theorem forestBinomFactor_isBigO {m c R : ℕ} (hcm : c ≤ m) (hRmc : 2 * c ≤ R + m) :
    (fun n : ℕ ↦ forestBinomFactor n m c R) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by
  obtain ⟨C, N, hN⟩ := forestBinomFactor_asymptotic_two_terms hcm hRmc
  set L : ℝ := (4 : ℝ) ^ m / (3 : ℝ) ^ (R + 3 * m - 2 * c)
  set K : ℝ := forestLinearCoeff m c R
  refine isBigO_iff.mpr ⟨L * (1 + |K|) + |C|, eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrem := hN n (le_trans (le_max_left _ _) hn)
  have hpow_le : (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) ≤ (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ hnpos.ne', zpow_neg]
    have hinv : ((n : ℝ) ^ (2 : ℤ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_zpow₀ h1le (by omega))
    nlinarith [zpow_pos hnpos ((c : ℤ) - (m : ℤ))]
  simp only [Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos ((c : ℤ) - (m : ℤ)))]
  have hmain : |L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) * (1 + K / (n : ℝ))| ≤
      L * (1 + |K|) * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by
    have hLpos : 0 < L := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hLpos, abs_of_pos (zpow_pos hnpos _)]
    have h1K : |1 + K / (n : ℝ)| ≤ 1 + |K| := by
      calc |1 + K / (n : ℝ)| ≤ |1| + |K / (n : ℝ)| := abs_add_le _ _
        _ = 1 + |K| / (n : ℝ) := by rw [abs_one, abs_div, abs_of_pos hnpos]
        _ ≤ 1 + |K| / 1 := by gcongr
        _ = 1 + |K| := by rw [div_one]
    calc L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) * |1 + K / (n : ℝ)|
        ≤ L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) * (1 + |K|) := by gcongr
      _ = L * (1 + |K|) * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by ring
  have htri := abs_sub_abs_le_abs_sub (forestBinomFactor n m c R)
    (L * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) * (1 + K / (n : ℝ)))
  have hC_le : C * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) ≤
      |C| * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by
    calc C * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2)
        ≤ |C| * (n : ℝ) ^ ((c : ℤ) - (m : ℤ) - 2) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (n : ℝ) ^ ((c : ℤ) - (m : ℤ)) := by gcongr
  linarith

/-- Conditional-minus-unconditional difference bound for disjoint forests:
`forestBinomFactor n (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) / forestBinomFactor n m₂ c₂ R₂ -
forestBinomFactor n m₁ c₁ R₁ = O(n^(c₁ - m₁ - 1))`. -/
theorem forestBinomFactor_cond_sub_isBigO {m₁ c₁ R₁ m₂ c₂ R₂ : ℕ}
    (hcm₁ : c₁ ≤ m₁) (hRmc₁ : 2 * c₁ ≤ R₁ + m₁)
    (hcm₂ : c₂ ≤ m₂) (hRmc₂ : 2 * c₂ ≤ R₂ + m₂) :
    (fun n : ℕ ↦
      forestBinomFactor n (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) / forestBinomFactor n m₂ c₂ R₂ -
        forestBinomFactor n m₁ c₁ R₁) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ) - 1) := by
  have hcm₁₂ : c₁ + c₂ ≤ m₁ + m₂ := by omega
  have hRmc₁₂ : 2 * (c₁ + c₂) ≤ (R₁ + R₂) + (m₁ + m₂) := by omega
  set L₁ : ℝ := (4 : ℝ) ^ m₁ / (3 : ℝ) ^ (R₁ + 3 * m₁ - 2 * c₁)
  set L₂ : ℝ := (4 : ℝ) ^ m₂ / (3 : ℝ) ^ (R₂ + 3 * m₂ - 2 * c₂)
  set L₁₂ : ℝ := (4 : ℝ) ^ (m₁ + m₂) / (3 : ℝ) ^ ((R₁ + R₂) + 3 * (m₁ + m₂) - 2 * (c₁ + c₂))
  have hL_eq : L₁₂ / L₂ = L₁ := by
    have ha : (R₁ + R₂) + 3 * (m₁ + m₂) - 2 * (c₁ + c₂) =
        (R₁ + 3 * m₁ - 2 * c₁) + (R₂ + 3 * m₂ - 2 * c₂) := by omega
    dsimp only [L₁, L₂, L₁₂]
    rw [pow_add, ha, pow_add]
    have h4 : (4 : ℝ) ^ m₂ ≠ 0 := by positivity
    have h3₁ : (3 : ℝ) ^ (R₁ + 3 * m₁ - 2 * c₁) ≠ 0 := by positivity
    have h3₂ : (3 : ℝ) ^ (R₂ + 3 * m₂ - 2 * c₂) ≠ 0 := by positivity
    field_simp
  let u₁ : ℕ → ℝ := fun n ↦ forestBinomFactor n m₁ c₁ R₁ /
    (L₁ * (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)))
  let u₂ : ℕ → ℝ := fun n ↦ forestBinomFactor n m₂ c₂ R₂ /
    (L₂ * (n : ℝ) ^ ((c₂ : ℤ) - (m₂ : ℤ)))
  let u₁₂ : ℕ → ℝ := fun n ↦ forestBinomFactor n (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) /
    (L₁₂ * (n : ℝ) ^ (((c₁ + c₂ : ℕ) : ℤ) - ((m₁ + m₂ : ℕ) : ℤ)))
  have hu₁ := forestBinomFactor_normalized_asymptotic hcm₁ hRmc₁
  have hu₂ := forestBinomFactor_normalized_asymptotic hcm₂ hRmc₂
  have hu₁₂ := forestBinomFactor_normalized_asymptotic hcm₁₂ hRmc₁₂
  have hquot : (fun n ↦ u₁₂ n / u₂ n -
      (1 + (forestLinearCoeff (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) - forestLinearCoeff m₂ c₂ R₂) /
        (n : ℝ))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ :=
    div_one_add_inv_asymptotic hu₁₂ hu₂
  set ΔK : ℝ := forestLinearCoeff (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) -
    forestLinearCoeff m₂ c₂ R₂ - forestLinearCoeff m₁ c₁ R₁
  have hdiff_sq : (fun n ↦ (u₁₂ n / u₂ n - u₁ n) - ΔK / (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    refine (hquot.sub hu₁).congr' (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [ΔK]; ring
  have hdiff_inv : (fun n ↦ u₁₂ n / u₂ n - u₁ n) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    have hsq_le : (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      simp only [Real.norm_eq_abs, one_mul,
        abs_of_pos (by positivity : 0 < ((n : ℝ) ^ (2 : ℕ))⁻¹), abs_of_pos (inv_pos.mpr hn0)]
      rw [inv_le_inv₀ (by positivity) hn0]
      nlinarith
    have hlin : (fun n : ℕ ↦ ΔK / (n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      simpa [div_eq_mul_inv] using isBigO_const_mul_self ΔK (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop
    simpa using (hdiff_sq.trans hsq_le).add hlin
  obtain ⟨C, hC⟩ := isBigO_iff.mp hdiff_inv
  refine isBigO_iff.mpr ⟨|C| * L₁, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL₁_pos : 0 < L₁ := by positivity
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₁₂_pos : 0 < L₁₂ := by positivity
  have hz_add : (((c₁ + c₂ : ℕ) : ℤ) - ((m₁ + m₂ : ℕ) : ℤ)) =
      ((c₁ : ℤ) - (m₁ : ℤ)) + ((c₂ : ℤ) - (m₂ : ℤ)) := by push_cast; ring
  have hident :
      forestBinomFactor n (m₁ + m₂) (c₁ + c₂) (R₁ + R₂) / forestBinomFactor n m₂ c₂ R₂ -
        forestBinomFactor n m₁ c₁ R₁ =
      L₁ * (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) * (u₁₂ n / u₂ n - u₁ n) := by
    dsimp only [u₁, u₂, u₁₂]
    rw [hz_add, zpow_add₀ hnpos.ne', ← hL_eq]
    have h1 : (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) ≠ 0 := (zpow_pos hnpos _).ne'
    have h2 : (n : ℝ) ^ ((c₂ : ℤ) - (m₂ : ℤ)) ≠ 0 := (zpow_pos hnpos _).ne'
    field_simp
  rw [hident, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hL₁_pos,
    abs_of_pos (zpow_pos hnpos _), Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)]
  have hn' : |u₁₂ n / u₂ n - u₁ n| ≤ |C| * (n : ℝ)⁻¹ := by
    simp only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.mpr hnpos.le))
  have hpow : (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) * (n : ℝ)⁻¹ =
      (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ) - 1) := by
    rw [← zpow_neg_one (n : ℝ), ← zpow_add₀ hnpos.ne', ← sub_eq_add_neg]
  calc L₁ * (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) * |u₁₂ n / u₂ n - u₁ n|
      ≤ L₁ * (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) * (|C| * (n : ℝ)⁻¹) := by gcongr
    _ = |C| * L₁ * ((n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ)) * (n : ℝ)⁻¹) := by ring
    _ = |C| * L₁ * (n : ℝ) ^ ((c₁ : ℤ) - (m₁ : ℤ) - 1) := by rw [hpow]

private lemma forestLinearCoeff_scale (j k R : ℕ) :
    forestLinearCoeff (j * k) j (j * R) =
      (j : ℝ) ^ 2 *
        ((((R : ℝ) + 3 * k - 2) ^ 2) / 6 + ((k : ℝ) - 1) ^ 2 / 2 -
          ((R : ℝ) + k - 2) ^ 2 / 2 - (k : ℝ) ^ 2) +
      (j : ℝ) *
        (5 * ((R : ℝ) + 3 * k - 2) / 6 + 3 * ((k : ℝ) - 1) / 2 -
          3 * ((R : ℝ) + k - 2) / 2 - (k : ℝ) / 2) := by
  rw [forestLinearCoeff_def]
  push_cast
  ring

/-- Case I fourth centered moment cancellation: for fixed `k, R` with `1 ≤ k` and `2 ≤ R + k`,
and any real constant `H`, setting `p j n := H^j * forestBinomFactor n (j*k) j (j*R)`, both the
`n^{4 - 4k}` and `n^{3 - 4k}` terms cancel identically in
`p 4 n - 4 * p 3 n * p 1 n + 6 * p 2 n * (p 1 n)^2 - 3 * (p 1 n)^4`, leaving `O(n^{2 - 4k})`. -/
theorem forestBinomFactor_fourth_centered_isBigO {k R : ℕ}
    (hk : 1 ≤ k) (hRk : 2 ≤ R + k) (H : ℝ) :
    let p : ℕ → ℕ → ℝ := fun j n ↦ H ^ j * forestBinomFactor n (j * k) j (j * R)
    (fun n : ℕ ↦
      p 4 n - 4 * p 3 n * p 1 n + 6 * p 2 n * (p 1 n) ^ 2 - 3 * (p 1 n) ^ 4) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - 4 * (k : ℤ)) := by
  intro p
  set L : ℝ := H * ((4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2))
  set α : ℝ := (((R : ℝ) + 3 * k - 2) ^ 2) / 6 + ((k : ℝ) - 1) ^ 2 / 2 -
    ((R : ℝ) + k - 2) ^ 2 / 2 - (k : ℝ) ^ 2
  set β : ℝ := 5 * ((R : ℝ) + 3 * k - 2) / 6 + 3 * ((k : ℝ) - 1) / 2 -
    3 * ((R : ℝ) + k - 2) / 2 - (k : ℝ) / 2
  let u : ℕ → ℕ → ℝ := fun j n ↦
    forestBinomFactor n (j * k) j (j * R) /
      ((4 : ℝ) ^ (j * k) / (3 : ℝ) ^ (j * R + 3 * (j * k) - 2 * j) *
        (n : ℝ) ^ ((j : ℤ) - ((j * k : ℕ) : ℤ)))
  have hu : ∀ j : ℕ,
      (fun n ↦ u j n - (1 + ((j : ℝ) ^ 2 * α + (j : ℝ) * β) / (n : ℝ))) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    intro j
    have hcm : j ≤ j * k := Nat.le_mul_of_pos_right j (by omega)
    have hRmc : 2 * j ≤ j * R + j * k := by
      have : j * 2 ≤ j * (R + k) := Nat.mul_le_mul_left j hRk
      linarith
    simpa only [forestLinearCoeff_scale] using forestBinomFactor_normalized_asymptotic hcm hRmc
  have hu1 := hu 1
  have hu2 := hu 2
  have hu3 := hu 3
  have hu4 := hu 4
  have hu31 := mul_one_add_inv_asymptotic hu3 hu1
  have hu11 := mul_one_add_inv_asymptotic hu1 hu1
  have hu211 := mul_one_add_inv_asymptotic hu2 hu11
  have hu1111 := mul_one_add_inv_asymptotic hu11 hu11
  have hcomb : (fun n ↦ u 4 n - 4 * (u 3 n * u 1 n) + 6 * (u 2 n * (u 1 n * u 1 n)) -
      3 * ((u 1 n * u 1 n) * (u 1 n * u 1 n))) =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    have hlin := ((hu4.sub (hu31.const_mul_left 4)).add
      (hu211.const_mul_left 6)).sub (hu1111.const_mul_left 3)
    refine hlin.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    ring
  obtain ⟨C, hC⟩ := isBigO_iff.mp hcomb
  refine isBigO_iff.mpr ⟨|C| * L ^ 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_eq : ∀ j : ℕ, p j n = L ^ j * (n : ℝ) ^ ((j : ℤ) * (1 - (k : ℤ))) * u j n := by
    intro j
    dsimp only [p, u, L]
    have hpow4 : (4 : ℝ) ^ (j * k) = ((4 : ℝ) ^ k) ^ j := by rw [mul_comm, pow_mul]
    have hpow3 : (3 : ℝ) ^ (j * R + 3 * (j * k) - 2 * j) = ((3 : ℝ) ^ (R + 3 * k - 2)) ^ j := by
      have hexp : j * R + 3 * (j * k) - 2 * j = (R + 3 * k - 2) * j := by
        have h2le : 2 ≤ R + 3 * k := by omega
        zify [h2le, (show 2 * j ≤ j * R + 3 * (j * k) by nlinarith)]
        ring
      rw [hexp, pow_mul]
    have hzexp : (j : ℤ) - ((j * k : ℕ) : ℤ) = (j : ℤ) * (1 - (k : ℤ)) := by push_cast; ring
    have h4ne : ((4 : ℝ) ^ k) ^ j ≠ 0 := by positivity
    have h3ne : ((3 : ℝ) ^ (R + 3 * k - 2)) ^ j ≠ 0 := by positivity
    have hzne : (n : ℝ) ^ ((j : ℤ) * (1 - (k : ℤ))) ≠ 0 := (zpow_pos hnpos _).ne'
    rw [hpow4, hpow3, hzexp, mul_pow, div_pow]
    field_simp
  have hzpow : ∀ j : ℕ, (n : ℝ) ^ ((j : ℤ) * (1 - (k : ℤ))) =
      ((n : ℝ) ^ (1 - (k : ℤ))) ^ j := fun j ↦ by
    rw [mul_comm, zpow_mul, zpow_natCast]
  have hfactor : p 4 n - 4 * p 3 n * p 1 n + 6 * p 2 n * (p 1 n) ^ 2 - 3 * (p 1 n) ^ 4 =
      L ^ 4 * ((n : ℝ) ^ (1 - (k : ℤ))) ^ 4 *
        (u 4 n - 4 * (u 3 n * u 1 n) + 6 * (u 2 n * (u 1 n * u 1 n)) -
          3 * ((u 1 n * u 1 n) * (u 1 n * u 1 n))) := by
    rw [hp_eq 4, hp_eq 3, hp_eq 2, hp_eq 1, hzpow 4, hzpow 3, hzpow 2, hzpow 1]
    ring
  rw [hfactor, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L ^ 4),
    abs_of_pos (pow_pos (zpow_pos hnpos _) 4), Real.norm_eq_abs, abs_of_pos (zpow_pos hnpos _)]
  have hn' : |u 4 n - 4 * (u 3 n * u 1 n) + 6 * (u 2 n * (u 1 n * u 1 n)) -
      3 * ((u 1 n * u 1 n) * (u 1 n * u 1 n))| ≤ |C| * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((n : ℝ) ^ (2 : ℕ))⁻¹)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hexp_eq : ((n : ℝ) ^ (1 - (k : ℤ))) ^ 4 * ((n : ℝ) ^ (2 : ℕ))⁻¹ =
      (n : ℝ) ^ (2 - 4 * (k : ℤ)) := by
    rw [← zpow_natCast ((n : ℝ) ^ (1 - (k : ℤ))) 4, ← zpow_mul, ← zpow_natCast (n : ℝ) 2,
      ← zpow_neg, ← zpow_add₀ hnpos.ne']
    congr 1
    ring
  calc L ^ 4 * ((n : ℝ) ^ (1 - (k : ℤ))) ^ 4 *
        |u 4 n - 4 * (u 3 n * u 1 n) + 6 * (u 2 n * (u 1 n * u 1 n)) -
          3 * ((u 1 n * u 1 n) * (u 1 n * u 1 n))|
      ≤ L ^ 4 * ((n : ℝ) ^ (1 - (k : ℤ))) ^ 4 * (|C| * ((n : ℝ) ^ (2 : ℕ))⁻¹) := by gcongr
    _ = |C| * L ^ 4 * (((n : ℝ) ^ (1 - (k : ℤ))) ^ 4 * ((n : ℝ) ^ (2 : ℕ))⁻¹) := by ring
    _ = |C| * L ^ 4 * (n : ℝ) ^ (2 - 4 * (k : ℤ)) := by rw [hexp_eq]

private lemma tendsto_prod_one_sub_div (m : ℕ) (α : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range m, (1 - α j / (n : ℝ))) atTop (𝓝 1) := by
  have h := prod_one_sub_div_asymptotic m α
  exact tendsto_one_of_one_add_inv_asymptotic h

/-- Limit of the tree binomial ratio appearing in the local limit evaluation:
for `1 ≤ k` and `1 ≤ R`,
`((n - 1) / (n - k)) * choose(3n - R - 3k - 1, n - R - k) / choose(3n - 3, n - 2)`
tends to `9 * (4 / 27)^k / 3^R` as `n → ∞`. -/
theorem forestBinomFactor_tendsto_tree {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) *
        ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)))
      atTop (𝓝 (9 * (4 / 27 : ℝ) ^ k / (3 : ℝ) ^ R)) := by
  have hRk : 2 ≤ R + k := by omega
  have hu_one : Tendsto
      (fun n : ℕ ↦ forestBinomFactor n k 1 R /
        ((4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2) * (n : ℝ) ^ ((1 : ℤ) - (k : ℤ))))
      atTop (𝓝 1) :=
    tendsto_one_of_one_add_inv_asymptotic
      (forestBinomFactor_normalized_asymptotic (m := k) (c := 1) (R := R) hk hRk)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfall : Tendsto
      (fun n : ℕ ↦ (∏ j ∈ Finset.range (k - 1), (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ))) *
        ((1 - 1 / (n : ℝ)) / (1 - (k : ℝ) / (n : ℝ))))
      atTop (𝓝 1) := by
    have h1 := tendsto_prod_one_sub_div (k - 1) (fun j ↦ ((2 + j : ℕ) : ℝ) / 1)
    have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / (1 - (k : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      have ha : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hinv
      have hb : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / (1 - (k : ℝ) / (n : ℝ)))
          atTop (𝓝 ((1 : ℝ) / 1)) := ha.div hb one_ne_zero
      simpa only [div_one] using hdiv
    simpa using h1.mul h2
  have hconst : (4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2) = 9 * (4 / 27 : ℝ) ^ k / (3 : ℝ) ^ R := by
    have h3 : (3 : ℝ) ^ (R + 3 * k - 2) * 9 = (3 : ℝ) ^ R * (27 : ℝ) ^ k := by
      have hexp : R + 3 * k - 2 + 2 = R + 3 * k := by omega
      calc (3 : ℝ) ^ (R + 3 * k - 2) * 9
          = (3 : ℝ) ^ (R + 3 * k - 2) * (3 : ℝ) ^ 2 := by norm_num
        _ = (3 : ℝ) ^ (R + 3 * k - 2 + 2) := by rw [← pow_add]
        _ = (3 : ℝ) ^ (R + 3 * k) := by rw [hexp]
        _ = (3 : ℝ) ^ R * ((3 : ℝ) ^ 3) ^ k := by rw [pow_add, pow_mul]
        _ = (3 : ℝ) ^ R * (27 : ℝ) ^ k := by norm_num
    rw [div_pow]
    have h3a : (3 : ℝ) ^ (R + 3 * k - 2) ≠ 0 := by positivity
    have h3R : (3 : ℝ) ^ R ≠ 0 := by positivity
    have h27 : (27 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    nlinarith [h3]
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2)) *
        (forestBinomFactor n k 1 R /
          ((4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2) * (n : ℝ) ^ ((1 : ℤ) - (k : ℤ)))) *
        ((∏ j ∈ Finset.range (k - 1), (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ))) *
          ((1 - 1 / (n : ℝ)) / (1 - (k : ℝ) / (n : ℝ)))))
      atTop (𝓝 (9 * (4 / 27 : ℝ) ^ k / (3 : ℝ) ^ R)) := by
    rw [← hconst]
    simpa using (tendsto_const_nhds.mul hu_one).mul hfall
  refine hprod_lim.congr' (eventually_atTop.mpr ⟨R + 3 * k + 4, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
    linarith
  have hfac_eq : ((n - 2)! : ℝ) / ((n + 1 - k - 2)! : ℝ) =
      (n : ℝ) ^ (k - 1) *
        ∏ j ∈ Finset.range (k - 1), (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ)) := by
    have hsub : n + 1 - k - 2 = (n - 2) - (k - 1) := by omega
    rw [hsub, factorial_div_factorial_eq_prod (by omega : k - 1 ≤ n - 2)]
    simpa using prod_nat_sub_eq_pow_mul (n := n) (s := 1) (t := 2) (k := k - 1)
      le_rfl hn1 (by omega)
  have hch1 : 3 * n + 2 * 1 - R - 3 * k - 3 = 3 * n - R - 3 * k - 1 := by omega
  have hch2 : n + 2 * 1 - R - k - 2 = n - R - k := by omega
  have hzpow : (n : ℝ) ^ ((1 : ℤ) - (k : ℤ)) = ((n : ℝ) ^ (k - 1))⁻¹ := by
    have hexp : (1 : ℤ) - (k : ℤ) = -(((k - 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  have hlin_rat : (1 - 1 / (n : ℝ)) / (1 - (k : ℝ) / (n : ℝ)) =
      ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) := by field_simp
  rw [forestBinomFactor_def, hch1, hch2, hzpow, hlin_rat]
  have hfac_ne1 : (((n - 2)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfac_ne2 : (((n + 1 - k - 2)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hL_ne : (4 : ℝ) ^ k / (3 : ℝ) ^ (R + 3 * k - 2) ≠ 0 := by positivity
  have hprod_eq : ∏ j ∈ Finset.range (k - 1), (1 - (((2 + j : ℕ) : ℝ) / 1) / (n : ℝ)) =
      ((n - 2)! : ℝ) / ((n + 1 - k - 2)! : ℝ) / (n : ℝ) ^ (k - 1) := by
    rw [hfac_eq, mul_div_cancel_left₀ _ hpow_ne]
  rw [hprod_eq]
  field_simp

/-! ### 2. Uniform Single-Vertex Degree Binomial Ratio Bounds -/

/-- Exact uniform-in-`k` upper bound for the single-vertex degree binomial ratio:
for all `n ≥ 2` and `1 ≤ k ≤ n - 1`,
`choose(3n - k - 4, n - k - 1) / choose(3n - 3, n - 2) ≤ (2 * (2n - 1) / (3n - 4)) * (1/3)^k`. -/
theorem choose_deg_singleton_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (Nat.choose (3 * n - k - 4) (n - k - 1) : ℝ) / (Nat.choose (3 * n - 3) (n - 2) : ℝ) ≤
      (2 * (2 * (n : ℝ) - 1) / (3 * (n : ℝ) - 4)) * (1 / 3 : ℝ) ^ k := by
  have hle1 : n - 2 ≤ 3 * n - 3 := by omega
  have hle2 : n - k - 1 ≤ 3 * n - k - 4 := by omega
  have hsub1 : 3 * n - 3 - (n - 2) = 2 * n - 1 := by omega
  have hsub2 : 3 * n - k - 4 - (n - k - 1) = 2 * n - 3 := by omega
  rw [choose_cast_eq_factorial_div hle2, choose_cast_eq_factorial_div hle1, hsub1, hsub2]
  have hf1 := factorial_div_factorial_eq_prod (M := n - 2) (k := k - 1) (by omega)
  have hf2 := factorial_div_factorial_eq_prod (M := 2 * n - 1) (k := 2) (by omega)
  have hf3 := factorial_div_factorial_eq_prod (M := 3 * n - 3) (k := k + 1) (by omega)
  rw [show (n - 2) - (k - 1) = n - k - 1 by omega] at hf1
  rw [show (2 * n - 1) - 2 = 2 * n - 3 by omega] at hf2
  rw [show (3 * n - 3) - (k + 1) = 3 * n - k - 4 by omega] at hf3
  have hfac_ne : ∀ m : ℕ, ((m ! : ℕ) : ℝ) ≠ 0 := fun m ↦ by
    exact_mod_cast Nat.factorial_ne_zero m
  have hratio :
      ((3 * n - k - 4)! : ℝ) / (((n - k - 1)! : ℝ) * ((2 * n - 3)! : ℝ)) /
        (((3 * n - 3)! : ℝ) / (((n - 2)! : ℝ) * ((2 * n - 1)! : ℝ))) =
      ((∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range 2, ((2 * n - 1 - j : ℕ) : ℝ))) /
        (∏ j ∈ Finset.range (k + 1), ((3 * n - 3 - j : ℕ) : ℝ)) := by
    rw [← hf1, ← hf2, ← hf3]
    field_simp [hfac_ne]
  rw [hratio]
  have hprod2 : ∏ j ∈ Finset.range 2, ((2 * n - 1 - j : ℕ) : ℝ) =
      (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.sub_zero]
    have h1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    have h2 : ((2 * n - 1 - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega, Nat.cast_sub (by omega : 2 ≤ 2 * n)]
      push_cast; ring
    rw [h1, h2]
  have hprod_den : ∏ j ∈ Finset.range (k + 1), ((3 * n - 3 - j : ℕ) : ℝ) =
      (3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4) *
        ∏ j ∈ Finset.range (k - 1), ((3 * n - 5 - j : ℕ) : ℝ) := by
    rw [show k + 1 = 2 + (k - 1) by omega, Finset.prod_range_add]
    congr 1
    · simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
        Nat.sub_zero]
      have h1 : ((3 * n - 3 : ℕ) : ℝ) = 3 * (n : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 3 * n)]; push_cast; ring
      have h2 : ((3 * n - 3 - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 4 := by
        rw [show 3 * n - 3 - 1 = 3 * n - 4 by omega, Nat.cast_sub (by omega : 4 ≤ 3 * n)]
        push_cast; ring
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; omega
  rw [hprod2, hprod_den]
  have hprod_le : (∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)) /
      (∏ j ∈ Finset.range (k - 1), ((3 * n - 5 - j : ℕ) : ℝ)) ≤ (1 / 3 : ℝ) ^ (k - 1) := by
    rw [← Finset.prod_div_distrib]
    calc ∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ) / ((3 * n - 5 - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range (k - 1), (1 / 3 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
          have hj' : j < k - 1 := Finset.mem_range.mp hj
          have hden_pos : (0 : ℝ) < ((3 * n - 5 - j : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < 3 * n - 5 - j)
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
          have hreal : (3 : ℝ) * ((n - 2 - j : ℕ) : ℝ) ≤ ((3 * n - 5 - j : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 * (n - 2 - j) ≤ 3 * n - 5 - j)
          linarith
      _ = (1 / 3 : ℝ) ^ (k - 1) := by rw [Finset.prod_const, Finset.card_range]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4) := by nlinarith
  have hnum_nonneg : 0 ≤ (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2) := by nlinarith
  have hsplit :
      ((∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)) *
        ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2))) /
      ((3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4) *
        (∏ j ∈ Finset.range (k - 1), ((3 * n - 5 - j : ℕ) : ℝ))) =
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2)) / ((3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4)) *
        ((∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range (k - 1), ((3 * n - 5 - j : ℕ) : ℝ))) := by
    rw [mul_comm (∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)), mul_div_mul_comm]
  rw [hsplit]
  have hpref :
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2)) / ((3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4)) *
        (1 / 3 : ℝ) ^ (k - 1) =
      (2 * (2 * (n : ℝ) - 1) / (3 * (n : ℝ) - 4)) * (1 / 3 : ℝ) ^ k := by
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have h3n4_ne : 3 * (n : ℝ) - 4 ≠ 0 := by linarith
    have hpow : (1 / 3 : ℝ) ^ k = (1 / 3 : ℝ) ^ (k - 1) * (1 / 3 : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
    rw [hpow]
    field_simp
  calc ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2)) / ((3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4)) *
        ((∏ j ∈ Finset.range (k - 1), ((n - 2 - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range (k - 1), ((3 * n - 5 - j : ℕ) : ℝ)))
      ≤ ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 2)) / ((3 * (n : ℝ) - 3) * (3 * (n : ℝ) - 4)) *
        (1 / 3 : ℝ) ^ (k - 1) := by gcongr
    _ = (2 * (2 * (n : ℝ) - 1) / (3 * (n : ℝ) - 4)) * (1 / 3 : ℝ) ^ k := hpref

/-- Uniform-in-`k` strict bound on the degree-`k` singleton probability:
for every `δ > 0`, there exists `n₀` such that for all `n > n₀` and all `1 ≤ k ≤ n - 1`,
`k * choose(3n - k - 4, n - k - 1) / choose(3n - 3, n - 2) < (4 / 3) * (1 + δ) * k / 3^k`. -/
theorem choose_deg_singleton_lt_of_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      (k : ℝ) * (Nat.choose (3 * n - k - 4) (n - k - 1) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ) <
      (4 / 3 : ℝ) * (1 + δ) * (k : ℝ) / (3 : ℝ) ^ k := by
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / (6 * δ) + 2)
  refine ⟨max m 2, fun n hn k hk1 hkn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hbase := choose_deg_singleton_le hn2 hk1 hkn
  have hnR : (5 / (6 * δ) + 2 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast (by omega : m ≤ n))
  have h3n4_pos : 0 < 3 * (n : ℝ) - 4 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hpref_lt : 2 * (2 * (n : ℝ) - 1) / (3 * (n : ℝ) - 4) < (4 / 3 : ℝ) * (1 + δ) := by
    rw [div_lt_iff₀ h3n4_pos]
    have hmul : 5 < 6 * δ * ((n : ℝ) - 2) := by
      have : 5 / (6 * δ) < (n : ℝ) - 2 := by linarith
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * δ), mul_comm] at this
    nlinarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h3pow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
  calc (k : ℝ) * (Nat.choose (3 * n - k - 4) (n - k - 1) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ)
      = (k : ℝ) * ((Nat.choose (3 * n - k - 4) (n - k - 1) : ℝ) /
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)) := by ring
    _ ≤ (k : ℝ) * ((2 * (2 * (n : ℝ) - 1) / (3 * (n : ℝ) - 4)) * (1 / 3 : ℝ) ^ k) := by gcongr
    _ < (k : ℝ) * (((4 / 3 : ℝ) * (1 + δ)) * (1 / 3 : ℝ) ^ k) := by gcongr
    _ = (4 / 3 : ℝ) * (1 + δ) * (k : ℝ) / (3 : ℝ) ^ k := by rw [one_div_pow]; ring

/-! ### 3. Stirling Asymptotics and Central Binomial Lower Bounds -/

private lemma stirling_choose_3n_identity {n : ℕ} (hn : 2 ≤ n) :
    (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n / ((Nat.choose (3 * n - 3) (n - 2) : ℝ) * Real.sqrt n) =
      (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq (3 * n)) *
        Real.sqrt (4 / 3) *
        (((3 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) / (6 * (n : ℝ) * ((n : ℝ) - 1))) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3n1_ne : 3 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h3n2_ne : 3 * (n : ℝ) - 2 ≠ 0 := by linarith
  have hchoose_rel : (Nat.choose (3 * n - 3) (n - 2) : ℝ) =
      ((3 * n)! : ℝ) / ((n ! : ℝ) * ((2 * n)! : ℝ)) *
        ((2 * (n : ℝ) * ((n : ℝ) - 1)) / (3 * (3 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2))) := by
    rw [choose_cast_eq_factorial_div (by omega : n - 2 ≤ 3 * n - 3),
      show 3 * n - 3 - (n - 2) = 2 * n - 1 by omega]
    have hf3 : ((3 * n)! : ℝ) = (3 * (n : ℝ)) * (3 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2) *
        ((3 * n - 3)! : ℝ) := by
      have hnat : (3 * n)! = (3 * n) * (3 * n - 1) * (3 * n - 2) * (3 * n - 3)! := by
        have h1 : 3 * n = (3 * n - 1) + 1 := by omega
        have h2 : 3 * n - 1 = (3 * n - 2) + 1 := by omega
        have h3 : 3 * n - 2 = (3 * n - 3) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
        conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
        conv_lhs => rw [h3, Nat.factorial_succ, ← h3]
        ring
      have hcast : ((3 * n)! : ℝ) = ((3 * n : ℕ) : ℝ) * ((3 * n - 1 : ℕ) : ℝ) *
          ((3 * n - 2 : ℕ) : ℝ) * ((3 * n - 3)! : ℝ) := by exact_mod_cast hnat
      rw [hcast, Nat.cast_sub (by omega : 1 ≤ 3 * n), Nat.cast_sub (by omega : 2 ≤ 3 * n)]
      push_cast; ring
    have hf1 : (n ! : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
      have hnat : n ! = n * (n - 1) * (n - 2)! := by
        have h1 : n = (n - 1) + 1 := by omega
        have h2 : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
        conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
        ring
      have hcast : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2)! : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    have hf2 : ((2 * n)! : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1)! : ℝ) := by
      have hnat : (2 * n)! = (2 * n) * (2 * n - 1)! := by
        have h1 : 2 * n = (2 * n - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
      exact_mod_cast hnat
    have hfac_ne : ∀ m : ℕ, ((m ! : ℕ) : ℝ) ≠ 0 := fun m ↦ by
      exact_mod_cast Nat.factorial_ne_zero m
    rw [hf3, hf1, hf2]
    field_simp [hfac_ne]
  have hstirl : ((3 * n)! : ℝ) / ((n ! : ℝ) * ((2 * n)! : ℝ)) =
      (Stirling.stirlingSeq (3 * n) / (Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * n))) *
        (Real.sqrt (3 / 4) / Real.sqrt n) * (27 / 4 : ℝ) ^ n := by
    simp only [Stirling.stirlingSeq]
    set d₁ : ℝ := Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
    set d₂ : ℝ := Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)
    set d₃ : ℝ := Real.sqrt (2 * ((3 * n : ℕ) : ℝ)) * (((3 * n : ℕ) : ℝ) / Real.exp 1) ^ (3 * n)
    have hd₁ : d₁ ≠ 0 := by positivity
    have hd₂ : d₂ ≠ 0 := by positivity
    have hd₃ : d₃ ≠ 0 := by positivity
    have hpow : (((3 * n : ℕ) : ℝ) / Real.exp 1) ^ (3 * n) /
        (((n : ℝ) / Real.exp 1) ^ n * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) =
        (27 / 4 : ℝ) ^ n := by
      have hexp3 : (((3 * n : ℕ) : ℝ) / Real.exp 1) ^ (3 * n) =
          (27 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (3 * n) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, pow_mul]
        norm_num
      have hexp2 : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
          (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, pow_mul]
        norm_num
      have hexp_add : ((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) =
          ((n : ℝ) / Real.exp 1) ^ (3 * n) := by
        rw [← pow_add, show n + 2 * n = 3 * n by omega]
      have hne : ((n : ℝ) / Real.exp 1) ^ (3 * n) ≠ 0 := by positivity
      have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [hexp3, hexp2]
      calc (27 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (3 * n) /
            (((n : ℝ) / Real.exp 1) ^ n * ((4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n)))
          = (27 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (3 * n) /
            ((4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n))) := by
              ring
        _ = (27 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (3 * n) /
            ((4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (3 * n)) := by rw [hexp_add]
        _ = (27 : ℝ) ^ n / (4 : ℝ) ^ n := by field_simp
        _ = (27 / 4 : ℝ) ^ n := by rw [div_pow]
    have hsqrt : Real.sqrt (2 * ((3 * n : ℕ) : ℝ)) /
        (Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ))) =
        Real.sqrt (3 / 4) / Real.sqrt n := by
      have ha : 2 * ((3 * n : ℕ) : ℝ) = 6 * (n : ℝ) := by push_cast; ring
      have hb : 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [ha, hb, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (3 / 4) = Real.sqrt 3 / Real.sqrt 4 by rw [Real.sqrt_div (by norm_num)],
        show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hs4 : Real.sqrt 4 ≠ 0 := by positivity
      have hsn : Real.sqrt n ≠ 0 := by positivity
      field_simp
    have hfac_ne : ∀ m : ℕ, ((m ! : ℕ) : ℝ) ≠ 0 := fun m ↦ by
      exact_mod_cast Nat.factorial_ne_zero m
    have hd_ratio : d₃ / (d₁ * d₂) = (Real.sqrt (3 / 4) / Real.sqrt n) * (27 / 4 : ℝ) ^ n := by
      dsimp only [d₁, d₂, d₃]
      rw [← hsqrt, ← hpow]
      ring
    calc ((3 * n)! : ℝ) / ((n ! : ℝ) * ((2 * n)! : ℝ))
        = (((3 * n)! : ℝ) / d₃ / (((n ! : ℝ) / d₁) * (((2 * n)! : ℝ) / d₂))) *
          (d₃ / (d₁ * d₂)) := by field_simp [hfac_ne]
      _ = (((3 * n)! : ℝ) / d₃ / (((n ! : ℝ) / d₁) * (((2 * n)! : ℝ) / d₂))) *
          (Real.sqrt (3 / 4) / Real.sqrt n) * (27 / 4 : ℝ) ^ n := by rw [hd_ratio]; ring
  rw [hchoose_rel, hstirl]
  have hs34_ne : Real.sqrt (3 / 4) ≠ 0 := by positivity
  have hs43_ne : Real.sqrt (4 / 3) ≠ 0 := by positivity
  have hsn_ne : Real.sqrt n ≠ 0 := by positivity
  have hpow_ne : (27 / 4 : ℝ) ^ n ≠ 0 := by positivity
  have hst1 : Stirling.stirlingSeq n ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (Stirling.stirlingSeq'_pos m).ne'
  have hst2 : Stirling.stirlingSeq (2 * n) ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
    rw [hm]; exact (Stirling.stirlingSeq'_pos m).ne'
  have hst3 : Stirling.stirlingSeq (3 * n) ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * n ≠ 0)
    rw [hm]; exact (Stirling.stirlingSeq'_pos m).ne'
  have hsq : Real.sqrt (3 / 4) * Real.sqrt (4 / 3) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  field_simp
  nlinarith [hsq]

/-- Exact Stirling limit for the normalizing binomial coefficient `choose(3n - 3, n - 2)`:
`(1/9) * (27/4)^n / (choose(3n - 3, n - 2) * √n) → √(3π)` as `n → ∞`. -/
theorem tendsto_pow_div_choose_sqrt :
    Tendsto
      (fun n : ℕ ↦ (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n /
        ((Nat.choose (3 * n - 3) (n - 2) : ℝ) * Real.sqrt n))
      atTop (𝓝 (Real.sqrt (3 * Real.pi))) := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (tendsto_id.const_mul_atTop' two_pos)
  have hst3 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (3 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 3))
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hst_rat : Tendsto
      (fun n : ℕ ↦ Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * n) /
        Stirling.stirlingSeq (3 * n))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
    have h : Tendsto
        (fun n : ℕ ↦ Stirling.stirlingSeq n * Stirling.stirlingSeq (2 * n) /
          Stirling.stirlingSeq (3 * n))
        atTop (𝓝 (Real.sqrt Real.pi * Real.sqrt Real.pi / Real.sqrt Real.pi)) :=
      (hst.mul hst2).div hst3 hpi_ne
    simpa only [mul_div_cancel_right₀ _ hpi_ne] using h
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpoly : Tendsto
      (fun n : ℕ ↦ ((3 * (n : ℝ) - 1) * (3 * (n : ℝ) - 2)) / (6 * (n : ℝ) * ((n : ℝ) - 1)))
      atTop (𝓝 (3 / 2 : ℝ)) := by
    have hnum1 : Tendsto (fun n : ℕ ↦ (3 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.sub hinv
    have hnum2 : Tendsto (fun n : ℕ ↦ (3 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hnum : Tendsto (fun n : ℕ ↦ (3 - (n : ℝ)⁻¹) * (3 - 2 * (n : ℝ)⁻¹)) atTop (𝓝 9) := by
      simpa [show (3 : ℝ) * 3 = 9 by norm_num] using hnum1.mul hnum2
    have hden1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hden : Tendsto (fun n : ℕ ↦ 6 * (1 - (n : ℝ)⁻¹)) atTop (𝓝 6) := by
      simpa using tendsto_const_nhds.mul hden1
    have hrat : Tendsto
        (fun n : ℕ ↦ ((3 - (n : ℝ)⁻¹) * (3 - 2 * (n : ℝ)⁻¹)) / (6 * (1 - (n : ℝ)⁻¹)))
        atTop (𝓝 (3 / 2 : ℝ)) := by
      have h : Tendsto
          (fun n : ℕ ↦ ((3 - (n : ℝ)⁻¹) * (3 - 2 * (n : ℝ)⁻¹)) / (6 * (1 - (n : ℝ)⁻¹)))
          atTop (𝓝 ((9 : ℝ) / 6)) := hnum.div hden (by norm_num : (6 : ℝ) ≠ 0)
      simpa only [show (9 : ℝ) / 6 = 3 / 2 by norm_num] using h
    refine hrat.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hlim : Real.sqrt Real.pi * Real.sqrt (4 / 3) * (3 / 2 : ℝ) = Real.sqrt (3 * Real.pi) := by
    have h1 : Real.sqrt (4 / 3) * (3 / 2 : ℝ) = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [mul_assoc, h1, ← Real.sqrt_mul Real.pi_pos.le, mul_comm]
  have hprod := (hst_rat.mul (tendsto_const_nhds (x := Real.sqrt (4 / 3)))).mul hpoly
  rw [hlim] at hprod
  exact hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ (stirling_choose_3n_identity hn).symm⟩)

/-- Effective global Stirling lower bound on `choose(3n - 3, n - 2)`:
there exists `C > 0` such that for all `n ≥ 2`,
`(1/9) * (27/4)^n / choose(3n - 3, n - 2) ≤ C * √n`. -/
theorem exists_const_mul_sqrt_ge_pow_div_choose :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n / (Nat.choose (3 * n - 3) (n - 2) : ℝ) ≤
        C * Real.sqrt n := by
  have hlim := tendsto_pow_div_choose_sqrt
  have hlt : Real.sqrt (3 * Real.pi) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_four]
  have hev : ∀ᶠ n in atTop,
      (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n /
        ((Nat.choose (3 * n - 3) (n - 2) : ℝ) * Real.sqrt n) ≤ 4 :=
    hlim.eventually (Iic_mem_nhds hlt)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let f : ℕ → ℝ := fun n ↦ (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n /
    ((Nat.choose (3 * n - 3) (n - 2) : ℝ) * Real.sqrt n)
  let C : ℝ := max 4 (Finset.sup' (Finset.range (max N 2)) ⟨0, Finset.mem_range.mpr (by omega)⟩ f)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hf_le : f n ≤ C := by
    by_cases h : N ≤ n
    · exact (hN n h).trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range (max N 2) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' f hmem).trans (le_max_right _ _)
  have hdiv : (1 / 9 : ℝ) * (27 / 4 : ℝ) ^ n / (Nat.choose (3 * n - 3) (n - 2) : ℝ) =
      f n * Real.sqrt n := by
    dsimp only [f]
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hsqrt_pos.ne']
  rw [hdiv]
  exact mul_le_mul_of_nonneg_right hf_le hsqrt_pos.le

/-! ### 4. Geometric-Series Identities and Tails -/

/-- Exact partial sum identity:
`∑_{i=0}^{k-1} (i + 1) / 3^i = 9 / 4 - (6k + 9) / (4 * 3^k)`. -/
theorem sum_mul_inv_three_pow (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i =
      9 / 4 - (6 * (k : ℝ) + 9) / (4 * (3 : ℝ) ^ k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    have h3 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    ring

/-- Upper bound on the partial sum used in Lemma 4:
`∑_{i=0}^{k-1} (i + 1) / 3^i ≤ 9 / 4 - (k + 1) / 3^k`. -/
theorem sum_mul_inv_three_pow_le (k : ℕ) :
    ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ i ≤
      9 / 4 - ((k : ℝ) + 1) / (3 : ℝ) ^ k := by
  rw [sum_mul_inv_three_pow]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hle : ((k : ℝ) + 1) / (3 : ℝ) ^ k ≤ (6 * (k : ℝ) + 9) / (4 * (3 : ℝ) ^ k) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  linarith

/-- Exact tail sum used in Lemma 3:
`∑_{j=0}^∞ (4 / 3) * (k + 1 + j) / 3^{k + 1 + j} = (2k + 3) / 3^{k + 1}`. -/
theorem hasSum_mul_inv_three_pow_tail (k : ℕ) :
    HasSum (fun j : ℕ ↦ (4 / 3 : ℝ) * ((k + 1 + j : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1 + j))
      ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by positivity)]
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (4 / 3 : ℝ) * ((k + 1 + j : ℕ) : ℝ) / (3 : ℝ) ^ (k + 1 + j) =
        (2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1) -
          (2 * ((k + N : ℕ) : ℝ) + 3) / (3 : ℝ) ^ (k + 1 + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hexp : k + 1 + (N + 1) = (k + 1 + N) + 1 := by omega
      rw [hexp, pow_succ]
      push_cast
      have h3 : (3 : ℝ) ^ (k + 1 + N) ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hpart]
  have htail : Tendsto
      (fun N : ℕ ↦ (2 * ((k + N : ℕ) : ℝ) + 3) / (3 : ℝ) ^ (k + 1 + N))
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun N : ℕ ↦ (1 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlin0 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 / 3 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)
    have hrew : ∀ N : ℕ, (2 * ((k + N : ℕ) : ℝ) + 3) / (3 : ℝ) ^ (k + 1 + N) =
        ((2 * (k : ℝ) + 3) / (3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ N +
          (2 / (3 : ℝ) ^ (k + 1)) * ((N : ℝ) * (1 / 3 : ℝ) ^ N) := by
      intro N
      rw [pow_add, one_div_pow]
      push_cast
      have h3k : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have h3N : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [hrew]
    simpa using (tendsto_const_nhds.mul hpow0).add (tendsto_const_nhds.mul hlin0)
  simpa using tendsto_const_nhds.sub htail

/-- Geometric derivative sum: `∑_{r=0}^∞ (r + 1) / 3^r = 9 / 4`. -/
theorem hasSum_succ_div_three_pow :
    HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) / (3 : ℝ) ^ r) (9 / 4) := by
  have h := (hasSum_mul_inv_three_pow_tail 0).mul_left (9 / 4 : ℝ)
  convert h using 1
  · ext r
    rw [zero_add, add_comm 1 r, pow_succ]
    have h3 : (3 : ℝ) ^ r ≠ 0 := by positivity
    field_simp
    ring
  · norm_num

/-- Second-moment geometric sum: `∑_{r=0}^∞ r * (r + 1) / 3^r = 9 / 4`. -/
theorem hasSum_mul_succ_div_three_pow :
    HasSum (fun r : ℕ ↦ (r : ℝ) * ((r + 1 : ℕ) : ℝ) / (3 : ℝ) ^ r) (9 / 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun r ↦ by positivity)]
  have hpart : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, (r : ℝ) * ((r + 1 : ℕ) : ℝ) / (3 : ℝ) ^ r =
        9 / 4 - (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) * 3 / (4 * (3 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hpart]
  have h0 : Tendsto (fun N : ℕ ↦ (1 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 / 3 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (1 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hrew : ∀ N : ℕ, (2 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 3) * 3 / (4 * (3 : ℝ) ^ N) =
      (3 / 2 : ℝ) * ((N : ℝ) ^ 2 * (1 / 3 : ℝ) ^ N) +
        (3 : ℝ) * ((N : ℝ) * (1 / 3 : ℝ) ^ N) +
        (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ N := by
    intro N
    rw [one_div_pow]
    have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hrew]
  have htail : Tendsto
      (fun N : ℕ ↦ (3 / 2 : ℝ) * ((N : ℝ) ^ 2 * (1 / 3 : ℝ) ^ N) +
        (3 : ℝ) * ((N : ℝ) * (1 / 3 : ℝ) ^ N) + (9 / 4 : ℝ) * (1 / 3 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul h2).add (tendsto_const_nhds.mul h1)).add
      (tendsto_const_nhds.mul h0)
  simpa using tendsto_const_nhds.sub htail

/-- Shifted geometric derivative sum: `∑_{r=0}^∞ (r + 1) / 3^{r + 1} = 3 / 4`. -/
theorem hasSum_succ_div_three_pow_succ :
    HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) / (3 : ℝ) ^ (r + 1)) (3 / 4) := by
  have h := hasSum_succ_div_three_pow.div_const (3 : ℝ)
  convert h using 1
  · ext r; rw [pow_succ, div_div]
  · norm_num

/-- Shifted second-moment geometric sum: `∑_{r=0}^∞ (r + 1) * (r + 2) / 3^{r + 1} = 9 / 4`. -/
theorem hasSum_succ_mul_add_two_div_three_pow_succ :
    HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / (3 : ℝ) ^ (r + 1)) (9 / 4) := by
  have h := (hasSum_mul_succ_div_three_pow.add
    (hasSum_succ_div_three_pow.mul_left 2)).div_const (3 : ℝ)
  have hsum : ((9 / 4 : ℝ) + 2 * (9 / 4)) / 3 = 9 / 4 := by norm_num
  rw [hsum] at h
  refine h.congr_fun fun r ↦ ?_
  rw [pow_succ]
  push_cast
  have h3 : (3 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

end Papers.arxiv_1401_2521

end
