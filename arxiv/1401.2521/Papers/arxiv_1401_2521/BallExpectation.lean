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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1401_2521.Asymptotics
public import Papers.arxiv_1401_2521.Defs
public import Papers.arxiv_1401_2521.ForestDefs
public import Papers.arxiv_1401_2521.LimitBallProb
public import Papers.arxiv_1401_2521.BallCounting

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_1401_2521.ForestProb
import Papers.arxiv_1401_2521.MaxDegree

/-!
# Cutoff Ball-Counting Expectation Convergence (Eq. 32)

Formalizes the binomial-ratio geometric domination bound, dominated-convergence limit with degree
cutoff `B(n) = ⌊3 * log_3 n⌋₊`, constant-cutoff finite-sum convergence, and expected local
ball-probability convergence (`\label{negdens}`, Eq. (32)) from Section 5 of Attila Deák, *Limits
of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».forestBinomFactor_tree_div_le`
- `Papers.«arxiv-1401.2521».tendsto_sum_forestCount_div_n_of_cutoff`
- `Papers.«arxiv-1401.2521».tendsto_sum_forestCount_div_n`
- `Papers.«arxiv-1401.2521».exists_fin_tree_of_isFiniteRootedTree`
- `Papers.«arxiv-1401.2521».tendsto_sum_forestCount_div_n_const`
- `Papers.«arxiv-1401.2521».tendsto_integral_ballProb_empiricalRootMeasure`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.2521v1`, Section 5):
- Eq. (32) (`\label{negdens}`, lines 763–775): `forestBinomFactor_tree_div_le`,
  `tendsto_sum_forestCount_div_n`, `tendsto_integral_ballProb_empiricalRootMeasure`.
-/

public section
noncomputable section

open scoped BigOperators Nat Topology
open Filter MeasureTheory SimpleGraph

namespace Papers.arxiv_1401_2521

section ExpectationLimit

private lemma factorial_div_factorial_eq_prod {M k : ℕ} (hk : k ≤ M) :
    ((M ! : ℝ) / ((M - k)! : ℝ)) = ∏ j ∈ Finset.range k, ((M - j : ℕ) : ℝ) := by
  induction k with
  | zero => simp [Nat.factorial_ne_zero]
  | succ k ih =>
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    have hfac : (M - k)! = (M - k) * (M - (k + 1))! := by
      have hsub : M - k = (M - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    rw [Finset.prod_range_succ, ← ih hk']
    have hne0 : ((M - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - k ≠ 0)
    have hne2 : (((M - (k + 1))! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hfacR : ((M - k)! : ℝ) = ((M - k : ℕ) : ℝ) * ((M - (k + 1))! : ℝ) := by exact_mod_cast hfac
    rw [hfacR]; field_simp

private lemma choose_cast_eq_factorial_div {a b : ℕ} (h : b ≤ a) :
    (Nat.choose a b : ℝ) = (a ! : ℝ) / ((b ! : ℝ) * ((a - b)! : ℝ)) := by
  have hmul : (Nat.choose a b : ℝ) * ((b ! : ℝ) * ((a - b)! : ℝ)) = (a ! : ℝ) := by
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial h :
      a.choose b * (b ! * (a - b)!) = a !)
  exact eq_div_of_mul_eq (by positivity) hmul

private lemma descFactorial_mul_forestBinomFactor_div {n k R : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Nat.descFactorial n k : ℝ) * forestBinomFactor n k 1 R / (n : ℝ) =
      ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) *
        ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hfn : (n ! : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
    have hnat : n ! = n * (n - 1) * (n - 2)! := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
      conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
      ring
    have hcast : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2)! : ℝ) := by exact_mod_cast hnat
    rw [hcast, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hfnk : ((n - k)! : ℝ) = ((n : ℝ) - (k : ℝ)) * ((n - k - 1)! : ℝ) := by
    have hnat : (n - k)! = (n - k) * (n - k - 1)! := by
      have h1 : n - k = (n - k - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    have hcast : ((n - k)! : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1)! : ℝ) := by exact_mod_cast hnat
    rw [hcast, Nat.cast_sub (by omega : k ≤ n)]
  have hsub1 : n + 1 - k - 2 = n - k - 1 := by omega
  have hsub2 : 3 * n + 2 * 1 - R - 3 * k - 3 = 3 * n - R - 3 * k - 1 := by omega
  have hsub3 : n + 2 * 1 - R - k - 2 = n - R - k := by omega
  rw [forestBinomFactor_def, hsub1, hsub2, hsub3]
  have hdesc_eq : (Nat.descFactorial n k : ℝ) / (n : ℝ) =
      ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) * (((n - 2)! : ℝ) / ((n - k - 1)! : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hf2_ne : ((n - 2)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hfk_ne : ((n - k - 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hval : (Nat.descFactorial n k : ℝ) =
        ((n : ℝ) * ((n : ℝ) - 1) * ((n - 2)! : ℝ)) /
          (((n : ℝ) - (k : ℝ)) * ((n - k - 1)! : ℝ)) := by
      have h1 : ((n : ℝ) - (k : ℝ)) * ((n - k - 1)! : ℝ) * (Nat.descFactorial n k : ℝ) =
          (n : ℝ) * ((n : ℝ) - 1) * ((n - 2)! : ℝ) := by
        calc ((n : ℝ) - (k : ℝ)) * ((n - k - 1)! : ℝ) * (Nat.descFactorial n k : ℝ)
            = ((n - k)! : ℝ) * (Nat.descFactorial n k : ℝ) := by rw [← hfnk]
          _ = (n ! : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial (by omega : k ≤ n)
          _ = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2)! : ℝ) := hfn
      exact eq_div_of_mul_eq (mul_ne_zero hnk_ne hfk_ne) (by linarith [h1])
    rw [hval]; field_simp
  have hf2_ne : ((n - 2)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfk_ne : ((n - k - 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  calc (Nat.descFactorial n k : ℝ) *
        (((n - k - 1)! : ℝ) / ((n - 2)! : ℝ) *
          ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
            (Nat.choose (3 * n - 3) (n - 2) : ℝ))) / (n : ℝ)
      = ((Nat.descFactorial n k : ℝ) / (n : ℝ)) * (((n - k - 1)! : ℝ) / ((n - 2)! : ℝ)) *
          ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
            (Nat.choose (3 * n - 3) (n - 2) : ℝ)) := by ring
    _ = ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) *
          ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
            (Nat.choose (3 * n - 3) (n - 2) : ℝ)) := by
        rw [hdesc_eq]; field_simp

/-- Uniform-in-`R` geometric domination bound for the tree binomial ratio:
for `1 ≤ k`, `1 ≤ R`, `2 * k ≤ n`, and `R + 3 * k ≤ n`,
`((n - 1) / (n - k)) * choose(3n - R - 3k - 1, n - R - k) / choose(3n - 3, n - 2) ≤ 4 * (1/2)^R`.
-/
theorem forestBinomFactor_tree_div_le {n k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) (h2k : 2 * k ≤ n)
    (hR3k : R + 3 * k ≤ n) :
    ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) *
        ((Nat.choose (3 * n - R - 3 * k - 1) (n - R - k) : ℝ) /
          (Nat.choose (3 * n - 3) (n - 2) : ℝ)) ≤
      4 * (1 / 2 : ℝ) ^ R := by
  have hn4 : 4 ≤ n := by omega
  have hle1 : n - 2 ≤ 3 * n - 3 := by omega
  have hle2 : n - R - k ≤ 3 * n - R - 3 * k - 1 := by omega
  have hsub1 : 3 * n - 3 - (n - 2) = 2 * n - 1 := by omega
  have hsub2 : 3 * n - R - 3 * k - 1 - (n - R - k) = (2 * n - 1) - 2 * k := by omega
  have ha_eq : 3 * n - R - 3 * k - 1 = (3 * n - 3) - (R + 3 * k - 2) := by omega
  have hb_eq : n - R - k = (n - 2) - (R + k - 2) := by omega
  rw [choose_cast_eq_factorial_div hle2, choose_cast_eq_factorial_div hle1, hsub1, hsub2, ha_eq,
    hb_eq]
  have hf1 := factorial_div_factorial_eq_prod (M := n - 2) (k := R + k - 2) (by omega)
  have hf2 := factorial_div_factorial_eq_prod (M := 2 * n - 1) (k := 2 * k) (by omega)
  have hf3 := factorial_div_factorial_eq_prod (M := 3 * n - 3) (k := R + 3 * k - 2) (by omega)
  have hfac_ne : ∀ m : ℕ, ((m ! : ℕ) : ℝ) ≠ 0 := fun m ↦ by exact_mod_cast Nat.factorial_ne_zero m
  have hratio :
      (((3 * n - 3 - (R + 3 * k - 2))! : ℝ) /
          (((n - 2 - (R + k - 2))! : ℝ) * ((2 * n - 1 - 2 * k)! : ℝ))) /
        (((3 * n - 3)! : ℝ) / (((n - 2)! : ℝ) * ((2 * n - 1)! : ℝ))) =
      ((∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - j : ℕ) : ℝ)) *
        (∏ j ∈ Finset.range (R + k - 2), ((n - 2 - j : ℕ) : ℝ))) /
        (∏ j ∈ Finset.range (R + 3 * k - 2), ((3 * n - 3 - j : ℕ) : ℝ)) := by
    rw [← hf1, ← hf2, ← hf3]; field_simp [hfac_ne]
  have hden_split :
      ∏ j ∈ Finset.range (R + 3 * k - 2), ((3 * n - 3 - j : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (2 * k), ((3 * n - 3 - j : ℕ) : ℝ)) *
          (∏ j ∈ Finset.range (R + k - 2), ((3 * n - 2 * k - 3 - j : ℕ) : ℝ)) := by
    rw [show R + 3 * k - 2 = 2 * k + (R + k - 2) by omega, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; omega
  rw [hratio, hden_split, ← div_mul_div_comm]
  have hp1_le :
      (∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range (2 * k), ((3 * n - 3 - j : ℕ) : ℝ)) ≤ 1 := by
    rw [← Finset.prod_div_distrib]
    calc ∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - j : ℕ) : ℝ) / ((3 * n - 3 - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range (2 * k), (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
          have hj' := Finset.mem_range.mp hj
          have hden : (0 : ℝ) < ((3 * n - 3 - j : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < 3 * n - 3 - j)
          rw [div_le_one hden]; exact_mod_cast (by omega : 2 * n - 1 - j ≤ 3 * n - 3 - j)
      _ = 1 := by simp
  have hp2_le :
      (∏ j ∈ Finset.range (R + k - 2), ((n - 2 - j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range (R + k - 2), ((3 * n - 2 * k - 3 - j : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (R + k - 2) := by
    rw [← Finset.prod_div_distrib]
    calc ∏ j ∈ Finset.range (R + k - 2), ((n - 2 - j : ℕ) : ℝ) /
            ((3 * n - 2 * k - 3 - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range (R + k - 2), (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
          have hj' := Finset.mem_range.mp hj
          have hden : (0 : ℝ) < ((3 * n - 2 * k - 3 - j : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < 3 * n - 2 * k - 3 - j)
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (by omega : (n - 2 - j) * 2 ≤ 1 * (3 * n - 2 * k - 3 - j))
      _ = (1 / 2 : ℝ) ^ (R + k - 2) := by rw [Finset.prod_const, Finset.card_range]
  have hpow_le : (1 / 2 : ℝ) ^ (R + k - 2) ≤ (1 / 2 : ℝ) ^ (R - 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : R - 1 ≤ R + k - 2)
  have hpref_le : ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) ≤ 2 := by
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2kR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hp1_nonneg :
      0 ≤ (∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range (2 * k), ((3 * n - 3 - j : ℕ) : ℝ)) := by positivity
  have hp2_nonneg :
      0 ≤ (∏ j ∈ Finset.range (R + k - 2), ((n - 2 - j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range (R + k - 2), ((3 * n - 2 * k - 3 - j : ℕ) : ℝ)) := by positivity
  have hQ_le :
      ((∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range (2 * k), ((3 * n - 3 - j : ℕ) : ℝ))) *
        ((∏ j ∈ Finset.range (R + k - 2), ((n - 2 - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range (R + k - 2), ((3 * n - 2 * k - 3 - j : ℕ) : ℝ))) ≤
        (1 / 2 : ℝ) ^ (R - 1) := by
    calc _ ≤ 1 * (1 / 2 : ℝ) ^ (R + k - 2) :=
          mul_le_mul hp1_le hp2_le hp2_nonneg zero_le_one
      _ = (1 / 2 : ℝ) ^ (R + k - 2) := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ (R - 1) := hpow_le
  have hpow_eq : 2 * (1 / 2 : ℝ) ^ (R - 1) = 4 * (1 / 2 : ℝ) ^ R := by
    conv_rhs => rw [show R = (R - 1) + 1 by omega, pow_succ]
    ring
  calc ((n : ℝ) - 1) / ((n : ℝ) - (k : ℝ)) * _
      ≤ 2 * (1 / 2 : ℝ) ^ (R - 1) :=
        mul_le_mul hpref_le hQ_le (mul_nonneg hp1_nonneg hp2_nonneg) (by norm_num)
    _ = 4 * (1 / 2 : ℝ) ^ R := hpow_eq

private lemma prod_one_add_ge_one {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    1 ≤ ∏ u ∈ s, ((c u : ℝ) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ (c a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (c a)]
    nlinarith

private lemma sum_le_prod_add_one {ι : Type*} [Fintype ι] (c : ι → ℕ) :
    ∑ u : ι, (c u : ℝ) ≤ ∏ u : ι, ((c u : ℝ) + 1) := by
  classical
  have hgen : ∀ s : Finset ι, ∑ u ∈ s, (c u : ℝ) ≤ ∏ u ∈ s, ((c u : ℝ) + 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hp1 : 1 ≤ ∏ u ∈ s, ((c u : ℝ) + 1) := prod_one_add_ge_one s c
      nlinarith [Nat.cast_nonneg (α := ℝ) (c a)]
  exact hgen Finset.univ

private lemma summable_sq_add_one_div_two_pow :
    Summable fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ r := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 := (hasSum_geometric_of_norm_lt_one hnorm).summable
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun r ↦ ?_
  push_cast; rw [one_div, inv_pow, div_eq_mul_inv]; ring

private def finSuccEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
  ⟨fun p i ↦ Fin.cases p.1 p.2 i, fun c ↦ (c 0, fun j ↦ c j.succ), fun ⟨_, _⟩ ↦ rfl,
   fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩

private lemma summable_prod_sq_div_two_pow_fin (m : ℕ) :
    Summable fun c : Fin m → ℕ ↦ ∏ i : Fin m, ((c i + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ c i := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    rw [← (finSuccEquiv m).summable_iff]
    have hmul := summable_sq_add_one_div_two_pow.mul_of_nonneg ih
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hmul.congr fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]; rfl

private lemma summable_prod_sq_div_two_pow {ι : Type*} [Fintype ι] :
    Summable fun c : ι → ℕ ↦ ∏ u : ι, ((c u + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ c u := by
  let e := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  rw [← eqv.summable_iff]
  refine (summable_prod_sq_div_two_pow_fin (Fintype.card ι)).congr fun c ↦ ?_
  dsimp only [Function.comp_def]
  exact (Fintype.prod_equiv e (fun u ↦ ((eqv c u + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ eqv c u)
    (fun i ↦ ((c i + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ c i) fun u ↦ by simp [eqv]).symm

private lemma hasSum_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    HasSum (fun p : α × β ↦ f p.1 * g p.2) (a * b) := by
  have hsum := hf.summable.mul_of_nonneg hg.summable hf0 hg0
  have htsum := hf.summable.tsum_mul_tsum hg.summable hsum
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  exact htsum ▸ hsum.hasSum

private lemma hasSum_prod_three_pow_fin (m : ℕ) :
    HasSum (fun c : Fin m → ℕ ↦ ∏ i : Fin m, (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i))
      ((9 / 4 : ℝ) ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [← (finSuccEquiv m).hasSum_iff, pow_succ']
    refine (hasSum_mul_nonneg hasSum_succ_div_three_pow ih
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]; rfl

private lemma hasSum_sum_mul_prod_three_pow_fin (m : ℕ) :
    HasSum (fun c : Fin m → ℕ ↦ (∑ i : Fin m, (c i : ℝ)) *
        ∏ i : Fin m, (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i))
      ((m : ℝ) * (9 / 4 : ℝ) ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [← (finSuccEquiv m).hasSum_iff]
    have h1 := hasSum_mul_nonneg hasSum_mul_succ_div_three_pow (hasSum_prod_three_pow_fin m)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have h2 := hasSum_mul_nonneg hasSum_succ_div_three_pow ih
      (fun _ ↦ by positivity) fun _ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have htarget :
        HasSum ((fun c : Fin (m + 1) → ℕ ↦ (∑ i : Fin (m + 1), (c i : ℝ)) *
            ∏ i : Fin (m + 1), (((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i)) ∘ finSuccEquiv m)
          (9 / 4 * (9 / 4) ^ m + 9 / 4 * (↑m * (9 / 4) ^ m)) := by
      refine (h1.add h2).congr_fun fun p ↦ ?_
      dsimp only [Function.comp_def]
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]; ring
    convert htarget using 1; push_cast; rw [pow_succ']; ring

private lemma hasSum_sum_mul_prod_three_pow {ι : Type*} [Fintype ι] :
    HasSum (fun c : ι → ℕ ↦ (∑ u : ι, (c u : ℝ)) *
        ∏ u : ι, (((c u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c u))
      ((Fintype.card ι : ℝ) * (9 / 4 : ℝ) ^ Fintype.card ι) := by
  let e := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  rw [← eqv.hasSum_iff]
  refine (hasSum_sum_mul_prod_three_pow_fin (Fintype.card ι)).congr_fun fun c ↦ ?_
  dsimp only [Function.comp_def]; congr 1
  · exact Fintype.sum_equiv e (fun u ↦ (eqv c u : ℝ)) (fun i ↦ (c i : ℝ))
      fun u ↦ by simp [eqv]
  · exact Fintype.prod_equiv e (fun u ↦ ((eqv c u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ eqv c u)
      (fun i ↦ ((c i + 1 : ℕ) : ℝ) / (3 : ℝ) ^ c i) fun u ↦ by simp [eqv]

private lemma sum_card_depthLayer_range {k : ℕ} (G₀ : SimpleGraph (Fin k)) (x₀ : Fin k) (l : ℕ)
    (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) :
    (∑ j ∈ Finset.range l, (depthLayer G₀ x₀ j).card) + (depthLayer G₀ x₀ l).card = k := by
  classical
  have hpart : (Finset.univ : Finset (Fin k)) =
      (Finset.range (l + 1)).biUnion (depthLayer G₀ x₀) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, mem_depthLayer_iff,
      true_iff]
    exact ⟨G₀.dist x₀ v, Nat.lt_succ_of_le (hdepth v), rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (l + 1) : Set ℕ) (depthLayer G₀ x₀) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj; rw [mem_depthLayer_iff] at hvi hvj; exact hij (hvi.symm.trans hvj)
  have hk : ∑ j ∈ Finset.range (l + 1), (depthLayer G₀ x₀ j).card = k := by
    calc ∑ j ∈ Finset.range (l + 1), (depthLayer G₀ x₀ j).card
        = ((Finset.range (l + 1)).biUnion (depthLayer G₀ x₀)).card :=
            (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin k)).card := by rw [← hpart]
      _ = k := Fintype.card_fin k
  have hk_succ := Finset.sum_range_succ (fun j ↦ (depthLayer G₀ x₀ j).card) l
  linarith

private lemma tendsto_term_forestCount_div_n {k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (rL : depthLayer G₀ x₀ l → ℕ) :
    let L₀ := depthLayer G₀ x₀ l
    let A : ℝ := Nat.card (PointedIso G₀ x₀ G₀ x₀)
    let F_lt := @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l) (Classical.decPred _) Finset.univ
    let K_lt : ℝ := ∏ v ∈ F_lt, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)
    Tendsto
      (fun n : ℕ ↦
        (1 / A) * (∫ T : LabeledTree (n + 2), forestCount G₀ (leafRemExt G₀ x₀ l rL) T
          ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ))
      atTop
      (𝓝 ((1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
        ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u)))) := by
  classical
  intro L₀ A F_lt K_lt
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨x₀⟩ |>.trans_eq (Fintype.card_fin k)
  let R : ℕ := ∑ u : L₀, rL u
  have hR_eq : ∑ i : Fin k, leafRemExt G₀ x₀ l rL i = R := sum_leafRemExt G₀ x₀ l rL
  by_cases hR0 : R = 0
  · have hf0 : ∀ᶠ n : ℕ in atTop,
        (1 / A) * (∫ T : LabeledTree (n + 2), forestCount G₀ (leafRemExt G₀ x₀ l rL) T
          ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ) = 0 := by
      filter_upwards [eventually_ge_atTop k] with n hnk
      have hfc0 : forestConst G₀ (leafRemExt G₀ x₀ l rL) = 0 := by
        rw [forestConst_leafRemExt hG₀ x₀ hl hdepth rL, show ∑ u : L₀, rL u = R from rfl, hR0]
        simp
      rw [integral_forestCount_tree (by omega) (by omega : k < n + 2) G₀ hG₀ _
        (by rw [hR_eq, hR0]; omega), hfc0]
      simp
    have hg0 : (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
        ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u)) = 0 := by
      have hsum0 : ∑ u : L₀, (rL u : ℝ) = 0 := by exact_mod_cast hR0
      rw [hsum0, zero_mul, mul_zero]
    rw [hg0]
    exact tendsto_const_nhds.congr' (hf0.mono fun _ h ↦ h.symm)
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hApos : 0 < A := Nat.cast_pos.mpr (card_pointedIso_pos G₀ x₀)
    have hlim_ratio : Tendsto (fun n : ℕ ↦
        ((n + 2 : ℝ) - 1) / ((n + 2 : ℝ) - (k : ℝ)) *
          ((Nat.choose (3 * (n + 2) - R - 3 * k - 1) ((n + 2) - R - k) : ℝ) /
            (Nat.choose (3 * (n + 2) - 3) n : ℝ)))
        atTop (𝓝 (9 * (4 / 27 : ℝ) ^ k / (3 : ℝ) ^ R)) := by
      have h := (forestBinomFactor_tendsto_tree hk1 hR1).comp (tendsto_add_atTop_nat 2)
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.add_sub_cancel]; push_cast; rfl
    have hconst_eq :
        (1 / A) * (9 * (4 / 27 : ℝ) ^ k / (3 : ℝ) ^ R) *
            (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) =
          (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
            ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u)) := by
      rw [forestConst_leafRemExt hG₀ x₀ hl hdepth rL]
      have hpow3 : (3 : ℝ) ^ R = ∏ u : L₀, (3 : ℝ) ^ rL u := by
        change (3 : ℝ) ^ (∑ u : L₀, rL u) = _
        rw [← Finset.prod_pow_eq_pow_sum Finset.univ rL (3 : ℝ)]
      have hprod_div :
          (∏ u : L₀, ((rL u : ℝ) + 1)) / ∏ u : L₀, (3 : ℝ) ^ rL u =
            ∏ u : L₀, ((rL u : ℝ) + 1) / (3 : ℝ) ^ rL u :=
        (Finset.prod_div_distrib _ _).symm
      have h3ne : (∏ u : L₀, (3 : ℝ) ^ rL u) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
      have hK_eq : (∏ v ∈ @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l)
          (Classical.decPred _) Finset.univ, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)) =
          K_lt := rfl
      push_cast
      rw [hK_eq, hpow3]
      calc (1 / A) * (9 * (4 / 27 : ℝ) ^ k / ∏ u : L₀, (3 : ℝ) ^ rL u) *
            ((∑ u : L₀, (rL u : ℝ)) * (∏ u : L₀, ((rL u : ℝ) + 1)) * K_lt)
          = (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
              ((∑ u : L₀, (rL u : ℝ)) *
                ((∏ u : L₀, ((rL u : ℝ) + 1)) / ∏ u : L₀, (3 : ℝ) ^ rL u)) := by
              field_simp
        _ = (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
              ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, ((rL u : ℝ) + 1) / (3 : ℝ) ^ rL u) := by
              rw [hprod_div]
    have hf_eq : ∀ᶠ n : ℕ in atTop,
        (1 / A) * (∫ T : LabeledTree (n + 2), forestCount G₀ (leafRemExt G₀ x₀ l rL) T
          ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ) =
          (1 / A) *
            (((n + 2 : ℝ) - 1) / ((n + 2 : ℝ) - (k : ℝ)) *
              ((Nat.choose (3 * (n + 2) - R - 3 * k - 1) ((n + 2) - R - k) : ℝ) /
                (Nat.choose (3 * (n + 2) - 3) n : ℝ))) *
            (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) := by
      filter_upwards [eventually_ge_atTop (R + k + 1)] with n hnR
      rw [integral_forestCount_tree (by omega) (by omega : k < n + 2) G₀ hG₀ _
        (by rw [hR_eq]; omega), hR_eq]
      have hdiv := descFactorial_mul_forestBinomFactor_div (n := n + 2) (k := k) (R := R)
        hk1 (by omega)
      rw [show n + 2 - 2 = n by omega] at hdiv
      push_cast at hdiv
      calc (1 / A) * ((Nat.descFactorial (n + 2) k : ℝ) * forestBinomFactor (n + 2) k 1 R *
              (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ)) / ((n + 2 : ℕ) : ℝ)
          = (1 / A) * ((Nat.descFactorial (n + 2) k : ℝ) * forestBinomFactor (n + 2) k 1 R /
              ((n : ℝ) + 2)) * (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) := by
              push_cast; ring
        _ = _ := by rw [hdiv]
    rw [← hconst_eq]
    exact (((hlim_ratio.const_mul (1 / A)).mul_const _).congr'
      (hf_eq.mono fun _ h ↦ h.symm))

/-- Cutoff-general version of Eq. (32) (`\label{negdens}`) using dominated convergence on
`depthLayer G₀ x₀ l → ℕ`. -/
theorem tendsto_sum_forestCount_div_n_of_cutoff {k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l)
    (B : ℕ → ℕ) (hB_top : Tendsto B atTop atTop)
    (hB_le : ∀ᶠ n : ℕ in atTop, k * B (n + 2) + 3 * k ≤ n + 2) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
          ∑ rL : depthLayer G₀ x₀ l → Fin (B (n + 2) + 1),
            (∫ T : LabeledTree (n + 2),
              forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
                ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ))
      atTop
      (𝓝 (limitBallProb l (RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)))) := by
  classical
  let L₀ := depthLayer G₀ x₀ l
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨x₀⟩ |>.trans_eq (Fintype.card_fin k)
  let A : ℝ := Nat.card (PointedIso G₀ x₀ G₀ x₀)
  have hApos : 0 < A := Nat.cast_pos.mpr (card_pointedIso_pos G₀ x₀)
  let F_lt := @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l) (Classical.decPred _) Finset.univ
  let K_lt : ℝ := ∏ v ∈ F_lt, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)
  have hKnonneg : 0 ≤ K_lt := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let f : ℕ → (L₀ → ℕ) → ℝ := fun n rL ↦
    if ∀ u : L₀, rL u ≤ B (n + 2) then
      (1 / A) * (∫ T : LabeledTree (n + 2), forestCount G₀ (leafRemExt G₀ x₀ l rL) T
        ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ)
    else 0
  let g : (L₀ → ℕ) → ℝ := fun rL ↦
    (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
      ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u))
  let bound : (L₀ → ℕ) → ℝ := fun rL ↦
    (1 / A) * (4 * K_lt) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ rL u)
  have hsum_bound : Summable bound :=
    (summable_prod_sq_div_two_pow (ι := L₀)).mul_left ((1 / A) * (4 * K_lt))
  have h_pt : ∀ rL : L₀ → ℕ, Tendsto (fun n ↦ f n rL) atTop (𝓝 (g rL)) := fun rL ↦ by
    have hB_ev : ∀ᶠ n : ℕ in atTop, ∀ u : L₀, rL u ≤ B (n + 2) :=
      eventually_all.mpr fun u ↦
        (tendsto_add_atTop_nat 2).eventually (tendsto_atTop.mp hB_top (rL u))
    have h_uncond := tendsto_term_forestCount_div_n hG₀ x₀ hl hdepth rL
    refine h_uncond.congr' (hB_ev.mono fun n hnB ↦ ?_)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hnB h).symm
  have h_bound : ∀ᶠ n : ℕ in atTop, ∀ rL : L₀ → ℕ, ‖f n rL‖ ≤ bound rL := by
    filter_upwards [hB_le] with n hnB rL
    by_cases hrB : ∀ u : L₀, rL u ≤ B (n + 2)
    · have hL0_le : L₀.card ≤ k := by
        calc L₀.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ L₀
          _ = k := Fintype.card_fin k
      let R : ℕ := ∑ u : L₀, rL u
      have hR_le_B : R ≤ k * B (n + 2) := by
        calc R = ∑ u : L₀, rL u := rfl
          _ ≤ ∑ _u : L₀, B (n + 2) := Finset.sum_le_sum fun u _ ↦ hrB u
          _ = L₀.card * B (n + 2) := by simp
          _ ≤ k * B (n + 2) := Nat.mul_le_mul_right _ hL0_le
      have h2k : 2 * k ≤ n + 2 := by omega
      have hR3k : R + 3 * k ≤ n + 2 := by omega
      have hR_eq : ∑ i : Fin k, leafRemExt G₀ x₀ l rL i = R := sum_leafRemExt G₀ x₀ l rL
      rw [show f n rL = _ from ite_eq_left_iff.mpr fun h ↦ absurd hrB h]
      by_cases hR0 : R = 0
      · have hfc0 : forestConst G₀ (leafRemExt G₀ x₀ l rL) = 0 := by
          rw [forestConst_leafRemExt hG₀ x₀ hl hdepth rL, show ∑ u : L₀, rL u = R from rfl, hR0]
          simp
        rw [integral_forestCount_tree (by omega) (by omega : k < n + 2) G₀ hG₀ _
          (by rw [hR_eq, hR0]; omega), hfc0]
        simp only [Nat.cast_zero, mul_zero, zero_div, norm_zero]
        dsimp only [bound]; positivity
      · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
        have hfn_nonneg : 0 ≤ (1 / A) * (∫ T : LabeledTree (n + 2),
            forestCount G₀ (leafRemExt G₀ x₀ l rL) T ∂(deakTreeMeasure (n + 2) (by omega))) /
            ((n + 2 : ℕ) : ℝ) := by
          refine div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun T ↦ ?_))
            (by positivity)
          exact Finset.sum_nonneg fun s _ ↦ by
            by_cases hs : HasLabeledForest G₀ (leafRemExt G₀ x₀ l rL) s T
            · rw [forestIndicator_eq_one_iff.mpr hs]; exact zero_le_one
            · rw [forestIndicator_eq_zero_iff.mpr hs]
        rw [Real.norm_of_nonneg hfn_nonneg,
          integral_forestCount_tree (by omega) (by omega : k < n + 2) G₀ hG₀ _
            (by rw [hR_eq]; omega), hR_eq]
        have hdiv := descFactorial_mul_forestBinomFactor_div (n := n + 2) (k := k) (R := R)
          hk1 (by omega)
        rw [show n + 2 - 2 = n by omega] at hdiv
        have hrew : (1 / A) * ((Nat.descFactorial (n + 2) k : ℝ) *
              forestBinomFactor (n + 2) k 1 R *
              (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ)) / ((n + 2 : ℕ) : ℝ) =
            (1 / A) * (((n + 2 : ℝ) - 1) / ((n + 2 : ℝ) - (k : ℝ)) *
              ((Nat.choose (3 * (n + 2) - R - 3 * k - 1) ((n + 2) - R - k) : ℝ) /
                (Nat.choose (3 * (n + 2) - 3) n : ℝ))) *
              (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) := by
          push_cast at hdiv; rw [← hdiv]; push_cast; ring
        rw [hrew]
        have hdom := forestBinomFactor_tree_div_le (n := n + 2) (k := k) (R := R) hk1 hR1 h2k hR3k
        rw [show n + 2 - 2 = n by omega] at hdom
        push_cast at hdom
        have hfc_le : (1 / 2 : ℝ) ^ R * (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) ≤
            K_lt * ∏ u : L₀, (((rL u : ℝ) + 1) ^ 2 / (2 : ℝ) ^ rL u) := by
          rw [forestConst_leafRemExt hG₀ x₀ hl hdepth rL]
          have hpow2 : (2 : ℝ) ^ R = ∏ u : L₀, (2 : ℝ) ^ rL u := by
            change (2 : ℝ) ^ (∑ u : L₀, rL u) = _
            rw [← Finset.prod_pow_eq_pow_sum Finset.univ rL (2 : ℝ)]
          have hsum_le := sum_le_prod_add_one rL
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
          have hprod_eq : (∏ u : L₀, ((rL u : ℝ) + 1)) *
                (∏ u : L₀, ((rL u : ℝ) + 1)) / (2 : ℝ) ^ R =
              ∏ u : L₀, (((rL u : ℝ) + 1) ^ 2 / (2 : ℝ) ^ rL u) := by
            rw [hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun u _ ↦ by ring
          have hK_eq : (∏ v ∈ @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l)
              (Classical.decPred _) Finset.univ,
              ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)) = K_lt := rfl
          push_cast; rw [hK_eq]
          calc (1 / 2 : ℝ) ^ R * ((∑ u : L₀, (rL u : ℝ)) *
                  (∏ u : L₀, ((rL u : ℝ) + 1)) * K_lt)
              ≤ (1 / 2 : ℝ) ^ R * ((∏ u : L₀, ((rL u : ℝ) + 1)) *
                  (∏ u : L₀, ((rL u : ℝ) + 1)) * K_lt) := by
                gcongr
            _ = K_lt * (((∏ u : L₀, ((rL u : ℝ) + 1)) *
                  (∏ u : L₀, ((rL u : ℝ) + 1))) / (2 : ℝ) ^ R) := by
                rw [one_div_pow]; ring
            _ = K_lt * ∏ u : L₀, (((rL u : ℝ) + 1) ^ 2 / (2 : ℝ) ^ rL u) := by
                rw [hprod_eq]
        calc (1 / A) * _ * (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ)
            ≤ (1 / A) * (4 * (1 / 2 : ℝ) ^ R) * (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ) := by
              gcongr
          _ = (1 / A) * (4 * ((1 / 2 : ℝ) ^ R * (forestConst G₀ (leafRemExt G₀ x₀ l rL) : ℝ))) :=
              by ring
          _ ≤ (1 / A) * (4 * (K_lt * ∏ u : L₀, (((rL u : ℝ) + 1) ^ 2 / (2 : ℝ) ^ rL u))) := by
              gcongr
          _ = bound rL := by dsimp only [bound]; push_cast; ring
    · rw [show f n rL = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hrB, norm_zero]
      dsimp only [bound]; positivity
  have htsum_f : ∀ n : ℕ, (∑' rL : L₀ → ℕ, f n rL) =
      (1 / A) * ∑ rL : L₀ → Fin (B (n + 2) + 1),
        (∫ T : LabeledTree (n + 2),
          forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
            ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ) := fun n ↦ by
    let S : Finset (L₀ → ℕ) :=
      Finset.univ.image (fun (rL : L₀ → Fin (B (n + 2) + 1)) (u : L₀) ↦ (rL u).1)
    have hsupp : ∀ rL : L₀ → ℕ, rL ∉ S → f n rL = 0 := fun rL hrL ↦ by
      by_cases hrB : ∀ u : L₀, rL u ≤ B (n + 2)
      · exfalso; apply hrL; refine Finset.mem_image.mpr
          ⟨fun u ↦ ⟨rL u, by have := hrB u; omega⟩, Finset.mem_univ _, rfl⟩
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hrB
    rw [tsum_eq_sum hsupp, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rL _ ↦ ?_
      have hrB : ∀ u : L₀, (rL u).1 ≤ B (n + 2) := fun u ↦ Nat.lt_succ_iff.mp (rL u).2
      rw [show f n (fun u ↦ (rL u).1) = _ from ite_eq_left_iff.mpr fun h ↦ absurd hrB h]; ring
    · intro r₁ _ r₂ _ h
      ext u; exact congrFun h u
  have htsum_g : (∑' rL : L₀ → ℕ, g rL) =
      limitBallProb l (RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)) := by
    have hg_sum := (hasSum_sum_mul_prod_three_pow (ι := L₀)).mul_left
      ((1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt))
    rw [hg_sum.tsum_eq, limitBallProb_mk_eq_raw hG₀ x₀ hl hdepth, treeBallLimitProbRaw_def]
    have hsum_k := sum_card_depthLayer_range G₀ x₀ l hdepth
    have hK_eq : (∏ v ∈ @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l)
        (Classical.decPred _) Finset.univ, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)) =
        K_lt := rfl
    have hA_eq : (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) = A := rfl
    have hpow_k : (4 / 27 : ℝ) ^ k = (4 / 27 : ℝ) ^
        ((∑ j ∈ Finset.range l, (depthLayer G₀ x₀ j).card) + (depthLayer G₀ x₀ l).card) :=
      congrArg ((4 / 27 : ℝ) ^ ·) hsum_k.symm
    rw [Fintype.card_coe L₀, hK_eq, hA_eq]
    dsimp only [L₀]
    rw [hpow_k, pow_add]
    have hdiv : ((depthLayer G₀ x₀ l).card : ℝ) / (3 : ℝ) ^ (depthLayer G₀ x₀ l).card =
        ((depthLayer G₀ x₀ l).card : ℝ) *
          ((4 / 27 : ℝ) ^ (depthLayer G₀ x₀ l).card * (9 / 4 : ℝ) ^ (depthLayer G₀ x₀ l).card) := by
      rw [← mul_pow, show (4 / 27 : ℝ) * (9 / 4 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow,
        div_eq_mul_inv]
    rw [hdiv]; ring
  have hconv := tendsto_tsum_of_dominated_convergence hsum_bound h_pt h_bound
  rw [htsum_g] at hconv
  exact hconv.congr fun n ↦ htsum_f n

/-- **Eq. (32)** (`\label{negdens}`): with the logarithmic cutoff `B(n) := ⌊3 * log_3 n⌋₊`, the
normalized truncated expectation of `forestCount` converges to `limitBallProb l (mk G₀)`. -/
theorem tendsto_sum_forestCount_div_n {k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
          ∑ rL : depthLayer G₀ x₀ l → Fin (⌊3 * Real.logb 3 ((n + 2 : ℕ) : ℝ)⌋₊ + 1),
            (∫ T : LabeledTree (n + 2),
              forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
                ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ))
      atTop
      (𝓝 (limitBallProb l (RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)))) := by
  let B : ℕ → ℕ := fun n ↦ ⌊3 * Real.logb 3 (n : ℝ)⌋₊
  have hB_top : Tendsto B atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨3 ^ M, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast (by omega : 0 < n)
    have hpow : (3 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog := (Real.logb_le_logb (b := 3) (by norm_num) (by positivity) hnpos).mpr hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    exact Nat.le_floor (by linarith)
  have hB_le : ∀ᶠ n : ℕ in atTop, k * B (n + 2) + 3 * k ≤ n + 2 := by
    have hkpos : 0 < k := Fintype.card_pos_iff.mpr ⟨x₀⟩ |>.trans_eq (Fintype.card_fin k)
    have hdiv : Tendsto (fun n : ℕ ↦ 3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 3 * (Real.log x / x) / Real.log 3) atTop (𝓝 0) := by
        simpa using ((isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.const_mul
          3).div_const (Real.log 3)
      have hnat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop := by
        push_cast; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h0.comp hnat).congr fun n ↦ ?_
      simp only [Function.comp_apply, Real.logb]; ring
    have hev1 : ∀ᶠ n : ℕ in atTop,
        3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 / (2 * (k : ℝ)) :=
      hdiv.eventually (Iic_mem_nhds (by positivity))
    filter_upwards [hev1, eventually_ge_atTop (6 * k)] with n hn hnk
    have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hle1 : 3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / (2 * (k : ℝ)) := by
      rw [div_le_iff₀ hnpos] at hn
      rw [le_div_iff₀ (by positivity)]
      calc 3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) * (2 * (k : ℝ))
          ≤ 1 / (2 * (k : ℝ)) * ((n + 2 : ℕ) : ℝ) * (2 * (k : ℝ)) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) := by field_simp
    have hB_real : ((k * B (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / 2 := by
      have hfloor : (B (n + 2) : ℝ) ≤ 3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) :=
        Nat.floor_le (by
          have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
          exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h1))
      calc ((k * B (n + 2) : ℕ) : ℝ) = (k : ℝ) * (B (n + 2) : ℝ) := by push_cast; rfl
        _ ≤ (k : ℝ) * (((n + 2 : ℕ) : ℝ) / (2 * (k : ℝ))) := by gcongr; exact hfloor.trans hle1
        _ = ((n + 2 : ℕ) : ℝ) / 2 := by field_simp
    have hkB_nat : 2 * (k * B (n + 2)) ≤ n + 2 := by
      have h2 : ((2 * (k * B (n + 2)) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        push_cast at hB_real ⊢; linarith
      exact_mod_cast h2
    omega
  exact tendsto_sum_forestCount_div_n_of_cutoff hG₀ x₀ hl hdepth B hB_top hB_le

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Constant-cutoff limit for the normalized finite sum of `forestCount`, and convergence of the
truncated limits to `limitBallProb` as the constant cutoff `M → ∞`. -/
theorem tendsto_sum_forestCount_div_n_const {k : ℕ} {G₀ : SimpleGraph (Fin k)} (hG₀ : G₀.IsTree)
    (x₀ : Fin k) {l : ℕ} (hl : 1 ≤ l) (hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l) :
    let L₀ := depthLayer G₀ x₀ l
    let A : ℝ := Nat.card (PointedIso G₀ x₀ G₀ x₀)
    let F_lt := @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l) (Classical.decPred _) Finset.univ
    let K_lt : ℝ := ∏ v ∈ F_lt, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)
    let g : (L₀ → ℕ) → ℝ := fun rL ↦
      (1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt) *
        ((∑ u : L₀, (rL u : ℝ)) * ∏ u : L₀, (((rL u + 1 : ℕ) : ℝ) / (3 : ℝ) ^ rL u))
    (∀ M : ℕ, Tendsto
      (fun n : ℕ ↦
        (1 / A) * ∑ rL : L₀ → Fin (M + 1),
          (∫ T : LabeledTree (n + 2),
            forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
              ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 (∑ rL : L₀ → Fin (M + 1), g (fun u ↦ (rL u).1)))) ∧
    Tendsto (fun M : ℕ ↦ ∑ rL : L₀ → Fin (M + 1), g (fun u ↦ (rL u).1)) atTop
      (𝓝 (limitBallProb l (RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)))) := by
  classical
  intro L₀ A F_lt K_lt g
  refine ⟨fun M ↦ ?_, ?_⟩
  · have hsum := tendsto_finset_sum_real (Finset.univ : Finset (L₀ → Fin (M + 1))) fun rL _ ↦
      tendsto_term_forestCount_div_n hG₀ x₀ hl hdepth (fun u ↦ (rL u).1)
    refine hsum.congr fun n ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rL _ ↦ by ring
  · have hg_sum : HasSum g (limitBallProb l (RootedCountableClass.mk
        (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))) := by
      have h1 := (hasSum_sum_mul_prod_three_pow (ι := L₀)).mul_left
        ((1 / A) * (9 * (4 / 27 : ℝ) ^ k * K_lt))
      convert h1 using 1
      rw [limitBallProb_mk_eq_raw hG₀ x₀ hl hdepth, treeBallLimitProbRaw_def]
      have hsum_k := sum_card_depthLayer_range G₀ x₀ l hdepth
      have hK_eq : (∏ v ∈ @Finset.filter (Fin k) (fun v ↦ G₀.dist x₀ v < l)
          (Classical.decPred _) Finset.univ, ((Nat.factorial (G₀.neighborSet v).ncard) : ℝ)) =
          K_lt := rfl
      have hA_eq : (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ) = A := rfl
      have hpow_k : (4 / 27 : ℝ) ^ k = (4 / 27 : ℝ) ^
          ((∑ j ∈ Finset.range l, (depthLayer G₀ x₀ j).card) + (depthLayer G₀ x₀ l).card) :=
        congrArg ((4 / 27 : ℝ) ^ ·) hsum_k.symm
      rw [Fintype.card_coe L₀, hK_eq, hA_eq]
      dsimp only [L₀]; rw [hpow_k, pow_add]
      have hdiv : ((depthLayer G₀ x₀ l).card : ℝ) / (3 : ℝ) ^ (depthLayer G₀ x₀ l).card =
          ((depthLayer G₀ x₀ l).card : ℝ) *
            ((4 / 27 : ℝ) ^ (depthLayer G₀ x₀ l).card *
              (9 / 4 : ℝ) ^ (depthLayer G₀ x₀ l).card) := by
        rw [← mul_pow, show (4 / 27 : ℝ) * (9 / 4 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_pow,
          div_eq_mul_inv]
      rw [hdiv]; ring
    let S : ℕ → Finset (L₀ → ℕ) := fun M ↦
      Finset.univ.image fun (rL : L₀ → Fin (M + 1)) (u : L₀) ↦ (rL u).1
    have hS_mono : Monotone S := fun M₁ M₂ hM rL hrL ↦ by
      obtain ⟨r₀, _, rfl⟩ := Finset.mem_image.mp hrL
      exact Finset.mem_image.mpr ⟨fun u ↦ ⟨(r₀ u).1, by have := (r₀ u).2; omega⟩,
        Finset.mem_univ _, rfl⟩
    have hS_cov : ⋃ M : ℕ, (S M : Set (L₀ → ℕ)) = Set.univ := by
      ext rL; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true, S,
        Finset.mem_image, Finset.mem_univ, true_and]
      let M : ℕ := Finset.univ.sup rL
      refine ⟨M, fun u ↦ ⟨rL u, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))⟩, rfl⟩
    have hS_top : Tendsto S atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro F
      have hex : ∀ x ∈ F, ∃ M : ℕ, x ∈ S M := fun x _ ↦ by
        have hmem : x ∈ ⋃ M : ℕ, (S M : Set (L₀ → ℕ)) := hS_cov ▸ Set.mem_univ x
        simpa [Set.mem_iUnion, Finset.mem_coe] using hmem
      let M₀ : ℕ := F.sup fun x ↦ if hx : x ∈ F then (hex x hx).choose else 0
      refine ⟨M₀, fun M hM x hx ↦ ?_⟩
      have hMx : (hex x hx).choose ≤ M := by
        have hle : (if hx' : x ∈ F then (hex x hx').choose else 0) ≤ M₀ :=
          Finset.le_sup (f := fun x ↦ if hx : x ∈ F then (hex x hx).choose else 0) hx
        simp only [hx, ↓reduceDIte] at hle; exact hle.trans hM
      exact hS_mono hMx (hex x hx).choose_spec
    have hconv : Tendsto (fun M ↦ ∑ rL ∈ S M, g rL) atTop
        (𝓝 (limitBallProb l (RootedCountableClass.mk
          (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)))) :=
      hg_sum.comp hS_top
    refine hconv.congr fun M ↦ ?_
    rw [Finset.sum_image]
    intro r₁ _ r₂ _ h; ext u; exact congrFun h u

private lemma pointedIso_dist_root' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) (v : V) : H.dist r₂ (e v) = G.dist r₁ v := by
  have he : H.edist (e r₁) (e v) = G.edist r₁ v := le_antisymm (e.toIso.toHom.edist_le r₁ v)
    (by simpa using e.symm.toIso.toHom.edist_le (e r₁) (e v))
  rw [e.map_root] at he
  simp only [SimpleGraph.dist, he]

/-- Represent any finite rooted tree class fixed under `ballClass l` on a canonical `Fin k`
tree `(G₀, x₀)` of depth `≤ l`. -/
theorem exists_fin_tree_of_isFiniteRootedTree {l : ℕ} {F : RootedCountableClass}
    (hFT : IsFiniteRootedTree F) (hball : F.ballClass l = F) :
    ∃ (k : ℕ) (G₀ : SimpleGraph (Fin k)) (hG₀ : G₀.IsTree) (x₀ : Fin k),
      (∀ v : Fin k, G₀.dist x₀ v ≤ l) ∧
      RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀) = F := by
  obtain ⟨y, rfl, hyfin, hytree⟩ := hFT
  let _ : Fintype y.verts := hyfin.fintype
  let k := Fintype.card y.verts
  let e : y.verts ≃ Fin k := Fintype.equivFin y.verts
  let G₀ : SimpleGraph (Fin k) := y.graph.comap e.symm
  let iso : y.graph ≃g G₀ := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G₀] }
  let x₀ : Fin k := e y.root
  let hpiso : PointedIso y.graph y.root G₀ x₀ := ⟨iso, rfl⟩
  have hG₀ : G₀.IsTree := (pointedIso_isTree_iff hpiso).mp hytree
  have hdepth : ∀ v : Fin k, G₀.dist x₀ v ≤ l := fun v ↦ by
    have h1 := pointedIso_dist_root' hpiso.symm v
    have hev : hpiso.symm v = e.symm v :=
      e.injective ((show e (hpiso.symm v) = v from hpiso.toIso.apply_symm_apply v).trans
        (e.apply_symm_apply v).symm)
    rw [hev] at h1
    rw [← h1]; exact dist_le_of_ballClass_eq hball (e.symm v)
  have hmk : RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀) =
      RootedCountableClass.mk y := by
    rw [RootedCountableClass.mk_eq_iff]
    exact ⟨(RootedCountableGraph.ofCountablePointedIso G₀ hG₀.connected x₀).symm.trans hpiso.symm⟩
  exact ⟨k, G₀, hG₀, x₀, hdepth, hmk⟩

/-- Convergence of the expected local ball probability under `deakTreeMeasure (n + 2)` to
`limitBallProb l F` for all radii `l ≥ 1` and all rooted classes `F`. -/
theorem tendsto_integral_ballProb_empiricalRootMeasure {l : ℕ} (hl : 1 ≤ l)
    (F : RootedCountableClass) :
    Tendsto
      (fun n : ℕ ↦
        ∫ T : LabeledTree (n + 2),
          ballProb l F (SimpleGraph.empiricalRootMeasure T.1)
            ∂(deakTreeMeasure (n + 2) (by omega)))
      atTop (𝓝 (limitBallProb l F)) := by
  classical
  by_cases hF : IsFiniteRootedTree F ∧ F.ballClass l = F
  · obtain ⟨k, G₀, hG₀, x₀, hdepth, rfl⟩ := exists_fin_tree_of_isFiniteRootedTree hF.1 hF.2
    let B : ℕ → ℕ := fun m ↦ ⌊3 * Real.logb 3 (m : ℝ)⌋₊
    let S : ∀ n : ℕ, LabeledTree (n + 2) → ℝ := fun n T ↦
      (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
        ∑ rL : depthLayer G₀ x₀ l → Fin (B (n + 2) + 1),
          forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T / ((n + 2 : ℕ) : ℝ)
    let p : ∀ n : ℕ, LabeledTree (n + 2) → ℝ := fun n T ↦
      ballProb l (RootedCountableClass.mk (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀))
        (SimpleGraph.empiricalRootMeasure T.1)
    let E (n : ℕ) : Set (LabeledTree (n + 2)) :=
      {T | 3 * Real.logb 3 ((n + 2 : ℕ) : ℝ) ≤ (maxTreeDeg T : ℝ)}
    have hdiff_le : ∀ n : ℕ,
        0 ≤ (∫ T, p n T ∂(deakTreeMeasure (n + 2) (by omega))) -
          (∫ T, S n T ∂(deakTreeMeasure (n + 2) (by omega))) ∧
        (∫ T, p n T ∂(deakTreeMeasure (n + 2) (by omega))) -
          (∫ T, S n T ∂(deakTreeMeasure (n + 2) (by omega))) ≤
          (deakTreeMeasure (n + 2) (by omega)).real (E n) := fun n ↦ by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      have hpw_nonneg : ∀ T : LabeledTree (n + 2), 0 ≤ p n T - S n T := fun T ↦
        sub_nonneg.mpr (sum_forestCount_div_le_ballProb_empiricalRootMeasure hG₀ x₀ hl hdepth T)
      have hpw_le : ∀ T : LabeledTree (n + 2),
          p n T - S n T ≤ (E n).indicator (fun _ ↦ (1 : ℝ)) T := fun T ↦ by
        by_cases hT : T ∈ E n
        · rw [Set.indicator_of_mem hT]
          have hp1 : p n T ≤ 1 := by
            dsimp only [p]; rw [ballProb_def]; exact measureReal_le_one
          have hS0 : 0 ≤ S n T := by
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun rL _ ↦
              div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (by positivity))
            by_cases hs : HasLabeledForest G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) s T
            · rw [forestIndicator_eq_one_iff.mpr hs]; exact zero_le_one
            · rw [forestIndicator_eq_zero_iff.mpr hs]
          linarith
        · rw [Set.indicator_of_notMem hT]
          simp only [E, Set.mem_ofPred_eq, not_le] at hT
          have hB_deg : maxTreeDeg T ≤ B (n + 2) + 1 :=
            (Nat.le_floor hT.le).trans (Nat.le_succ _)
          dsimp only [p, S]
          rw [ballProb_empiricalRootMeasure_eq_sum_forestCount hG₀ x₀ hl hdepth T hB_deg, sub_self]
      refine ⟨integral_nonneg hpw_nonneg, (integral_mono Integrable.of_finite Integrable.of_finite
        hpw_le).trans_eq ?_⟩
      rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
    have hS_lim : Tendsto (fun n ↦ ∫ T, S n T ∂(deakTreeMeasure (n + 2) (by omega)))
        atTop (𝓝 (limitBallProb l (RootedCountableClass.mk
          (RootedCountableGraph.ofCountable G₀ hG₀.connected x₀)))) := by
      have hsum_int : ∀ n : ℕ, (∫ T, S n T ∂(deakTreeMeasure (n + 2) (by omega))) =
          (1 / (Nat.card (PointedIso G₀ x₀ G₀ x₀) : ℝ)) *
            ∑ rL : depthLayer G₀ x₀ l → Fin (B (n + 2) + 1),
              (∫ T : LabeledTree (n + 2),
                forestCount G₀ (leafRemExt G₀ x₀ l (fun u ↦ (rL u).1)) T
                  ∂(deakTreeMeasure (n + 2) (by omega))) / ((n + 2 : ℕ) : ℝ) := fun n ↦ by
        simp only [S]
        rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
        congr 1; refine Finset.sum_congr rfl fun rL _ ↦ ?_
        rw [integral_div]
      simp_rw [hsum_int]
      exact tendsto_sum_forestCount_div_n hG₀ x₀ hl hdepth
    have hdiff_lim : Tendsto (fun n ↦
        (∫ T, p n T ∂(deakTreeMeasure (n + 2) (by omega))) -
          (∫ T, S n T ∂(deakTreeMeasure (n + 2) (by omega)))) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (hdiff_le n).1) (fun n ↦ (hdiff_le n).2)
        (by simpa [E] using deakTreeMeasure_real_maxTreeDeg_ge_three_log)
    simpa using hS_lim.add hdiff_lim
  · have h0 : ∀ n : ℕ, (∫ T : LabeledTree (n + 2),
        ballProb l F (SimpleGraph.empiricalRootMeasure T.1)
          ∂(deakTreeMeasure (n + 2) (by omega))) = 0 := fun n ↦ by
      simp_rw [ballProb_empiricalRootMeasure_eq_zero_of_not_finiteTree _ l hF]
      simp
    simp_rw [h0, limitBallProb_eq_zero_of_not_finiteTree hl hF]
    exact tendsto_const_nhds

end ExpectationLimit

end Papers.arxiv_1401_2521

end
