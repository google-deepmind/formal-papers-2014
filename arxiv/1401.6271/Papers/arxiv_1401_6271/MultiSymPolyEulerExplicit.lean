module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Roberto B. Corcino,
   "More Properties on Multi Poly-Euler Polynomials", arXiv:1401.6271 (v1),
   https://arxiv.org/abs/1401.6271, Boletin de la Sociedad Matematica Mexicana 21(2) (2015),
   149-162, doi:10.1007/s40590-015-0061-y. Original paper copyright (c) 2014 Hassan Jolany and
   Roberto B. Corcino, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_6271.MultiSymPolyEuler

import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Explicit Finite Formula for Symmetrized Generalized Multi Poly-Euler Polynomials

This module proves the exact finite explicit formula `multiSymPolyEuler_eq_repaired` for
`multiSymPolyEuler r' m n x y a b c` (`𝒟_n^{(m)}(x, y; a, b, c)` of order `r = r' + 1`,
Theorem 3.7 of Hassan Jolany and Roberto B. Corcino,
*More Properties on Multi Poly-Euler Polynomials*, `arXiv:1401.6271v1`), obtained from the
double generating function `multiSymPolyEulerDoubleSeries_eq` by truncating both
`((1 + e^T)⁻¹)^{r'}` (at degree `n - l` in `e^T - 1`) and
`∏_{i=0}^{r'-1} (1 - (e^T - 1)(e^{(i+1)U} - 1))⁻¹` (at degree `min n m`).

## Main declarations

- `Papers.«arxiv-1401.6271».multiSymPolyEuler_eq_repaired`: exact finite explicit formula for
  `multiSymPolyEuler`.

## Source correspondence

Corresponds to Theorem 3.7 (lines 489–497) of
`main.tex` (`arXiv:1401.6271v1`).
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

section MultiSymPolyEulerFiniteFormula

private lemma coeff_univar_embed_X0_exp (g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) =
      if d 1 = 0 then PowerSeries.coeff (d 0) g else 0 := by
  have hiff : d = Finsupp.single (0 : Fin 2) (d 0) ↔ d 1 = 0 :=
    ⟨fun h ↦ by have := DFunLike.congr_fun h 1; simpa using this,
     fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  rw [PowerSeries.coeff_subst_single (0 : Fin 2) g d]
  split_ifs with hd hd1 hd1
  · rfl
  · exact absurd (hiff.mp hd) hd1
  · exact absurd (hiff.mpr hd1) hd
  · rfl

private lemma coeff_subst_X0_mul_subst_X1_exp (f g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) f *
        PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) =
      PowerSeries.coeff (d 0) f * PowerSeries.coeff (d 1) g := by
  have hX1 : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e
        (PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) =
        if e 0 = 0 then PowerSeries.coeff (e 1) g else 0 := by
    intro e
    rw [PowerSeries.coeff_subst_single (1 : Fin 2) g e]
    have hiff : e = Finsupp.single (1 : Fin 2) (e 1) ↔ e 0 = 0 :=
      ⟨fun h ↦ by have := DFunLike.congr_fun h 0; simpa using this,
       fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
    split_ifs with he he0 he0
    · rfl
    · exact absurd (hiff.mp he) he0
    · exact absurd (hiff.mpr he0) he
    · rfl
  rw [MvPowerSeries.coeff_mul]
  let p0 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single (0 : Fin 2) (d 0), Finsupp.single (1 : Fin 2) (d 1))
  have hp0 : p0 ∈ Finset.antidiagonal d := by
    rw [Finset.mem_antidiagonal]; ext i; fin_cases i <;> simp [p0]
  rw [Finset.sum_eq_single p0]
  · rw [coeff_univar_embed_X0_exp, hX1]; simp [p0]
  · intro p hp hne
    rw [coeff_univar_embed_X0_exp, hX1]
    split_ifs with h1 h2
    · exfalso; apply hne
      rw [Finset.mem_antidiagonal] at hp
      have h0 : p.1 0 = d 0 := by
        have := DFunLike.congr_fun hp 0; rw [Finsupp.add_apply, h2, add_zero] at this; exact this
      have h1' : p.2 1 = d 1 := by
        have := DFunLike.congr_fun hp 1; rw [Finsupp.add_apply, h1, zero_add] at this; exact this
      exact Prod.ext (by ext i; fin_cases i <;> simp [p0, h0, h1])
        (by ext i; fin_cases i <;> simp [p0, h2, h1'])
    · simp
    · simp
    · simp
  · intro h; exact (h hp0).elim

private lemma subst_X0_exp_rescale_exp (c : ℝ) :
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      MvPowerSeries.formalExp (c • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.X 0
  rw [MvPowerSeries.formalExp_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hsub,
    PowerSeries.subst_smul hsub, PowerSeries.subst_X hsub]

private lemma subst_X1_exp_rescale_exp (c : ℝ) :
    PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.X 1
  rw [MvPowerSeries.formalExp_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hsub,
    PowerSeries.subst_smul hsub, PowerSeries.subst_X hsub]

private lemma subst_X0_one_add_exp_inv_exp :
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        ((1 + PowerSeries.exp ℝ)⁻¹) =
      (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) + 1)⁻¹ := by
  have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) =
      0 := by simp
  have hc2 : MvPowerSeries.constantCoeff
      (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) + 1) ≠
      0 := by
    rw [map_add, map_one, MvPowerSeries.constantCoeff_formalExp h0]; norm_num
  have hmul :
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
          ((1 + PowerSeries.exp ℝ)⁻¹) *
        (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) + 1) =
        1 := by
    have hsub : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
      PowerSeries.HasSubst.X 0
    have hr :
        MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) + 1 =
          PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
            (1 + PowerSeries.exp ℝ) := by
      rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_one, PowerSeries.coe_substAlgHom hsub,
        MvPowerSeries.formalExp_def, add_comm]
    rw [hr, ← PowerSeries.subst_mul hsub, PowerSeries.inv_mul_cancel _ hc1,
      ← PowerSeries.coe_substAlgHom hsub, map_one]
  exact (MvPowerSeries.eq_inv_iff_mul_eq_one hc2).mpr hmul

private lemma sum_antidiagonalTuple_succ_eq_sigma_exp (r' m : ℕ) (f : (Fin (r' + 1) → ℕ) → ℝ) :
    (∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) m, f k) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple r' s, f (Fin.snoc k' (m - s)) := by
  rw [show (∑ s ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple r' s, f (Fin.snoc k' (m - s))) =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun s ↦ Finset.Nat.antidiagonalTuple r' s),
        f (Fin.snoc p.2 (m - p.1)) from
    (Finset.sum_sigma (Finset.range (m + 1)) (fun s ↦ Finset.Nat.antidiagonalTuple r' s)
      (fun p ↦ f (Fin.snoc p.2 (m - p.1)))).symm]
  refine Finset.sum_nbij'
    (fun k ↦ ⟨∑ i : Fin r', k (Fin.castSucc i), fun i : Fin r' ↦ k (Fin.castSucc i)⟩)
    (fun p ↦ Fin.snoc p.2 (m - p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    rw [Finset.mem_sigma, Finset.mem_range (n := m + 1), Finset.Nat.mem_antidiagonalTuple]
    dsimp only
    exact ⟨by omega, rfl⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range (n := m + 1), Finset.Nat.mem_antidiagonalTuple] at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
    simp [hp.2]
    omega
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp; omega
    · simp
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range (n := m + 1), Finset.Nat.mem_antidiagonalTuple] at hp
    ext <;> simp [hp.2]
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp; omega
    · simp

private lemma multinomial_snoc_eq_choose_mul_exp (r' m s : ℕ) (hsm : s ≤ m)
    {k' : Fin r' → ℕ} (hk' : k' ∈ Finset.Nat.antidiagonalTuple r' s) :
    Nat.multinomial (Finset.univ : Finset (Fin (r' + 1))) (Fin.snoc k' (m - s)) =
      m.choose s * Nat.multinomial (Finset.univ : Finset (Fin r')) k' := by
  have hsum_k' : ∑ i : Fin r', k' i = s := Finset.Nat.mem_antidiagonalTuple.mp hk'
  have hspec1 := Nat.multinomial_spec
    (Finset.univ : Finset (Fin (r' + 1))) (Fin.snoc k' (m - s))
  rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc] at hspec1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum_k'] at hspec1
  have hs_add : s + (m - s) = m := Nat.add_sub_cancel' hsm
  rw [hs_add, mul_comm] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin r')) k'
  rw [hsum_k', mul_comm] at hspec2
  have hch := Nat.choose_mul_factorial_mul_factorial hsm
  have hne : (∏ i : Fin r', (k' i).factorial) * (m - s).factorial ≠ 0 :=
    Nat.mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)
  refine Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) ?_
  calc
    Nat.multinomial Finset.univ (Fin.snoc k' (m - s)) *
        ((∏ i : Fin r', (k' i).factorial) * (m - s).factorial)
      = m.factorial := hspec1
    _ = m.choose s * s.factorial * (m - s).factorial := hch.symm
    _ = m.choose s * (Nat.multinomial Finset.univ k' * ∏ i : Fin r', (k' i).factorial) *
          (m - s).factorial := by rw [← hspec2]
    _ = (m.choose s * Nat.multinomial Finset.univ k') *
          ((∏ i : Fin r', (k' i).factorial) * (m - s).factorial) := by ring

private lemma coeff_one_sub_W_i_inv_trunc (i N : ℕ) (d : Fin 2 →₀ ℕ)
    (hd0 : d 0 ≤ N) (hd1 : d 1 ≤ N) :
    MvPowerSeries.coeff d
      ((1 - (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) *
        (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℝ) - 1))⁻¹) =
      ∑ c ∈ Finset.range (min (d 0) (d 1) + 1),
        MvPowerSeries.coeff d
          ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) ^
              c *
            (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
              MvPowerSeries (Fin 2) ℝ) - 1) ^ c) := by
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  let A : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.formalExp T - 1
  let Bi : MvPowerSeries (Fin 2) ℝ :=
    MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1
  let W : MvPowerSeries (Fin 2) ℝ := A * Bi
  have hT0 : MvPowerSeries.constantCoeff T = 0 := by simp [T]
  have hUi0 : MvPowerSeries.constantCoeff (((i + 1 : ℕ) : ℝ) • U) = 0 := by simp [U]
  have hcA : MvPowerSeries.constantCoeff A = 0 := by
    simp [A, MvPowerSeries.constantCoeff_formalExp hT0]
  have hcB : MvPowerSeries.constantCoeff Bi = 0 := by
    dsimp only [Bi]
    rw [map_sub, MvPowerSeries.constantCoeff_formalExp hUi0, map_one, sub_self]
  have hcW : MvPowerSeries.constantCoeff W = 0 := by simp [W, hcA, hcB]
  have hc1W : MvPowerSeries.constantCoeff (1 - W) ≠ 0 := by simp [hcW]
  let B0 : ℝ⟦X⟧ := PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1
  have hsub_exp : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
  have hsub_B0 : PowerSeries.constantCoeff B0 = 0 := by
    dsimp only [B0]
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hA_eq : A = PowerSeries.subst T (PowerSeries.exp ℝ - 1) := by
    have hsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
    rw [← PowerSeries.coe_substAlgHom hsub, map_sub, map_one, PowerSeries.coe_substAlgHom hsub,
      ← MvPowerSeries.formalExp_def]
  have hB_eq : Bi = PowerSeries.subst U B0 := by
    have hsub : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
    dsimp only [Bi, B0]
    rw [← PowerSeries.coe_substAlgHom hsub, map_sub, map_one, PowerSeries.coe_substAlgHom hsub,
      subst_X1_exp_rescale_exp]
  have hW_pow : ∀ c : ℕ, ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (W ^ c) =
        PowerSeries.coeff (e 0) ((PowerSeries.exp ℝ - 1) ^ c) *
          PowerSeries.coeff (e 1) (B0 ^ c) := by
    intro c e
    have hpow : W ^ c = PowerSeries.subst T ((PowerSeries.exp ℝ - 1) ^ c) *
        PowerSeries.subst U (B0 ^ c) := by
      have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
      have hsubU : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
      dsimp only [W]
      rw [mul_pow, hA_eq, hB_eq, PowerSeries.subst_pow hsubT, PowerSeries.subst_pow hsubU]
    rw [hpow, coeff_subst_X0_mul_subst_X1_exp]
  have hvanish : ∀ (c : ℕ) (e : Fin 2 →₀ ℕ), min (e 0) (e 1) < c →
      MvPowerSeries.coeff e (W ^ c) = 0 := by
    intro c e hc
    rw [hW_pow]
    rcases min_lt_iff.mp hc with h0 | h1
    · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_exp c (e 0) h0, zero_mul]
    · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_B0 c (e 1) h1, mul_zero]
  let S : MvPowerSeries (Fin 2) ℝ := ∑ c ∈ Finset.range (2 * N + 1), W ^ c
  have hmul : S * (1 - W) = 1 - W ^ (2 * N + 1) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [mul_sub, mul_one, ← pow_succ]
    have htel := Finset.sum_range_sub' (fun c ↦ W ^ c) (2 * N + 1)
    have h0 : W ^ 0 = 1 := pow_zero W
    rw [h0] at htel
    exact htel
  have hcoeff : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 ≤ 2 * N →
      MvPowerSeries.coeff e ((1 - W)⁻¹) = MvPowerSeries.coeff e S := by
    intro e he
    have hex : ∃ s : ℕ, e 0 + e 1 = s ∧ s ≤ 2 * N := ⟨e 0 + e 1, rfl, he⟩
    obtain ⟨s, hs_eq, hs_le⟩ := hex
    induction s using Nat.strong_induction_on generalizing e with
    | ind s ih =>
      have hmin : min (e 0) (e 1) < 2 * N + 1 := by omega
      have hprod : MvPowerSeries.coeff e (S * (1 - W)) =
          MvPowerSeries.coeff e (1 : MvPowerSeries (Fin 2) ℝ) := by
        rw [hmul, map_sub, hvanish _ _ hmin, sub_zero]
      have hinv := congrArg (MvPowerSeries.coeff e) (MvPowerSeries.inv_mul_cancel _ hc1W)
      rw [← hinv] at hprod
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul] at hprod
      have hsplit :
          ∀ F : MvPowerSeries (Fin 2) ℝ,
            ∑ p ∈ Finset.antidiagonal e,
              MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 (1 - W) =
              MvPowerSeries.coeff e F * MvPowerSeries.constantCoeff (1 - W) +
                ∑ p ∈ (Finset.antidiagonal e).erase (e, 0),
                  MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 (1 - W) := by
        intro F
        have he0 : (e, (0 : Fin 2 →₀ ℕ)) ∈ Finset.antidiagonal e := by
          rw [Finset.mem_antidiagonal, add_zero]
        rw [← Finset.add_sum_erase _ _ he0]
        simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
      rw [hsplit S, hsplit ((1 - W)⁻¹)] at hprod
      have hrest :
          ∑ p ∈ (Finset.antidiagonal e).erase (e, 0),
            MvPowerSeries.coeff p.1 S * MvPowerSeries.coeff p.2 (1 - W) =
          ∑ p ∈ (Finset.antidiagonal e).erase (e, 0),
            MvPowerSeries.coeff p.1 ((1 - W)⁻¹) * MvPowerSeries.coeff p.2 (1 - W) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
        have hp2ne : p.2 ≠ 0 := fun hz ↦ hp.1 (Prod.ext (by rw [← hp.2, hz, add_zero]) hz)
        have hpos : 0 < p.2 0 + p.2 1 := by
          by_contra hz
          have h0 : p.2 0 = 0 := by omega
          have h1 : p.2 1 = 0 := by omega
          exact hp2ne (by ext j; fin_cases j <;> simp [h0, h1])
        have hlt : p.1 0 + p.1 1 < s := by
          have h0 := DFunLike.congr_fun hp.2 0
          have h1 := DFunLike.congr_fun hp.2 1
          simp only [Finsupp.add_apply] at h0 h1
          omega
        have hp1 : MvPowerSeries.coeff p.1 S = MvPowerSeries.coeff p.1 ((1 - W)⁻¹) :=
          (ih (p.1 0 + p.1 1) hlt p.1 (by omega) rfl (by omega)).symm
        rw [hp1]
      rw [hrest, map_sub, map_one, hcW, sub_zero] at hprod
      linarith
  have hd_le : d 0 + d 1 ≤ 2 * N := by omega
  rw [hcoeff d hd_le]
  dsimp only [S]
  rw [map_sum]
  have hsub : Finset.range (min (d 0) (d 1) + 1) ⊆ Finset.range (2 * N + 1) :=
    Finset.range_mono (by omega)
  symm
  refine Finset.sum_subset_zero_on_sdiff hsub (fun c hc ↦ ?_) (fun _ _ ↦ by
    dsimp only [W]; rw [mul_pow])
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hc
  exact hvanish c d (by omega)

private lemma coeff_prod_one_sub_W_inv_trunc (r' K : ℕ) (d : Fin 2 →₀ ℕ)
    (hdK : min (d 0) (d 1) ≤ K) :
    MvPowerSeries.coeff d
      (∏ i ∈ Finset.range r',
        (1 - (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) *
          (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ) - 1))⁻¹) =
      ∑ j ∈ Finset.range (K + 1),
        ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
          MvPowerSeries.coeff d
            ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) ^
                j *
              ∏ i : Fin r',
                (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
                  MvPowerSeries (Fin 2) ℝ) - 1) ^ (k i)) := by
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
  have hsubU : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
  have hA_univar :
      MvPowerSeries.formalExp T - 1 = PowerSeries.subst T (PowerSeries.exp ℝ - 1) := by
    rw [← PowerSeries.coe_substAlgHom hsubT, map_sub, map_one, PowerSeries.coe_substAlgHom hsubT,
      ← MvPowerSeries.formalExp_def]
  have hB_univar : ∀ i : ℕ,
      MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1 =
        PowerSeries.subst U (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) := by
    intro i
    rw [← PowerSeries.coe_substAlgHom hsubU, map_sub, map_one, PowerSeries.coe_substAlgHom hsubU,
      subst_X1_exp_rescale_exp]
  have hvanish_tuple : ∀ (s j : ℕ) (k : Fin s → ℕ) (e : Fin 2 →₀ ℕ),
      k ∈ Finset.Nat.antidiagonalTuple s j → min (e 0) (e 1) < j →
        MvPowerSeries.coeff e
          ((MvPowerSeries.formalExp T - 1) ^ j *
            ∏ i : Fin s, (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i)) = 0 := by
    intro s j k e hk hj
    have hprod_subst :
        (∏ i : Fin s, (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i)) =
          PowerSeries.subst U
            (∏ i : Fin s,
              (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) := by
      rw [← PowerSeries.coe_substAlgHom hsubU, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, PowerSeries.coe_substAlgHom hsubU, hB_univar]
    rw [hA_univar, ← PowerSeries.subst_pow hsubT, hprod_subst, coeff_subst_X0_mul_subst_X1_exp]
    rcases min_lt_iff.mp hj with h0 | h1
    · have hc0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
      rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hc0 j (e 0) h0, zero_mul]
    · have hprod_zero :
          PowerSeries.coeff (e 1)
            (∏ i : Fin s,
              (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) = 0 := by
        have hsum_k : ∑ i : Fin s, k i = j := Finset.Nat.mem_antidiagonalTuple.mp hk
        clear hk hprod_subst hA_univar hB_univar hj
        generalize hm : e 1 = m at h1
        clear hm e
        induction s generalizing m j with
        | zero =>
          simp at hsum_k; omega
        | succ s ih =>
          rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          rw [Fin.sum_univ_castSucc] at hsum_k
          have hlt_cases : p.1 < ∑ i : Fin s, k i.castSucc ∨ p.2 < k (Fin.last s) := by omega
          rcases hlt_cases with hlt1 | hlt2
          · simp only [Fin.val_castSucc]
            rw [ih (∑ i : Fin s, k i.castSucc) (fun i : Fin s ↦ k i.castSucc) rfl p.1 hlt1,
              zero_mul]
          · simp only [Fin.val_last]
            have hcb : PowerSeries.constantCoeff
                (PowerSeries.rescale ((s + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) = 0 := by
              rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
                pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
              simp
            rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hcb _ _ hlt2, mul_zero]
      rw [hprod_zero, mul_zero]
  induction r' generalizing d with
  | zero =>
    simp [Finset.sum_range_succ', Finset.Nat.antidiagonalTuple_zero_zero,
      Finset.Nat.antidiagonalTuple_zero_succ]
  | succ r' ih =>
    rw [Finset.prod_range_succ, MvPowerSeries.coeff_mul]
    have hterm_p : ∀ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1
          (∏ i ∈ Finset.range r',
            (1 - (MvPowerSeries.formalExp T - 1) *
              (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1))⁻¹) *
        MvPowerSeries.coeff p.2
          ((1 - (MvPowerSeries.formalExp T - 1) *
            (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1))⁻¹) =
        ∑ j ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) j,
            MvPowerSeries.coeff p.1
              ((MvPowerSeries.formalExp T - 1) ^ (∑ i : Fin r', k i.castSucc) *
                ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^
                  (k i.castSucc)) *
            MvPowerSeries.coeff p.2
              ((MvPowerSeries.formalExp T - 1) ^ (k (Fin.last r')) *
                (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ (k (Fin.last r'))) := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hp1K : min (p.1 0) (p.1 1) ≤ K := by
        have h0 := DFunLike.congr_fun hp 0
        have h1 := DFunLike.congr_fun hp 1
        simp only [Finsupp.add_apply] at h0 h1
        omega
      have hp2K : min (p.2 0) (p.2 1) ≤ K := by
        have h0 := DFunLike.congr_fun hp 0
        have h1 := DFunLike.congr_fun hp 1
        simp only [Finsupp.add_apply] at h0 h1
        omega
      rw [ih p.1 hp1K, coeff_one_sub_W_i_inv_trunc r' (max (p.2 0) (p.2 1)) p.2
        (le_max_left _ _) (le_max_right _ _)]
      have hlast_ext :
          (∑ c ∈ Finset.range (min (p.2 0) (p.2 1) + 1),
            MvPowerSeries.coeff p.2
              ((MvPowerSeries.formalExp T - 1) ^ c *
                (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ c)) =
          ∑ c ∈ Finset.range (K + 1),
            MvPowerSeries.coeff p.2
              ((MvPowerSeries.formalExp T - 1) ^ c *
                (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ c) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2K)) fun c _ hc ↦ ?_
        have hclt : min (p.2 0) (p.2 1) < c := by rw [Finset.mem_range] at hc; omega
        rw [hA_univar, ← PowerSeries.subst_pow hsubT, hB_univar r', ← PowerSeries.subst_pow hsubU]
        dsimp only [T, U]
        rw [coeff_subst_X0_mul_subst_X1_exp]
        rcases min_lt_iff.mp hclt with h0 | h1
        · have hc0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
          rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hc0 c (p.2 0) h0, zero_mul]
        · have hcb : PowerSeries.constantCoeff
              (PowerSeries.rescale ((r' + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) = 0 := by
            rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
              pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
            simp
          rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hcb c (p.2 1) h1, mul_zero]
      rw [hlast_ext, Finset.sum_mul]
      have hpair :
          (∑ j₁ ∈ Finset.range (K + 1),
            (∑ k' ∈ Finset.Nat.antidiagonalTuple r' j₁,
              MvPowerSeries.coeff p.1
                ((MvPowerSeries.formalExp T - 1) ^ j₁ *
                  ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k' i))) *
            ∑ c ∈ Finset.range (K + 1),
              MvPowerSeries.coeff p.2
                ((MvPowerSeries.formalExp T - 1) ^ c *
                  (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ c)) =
          ∑ x ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)),
            ∑ k' ∈ Finset.Nat.antidiagonalTuple r' x.1,
              MvPowerSeries.coeff p.1
                ((MvPowerSeries.formalExp T - 1) ^ x.1 *
                  ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k' i)) *
              MvPowerSeries.coeff p.2
                ((MvPowerSeries.formalExp T - 1) ^ x.2 *
                  (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ x.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
      rw [hpair]
      have hfilt :
          (∑ x ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
            ∑ k' ∈ Finset.Nat.antidiagonalTuple r' x.1,
              MvPowerSeries.coeff p.1
                ((MvPowerSeries.formalExp T - 1) ^ x.1 *
                  ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k' i)) *
              MvPowerSeries.coeff p.2
                ((MvPowerSeries.formalExp T - 1) ^ x.2 *
                  (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ x.2)) =
          ∑ x ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 ∈ Finset.range (K + 1)),
            ∑ k' ∈ Finset.Nat.antidiagonalTuple r' x.1,
              MvPowerSeries.coeff p.1
                ((MvPowerSeries.formalExp T - 1) ^ x.1 *
                  ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k' i)) *
              MvPowerSeries.coeff p.2
                ((MvPowerSeries.formalExp T - 1) ^ x.2 *
                  (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ x.2) := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
          (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range, Finset.mem_range] at hx
        have hgt : K < x.1 + x.2 := by omega
        have hlt_either : min (p.1 0) (p.1 1) < x.1 ∨ min (p.2 0) (p.2 1) < x.2 := by
          have h0 := DFunLike.congr_fun hp 0
          have h1 := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply] at h0 h1
          rcases min_le_iff.mp hdK with hd0K | hd1K <;> omega
        rcases hlt_either with hlt1 | hlt2
        · refine Finset.sum_eq_zero fun k' hk' ↦ ?_
          rw [hvanish_tuple r' x.1 k' p.1 hk' hlt1, zero_mul]
        · refine Finset.sum_eq_zero fun _ _ ↦ ?_
          simp_rw [hA_univar, hB_univar r', ← PowerSeries.subst_pow hsubT,
            ← PowerSeries.subst_pow hsubU]
          dsimp only [T, U]
          rw [coeff_subst_X0_mul_subst_X1_exp]
          rcases min_lt_iff.mp hlt2 with h0 | h1
          · have hc0 : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
            rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hc0 _ _ h0, zero_mul, mul_zero]
          · have hcb : PowerSeries.constantCoeff
                (PowerSeries.rescale ((r' + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) = 0 := by
              rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
                pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff]
              simp
            rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hcb _ _ h1, mul_zero, mul_zero]
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ (Finset.mem_filter.mp hx).2)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfib :
          ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 ∈ Finset.range (K + 1))).filter
            (fun x : ℕ × ℕ ↦ x.1 + x.2 = j) =
          Finset.antidiagonal j := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal]
        constructor
        · exact fun h ↦ h.2
        · intro hx; omega
      rw [hfib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_antidiagonalTuple_succ_eq_sigma_exp]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      have hj₁j : j₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hsum_k' : ∑ i : Fin r', (Fin.snoc k' (j - j₁) : Fin (r' + 1) → ℕ) i.castSucc = j₁ := by
        simp only [Fin.snoc_castSucc]
        exact Finset.Nat.mem_antidiagonalTuple.mp hk'
      rw [hsum_k']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.sum_congr rfl hterm_p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmul_k :
        ((MvPowerSeries.formalExp T - 1) ^ (∑ i : Fin r', k i.castSucc) *
          ∏ i : Fin r', (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i.castSucc)) *
        ((MvPowerSeries.formalExp T - 1) ^ (k (Fin.last r')) *
          (MvPowerSeries.formalExp (((r' + 1 : ℕ) : ℝ) • U) - 1) ^ (k (Fin.last r'))) =
        (MvPowerSeries.formalExp T - 1) ^ j *
          ∏ i : Fin (r' + 1), (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i) := by
      have hj_eq : (∑ i : Fin r', k i.castSucc) + k (Fin.last r') = j := by
        rw [← Fin.sum_univ_castSucc]
        exact Finset.Nat.mem_antidiagonalTuple.mp hk
      rw [Fin.prod_univ_castSucc, ← hj_eq, pow_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    rw [← MvPowerSeries.coeff_mul, hmul_k]

private lemma factorial_mul_coeff_prod_rescale_exp_sub_one_pow (r' l : ℕ) (k : Fin r' → ℕ) :
    (l.factorial : ℝ) *
      PowerSeries.coeff l
        (∏ i : Fin r',
          (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) =
      ∑ d ∈ Finset.Nat.antidiagonalTuple r' l,
        (Nat.multinomial (Finset.univ : Finset (Fin r')) d : ℝ) *
          ∏ i : Fin r',
            (((i : ℕ) + 1 : ℝ) ^ (d i) * ((k i).factorial : ℝ) *
              (Nat.stirlingSecond (d i) (k i) : ℝ)) := by
  induction r' generalizing l with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
    cases l with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton]
      simp
    | succ l =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty]
      simp
  | succ r' ih =>
    rw [Fin.prod_univ_castSucc, factorial_mul_coeff_mul, ← Finset.sum_range_reflect,
      sum_antidiagonalTuple_succ_eq_sigma_exp]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsl : s ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [Fin.val_castSucc]
    rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hsl,
      ih s (fun i ↦ k i.castSucc), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    rw [multinomial_snoc_eq_choose_mul_exp r' l s hsl hd',
      Nat.cast_mul, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
    have hfactor_last :
        ((l - s).factorial : ℝ) *
          PowerSeries.coeff (l - s)
            ((PowerSeries.rescale ((r' + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k (Fin.last r'))) =
        ((r' + 1 : ℝ) ^ (l - s) * ((k (Fin.last r')).factorial : ℝ) *
          (Nat.stirlingSecond (l - s) (k (Fin.last r')) : ℝ)) := by
      have hresc :
          (PowerSeries.rescale ((r' + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k (Fin.last r')) =
            PowerSeries.rescale ((r' + 1 : ℕ) : ℝ)
              ((PowerSeries.exp ℝ - 1) ^ (k (Fin.last r'))) := by
        rw [map_pow, map_sub, map_one]
      rw [hresc, PowerSeries.coeff_rescale, ← mul_assoc, mul_comm _ (((r' + 1 : ℕ) : ℝ) ^ (l - s)),
        mul_assoc, factorial_mul_coeff_exp_sub_one_pow]
      push_cast
      ring
    rw [hfactor_last]
    simp only [Fin.val_castSucc]
    ring

private lemma factorial_mul_coeff_multiSym_T (r' n j : ℕ) (x a b c : ℝ) :
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        (PowerSeries.rescale
            ((r' : ℝ) * ((x * Real.log c + Real.log a) /
              (Real.log a + Real.log b) + 1)) (PowerSeries.exp ℝ) *
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ r' *
          ((1 + PowerSeries.exp ℝ)⁻¹) ^ r' *
          (PowerSeries.exp ℝ - 1) ^ j) =
      (1 / 2 : ℝ) ^ r' * (j.factorial : ℝ) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (Nat.stirlingSecond l j : ℝ) *
            ∑ q ∈ Finset.range (n - l + 1),
              (-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ) *
                ∑ u ∈ Finset.range (q + 1),
                  (-1 : ℝ) ^ (q - u) * (q.choose u : ℝ) *
                    ∑ v ∈ Finset.range (r' + 1),
                      (-1 : ℝ) ^ v * (r'.choose v : ℝ) *
                        ((r' : ℝ) *
                          ((x * Real.log c + Real.log a) /
                            (Real.log a + Real.log b) + 1) -
                          (v : ℝ) + (u : ℝ)) ^ (n - l) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let P : ℝ⟦X⟧ :=
    PowerSeries.rescale ((r' : ℝ) * (α + 1)) (PowerSeries.exp ℝ) *
      (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ r' *
      ((1 + PowerSeries.exp ℝ)⁻¹) ^ r'
  change (n.factorial : ℝ) * PowerSeries.coeff n (P * (PowerSeries.exp ℝ - 1) ^ j) = _
  rw [factorial_mul_coeff_mul, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hln, Nat.choose_symm hln,
    factorial_mul_coeff_exp_sub_one_pow j l]
  have hP_coeff :
      ((n - l).factorial : ℝ) * PowerSeries.coeff (n - l) P =
        (1 / 2 : ℝ) ^ r' *
          ∑ q ∈ Finset.range (n - l + 1),
            (-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ) *
              ∑ u ∈ Finset.range (q + 1),
                (-1 : ℝ) ^ (q - u) * (q.choose u : ℝ) *
                  ∑ v ∈ Finset.range (r' + 1),
                    (-1 : ℝ) ^ v * (r'.choose v : ℝ) *
                      ((r' : ℝ) * (α + 1) - (v : ℝ) + (u : ℝ)) ^ (n - l) := by
    let Z : ℝ⟦X⟧ := PowerSeries.exp ℝ - 1
    have hZ : PowerSeries.constantCoeff Z = 0 := by simp [Z]
    have hinv_id :
        (1 + PowerSeries.exp ℝ : ℝ⟦X⟧)⁻¹ =
          PowerSeries.C (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) • Z)⁻¹ := by
      have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
      have hc2 : PowerSeries.constantCoeff (1 + (1 / 2 : ℝ) • Z) ≠ 0 := by simp [hZ]
      have hsplit : (1 + PowerSeries.exp ℝ : ℝ⟦X⟧) =
          PowerSeries.C 2 * (1 + (1 / 2 : ℝ) • Z) := by
        have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
        dsimp only [Z]
        rw [PowerSeries.smul_eq_C_mul, mul_add, mul_one, ← mul_assoc, ← map_mul]
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        rw [h1, map_one, one_mul, ← hC2]
        ring
      refine (PowerSeries.inv_eq_iff_mul_eq_one hc1).mpr ?_
      rw [hsplit]
      calc
        PowerSeries.C (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) • Z)⁻¹ *
            (PowerSeries.C 2 * (1 + (1 / 2 : ℝ) • Z))
          = (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C 2) *
              ((1 + (1 / 2 : ℝ) • Z)⁻¹ * (1 + (1 / 2 : ℝ) • Z)) := by ring
        _ = 1 := by
              rw [← map_mul, PowerSeries.inv_mul_cancel _ hc2, mul_one]
              have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
              rw [h1, map_one]
    let Q_front : ℝ⟦X⟧ :=
      PowerSeries.rescale ((r' : ℝ) * (α + 1)) (PowerSeries.exp ℝ) *
        (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ r'
    have hP_split :
        P = PowerSeries.C ((1 / 2 : ℝ) ^ r') * (Q_front * (1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r') := by
      dsimp only [P, Q_front]
      rw [hinv_id, mul_pow, ← map_pow]
      ring
    rw [hP_split, PowerSeries.coeff_C_mul]
    let S_Z : ℝ⟦X⟧ :=
      ∑ q ∈ Finset.range (n - l + 1),
        ((-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ)) • Z ^ q
    have htrunc_SZ :
        PowerSeries.coeff (n - l) (Q_front * (1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r') =
          PowerSeries.coeff (n - l) (Q_front * S_Z) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp2 : p.2 ≤ n - l := by rw [Finset.mem_antidiagonal] at hp; omega
      have hinv_p2 :
          PowerSeries.coeff p.2 ((1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r') =
            PowerSeries.coeff p.2 S_Z := by
        dsimp only [S_Z]
        rw [map_sum]
        simp_rw [PowerSeries.coeff_smul, smul_eq_mul]
        have hpol : ∀ m ≤ n - l,
            PowerSeries.coeff m ((1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r') =
              ∑ q ∈ Finset.range (n - l + 1),
                (-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ) * PowerSeries.coeff m (Z ^ q) := by
          intro m hm
          have h1 :
              PowerSeries.coeff m ((1 + (1 / 2 : ℝ) • Z)⁻¹ ^ r') =
                ∑ q ∈ Finset.range (m + 1),
                  (-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ) * PowerSeries.coeff m (Z ^ q) := by
            have hbase : ∀ (s i : ℕ),
                PowerSeries.coeff i ((1 + (1 / 2 : ℝ) • Z)⁻¹ ^ s) =
                  ∑ q ∈ Finset.range (i + 1),
                    (-1 / 2 : ℝ) ^ q * ((s + q - 1).choose q : ℝ) *
                      PowerSeries.coeff i (Z ^ q) := by
              let F : ℝ⟦X⟧ := (1 + (1 / 2 : ℝ) • Z)⁻¹
              have hc2 : PowerSeries.constantCoeff (1 + (1 / 2 : ℝ) • Z) ≠ 0 := by simp [hZ]
              have hmulF : (1 + (1 / 2 : ℝ) • Z) * F = 1 := PowerSeries.mul_inv_cancel _ hc2
              intro s
              induction s with
              | zero =>
                intro i
                rw [pow_zero, Finset.sum_range_succ', pow_zero]
                have hz :
                    ∑ q ∈ Finset.range i,
                      (-1 / 2 : ℝ) ^ (q + 1) * ((0 + (q + 1) - 1).choose (q + 1) : ℝ) *
                        PowerSeries.coeff i (Z ^ (q + 1)) = 0 := by
                  refine Finset.sum_eq_zero fun q _ ↦ ?_
                  have hc : (0 + (q + 1) - 1).choose (q + 1) = 0 :=
                    Nat.choose_eq_zero_of_lt (by omega)
                  rw [hc, Nat.cast_zero, mul_zero, zero_mul]
                rw [hz, zero_add]
                simp
              | succ s ihs =>
                have hstep :
                    ∀ i : ℕ,
                      PowerSeries.coeff i (F ^ (s + 1)) =
                        PowerSeries.coeff i (F ^ s) -
                          (1 / 2 : ℝ) * PowerSeries.coeff i (Z * F ^ (s + 1)) := by
                  intro i
                  have hFs : F ^ s = F ^ (s + 1) + (1 / 2 : ℝ) • (Z * F ^ (s + 1)) := by
                    calc
                      F ^ s = ((1 + (1 / 2 : ℝ) • Z) * F) * F ^ s := by rw [hmulF, one_mul]
                      _ = (1 + (1 / 2 : ℝ) • Z) * F ^ (s + 1) := by rw [pow_succ']; ring
                      _ = F ^ (s + 1) + (1 / 2 : ℝ) • (Z * F ^ (s + 1)) := by
                            rw [add_mul, one_mul, PowerSeries.smul_eq_C_mul,
                              PowerSeries.smul_eq_C_mul, mul_assoc]
                  have hc := congr_arg (PowerSeries.coeff i) hFs
                  rw [map_add, PowerSeries.coeff_smul, smul_eq_mul] at hc
                  linarith
                intro i
                induction i using Nat.strong_induction_on with
                | ind i ihi =>
                  have hZF :
                      PowerSeries.coeff i (Z * F ^ (s + 1)) =
                        ∑ q ∈ Finset.range i,
                          (-1 / 2 : ℝ) ^ q * ((s + 1 + q - 1).choose q : ℝ) *
                            PowerSeries.coeff i (Z ^ (q + 1)) := by
                    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                      Finset.sum_range_succ']
                    have hZ0 : PowerSeries.coeff 0 Z = 0 := by dsimp only [Z]; simp
                    rw [hZ0, zero_mul, add_zero]
                    have hinner :
                        ∀ k ∈ Finset.range i,
                          PowerSeries.coeff (k + 1) Z *
                              PowerSeries.coeff (i - (k + 1)) (F ^ (s + 1)) =
                            ∑ q ∈ Finset.range i,
                              (-1 / 2 : ℝ) ^ q * ((s + 1 + q - 1).choose q : ℝ) *
                                (PowerSeries.coeff (k + 1) Z *
                                  PowerSeries.coeff (i - (k + 1)) (Z ^ q)) := by
                      intro k hk
                      have hki : k < i := Finset.mem_range.mp hk
                      rw [ihi (i - (k + 1)) (by omega)]
                      have hext :
                          ∑ q ∈ Finset.range (i - (k + 1) + 1),
                              (-1 / 2 : ℝ) ^ q * ((s + 1 + q - 1).choose q : ℝ) *
                                PowerSeries.coeff (i - (k + 1)) (Z ^ q) =
                            ∑ q ∈ Finset.range i,
                              (-1 / 2 : ℝ) ^ q * ((s + 1 + q - 1).choose q : ℝ) *
                                PowerSeries.coeff (i - (k + 1)) (Z ^ q) := by
                        refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnot ↦ ?_
                        have hlt : i - (k + 1) < q := by rw [Finset.mem_range] at hnot; omega
                        rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ q (i - (k + 1)) hlt,
                          mul_zero]
                      rw [hext, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun q _ ↦ by ring
                    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    rw [← Finset.mul_sum]
                    congr 1
                    have hZq1 :
                        PowerSeries.coeff i (Z ^ (q + 1)) =
                          ∑ k ∈ Finset.range i,
                            PowerSeries.coeff (k + 1) Z *
                              PowerSeries.coeff (i - (k + 1)) (Z ^ q) := by
                      rw [pow_succ', PowerSeries.coeff_mul,
                        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
                        hZ0, zero_mul, add_zero]
                    exact hZq1.symm
                  rw [hstep i, ihs i, hZF, Finset.sum_range_succ', Finset.sum_range_succ',
                    Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
                  have h0 :
                      (-1 / 2 : ℝ) ^ 0 * ((s + 0 - 1).choose 0 : ℝ) * PowerSeries.coeff i (Z ^ 0) =
                        (-1 / 2 : ℝ) ^ 0 * ((s + 1 + 0 - 1).choose 0 : ℝ) *
                          PowerSeries.coeff i (Z ^ 0) := by
                    simp
                  rw [h0]
                  congr 1
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  have hidx1 : s + (q + 1) - 1 = s + q := by omega
                  have hidx2 : s + 1 + q - 1 = s + q := by omega
                  have hidx3 : s + 1 + (q + 1) - 1 = s + q + 1 := by omega
                  rw [hidx1, hidx2, hidx3, Nat.choose_succ_succ (s + q) q, Nat.cast_add, pow_succ]
                  ring
            exact hbase r' m
          rw [h1]
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun q _ hq ↦ ?_
          have hmq : m < q := by rw [Finset.mem_range] at hq; omega
          rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ q m hmq, mul_zero]
        exact hpol p.2 hp2
      rw [hinv_p2]
    rw [htrunc_SZ]
    have hQ_bin :
        Q_front =
          ∑ v ∈ Finset.range (r' + 1),
            PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) *
              PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ)) (PowerSeries.exp ℝ) := by
      dsimp only [Q_front]
      have hbin_v :
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ r' =
            ∑ v ∈ Finset.range (r' + 1),
              PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) *
                PowerSeries.rescale (-(v : ℝ)) (PowerSeries.exp ℝ) := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← map_pow,
          PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
        have hC : ((-1 : ℝ⟦X⟧) ^ v) * (r'.choose v : ℝ⟦X⟧) =
            PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) := by simp
        have h1 :
            ((-1 : ℝ⟦X⟧) ^ v * PowerSeries.rescale (-(v : ℝ)) (PowerSeries.exp ℝ)) *
              (r'.choose v : ℝ⟦X⟧) =
            PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) *
              PowerSeries.rescale (-(v : ℝ)) (PowerSeries.exp ℝ) := by
          rw [← hC]; ring
        have harg : (-1 : ℝ) * (v : ℝ) = -(v : ℝ) := by ring
        simpa [harg] using h1
      rw [hbin_v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mul_left_comm, PowerSeries.exp_mul_exp_eq_exp_add]
      have harg : (r' : ℝ) * (α + 1) + -(v : ℝ) = (r' : ℝ) * (α + 1) - (v : ℝ) := by ring
      rw [harg]
    have hSZ_bin :
        S_Z =
          ∑ q ∈ Finset.range (n - l + 1),
            (-1 / 2 : ℝ) ^ q • ((r' + q - 1).choose q : ℝ) •
              ∑ u ∈ Finset.range (q + 1),
                PowerSeries.C ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ)) *
                  PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ) := by
      dsimp only [S_Z]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_smul]
      refine congrArg ((-1 / 2 : ℝ) ^ q • ·) (congrArg (((r' + q - 1).choose q : ℝ) • ·) ?_)
      dsimp only [Z]
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [PowerSeries.exp_pow_eq_rescale_exp]
      have hC1 : ((-1 : ℝ⟦X⟧) ^ (q - u)) = PowerSeries.C ((-1) ^ (q - u)) := by simp
      have hC2 : (q.choose u : ℝ⟦X⟧) = PowerSeries.C (q.choose u : ℝ) := by simp
      calc
        PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ) *
            (-1 : ℝ⟦X⟧) ^ (q - u) * (q.choose u : ℝ⟦X⟧)
          = (PowerSeries.C ((-1 : ℝ) ^ (q - u)) * PowerSeries.C (q.choose u : ℝ)) *
              PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ) := by
              rw [hC1, hC2]; ring
        _ = PowerSeries.C ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ)) *
              PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ) := by
              rw [← map_mul]
    rw [hSZ_bin, Finset.mul_sum, map_sum, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_smul_comm, mul_smul_comm, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul, Finset.mul_sum, map_sum,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hQ_bin, Finset.sum_mul, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm_vu :
        PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) *
            PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ)) (PowerSeries.exp ℝ) *
          (PowerSeries.C ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ)) *
            PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ)) =
        PowerSeries.C
            ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ) * ((-1 : ℝ) ^ v * (r'.choose v : ℝ))) *
          PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ) + (u : ℝ)) (PowerSeries.exp ℝ) := by
      calc
        PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ)) *
            PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ)) (PowerSeries.exp ℝ) *
          (PowerSeries.C ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ)) *
            PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ))
          = (PowerSeries.C ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ)) *
              PowerSeries.C ((-1 : ℝ) ^ v * (r'.choose v : ℝ))) *
              (PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ)) (PowerSeries.exp ℝ) *
                PowerSeries.rescale (u : ℝ) (PowerSeries.exp ℝ)) := by ring
        _ = PowerSeries.C
              ((-1 : ℝ) ^ (q - u) * (q.choose u : ℝ) * ((-1 : ℝ) ^ v * (r'.choose v : ℝ))) *
            PowerSeries.rescale ((r' : ℝ) * (α + 1) - (v : ℝ) + (u : ℝ)) (PowerSeries.exp ℝ) := by
              rw [← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]
    rw [hterm_vu, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [map_div₀, map_one, map_natCast]
    have hfnl : ((n - l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    field_simp [hfnl]
  rw [hP_coeff]
  ring

private lemma factorial_mul_coeff_multiSym_U (r' m : ℕ) (k : Fin r' → ℕ) (y a b c : ℝ) :
    (m.factorial : ℝ) *
      PowerSeries.coeff m
        (PowerSeries.rescale
            (((r' : ℝ) * y * Real.log c + Real.log a) / (Real.log a + Real.log b) +
              (((r' + 1).choose 2 : ℕ) : ℝ)) (PowerSeries.exp ℝ) *
          ∏ i : Fin r',
            (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) *
          (((r' : ℝ) * y * Real.log c + Real.log a) /
            (Real.log a + Real.log b) +
            (((r' + 1).choose 2 : ℕ) : ℝ)) ^ (m - l) *
          ∑ d ∈ Finset.Nat.antidiagonalTuple r' l,
            (Nat.multinomial (Finset.univ : Finset (Fin r')) d : ℝ) *
              ∏ i : Fin r',
                (((i : ℕ) + 1 : ℝ) ^ (d i) *
                  ((k i).factorial : ℝ) *
                  (Nat.stirlingSecond (d i) (k i) : ℝ)) := by
  rw [factorial_mul_coeff_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hlm, Nat.choose_symm hlm,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    factorial_mul_coeff_prod_rescale_exp_sub_one_pow]
  simp only [map_div₀, map_one, map_natCast]
  have hfml : ((m - l).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - l))
  field_simp [hfml]

/-- **Repaired explicit finite formula for `multiSymPolyEuler`** (Theorem 3.7 of
`main.tex`, replacing the divergent alternating series
`(∑_{n=0}^∞ (-1)^n e^{nt})^{r-1}` with the finite degree-`(n - l)` binomial truncation of
`((1 + e^T)⁻¹)^{r'}`, correcting the `r`-independent coefficient to `C(r' + q - 1, q)`, restoring
the dropped overall factor `2`, missing `C(m, l')`, and dropped `e^{r' t}` shift in the
`t`-exponent, and using the repaired `r' x ln c` scaling from Theorem 3.6):
for all `r' m n : ℕ`, `x y : ℝ`, and `a b c : ℝ` with `Real.log a + Real.log b ≠ 0`,
`𝒟_n^{(m)}(x, y; a, b, c)` of order `r = r' + 1` equals a finite sum over `0 ≤ j ≤ min n m`,
`k ∈ antidiagonalTuple r' j`, `l ≤ n`, `q ≤ n - l`, `u ≤ q`, `v ≤ r'`, `l' ≤ m`, and
`d ∈ antidiagonalTuple r' l'`. -/
theorem multiSymPolyEuler_eq_repaired (r' m n : ℕ) (x y : ℝ) {a b c : ℝ}
    (hab : Real.log a + Real.log b ≠ 0) :
    multiSymPolyEuler r' m n x y a b c =
      2 * (1 / 2 : ℝ) ^ r' *
        ∑ j ∈ Finset.range (min n m + 1),
          ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
            ((j.factorial : ℝ) *
              ∑ l ∈ Finset.range (n + 1),
                (n.choose l : ℝ) * (Nat.stirlingSecond l j : ℝ) *
                  ∑ q ∈ Finset.range (n - l + 1),
                    (-1 / 2 : ℝ) ^ q * ((r' + q - 1).choose q : ℝ) *
                      ∑ u ∈ Finset.range (q + 1),
                        (-1 : ℝ) ^ (q - u) * (q.choose u : ℝ) *
                          ∑ v ∈ Finset.range (r' + 1),
                            (-1 : ℝ) ^ v * (r'.choose v : ℝ) *
                              ((r' : ℝ) *
                                ((x * Real.log c + Real.log a) /
                                  (Real.log a + Real.log b) + 1) -
                                (v : ℝ) + (u : ℝ)) ^ (n - l)) *
            (∑ l ∈ Finset.range (m + 1),
              (m.choose l : ℝ) *
                (((r' : ℝ) * y * Real.log c + Real.log a) /
                  (Real.log a + Real.log b) +
                  (((r' + 1).choose 2 : ℕ) : ℝ)) ^ (m - l) *
                ∑ d ∈ Finset.Nat.antidiagonalTuple r' l,
                  (Nat.multinomial (Finset.univ : Finset (Fin r')) d : ℝ) *
                    ∏ i : Fin r',
                      (((i : ℕ) + 1 : ℝ) ^ (d i) *
                        ((k i).factorial : ℝ) *
                        (Nat.stirlingSecond (d i) (k i) : ℝ))) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let β : ℝ := ((r' : ℝ) * y * Real.log c + Real.log a) / L
  let d0 : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  have hT0 : MvPowerSeries.constantCoeff T = 0 := by simp [T]
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by simp [U]
  have hd00 : d0 0 = n := by simp [d0]
  have hd01 : d0 1 = m := by simp [d0]
  have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
  have hsubU : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
  have hLHS :
      multiSymPolyEuler r' m n x y a b c =
        (n.factorial : ℝ) * (m.factorial : ℝ) *
          MvPowerSeries.coeff d0 (multiSymPolyEulerDoubleSeries r' x y a b c) := by
    rw [coeff_multiSymPolyEulerDoubleSeries, hd00, hd01]
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfn, hfm]
  let P_T : MvPowerSeries (Fin 2) ℝ :=
    MvPowerSeries.formalExp (((r' : ℝ) * (α + 1)) • T) *
      (1 - MvPowerSeries.formalExp (-T)) ^ r' *
      ((MvPowerSeries.formalExp T + 1)⁻¹) ^ r'
  let P_U : MvPowerSeries (Fin 2) ℝ :=
    MvPowerSeries.formalExp ((β + (((r' + 1).choose 2 : ℕ) : ℝ)) • U)
  let D_prod : MvPowerSeries (Fin 2) ℝ :=
    ∏ i ∈ Finset.range r',
      (1 - (MvPowerSeries.formalExp T - 1) *
        (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1))⁻¹
  have hsym_eq :
      multiSymPolyEulerDoubleSeries r' x y a b c = (2 * P_U * P_T) * D_prod := by
    rw [multiSymPolyEulerDoubleSeries_eq r' x y hab]
    have hβU :
        MvPowerSeries.formalExp ((β + (((r' + 1).choose 2 : ℕ) : ℝ)) • U) =
          MvPowerSeries.formalExp (β • U) *
            MvPowerSeries.formalExp ((((r' + 1).choose 2 : ℕ) : ℝ) • U) := by
      have h1 : MvPowerSeries.constantCoeff (β • U) = 0 := by simp [U]
      have h2 : MvPowerSeries.constantCoeff ((((r' + 1).choose 2 : ℕ) : ℝ) • U) = 0 := by
        simp [U]
      rw [add_smul, MvPowerSeries.formalExp_add h1 h2]
    have hαT :
        MvPowerSeries.formalExp (((r' : ℝ) * (α + 1)) • T) =
          MvPowerSeries.formalExp (((r' : ℝ) * α) • T) *
            MvPowerSeries.formalExp ((r' : ℝ) • T) := by
      have h1 : MvPowerSeries.constantCoeff (((r' : ℝ) * α) • T) = 0 := by simp [T]
      have h2 : MvPowerSeries.constantCoeff ((r' : ℝ) • T) = 0 := by simp [T]
      have harg : (r' : ℝ) * (α + 1) = (r' : ℝ) * α + (r' : ℝ) := by ring
      rw [harg, add_smul, MvPowerSeries.formalExp_add h1 h2]
    have hTU_split :
        MvPowerSeries.formalExp
            ((r' : ℝ) • T + (((r' + 1).choose 2 : ℕ) : ℝ) • U) =
          MvPowerSeries.formalExp ((r' : ℝ) • T) *
            MvPowerSeries.formalExp ((((r' + 1).choose 2 : ℕ) : ℝ) • U) := by
      have h1 : MvPowerSeries.constantCoeff ((r' : ℝ) • T) = 0 := by simp [T]
      have h2 : MvPowerSeries.constantCoeff ((((r' + 1).choose 2 : ℕ) : ℝ) • U) = 0 := by
        simp [U]
      rw [MvPowerSeries.formalExp_add h1 h2]
    have hden_prod :
        (∏ i ∈ Finset.range r',
          (MvPowerSeries.formalExp T +
            MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
            MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹) = D_prod := by
      dsimp only [D_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      have hUi0 : MvPowerSeries.constantCoeff (((i + 1 : ℕ) : ℝ) • U) = 0 := by simp [U]
      rw [MvPowerSeries.formalExp_add hT0 hUi0]
      ring
    dsimp only [P_T, P_U]
    change 2 * MvPowerSeries.formalExp (β • U) * MvPowerSeries.formalExp (((r' : ℝ) * α) • T) *
        MvPowerSeries.formalExp
          ((r' : ℝ) • T + (((r' + 1).choose 2 : ℕ) : ℝ) • U) *
        (1 - MvPowerSeries.formalExp (-T)) ^ r' *
        ((MvPowerSeries.formalExp T + 1)⁻¹) ^ r' *
        ∏ i ∈ Finset.range r',
          (MvPowerSeries.formalExp T +
            MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
            MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹ = _
    rw [hden_prod, hTU_split, hβU, hαT]
    ring
  let P_T_u : ℝ⟦X⟧ :=
    PowerSeries.rescale ((r' : ℝ) * (α + 1)) (PowerSeries.exp ℝ) *
      (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) ^ r' *
      ((1 + PowerSeries.exp ℝ)⁻¹) ^ r'
  let P_U_u : ℝ⟦X⟧ :=
    PowerSeries.rescale (β + (((r' + 1).choose 2 : ℕ) : ℝ)) (PowerSeries.exp ℝ)
  have hP_T_univar : P_T = PowerSeries.subst T P_T_u := by
    dsimp only [P_T, P_T_u]
    rw [← PowerSeries.coe_substAlgHom hsubT]
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.coe_substAlgHom]
    rw [subst_X0_exp_rescale_exp, subst_X0_exp_rescale_exp, subst_X0_one_add_exp_inv_exp]
    simp [T]
  have hP_U_univar : P_U = PowerSeries.subst U P_U_u := by
    dsimp only [P_U, P_U_u]
    exact (subst_X1_exp_rescale_exp _).symm
  have hA_univar :
      MvPowerSeries.formalExp T - 1 = PowerSeries.subst T (PowerSeries.exp ℝ - 1) := by
    rw [← PowerSeries.coe_substAlgHom hsubT, map_sub, map_one, PowerSeries.coe_substAlgHom hsubT,
      ← MvPowerSeries.formalExp_def]
  have hB_univar : ∀ i : ℕ,
      MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1 =
        PowerSeries.subst U (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) := by
    intro i
    rw [← PowerSeries.coe_substAlgHom hsubU, map_sub, map_one, PowerSeries.coe_substAlgHom hsubU,
      subst_X1_exp_rescale_exp]
  have hcoeff_sum :
      MvPowerSeries.coeff d0 (multiSymPolyEulerDoubleSeries r' x y a b c) =
        2 * ∑ j ∈ Finset.range (min n m + 1),
          ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
            PowerSeries.coeff n (P_T_u * (PowerSeries.exp ℝ - 1) ^ j) *
            PowerSeries.coeff m
              (P_U_u * ∏ i : Fin r',
                (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) := by
    let Q := 2 * P_U * P_T
    rw [hsym_eq]
    change MvPowerSeries.coeff d0 (Q * D_prod) = _
    rw [MvPowerSeries.coeff_mul]
    have hsplit_Q :
        ∑ p ∈ Finset.antidiagonal d0,
          MvPowerSeries.coeff p.1 Q * MvPowerSeries.coeff p.2 D_prod =
        ∑ p ∈ Finset.antidiagonal d0,
          ∑ j ∈ Finset.range (min n m + 1),
            ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
              MvPowerSeries.coeff p.1 Q *
                MvPowerSeries.coeff p.2
                  ((MvPowerSeries.formalExp T - 1) ^ j *
                    ∏ i : Fin r',
                      (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp2K : min (p.2 0) (p.2 1) ≤ min n m := by
        have h0 := DFunLike.congr_fun hp 0
        have h1 := DFunLike.congr_fun hp 1
        simp only [Finsupp.add_apply, hd00, hd01] at h0 h1
        omega
      dsimp only [D_prod]
      rw [coeff_prod_one_sub_W_inv_trunc r' (min n m) p.2 hp2K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsplit_Q, Finset.sum_comm]
    have hswap2 :
        (∑ j ∈ Finset.range (min n m + 1),
          ∑ p ∈ Finset.antidiagonal d0,
            ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
              MvPowerSeries.coeff p.1 Q *
                MvPowerSeries.coeff p.2
                  ((MvPowerSeries.formalExp T - 1) ^ j *
                    ∏ i : Fin r',
                      (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i))) =
        2 * ∑ j ∈ Finset.range (min n m + 1),
          ∑ k ∈ Finset.Nat.antidiagonalTuple r' j,
            MvPowerSeries.coeff d0
              (P_T * (MvPowerSeries.formalExp T - 1) ^ j *
                (P_U * ∏ i : Fin r',
                  (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← MvPowerSeries.coeff_mul]
      have hQ_prod :
          Q * ((MvPowerSeries.formalExp T - 1) ^ j *
              ∏ i : Fin r',
                (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i)) =
            (2 : MvPowerSeries (Fin 2) ℝ) *
              (P_T * (MvPowerSeries.formalExp T - 1) ^ j *
                (P_U * ∏ i : Fin r',
                  (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i))) := by
        dsimp only [Q]; ring
      have hC2 : (2 : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C 2 :=
        (map_ofNat MvPowerSeries.C 2).symm
      rw [hQ_prod, hC2, MvPowerSeries.coeff_C_mul]
    rw [hswap2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsubstT :
        P_T * (MvPowerSeries.formalExp T - 1) ^ j =
          PowerSeries.subst T (P_T_u * (PowerSeries.exp ℝ - 1) ^ j) := by
      rw [PowerSeries.subst_mul hsubT, PowerSeries.subst_pow hsubT, hP_T_univar, hA_univar]
    have hsubstU :
        P_U * ∏ i : Fin r',
            (MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) - 1) ^ (k i) =
          PowerSeries.subst U
            (P_U_u * ∏ i : Fin r',
              (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)) := by
      rw [PowerSeries.subst_mul hsubU, ← PowerSeries.coe_substAlgHom hsubU, map_prod,
        PowerSeries.coe_substAlgHom hsubU, hP_U_univar]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← PowerSeries.coe_substAlgHom hsubU, map_pow, PowerSeries.coe_substAlgHom hsubU,
        hB_univar]
    rw [hsubstT, hsubstU]
    dsimp only [T, U]
    rw [coeff_subst_X0_mul_subst_X1_exp, hd00, hd01]
  rw [hLHS, hcoeff_sum, mul_left_comm, mul_assoc (2 : ℝ),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm (2 : ℝ)]
  have hmul_jk :
      (n.factorial : ℝ) * (m.factorial : ℝ) *
        (2 * (PowerSeries.coeff n (P_T_u * (PowerSeries.exp ℝ - 1) ^ j) *
          PowerSeries.coeff m
            (P_U_u * ∏ i : Fin r',
              (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)))) =
      2 * (((n.factorial : ℝ) * PowerSeries.coeff n (P_T_u * (PowerSeries.exp ℝ - 1) ^ j)) *
        ((m.factorial : ℝ) * PowerSeries.coeff m
          (P_U_u * ∏ i : Fin r',
            (PowerSeries.rescale ((i + 1 : ℕ) : ℝ) (PowerSeries.exp ℝ) - 1) ^ (k i)))) := by
    ring
  rw [hmul_jk]
  dsimp only [P_T_u, P_U_u, α, β, L]
  rw [factorial_mul_coeff_multiSym_T r' n j x a b c,
    factorial_mul_coeff_multiSym_U r' m k y a b c]
  ring

end MultiSymPolyEulerFiniteFormula

end Papers.arxiv_1401_6271
