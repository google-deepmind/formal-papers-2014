module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany and Roberto B. Corcino,
   "More Properties on Multi Poly-Euler Polynomials", arXiv:1401.6271 (v3),
   https://arxiv.org/abs/1401.6271, Boletin de la Sociedad Matematica Mexicana 21(2) (2015),
   149-162, doi:10.1007/s40590-015-0061-y. Original paper copyright (c) 2014 Hassan Jolany and
   Roberto B. Corcino, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_6271.GenPolyEuler

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Generalized Poly-Euler Polynomials

This module formalizes Theorems 2.7 and 2.8 of Section 2 of Hassan Jolany and Roberto B. Corcino,
*More Properties on Multi Poly-Euler Polynomials* (`arXiv:1401.6271v3`):

- Double exponential generating function of `symPolyEuler` (`D_n^{(m)}(x, y; a, b, c)`) in
  `MvPowerSeries (Fin 2) ℝ`.
- Analysis of the explicit alternating-series formula in Theorem 2.8: proof that the inner
  alternating `i`-series fails to converge at `n ≥ 1` (e.g. `l = 0, n = 1, a = 1, b = e`),
  concrete counterexample showing the paper's `tsum` formula disagrees with `D_n^{(m)}` at
  `n = 1, m = 0, x = y = 0, a = 1, b = e, c = e`, and the exact finite explicit formula for
  `symPolyEuler`.

## Main declarations

- `Papers.«arxiv-1401.6271».symPolyEulerDoubleSeries_eq`: double exponential generating function of
  `symPolyEuler` in `MvPowerSeries (Fin 2) ℝ`.
- `Papers.«arxiv-1401.6271».symPolyEuler_paper_not_summable`,
  `Papers.«arxiv-1401.6271».symPolyEuler_paper_tsum_ne`: non-summability and concrete numerical
  counterexample against the unguarded alternating `i`-series formula in Theorem 2.8.
- `Papers.«arxiv-1401.6271».symPolyEuler_eq_repaired`: exact finite explicit formula for
  `symPolyEuler`.

## Source correspondence

Corresponds to Section 2 (Theorems 2.7 and 2.8) of
`main.tex` (`arXiv:1401.6271v3`):
- Theorem 2.7 (Eq. (14), lines 229–258): `symPolyEulerDoubleSeries_eq`.
- Theorem 2.8 (lines 263–301): `symPolyEuler_paper_not_summable`,
  `symPolyEuler_paper_tsum_ne`, `symPolyEuler_eq_repaired`.

## Formalization notes

1. In Theorem 2.8 (lines 263–301 of `main.tex`), `(1 + e^t)^{-1}` is
   expanded as `∑_{i=0}^∞ (-1)^i e^{it}`, which diverges everywhere at `t = 0` in the formal power
   series ring: the resulting alternating `i`-series in the coefficient formula fails to converge
   whenever `n ≥ 1` and `l < n` (e.g. at `n = 1, l = 0, a = 1, b = e`, the `i`-th term is
   `(-1)^i`), causing Lean's totalized `tsum` to evaluate differently from
   `D_n^{(m)}(x, y; a, b, c)` (`1 ≠ 0` at `n = 1, m = 0, x = y = 0, a = 1, b = e, c = e`).
   Expanding `(1 + e^T)^{-1} = 1/2 * ∑_{q=0}^n (-1/2)^q (e^T - 1)^q` yields an exact finite
   explicit formula (`symPolyEuler_eq_repaired`).
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

/-! ### Double Generating Function Helpers and Theorem 2.7 -/

section SymPolyEulerDoubleGF

private lemma coeff_univar_embed_X0 (g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) :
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

private lemma coeff_formalExp_smul_X1 (c : ℝ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ)) =
      if e = Finsupp.single (1 : Fin 2) (e 1) then c ^ (e 1) / ((e 1).factorial : ℝ) else 0 := by
  have hsub1 : PowerSeries.HasSubst (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst hsub1]
  have hpow : ∀ n : ℕ, (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) ^ n =
      MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) n) (c ^ n) := fun n ↦ by
    rw [smul_pow, MvPowerSeries.X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  simp_rw [hpow, MvPowerSeries.coeff_monomial]
  split_ifs with he
  · rw [finsum_eq_single _ (e 1)]
    · rw [ite_eq_left he, smul_eq_mul, PowerSeries.coeff_exp]
      simp [div_eq_mul_inv, mul_comm]
    · intro n hn
      have hne : Finsupp.single (1 : Fin 2) n ≠ e := fun heq ↦ hn (by
        have := DFunLike.congr_fun heq 1; simpa using this)
      rw [ite_eq_right hne.symm, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    have hne : Finsupp.single (1 : Fin 2) n ≠ e := fun heq ↦ he (by
      have hns : n = e 1 := by have := DFunLike.congr_fun heq 1; simpa using this
      rw [← hns, heq])
    rw [ite_eq_right hne.symm, smul_zero]

private lemma coeff_formalExp_X1_mul_bivar (c : ℝ) (F : MvPowerSeries (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) * F) =
      ∑ k ∈ Finset.range (d 1 + 1),
        (c ^ (d 1 - k) / ((d 1 - k).factorial : ℝ)) *
          MvPowerSeries.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 k) F := by
  rw [MvPowerSeries.coeff_mul]
  let g : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun k ↦
    (Finsupp.single 1 (d 1 - k), Finsupp.single 0 (d 0) + Finsupp.single 1 k)
  have hmem : ∀ k ∈ Finset.range (d 1 + 1), g k ∈ Finset.antidiagonal d := fun k hk ↦ by
    have hkd : k ≤ d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp [g, Nat.sub_add_cancel hkd]
  have hsub_eq :
      ∑ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1
          (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ)) *
          MvPowerSeries.coeff p.2 F =
      ∑ p ∈ (Finset.range (d 1 + 1)).image g,
        MvPowerSeries.coeff p.1
          (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ)) *
          MvPowerSeries.coeff p.2 F := by
    symm
    refine Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun p hp hnot ↦ ?_
    rw [coeff_formalExp_smul_X1]
    split_ifs with hp1
    · exfalso; apply hnot
      rw [Finset.mem_antidiagonal] at hp
      have hp10 : p.1 0 = 0 := by rw [hp1]; simp
      have hp11 : p.1 1 ≤ d 1 := by
        have := DFunLike.congr_fun hp 1; simp only [Finsupp.add_apply] at this; omega
      have hk_le : d 1 - p.1 1 ≤ d 1 := Nat.sub_le _ _
      rw [Finset.mem_image]
      refine ⟨d 1 - p.1 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
      have h1 : Finsupp.single (1 : Fin 2) (d 1 - (d 1 - p.1 1)) = p.1 := by
        rw [Nat.sub_sub_self hp11, ← hp1]
      have h2 : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1 - p.1 1) =
          p.2 := by
        ext i; fin_cases i
        · have := DFunLike.congr_fun hp 0
          simp only [Finsupp.add_apply, hp10, zero_add] at this
          simp [this]
        · have := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply] at this
          simp; omega
      exact Prod.ext h1 h2
    · exact zero_mul _
  rw [hsub_eq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_formalExp_smul_X1]
    simp [g]
  · intro a _ b _ hab
    have := DFunLike.congr_fun (congrArg Prod.snd hab) 1
    simpa [g] using this

private lemma coeff_subst_X0_mul_negMultiPolylogBivar_one (g : ℝ⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g *
        negMultiPolylogBivar 1) =
      PowerSeries.coeff (e 0)
        (g * formalPolylog (-(e 1 : ℤ)) (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
        ((e 1).factorial : ℝ) := by
  rw [MvPowerSeries.coeff_mul]
  let f : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun a ↦
    (Finsupp.single 0 a, Finsupp.single 0 (e 0 - a) + Finsupp.single 1 (e 1))
  have hmem : ∀ a ∈ Finset.range (e 0 + 1), f a ∈ Finset.antidiagonal e := fun a ha ↦ by
    have hae : a ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp [f, Nat.add_sub_cancel' hae]
  have hsub_eq :
      ∑ p ∈ Finset.antidiagonal e,
        MvPowerSeries.coeff p.1
          (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) *
          MvPowerSeries.coeff p.2 (negMultiPolylogBivar 1) =
      ∑ p ∈ (Finset.range (e 0 + 1)).image f,
        MvPowerSeries.coeff p.1
          (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) *
          MvPowerSeries.coeff p.2 (negMultiPolylogBivar 1) := by
    symm
    refine Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun p hp hnot ↦ ?_
    rw [coeff_univar_embed_X0]
    split_ifs with hp1
    · exfalso; apply hnot
      rw [Finset.mem_antidiagonal] at hp
      have hp0le : p.1 0 ≤ e 0 := by
        have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply] at this; omega
      rw [Finset.mem_image]
      refine ⟨p.1 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hp0le), ?_⟩
      have h1 : Finsupp.single (0 : Fin 2) (p.1 0) = p.1 := by
        ext i; fin_cases i <;> simp [hp1]
      have h2 : Finsupp.single (0 : Fin 2) (e 0 - p.1 0) + Finsupp.single (1 : Fin 2) (e 1) =
          p.2 := by
        ext i; fin_cases i
        · have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply] at this; simp; omega
        · have := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply, hp1, zero_add] at this; simp [this]
      exact Prod.ext h1 h2
    · exact zero_mul _
  rw [hsub_eq, Finset.sum_image]
  · have hterm :
        ∀ a ∈ Finset.range (e 0 + 1),
          MvPowerSeries.coeff (f a).1
            (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) *
            MvPowerSeries.coeff (f a).2 (negMultiPolylogBivar 1) =
          PowerSeries.coeff a g *
            PowerSeries.coeff (e 0 - a)
              (formalPolylog (-(e 1 : ℤ)) (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
            ((e 1).factorial : ℝ) := by
      intro a _
      rw [coeff_univar_embed_X0, coeff_negMultiPolylogBivar]
      have hf1 : (f a).1 1 = 0 := by simp [f]
      have hf0 : (f a).1 0 = a := by simp [f]
      have hs0 : (f a).2 0 = e 0 - a := by simp [f]
      have hs1 : (f a).2 1 = e 1 := by simp [f]
      rw [ite_eq_left hf1, hf0, hs0, hs1, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton,
        Fintype.prod_unique, formalMultiplePolylog_one]
      simp [mul_div_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · intro a _ b _ hab
    have := DFunLike.congr_fun (congrArg Prod.fst hab) 0
    simpa [f] using this

private lemma subst_X0_exp_rescale (c : ℝ) :
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      MvPowerSeries.formalExp (c • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.X 0
  rw [MvPowerSeries.formalExp_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hsub,
    PowerSeries.subst_smul hsub, PowerSeries.subst_X hsub]

private lemma subst_X0_one_add_exp_inv :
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

/-- **Double exponential generating function of `symPolyEuler`** (Theorem 2.7 / Eq. (14) of
`main.tex`), for `Real.log a + Real.log b ≠ 0`:
with `T = X 0`, `U = X 1`, `α = (x ln c + ln a) / (ln a + ln b)`, and
`β = (y ln c + ln a) / (ln a + ln b)`,
`symPolyEulerDoubleSeries x y a b c` equals
`2 e^{β U} e^{α T} e^{T + U} (1 - e^{-T}) / ((e^T + 1) (e^T + e^U - e^{T + U}))`. -/
theorem symPolyEulerDoubleSeries_eq (x y : ℝ) {a b c : ℝ}
    (hlog : Real.log a + Real.log b ≠ 0) :
    symPolyEulerDoubleSeries x y a b c =
      2 * MvPowerSeries.formalExp
          (((y * Real.log c + Real.log a) / (Real.log a + Real.log b)) •
            MvPowerSeries.X (1 : Fin 2)) *
        MvPowerSeries.formalExp
          (((x * Real.log c + Real.log a) / (Real.log a + Real.log b)) •
            MvPowerSeries.X (0 : Fin 2)) *
        MvPowerSeries.formalExp
          (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))) *
        (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) + 1)⁻¹ *
        (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) +
          MvPowerSeries.formalExp (MvPowerSeries.X (1 : Fin 2)) -
          MvPowerSeries.formalExp
            (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2)))⁻¹ := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let β : ℝ := (y * Real.log c + Real.log a) / L
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  have hT0 : MvPowerSeries.constantCoeff T = 0 := by simp [T]
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by simp [U]
  have hTU0 : MvPowerSeries.constantCoeff (T + U) = 0 := by simp [T, U]
  have hnegT0 : MvPowerSeries.constantCoeff (-T) = 0 := by simp [T]
  have hneg1 : negMultiPolylogBivar 1 =
      (MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T))) *
        (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T)))⁻¹ := by
    have h := negMultiPolylogBivar_eq 1
    simpa [Finset.prod_range_one, T, U] using h
  have hden_eq :
    MvPowerSeries.formalExp T *
        (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T))) =
      MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
        MvPowerSeries.formalExp (T + U) := by
    have hinvT : MvPowerSeries.formalExp T * MvPowerSeries.formalExp (-T) = 1 :=
      MvPowerSeries.formalExp_mul_neg_self hT0
    have hTU : MvPowerSeries.formalExp (T + U) =
        MvPowerSeries.formalExp T * MvPowerSeries.formalExp U :=
      MvPowerSeries.formalExp_add hT0 hU0
    calc
      MvPowerSeries.formalExp T *
          (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T)))
        = MvPowerSeries.formalExp T -
            MvPowerSeries.formalExp U *
              (MvPowerSeries.formalExp T -
                MvPowerSeries.formalExp T * MvPowerSeries.formalExp (-T)) := by ring
      _ = MvPowerSeries.formalExp T -
            MvPowerSeries.formalExp U * (MvPowerSeries.formalExp T - 1) := by rw [hinvT]
      _ = MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
            MvPowerSeries.formalExp T * MvPowerSeries.formalExp U := by ring
      _ = MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
            MvPowerSeries.formalExp (T + U) := by rw [hTU]
  have hconst_Q :
      MvPowerSeries.constantCoeff
        (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T))) ≠ 0 := by
    rw [map_sub, map_one, map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_formalExp hU0,
      MvPowerSeries.constantCoeff_formalExp hnegT0]
    norm_num
  have hconst_den :
      MvPowerSeries.constantCoeff
        (MvPowerSeries.formalExp T + MvPowerSeries.formalExp U - MvPowerSeries.formalExp (T + U)) ≠
        0 := by
    rw [map_sub, map_add, MvPowerSeries.constantCoeff_formalExp hT0,
      MvPowerSeries.constantCoeff_formalExp hU0, MvPowerSeries.constantCoeff_formalExp hTU0]
    norm_num
  have hinv_rel :
      MvPowerSeries.formalExp T *
          (MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
            MvPowerSeries.formalExp (T + U))⁻¹ =
        (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T)))⁻¹ := by
    refine (MvPowerSeries.eq_inv_iff_mul_eq_one hconst_Q).mpr ?_
    rw [mul_assoc,
      mul_comm _ (1 - MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T))),
      ← mul_assoc, hden_eq, MvPowerSeries.mul_inv_cancel _ hconst_den]
  have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
  have hLHS :
      symPolyEulerDoubleSeries x y a b c =
        MvPowerSeries.formalExp (β • U) *
          (PowerSeries.subst T (2 * PowerSeries.rescale α (PowerSeries.exp ℝ) *
            (1 + PowerSeries.exp ℝ)⁻¹) * negMultiPolylogBivar 1) := by
    ext d
    rw [coeff_symPolyEulerDoubleSeries, coeff_formalExp_X1_mul_bivar]
    simp_rw [T, coeff_subst_X0_mul_negMultiPolylogBivar_one]
    rw [symPolyEuler_def, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [genPolyEuler_eq_mul_polyEuler _ _ _ hlog, polyEuler_def, polyEulerSeries_def]
    have hcomm :
        2 * PowerSeries.rescale α (PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹ *
          formalPolylog (-(k : ℤ)) (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) =
        2 * formalPolylog (-(k : ℤ)) (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) *
          PowerSeries.rescale α (PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹ := by ring
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, hcomm]
    have hLn : L ^ (d 0) ≠ 0 := pow_ne_zero (d 0) hlog
    have hch : ((d 1).choose k : ℝ) * (k.factorial : ℝ) * ((d 1 - k).factorial : ℝ) =
        ((d 1).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfd : ((d 1 - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 1 - k))
    have hf0 : ((d 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 0))
    change (1 / L ^ d 0 * (((d 1).choose k : ℝ) * (L ^ d 0 * ((d 0).factorial * _)) *
        β ^ (d 1 - k))) / ((d 0).factorial * (d 1).factorial) = _
    have hchk : ((d 1).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hkd))
    rw [← hch]
    dsimp only [α, L]
    field_simp [hLn, hfk, hfd, hf0, hchk]
  rw [hLHS]
  have hprodT :
      PowerSeries.subst T
          (2 * PowerSeries.rescale α (PowerSeries.exp ℝ) * (1 + PowerSeries.exp ℝ)⁻¹) =
        2 * MvPowerSeries.formalExp (α • T) * (MvPowerSeries.formalExp T + 1)⁻¹ := by
    have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [← PowerSeries.coe_substAlgHom hsubT, map_mul, map_mul, PowerSeries.coe_substAlgHom hsubT,
      hC2, PowerSeries.subst_C, ← map_ofNat (MvPowerSeries.C (σ := Fin 2)) 2,
      subst_X0_exp_rescale, subst_X0_one_add_exp_inv]
  rw [hprodT, hneg1, ← hinv_rel, MvPowerSeries.formalExp_add hT0 hU0]
  change MvPowerSeries.formalExp (β • U) *
      ((2 * MvPowerSeries.formalExp (α • T) * (MvPowerSeries.formalExp T + 1)⁻¹) *
        (MvPowerSeries.formalExp U * (1 - MvPowerSeries.formalExp (-T)) *
          (MvPowerSeries.formalExp T *
            (MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
              (MvPowerSeries.formalExp T * MvPowerSeries.formalExp U))⁻¹))) =
    2 * MvPowerSeries.formalExp (β • U) * MvPowerSeries.formalExp (α • T) *
      (MvPowerSeries.formalExp T * MvPowerSeries.formalExp U) *
      (1 - MvPowerSeries.formalExp (-T)) * (MvPowerSeries.formalExp T + 1)⁻¹ *
      (MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
        MvPowerSeries.formalExp T * MvPowerSeries.formalExp U)⁻¹
  ring

end SymPolyEulerDoubleGF

/-! ### Explicit Alternating-Series Counterexample and Repaired Formula (Theorem 2.8) -/

section SymPolyEulerExplicit

/-- Counterexample showing non-summability of the inner alternating `i`-series in Theorem 2.8
(line 267 of `main.tex`) at
`n = 1, l = 0, x = 0, a = 1, b = e, c = e`: the `i`-th summand equals `(-1 : ℝ) ^ i`, which
does not converge to `0`. -/
theorem symPolyEuler_paper_not_summable :
    ¬ Summable (fun i : ℕ ↦
      (-1 : ℝ) ^ i *
        (((0 * Real.log (Real.exp 1) + ((i : ℝ) + 2) * Real.log 1 +
            ((i : ℝ) + 1) * Real.log (Real.exp 1)) ^ 1 -
          (0 * Real.log (Real.exp 1) + ((i : ℝ) + 1) * Real.log 1 +
            (i : ℝ) * Real.log (Real.exp 1)) ^ 1) /
          (Real.log 1 + Real.log (Real.exp 1)) ^ 1)) := by
  intro hs
  have ht : Filter.Tendsto (fun i : ℕ ↦ (-1 : ℝ) ^ i) Filter.atTop (nhds 0) := by
    have h := hs.tendsto_atTop_zero
    refine h.congr fun i ↦ ?_
    simp [Real.log_one, Real.log_exp]
  have hnorm : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa using ht.norm
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  norm_num at hne

/-- Counterexample refuting the unguarded `tsum` form of Theorem 2.8 (lines 267–268 of
`main.tex`) under Lean's totalized `tsum`: at
`n = 1, m = 0, x = 0, y = 0, a = 1, b = e, c = e`, `D_1^{(0)}(0, 0; 1, e, e) = 1`, whereas the
paper's `tsum` formula evaluates to `0` (the `l = 0` inner `i`-sum diverges and evaluates to `0`
under `tsum`, while the `l = 1` inner `i`-sum has identically zero summands). -/
theorem symPolyEuler_paper_tsum_ne :
    symPolyEuler 0 1 0 0 1 (Real.exp 1) (Real.exp 1) ≠
      2 * ∑' j : ℕ, ((j.factorial : ℝ) ^ 2) *
        (∑ l ∈ Finset.range 2,
          (∑' i : ℕ, (-1 : ℝ) ^ i *
            (((0 * Real.log (Real.exp 1) + ((i : ℝ) + 2) * Real.log 1 +
                ((i : ℝ) + 1) * Real.log (Real.exp 1)) ^ (1 - l) -
              (0 * Real.log (Real.exp 1) + ((i : ℝ) + 1) * Real.log 1 +
                (i : ℝ) * Real.log (Real.exp 1)) ^ (1 - l)) /
              (Real.log 1 + Real.log (Real.exp 1)) ^ (1 - l))) *
            ((1 : ℕ).choose l : ℝ) * (Nat.stirlingSecond l j : ℝ)) *
        (∑ r ∈ Finset.range 1,
          ((0 * Real.log (Real.exp 1) + 2 * Real.log 1 + Real.log (Real.exp 1)) /
            (Real.log 1 + Real.log (Real.exp 1))) ^ (0 - r) *
            ((0 : ℕ).choose r : ℝ) * (Nat.stirlingSecond r j : ℝ)) := by
  have hLHS : symPolyEuler 0 1 0 0 1 (Real.exp 1) (Real.exp 1) = 1 := by
    rw [symPolyEuler_def]
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Int.natCast_zero,
      neg_zero, Nat.sub_self, pow_zero, mul_one, genPolyEuler_one_exp_exp, polyEuler_zero_one,
      Real.log_one, Real.log_exp, zero_add, pow_one, div_self one_ne_zero]
  have hL0 :
      (∑' i : ℕ, (-1 : ℝ) ^ i *
        (((0 * Real.log (Real.exp 1) + ((i : ℝ) + 2) * Real.log 1 +
            ((i : ℝ) + 1) * Real.log (Real.exp 1)) ^ 1 -
          (0 * Real.log (Real.exp 1) + ((i : ℝ) + 1) * Real.log 1 +
            (i : ℝ) * Real.log (Real.exp 1)) ^ 1) /
          (Real.log 1 + Real.log (Real.exp 1)) ^ 1)) = 0 :=
    tsum_eq_zero_of_not_summable symPolyEuler_paper_not_summable
  have hL1 :
      (∑' i : ℕ, (-1 : ℝ) ^ i *
        (((0 * Real.log (Real.exp 1) + ((i : ℝ) + 2) * Real.log 1 +
            ((i : ℝ) + 1) * Real.log (Real.exp 1)) ^ 0 -
          (0 * Real.log (Real.exp 1) + ((i : ℝ) + 1) * Real.log 1 +
            (i : ℝ) * Real.log (Real.exp 1)) ^ 0) /
          (Real.log 1 + Real.log (Real.exp 1)) ^ 0)) = 0 := by
    simp only [pow_zero, sub_self, zero_div, mul_zero, tsum_zero]
  have hterm0 : ∀ j : ℕ,
      (j.factorial : ℝ) ^ 2 *
        (∑ l ∈ Finset.range 2,
          (∑' i : ℕ, (-1 : ℝ) ^ i *
            (((0 * Real.log (Real.exp 1) + ((i : ℝ) + 2) * Real.log 1 +
                ((i : ℝ) + 1) * Real.log (Real.exp 1)) ^ (1 - l) -
              (0 * Real.log (Real.exp 1) + ((i : ℝ) + 1) * Real.log 1 +
                (i : ℝ) * Real.log (Real.exp 1)) ^ (1 - l)) /
              (Real.log 1 + Real.log (Real.exp 1)) ^ (1 - l))) *
            ((1 : ℕ).choose l : ℝ) * (Nat.stirlingSecond l j : ℝ)) *
        (∑ r ∈ Finset.range 1,
          ((0 * Real.log (Real.exp 1) + 2 * Real.log 1 + Real.log (Real.exp 1)) /
            (Real.log 1 + Real.log (Real.exp 1))) ^ (0 - r) *
            ((0 : ℕ).choose r : ℝ) * (Nat.stirlingSecond r j : ℝ)) = 0 := fun j ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hL0, hL1]
    ring
  rw [hLHS]
  simp_rw [hterm0, tsum_zero, mul_zero, ne_eq, one_ne_zero, not_false_eq_true]

private lemma one_add_exp_inv_eq_half_geom (q : ℕ) :
    PowerSeries.coeff q ((1 + PowerSeries.exp ℝ)⁻¹) =
      PowerSeries.coeff q
        ((1 / 2 : ℝ) • ∑ s ∈ Finset.range (q + 1),
          (-1 / 2 : ℝ) ^ s • (PowerSeries.exp ℝ - 1) ^ s) := by
  have hc1 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
  have hc_sub : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
  let S : ℝ⟦X⟧ :=
    (1 / 2 : ℝ) • ∑ s ∈ Finset.range (q + 1), (-1 / 2 : ℝ) ^ s • (PowerSeries.exp ℝ - 1) ^ s
  have hmul :
      S * (1 + PowerSeries.exp ℝ) =
        1 - (-1 / 2 : ℝ) ^ (q + 1) • (PowerSeries.exp ℝ - 1) ^ (q + 1) := by
    have hsplit : (1 + PowerSeries.exp ℝ : ℝ⟦X⟧) = 2 + (PowerSeries.exp ℝ - 1) := by ring
    have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    have htwo : S * (2 : ℝ⟦X⟧) =
        ∑ s ∈ Finset.range (q + 1), (-1 / 2 : ℝ) ^ s • (PowerSeries.exp ℝ - 1) ^ s := by
      dsimp only [S]
      rw [PowerSeries.smul_eq_C_mul, h2, mul_comm _ (PowerSeries.C (2 : ℝ)), ← mul_assoc, ← map_mul]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1, map_one, one_mul]
    have hsub : S * (PowerSeries.exp ℝ - 1) =
        ∑ s ∈ Finset.range (q + 1),
          -((-1 / 2 : ℝ) ^ (s + 1) • (PowerSeries.exp ℝ - 1) ^ (s + 1)) := by
      dsimp only [S]
      rw [PowerSeries.smul_eq_C_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, pow_succ, pow_succ]
      have hC :
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C ((-1 / 2 : ℝ) ^ s) =
            -PowerSeries.C ((-1 / 2 : ℝ) ^ s * (-1 / 2 : ℝ)) := by
        rw [← map_mul, ← map_neg]; congr 1; ring
      calc
        PowerSeries.C (1 / 2 : ℝ) *
            (PowerSeries.C ((-1 / 2 : ℝ) ^ s) * (PowerSeries.exp ℝ - 1) ^ s *
              (PowerSeries.exp ℝ - 1))
          = (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C ((-1 / 2 : ℝ) ^ s)) *
              ((PowerSeries.exp ℝ - 1) ^ s * (PowerSeries.exp ℝ - 1)) := by ring
        _ = -(PowerSeries.C ((-1 / 2 : ℝ) ^ s * (-1 / 2 : ℝ)) *
              ((PowerSeries.exp ℝ - 1) ^ s * (PowerSeries.exp ℝ - 1))) := by rw [hC]; ring
    rw [hsplit, mul_add, htwo, hsub, ← Finset.sum_add_distrib]
    have htel := Finset.sum_range_sub'
      (fun s ↦ (-1 / 2 : ℝ) ^ s • (PowerSeries.exp ℝ - 1) ^ s) (q + 1)
    have hp0 : (-1 / 2 : ℝ) ^ 0 • (PowerSeries.exp ℝ - 1) ^ 0 = (1 : ℝ⟦X⟧) := by simp
    simp_rw [← sub_eq_add_neg] at *
    rw [htel, hp0]
  have hcoeff : ∀ s ≤ q, PowerSeries.coeff s S =
      PowerSeries.coeff s ((1 + PowerSeries.exp ℝ)⁻¹) := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      have hprod : PowerSeries.coeff s (S * (1 + PowerSeries.exp ℝ)) =
          PowerSeries.coeff s (1 : ℝ⟦X⟧) := by
        rw [hmul, map_sub, PowerSeries.coeff_smul,
          coeff_pow_eq_zero_of_constantCoeff_eq_zero hc_sub (q + 1) s (by omega),
          smul_zero, sub_zero]
      have hinv := congrArg (PowerSeries.coeff s) (PowerSeries.inv_mul_cancel _ hc1)
      rw [← hinv] at hprod
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        map_add, map_one, PowerSeries.constantCoeff_exp] at hprod
      have hrest :
          ∑ k ∈ Finset.range s,
            PowerSeries.coeff k S * PowerSeries.coeff (s - k) (1 + PowerSeries.exp ℝ) =
          ∑ k ∈ Finset.range s,
            PowerSeries.coeff k ((1 + PowerSeries.exp ℝ)⁻¹) *
              PowerSeries.coeff (s - k) (1 + PowerSeries.exp ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hks : k < s := Finset.mem_range.mp hk
        rw [ih k hks (le_trans (le_of_lt hks) hs)]
      rw [hrest] at hprod
      linarith
  exact (hcoeff q le_rfl).symm

private lemma coeff_subst_X0_mul_subst_X1 (f g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) :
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
  · rw [coeff_univar_embed_X0, hX1]; simp [p0]
  · intro p hp hne
    rw [coeff_univar_embed_X0, hX1]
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

private lemma subst_X1_exp_rescale (c : ℝ) :
    PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.X 1
  rw [MvPowerSeries.formalExp_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hsub,
    PowerSeries.subst_smul hsub, PowerSeries.subst_X hsub]

private lemma one_sub_W_inv_trunc (N : ℕ) (d : Fin 2 →₀ ℕ) (hd0 : d 0 ≤ N) (hd1 : d 1 ≤ N) :
    MvPowerSeries.coeff d
      ((1 - (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) *
        (MvPowerSeries.formalExp (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1))⁻¹) =
      ∑ j ∈ Finset.range (min (d 0) (d 1) + 1),
        MvPowerSeries.coeff d
          ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) ^
              j *
            (MvPowerSeries.formalExp (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) - 1) ^
              j) := by
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  let A : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.formalExp T - 1
  let B : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.formalExp U - 1
  let W : MvPowerSeries (Fin 2) ℝ := A * B
  have hT0 : MvPowerSeries.constantCoeff T = 0 := by simp [T]
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by simp [U]
  have hcA : MvPowerSeries.constantCoeff A = 0 := by
    simp [A, MvPowerSeries.constantCoeff_formalExp hT0]
  have hcB : MvPowerSeries.constantCoeff B = 0 := by
    simp [B, MvPowerSeries.constantCoeff_formalExp hU0]
  have hcW : MvPowerSeries.constantCoeff W = 0 := by simp [W, hcA, hcB]
  have hc1W : MvPowerSeries.constantCoeff (1 - W) ≠ 0 := by simp [hcW]
  have hsub_exp : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
  have hA_eq : A = PowerSeries.subst T (PowerSeries.exp ℝ - 1) := by
    have hsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
    rw [← PowerSeries.coe_substAlgHom hsub, map_sub, map_one, PowerSeries.coe_substAlgHom hsub,
      ← MvPowerSeries.formalExp_def]
  have hB_eq : B = PowerSeries.subst U (PowerSeries.exp ℝ - 1) := by
    have hsub : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
    rw [← PowerSeries.coe_substAlgHom hsub, map_sub, map_one, PowerSeries.coe_substAlgHom hsub,
      ← MvPowerSeries.formalExp_def]
  have hW_pow : ∀ j : ℕ, ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (W ^ j) =
        PowerSeries.coeff (e 0) ((PowerSeries.exp ℝ - 1) ^ j) *
          PowerSeries.coeff (e 1) ((PowerSeries.exp ℝ - 1) ^ j) := by
    intro j e
    have hpow : W ^ j = PowerSeries.subst T ((PowerSeries.exp ℝ - 1) ^ j) *
        PowerSeries.subst U ((PowerSeries.exp ℝ - 1) ^ j) := by
      have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
      have hsubU : PowerSeries.HasSubst U := PowerSeries.HasSubst.X 1
      dsimp only [W]
      rw [mul_pow, hA_eq, hB_eq, PowerSeries.subst_pow hsubT, PowerSeries.subst_pow hsubU]
    rw [hpow, coeff_subst_X0_mul_subst_X1]
  have hvanish : ∀ (j : ℕ) (e : Fin 2 →₀ ℕ), min (e 0) (e 1) < j →
      MvPowerSeries.coeff e (W ^ j) = 0 := by
    intro j e hj
    rw [hW_pow]
    rcases min_lt_iff.mp hj with h0 | h1
    · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_exp j (e 0) h0, zero_mul]
    · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_exp j (e 1) h1, mul_zero]
  let S : MvPowerSeries (Fin 2) ℝ := ∑ j ∈ Finset.range (2 * N + 1), W ^ j
  have hmul : S * (1 - W) = 1 - W ^ (2 * N + 1) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [mul_sub, mul_one, ← pow_succ]
    have htel := Finset.sum_range_sub' (fun j ↦ W ^ j) (2 * N + 1)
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
          exact hp2ne (by ext i; fin_cases i <;> simp [h0, h1])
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
  refine Finset.sum_subset_zero_on_sdiff hsub (fun j hj ↦ ?_) (fun _ _ ↦ by
    dsimp only [W]; rw [mul_pow])
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
  exact hvanish j d (by omega)

private lemma factorial_mul_coeff_sym_T (n j : ℕ) (x a b c : ℝ)
    (hlog : Real.log a + Real.log b ≠ 0) :
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        (PowerSeries.rescale ((x * Real.log c + Real.log a) / (Real.log a + Real.log b) + 1)
            (PowerSeries.exp ℝ) *
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
          (PowerSeries.exp ℝ - 1) ^ j) =
      (j.factorial : ℝ) * (1 / 2 : ℝ) *
        ∑ l ∈ Finset.range (n + 1),
          (∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q *
            ∑ i ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - i) * (q.choose i : ℝ) *
              (((x * Real.log c + ((i : ℝ) + 2) * Real.log a +
                  ((i : ℝ) + 1) * Real.log b) ^ (n - l) -
                (x * Real.log c + ((i : ℝ) + 1) * Real.log a +
                  (i : ℝ) * Real.log b) ^ (n - l)) /
                (Real.log a + Real.log b) ^ (n - l))) *
            (n.choose l : ℝ) * (Nat.stirlingSecond l j : ℝ) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let K : ℝ⟦X⟧ :=
    PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
      (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))
  let G : ℝ⟦X⟧ := K * (1 + PowerSeries.exp ℝ)⁻¹
  change (n.factorial : ℝ) * PowerSeries.coeff n (G * (PowerSeries.exp ℝ - 1) ^ j) = _
  rw [factorial_mul_coeff_mul, ← Finset.sum_range_reflect]
  have hrefl :
      (∑ i ∈ Finset.range (n + 1),
        (n.choose (n + 1 - 1 - i) : ℝ) *
          (((n + 1 - 1 - i).factorial : ℝ) * PowerSeries.coeff (n + 1 - 1 - i) G) *
          (((n - (n + 1 - 1 - i)).factorial : ℝ) *
            PowerSeries.coeff (n - (n + 1 - 1 - i)) ((PowerSeries.exp ℝ - 1) ^ j))) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose (n - l) : ℝ) * (((n - l).factorial : ℝ) * PowerSeries.coeff (n - l) G) *
          ((l.factorial : ℝ) * PowerSeries.coeff l ((PowerSeries.exp ℝ - 1) ^ j)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hln]
  rw [hrefl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Nat.choose_symm hln, factorial_mul_coeff_exp_sub_one_pow j l]
  let S : ℝ⟦X⟧ :=
    (1 / 2 : ℝ) • ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q • (PowerSeries.exp ℝ - 1) ^ q
  have hGS : PowerSeries.coeff (n - l) G = PowerSeries.coeff (n - l) (K * S) := by
    change PowerSeries.coeff (n - l) (K * (1 + PowerSeries.exp ℝ)⁻¹) = _
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := by rw [Finset.mem_antidiagonal] at hp; omega
    have hc_sub : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
    have hS_trunc : PowerSeries.coeff p.2 S =
        PowerSeries.coeff p.2 ((1 / 2 : ℝ) • ∑ q ∈ Finset.range (p.2 + 1),
          (-1 / 2 : ℝ) ^ q • (PowerSeries.exp ℝ - 1) ^ q) := by
      dsimp only [S]
      simp only [PowerSeries.coeff_smul, smul_eq_mul, map_sum]
      congr 1
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun q _ hq ↦ ?_
      have hlt : p.2 < q := by rw [Finset.mem_range] at hq; omega
      rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hc_sub q p.2 hlt, mul_zero]
    rw [← one_add_exp_inv_eq_half_geom p.2] at hS_trunc
    rw [hS_trunc]
  have hKS :
      ((n - l).factorial : ℝ) * PowerSeries.coeff (n - l) (K * S) =
        (1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q *
          ∑ i ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - i) * (q.choose i : ℝ) *
            (((x * Real.log c + ((i : ℝ) + 2) * Real.log a +
                ((i : ℝ) + 1) * Real.log b) ^ (n - l) -
              (x * Real.log c + ((i : ℝ) + 1) * Real.log a +
                (i : ℝ) * Real.log b) ^ (n - l)) /
              L ^ (n - l)) := by
    have hS_bin : S = (1 / 2 : ℝ) • ∑ q ∈ Finset.range (n + 1),
        (-1 / 2 : ℝ) ^ q • ∑ i ∈ Finset.range (q + 1),
          PowerSeries.C ((-1 : ℝ) ^ (q - i) * (q.choose i : ℝ)) *
            PowerSeries.rescale (i : ℝ) (PowerSeries.exp ℝ) := by
      dsimp only [S]
      refine congrArg ((1 / 2 : ℝ) • ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
      refine congrArg ((-1 / 2 : ℝ) ^ q • ·) ?_
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.exp_pow_eq_rescale_exp]
      have hC1 : ((-1 : ℝ⟦X⟧) ^ (q - i)) = PowerSeries.C ((-1 : ℝ) ^ (q - i)) := by simp
      have hC2 : (q.choose i : ℝ⟦X⟧) = PowerSeries.C (q.choose i : ℝ) := by simp
      rw [hC1, hC2, map_mul]
      ring
    have hKS_prod :
        K * S = (1 / 2 : ℝ) • ∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q •
          ∑ i ∈ Finset.range (q + 1),
            PowerSeries.C ((-1 : ℝ) ^ (q - i) * (q.choose i : ℝ)) *
              (PowerSeries.rescale (α + 1 + (i : ℝ)) (PowerSeries.exp ℝ) -
                PowerSeries.rescale (α + (i : ℝ)) (PowerSeries.exp ℝ)) := by
      rw [hS_bin, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [K]
      have h1 : PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) =
          PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) -
            PowerSeries.rescale α (PowerSeries.exp ℝ) := by
        rw [mul_sub, mul_one, PowerSeries.exp_mul_exp_eq_exp_add]
        have hadd : α + 1 + (-1) = α := by ring
        rw [hadd]
      rw [h1, mul_left_comm, sub_mul, PowerSeries.exp_mul_exp_eq_exp_add,
        PowerSeries.exp_mul_exp_eq_exp_add]
    rw [hKS_prod, PowerSeries.coeff_smul, smul_eq_mul, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    have hfnl : ((n - l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    have hα2 : α + 1 + (i : ℝ) =
        (x * Real.log c + ((i : ℝ) + 2) * Real.log a + ((i : ℝ) + 1) * Real.log b) / L := by
      dsimp only [α, L]
      field_simp [hlog]
      ring
    have hα1 : α + (i : ℝ) =
        (x * Real.log c + ((i : ℝ) + 1) * Real.log a + (i : ℝ) * Real.log b) / L := by
      dsimp only [α, L]
      field_simp [hlog]
      ring
    rw [hα2, hα1]
    simp only [div_pow, map_div₀, map_one, map_natCast]
    field_simp [hfnl, hlog]
  rw [hGS, hKS]
  ring

private lemma factorial_mul_coeff_sym_U (m j : ℕ) (y a b c : ℝ)
    (hlog : Real.log a + Real.log b ≠ 0) :
    (m.factorial : ℝ) *
      PowerSeries.coeff m
        (PowerSeries.rescale ((y * Real.log c + Real.log a) / (Real.log a + Real.log b) + 1)
            (PowerSeries.exp ℝ) *
          (PowerSeries.exp ℝ - 1) ^ j) =
      (j.factorial : ℝ) *
        ∑ r ∈ Finset.range (m + 1),
          ((y * Real.log c + 2 * Real.log a + Real.log b) /
            (Real.log a + Real.log b)) ^ (m - r) *
            (m.choose r : ℝ) * (Nat.stirlingSecond r j : ℝ) := by
  let L : ℝ := Real.log a + Real.log b
  let β : ℝ := (y * Real.log c + Real.log a) / L
  change (m.factorial : ℝ) *
      PowerSeries.coeff m (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) *
        (PowerSeries.exp ℝ - 1) ^ j) = _
  rw [factorial_mul_coeff_mul, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hrm, Nat.choose_symm hrm,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, factorial_mul_coeff_exp_sub_one_pow j r]
  have hfmr : ((m - r).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
  have hβ1 : β + 1 = (y * Real.log c + 2 * Real.log a + Real.log b) / L := by
    dsimp only [β, L]
    field_simp [hlog]
    ring
  rw [hβ1]
  simp only [map_div₀, map_one, map_natCast]
  field_simp [hfmr]
  dsimp only [L]
  ring

/-- **Repaired explicit finite formula for `symPolyEuler`** (Theorem 2.8 of
`main.tex`, replacing the divergent alternating series
`∑_{i=0}^∞ (-1)^i e^{it}` with the finite geometric truncation
`(1 / 2) ∑_{q=0}^n (-1 / 2)^q (e^t - 1)^q` expanded binomially up to degree `n`):
for all `m n : ℕ`, `x y : ℝ`, and `a b c : ℝ` with `Real.log a + Real.log b ≠ 0`,
`D_n^{(m)}(x, y; a, b, c)` equals a finite triple sum with `(j!)^2`, binomial coefficients, and
Stirling numbers of the second kind. -/
theorem symPolyEuler_eq_repaired (m n : ℕ) (x y : ℝ) {a b c : ℝ}
    (hlog : Real.log a + Real.log b ≠ 0) :
    symPolyEuler m n x y a b c =
      ∑ j ∈ Finset.range (min n m + 1), ((j.factorial : ℝ) ^ 2) *
        (∑ l ∈ Finset.range (n + 1),
          (∑ q ∈ Finset.range (n + 1), (-1 / 2 : ℝ) ^ q *
            ∑ i ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - i) * (q.choose i : ℝ) *
              (((x * Real.log c + ((i : ℝ) + 2) * Real.log a +
                  ((i : ℝ) + 1) * Real.log b) ^ (n - l) -
                (x * Real.log c + ((i : ℝ) + 1) * Real.log a +
                  (i : ℝ) * Real.log b) ^ (n - l)) /
                (Real.log a + Real.log b) ^ (n - l))) *
            (n.choose l : ℝ) * (Nat.stirlingSecond l j : ℝ)) *
        (∑ r ∈ Finset.range (m + 1),
          ((y * Real.log c + 2 * Real.log a + Real.log b) /
            (Real.log a + Real.log b)) ^ (m - r) *
            (m.choose r : ℝ) * (Nat.stirlingSecond r j : ℝ)) := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let β : ℝ := (y * Real.log c + Real.log a) / L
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
      symPolyEuler m n x y a b c =
        (n.factorial : ℝ) * (m.factorial : ℝ) *
          MvPowerSeries.coeff d0 (symPolyEulerDoubleSeries x y a b c) := by
    rw [coeff_symPolyEulerDoubleSeries, hd00, hd01]
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hfn, hfm]
  let W : MvPowerSeries (Fin 2) ℝ :=
    (MvPowerSeries.formalExp T - 1) * (MvPowerSeries.formalExp U - 1)
  have hTU : MvPowerSeries.formalExp (T + U) =
      MvPowerSeries.formalExp T * MvPowerSeries.formalExp U :=
    MvPowerSeries.formalExp_add hT0 hU0
  have hden_W :
      MvPowerSeries.formalExp T + MvPowerSeries.formalExp U - MvPowerSeries.formalExp (T + U) =
        1 - W := by
    dsimp only [W]; rw [hTU]; ring
  have hsym_eq :
      symPolyEulerDoubleSeries x y a b c =
        2 * MvPowerSeries.formalExp ((β + 1) • U) *
          (MvPowerSeries.formalExp ((α + 1) • T) * (1 - MvPowerSeries.formalExp (-T)) *
            (MvPowerSeries.formalExp T + 1)⁻¹) *
          (1 - W)⁻¹ := by
    rw [symPolyEulerDoubleSeries_eq x y hlog]
    have hβ1U : MvPowerSeries.formalExp ((β + 1) • U) =
        MvPowerSeries.formalExp (β • U) * MvPowerSeries.formalExp U := by
      have hc1 : MvPowerSeries.constantCoeff (β • U) = 0 := by simp [U]
      rw [add_smul, one_smul, MvPowerSeries.formalExp_add hc1 hU0]
    have hα1T : MvPowerSeries.formalExp ((α + 1) • T) =
        MvPowerSeries.formalExp (α • T) * MvPowerSeries.formalExp T := by
      have hc1 : MvPowerSeries.constantCoeff (α • T) = 0 := by simp [T]
      rw [add_smul, one_smul, MvPowerSeries.formalExp_add hc1 hT0]
    change 2 * MvPowerSeries.formalExp (β • U) * MvPowerSeries.formalExp (α • T) *
        MvPowerSeries.formalExp (T + U) * (1 - MvPowerSeries.formalExp (-T)) *
        (MvPowerSeries.formalExp T + 1)⁻¹ *
        (MvPowerSeries.formalExp T + MvPowerSeries.formalExp U -
          MvPowerSeries.formalExp (T + U))⁻¹ = _
    rw [hden_W, hTU, hβ1U, hα1T]
    ring
  let P_T : MvPowerSeries (Fin 2) ℝ :=
    MvPowerSeries.formalExp ((α + 1) • T) * (1 - MvPowerSeries.formalExp (-T)) *
      (MvPowerSeries.formalExp T + 1)⁻¹
  let P_U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.formalExp ((β + 1) • U)
  have hP_T_univar :
      P_T = PowerSeries.subst T
        (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
          (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹) := by
    dsimp only [P_T]
    rw [← PowerSeries.coe_substAlgHom hsubT]
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom]
    rw [subst_X0_exp_rescale (α + 1), subst_X0_exp_rescale (-1), subst_X0_one_add_exp_inv]
    simp [T]
  have hP_U_univar :
      P_U = PowerSeries.subst U (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ)) := by
    dsimp only [P_U]; exact (subst_X1_exp_rescale (β + 1)).symm
  have hA_univar :
      MvPowerSeries.formalExp T - 1 = PowerSeries.subst T (PowerSeries.exp ℝ - 1) := by
    rw [← PowerSeries.coe_substAlgHom hsubT, map_sub, map_one, PowerSeries.coe_substAlgHom hsubT,
      ← MvPowerSeries.formalExp_def]
  have hB_univar :
      MvPowerSeries.formalExp U - 1 = PowerSeries.subst U (PowerSeries.exp ℝ - 1) := by
    rw [← PowerSeries.coe_substAlgHom hsubU, map_sub, map_one, PowerSeries.coe_substAlgHom hsubU,
      ← MvPowerSeries.formalExp_def]
  have hcoeff_sum :
      MvPowerSeries.coeff d0 (symPolyEulerDoubleSeries x y a b c) =
        2 * ∑ j ∈ Finset.range (min n m + 1),
          PowerSeries.coeff n
            (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
              (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
              (PowerSeries.exp ℝ - 1) ^ j) *
          PowerSeries.coeff m
            (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) * (PowerSeries.exp ℝ - 1) ^ j) := by
    let Q := 2 * P_U * P_T
    have hsym_Q : symPolyEulerDoubleSeries x y a b c = Q * (1 - W)⁻¹ := by
      dsimp only [Q, P_U, P_T]; exact hsym_eq
    have hsplit_Q :
        MvPowerSeries.coeff d0 (Q * (1 - W)⁻¹) =
          ∑ p ∈ Finset.antidiagonal d0,
            MvPowerSeries.coeff p.1 Q *
              ∑ j ∈ Finset.range (min (p.2 0) (p.2 1) + 1),
                MvPowerSeries.coeff p.2
                  ((MvPowerSeries.formalExp T - 1) ^ j *
                    (MvPowerSeries.formalExp U - 1) ^ j) := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp20 : p.2 0 ≤ max n m := by
        have := DFunLike.congr_fun hp 0; simp only [Finsupp.add_apply, hd00] at this; omega
      have hp21 : p.2 1 ≤ max n m := by
        have := DFunLike.congr_fun hp 1; simp only [Finsupp.add_apply, hd01] at this; omega
      rw [one_sub_W_inv_trunc (max n m) p.2 hp20 hp21]
    have hswap :
        (∑ p ∈ Finset.antidiagonal d0,
          MvPowerSeries.coeff p.1 Q *
            ∑ j ∈ Finset.range (min (p.2 0) (p.2 1) + 1),
              MvPowerSeries.coeff p.2
                ((MvPowerSeries.formalExp T - 1) ^ j * (MvPowerSeries.formalExp U - 1) ^ j)) =
          ∑ j ∈ Finset.range (min n m + 1),
            MvPowerSeries.coeff d0 (Q * ((MvPowerSeries.formalExp T - 1) ^ j *
              (MvPowerSeries.formalExp U - 1) ^ j)) := by
      have hterm :
          ∀ p ∈ Finset.antidiagonal d0,
            MvPowerSeries.coeff p.1 Q *
              ∑ j ∈ Finset.range (min (p.2 0) (p.2 1) + 1),
                MvPowerSeries.coeff p.2
                  ((MvPowerSeries.formalExp T - 1) ^ j * (MvPowerSeries.formalExp U - 1) ^ j) =
              ∑ j ∈ Finset.range (min n m + 1),
                MvPowerSeries.coeff p.1 Q *
                  MvPowerSeries.coeff p.2
                    ((MvPowerSeries.formalExp T - 1) ^ j *
                      (MvPowerSeries.formalExp U - 1) ^ j) := by
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have hle : min (p.2 0) (p.2 1) ≤ min n m := by
          have h0 := DFunLike.congr_fun hp 0
          have h1 := DFunLike.congr_fun hp 1
          simp only [Finsupp.add_apply, hd00, hd01] at h0 h1
          omega
        rw [Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun j _ hj ↦ ?_
        have hjlt : min (p.2 0) (p.2 1) < j := by rw [Finset.mem_range] at hj; omega
        rw [hA_univar, hB_univar, ← PowerSeries.subst_pow hsubT, ← PowerSeries.subst_pow hsubU,
          coeff_subst_X0_mul_subst_X1]
        have hsub_exp : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
        rcases min_lt_iff.mp hjlt with h0 | h1
        · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_exp j (p.2 0) h0, zero_mul, mul_zero]
        · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hsub_exp j (p.2 1) h1, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPowerSeries.coeff_mul]
    rw [hsym_Q, hsplit_Q, hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hQ_prod :
        Q * ((MvPowerSeries.formalExp T - 1) ^ j * (MvPowerSeries.formalExp U - 1) ^ j) =
          (2 : MvPowerSeries (Fin 2) ℝ) *
            (PowerSeries.subst T
              (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
                (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
                (PowerSeries.exp ℝ - 1) ^ j) *
              PowerSeries.subst U
                (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) *
                  (PowerSeries.exp ℝ - 1) ^ j)) := by
      dsimp only [Q]
      have hsubstT :
          PowerSeries.subst T
              (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
                (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
                (PowerSeries.exp ℝ - 1) ^ j) =
            P_T * (MvPowerSeries.formalExp T - 1) ^ j := by
        rw [PowerSeries.subst_mul hsubT, PowerSeries.subst_pow hsubT, ← hP_T_univar, ← hA_univar]
      have hsubstU :
          PowerSeries.subst U
              (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) * (PowerSeries.exp ℝ - 1) ^ j) =
            P_U * (MvPowerSeries.formalExp U - 1) ^ j := by
        rw [PowerSeries.subst_mul hsubU, PowerSeries.subst_pow hsubU, ← hP_U_univar, ← hB_univar]
      rw [hsubstT, hsubstU]
      ring
    rw [hQ_prod]
    have hC2 : (2 : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C 2 :=
      (map_ofNat MvPowerSeries.C 2).symm
    rw [hC2, MvPowerSeries.coeff_C_mul, coeff_subst_X0_mul_subst_X1, hd00, hd01]
  rw [hLHS, hcoeff_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul_j :
      (n.factorial : ℝ) * (m.factorial : ℝ) *
        (2 * (PowerSeries.coeff n
          (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
            (PowerSeries.exp ℝ - 1) ^ j) *
          PowerSeries.coeff m
            (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) * (PowerSeries.exp ℝ - 1) ^ j))) =
        2 * (((n.factorial : ℝ) * PowerSeries.coeff n
          (PowerSeries.rescale (α + 1) (PowerSeries.exp ℝ) *
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) * (1 + PowerSeries.exp ℝ)⁻¹ *
            (PowerSeries.exp ℝ - 1) ^ j)) *
          ((m.factorial : ℝ) * PowerSeries.coeff m
            (PowerSeries.rescale (β + 1) (PowerSeries.exp ℝ) * (PowerSeries.exp ℝ - 1) ^ j))) := by
    ring
  rw [hmul_j, factorial_mul_coeff_sym_T n j x a b c hlog,
    factorial_mul_coeff_sym_U m j y a b c hlog]
  ring

end SymPolyEulerExplicit

end Papers.arxiv_1401_6271


