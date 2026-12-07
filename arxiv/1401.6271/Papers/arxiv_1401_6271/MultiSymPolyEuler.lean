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

public import Papers.arxiv_1401_6271.SymPolyEuler
public import Papers.arxiv_1401_6271.MultiPolyEuler

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Generalized Multi Poly-Euler Polynomials

This module formalizes Definition 3.5, Theorem 3.6, and the divergence counterexamples for
Theorem 3.7 of Section 3 of Hassan Jolany and Roberto B. Corcino, *More Properties on Multi
Poly-Euler Polynomials* (`arXiv:1401.6271v3`):

- Definition 3.5 (Eq. (18)): symmetrized generalized multi poly-Euler polynomials
  `multiSymPolyEuler r' m n x y a b c` (`𝒟_n^{(m)}(x, y; a, b, c)` of order `r = r' + 1`) and
  their specialization `multiSymPolyEuler_one` (`r = 2`, i.e. `r' = 1`) to `symPolyEuler`.
- Theorem 3.6 (Eq. (19)): double exponential generating function `multiSymPolyEulerDoubleSeries_eq`
  in `MvPowerSeries (Fin 2) ℝ` (and counterexample
  `multiSymPolyEulerDoubleSeries_paper_counterexample`).
- Theorem 3.7 (lines 489–497): non-summability (`multiSymPolyEuler_paper_not_summable`) and
  concrete numerical counterexample (`multiSymPolyEuler_paper_tsum_ne`) against the divergent
  alternating series `(∑_{n ≥ 0} (-1)^n e^{nt})^{r-1}` in the paper's explicit formula (the exact
  finite explicit formula `multiSymPolyEuler_eq_repaired` is proved in
  `Papers.«arxiv-1401.6271».MultiSymPolyEulerExplicit`).

## Main declarations

- `Papers.«arxiv-1401.6271».multiSymPolyEuler`: symmetrized generalized multi poly-Euler
  polynomials `𝒟_n^{(m)}(x, y; a, b, c)` of order `r = r' + 1`.
- `Papers.«arxiv-1401.6271».multiSymPolyEuler_one`: specialization `r' = 1` (`r = 2`) to
  `symPolyEuler`.
- `Papers.«arxiv-1401.6271».multiSymPolyEulerDoubleSeries_eq`,
  `Papers.«arxiv-1401.6271».multiSymPolyEulerDoubleSeries_paper_counterexample`: repaired double
  exponential generating function in `MvPowerSeries (Fin 2) ℝ` and counterexample to the extra
  `r - 1` factor on `x ln c`.
- `Papers.«arxiv-1401.6271».multiSymPolyEuler_paper_not_summable`,
  `Papers.«arxiv-1401.6271».multiSymPolyEuler_paper_tsum_ne`: non-summability and counterexample
  for the unguarded `tsum` formula in Theorem 3.7. (See
  `Papers.«arxiv-1401.6271».MultiSymPolyEulerExplicit` for `multiSymPolyEuler_eq_repaired`.)

## Source correspondence

Corresponds to Section 3 (Definition 3.5, Theorem 3.6, and Theorem 3.7 counterexamples) of
`main.tex` (`arXiv:1401.6271v3`):
- Definition 3.5 (Eq. (18), lines 396–401) and Remark (line 445): `multiSymPolyEuler`,
  `multiSymPolyEuler_one`.
- Theorem 3.6 (Eq. (19), lines 406–442): `multiSymPolyEulerDoubleSeries_eq`,
  `multiSymPolyEulerDoubleSeries_paper_counterexample`.
- Theorem 3.7 (lines 489–497): `multiSymPolyEuler_paper_not_summable`,
  `multiSymPolyEuler_paper_tsum_ne` (`multiSymPolyEuler_eq_repaired` is proved in
  `MultiSymPolyEulerExplicit.lean`).

## Formalization notes

1. In Theorem 3.7 (lines 489–497 of `main.tex`), `(1 + e^t)^{-(r-1)}`
   is expanded via the divergent series `(∑_{n=0}^∞ (-1)^n e^{nt})^{r-1}`, so the inner `q`-series
   fails to converge (and evaluates to `0` under Lean's totalized `tsum` at `r = 2, m = 0, n = 1,
   x = y = 0, a = 1, b = e, c = e`, whereas `𝒟_1^{(0)} = 1`). In addition, lines 451, 464–469,
   484, and 495 write the negative-binomial coefficient `C(r - 2 + q, q)` as the `r`-independent
   expression `(∏_{j=0}^{q-2} (q + 1 + j)) / (q - 1)!` (colliding with outer index `j`, with
   undefined `(-1)!` at `q = 0`), lines 479–491 drop the overall factor `2` and the binomial
   coefficient `C(m, l)`, line 461 drops the `e^{(r-1)t}` factor (losing `(r - 1)(ln a + ln b)` in
   the `t`-exponent), and the `t`-exponent inherits `(r - 1)^2 x ln c` from Theorem 3.6.
   Truncating both `(1 + e^T)^{-r'}` and `(1 - (e^T - 1)(e^{iU} - 1))⁻¹` yields the exact finite
   formula `multiSymPolyEuler_eq_repaired` in `MultiSymPolyEulerExplicit.lean`.
-/

public section

namespace Papers.arxiv_1401_6271

open Finset
open scoped PowerSeries

/-! ### Definition 3.5 and Specialization to `symPolyEuler` -/

section MultiSymPolyEulerDef

/-- Symmetrized generalized multi poly-Euler polynomials `𝒟_n^{(m)}(x, y; a, b, c)` of order
`r = r' + 1` (Definition 3.5 / Eq. (18) of `main.tex`),
for `r' m n : ℕ` and `x y a b c : ℝ`:
`∑_{k₀ + … + k_{r'} = m} C(m; k₀, …, k_{r'}) ·`
`(E_n^{(-k₀, …, -k_{r'-1})}(x; a, b, c) / (ln a + ln b)^n) ·`
`(((r' y ln c + ln a) / (ln a + ln b))^{k_{r'}})`. -/
noncomputable def multiSymPolyEuler (r' m n : ℕ) (x y a b c : ℝ) : ℝ :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) m,
    (Nat.multinomial (Finset.univ : Finset (Fin (r' + 1))) k : ℝ) *
      (multiGenPolyEuler (fun i : Fin r' ↦ -(k (Fin.castSucc i) : ℤ)) n x a b c /
        (Real.log a + Real.log b) ^ n) *
      (((r' : ℝ) * y * Real.log c + Real.log a) /
        (Real.log a + Real.log b)) ^ (k (Fin.last r'))

/-- Explicit defining formula for `multiSymPolyEuler`. -/
theorem multiSymPolyEuler_def (r' m n : ℕ) (x y a b c : ℝ) :
    multiSymPolyEuler r' m n x y a b c =
      ∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) m,
        (Nat.multinomial (Finset.univ : Finset (Fin (r' + 1))) k : ℝ) *
          (multiGenPolyEuler (fun i : Fin r' ↦ -(k (Fin.castSucc i) : ℤ)) n x a b c /
            (Real.log a + Real.log b) ^ n) *
          (((r' : ℝ) * y * Real.log c + Real.log a) /
            (Real.log a + Real.log b)) ^ (k (Fin.last r')) := by
  unfold multiSymPolyEuler; rfl

/-- At order `r = 2` (`r' = 1`, where the multiple polylogarithm has `r - 1 = 1` index; note that
`main.tex` line 445 writes "`r = 1`" by an off-by-one slip for
`r - 1 = 1`), `multiSymPolyEuler 1` coincides with the two-variable symmetrized generalized
poly-Euler polynomial `symPolyEuler`. -/
theorem multiSymPolyEuler_one (m n : ℕ) (x y a b c : ℝ) :
    multiSymPolyEuler 1 m n x y a b c = symPolyEuler m n x y a b c := by
  rw [multiSymPolyEuler_def, symPolyEuler_def]
  change (∑ k ∈ Finset.Nat.antidiagonalTuple (1 + 1) m,
      (Nat.multinomial (Finset.univ : Finset (Fin 2)) k : ℝ) *
        (multiGenPolyEuler (fun i : Fin 1 ↦ -(k (Fin.castSucc i) : ℤ)) n x a b c /
          (Real.log a + Real.log b) ^ n) *
        ((((1 : ℕ) : ℝ) * y * Real.log c + Real.log a) /
          (Real.log a + Real.log b)) ^ (k (Fin.last 1))) =
    1 / (Real.log a + Real.log b) ^ n *
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * genPolyEuler (-(j : ℤ)) n x a b c *
          ((y * Real.log c + Real.log a) / (Real.log a + Real.log b)) ^ (m - j)
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun k : Fin 2 → ℕ ↦ k 0)
    (fun j : ℕ ↦ (![j, m - j] : Fin 2 → ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hk
    rw [Finset.mem_range]; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
    simp; omega
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hk
    ext i; fin_cases i <;> simp; omega
  · intro j _; simp
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_two] at hk
    have hmult :
        Nat.multinomial (Finset.univ : Finset (Fin 2)) k = m.choose (k 0) := by
      have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) k
      rw [Fin.sum_univ_two, hk, Fin.prod_univ_two] at hspec
      have hch := Nat.choose_mul_factorial_mul_factorial (show k 0 ≤ m by omega)
      have hk1 : m - k 0 = k 1 := by omega
      rw [hk1, mul_assoc, mul_comm (m.choose (k 0))] at hch
      have hne : (k 0).factorial * (k 1).factorial ≠ 0 :=
        Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hne) (hspec.trans hch.symm)
    have hlast : k (Fin.last 1) = m - k 0 := by
      change k 1 = m - k 0; omega
    have hgen :
        multiGenPolyEuler (fun i : Fin 1 ↦ -(k (Fin.castSucc i) : ℤ)) n x a b c =
          genPolyEuler (-(k 0 : ℤ)) n x a b c := by
      rw [multiGenPolyEuler_one]; rfl
    rw [hmult, hlast, hgen]
    simp only [Nat.cast_one, one_mul]
    ring

/-- Double exponential generating function
`∑_{n, m ≥ 0} 𝒟_n^{(m)}(x, y; a, b, c) T^n U^m / (n! m!)` in `MvPowerSeries (Fin 2) ℝ`. -/
noncomputable def multiSymPolyEulerDoubleSeries (r' : ℕ) (x y a b c : ℝ) :
    MvPowerSeries (Fin 2) ℝ :=
  fun d : Fin 2 →₀ ℕ ↦
    multiSymPolyEuler r' (d 1) (d 0) x y a b c /
      (((d 0).factorial : ℝ) * ((d 1).factorial : ℝ))

/-- Coefficient extraction for `multiSymPolyEulerDoubleSeries`. -/
@[simp]
theorem coeff_multiSymPolyEulerDoubleSeries (r' : ℕ) (x y a b c : ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (multiSymPolyEulerDoubleSeries r' x y a b c) =
      multiSymPolyEuler r' (d 1) (d 0) x y a b c /
        (((d 0).factorial : ℝ) * ((d 1).factorial : ℝ)) := by
  rw [MvPowerSeries.coeff_apply]; unfold multiSymPolyEulerDoubleSeries; rfl

end MultiSymPolyEulerDef

/-! ### Double Generating Function Helpers and Theorem 3.6 -/

section MultiSymPolyEulerDoubleGF

private lemma coeff_univar_embed_X0_multi (g : ℝ⟦X⟧) (d : Fin 2 →₀ ℕ) :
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

private lemma coeff_formalExp_smul_X1_multi (c : ℝ) (e : Fin 2 →₀ ℕ) :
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

private lemma coeff_formalExp_X1_mul_bivar_multi (c : ℝ) (F : MvPowerSeries (Fin 2) ℝ)
    (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.formalExp (c • MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) * F) =
      ∑ s ∈ Finset.range (d 1 + 1),
        (c ^ (d 1 - s) / ((d 1 - s).factorial : ℝ)) *
          MvPowerSeries.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 s) F := by
  rw [MvPowerSeries.coeff_mul]
  let g : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun s ↦
    (Finsupp.single 1 (d 1 - s), Finsupp.single 0 (d 0) + Finsupp.single 1 s)
  have hmem : ∀ s ∈ Finset.range (d 1 + 1), g s ∈ Finset.antidiagonal d := fun s hs ↦ by
    have hsd : s ≤ d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp [g, Nat.sub_add_cancel hsd]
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
    rw [coeff_formalExp_smul_X1_multi]
    split_ifs with hp1
    · exfalso; apply hnot
      rw [Finset.mem_antidiagonal] at hp
      have hp10 : p.1 0 = 0 := by rw [hp1]; simp
      have hp11 : p.1 1 ≤ d 1 := by
        have := DFunLike.congr_fun hp 1; simp only [Finsupp.add_apply] at this; omega
      have hs_le : d 1 - p.1 1 ≤ d 1 := Nat.sub_le _ _
      rw [Finset.mem_image]
      refine ⟨d 1 - p.1 1, Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le), ?_⟩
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
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_formalExp_smul_X1_multi]
    simp [g]
  · intro a _ b _ hab
    have := DFunLike.congr_fun (congrArg Prod.snd hab) 1
    simpa [g] using this

private lemma coeff_subst_X0_mul_negMultiPolylogBivar (r' : ℕ) (g : ℝ⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g *
        negMultiPolylogBivar r') =
      ∑ k ∈ Finset.Nat.antidiagonalTuple r' (e 1),
        PowerSeries.coeff (e 0)
          (g * formalMultiplePolylog (fun i : Fin r' ↦ -(k i : ℤ))
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
          (∏ i : Fin r', ((k i).factorial : ℝ)) := by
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
          MvPowerSeries.coeff p.2 (negMultiPolylogBivar r') =
      ∑ p ∈ (Finset.range (e 0 + 1)).image f,
        MvPowerSeries.coeff p.1
          (PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) g) *
          MvPowerSeries.coeff p.2 (negMultiPolylogBivar r') := by
    symm
    refine Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun p hp hnot ↦ ?_
    rw [coeff_univar_embed_X0_multi]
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
            MvPowerSeries.coeff (f a).2 (negMultiPolylogBivar r') =
          ∑ k ∈ Finset.Nat.antidiagonalTuple r' (e 1),
            PowerSeries.coeff a g *
              PowerSeries.coeff (e 0 - a)
                (formalMultiplePolylog (fun i : Fin r' ↦ -(k i : ℤ))
                  (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ))) /
              (∏ i : Fin r', ((k i).factorial : ℝ)) := by
      intro a _
      rw [coeff_univar_embed_X0_multi, coeff_negMultiPolylogBivar]
      have hf1 : (f a).1 1 = 0 := by simp [f]
      have hf0 : (f a).1 0 = a := by simp [f]
      have hs0 : (f a).2 0 = e 0 - a := by simp [f]
      have hs1 : (f a).2 1 = e 1 := by simp [f]
      rw [ite_eq_left hf1, hf0, hs0, hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · intro a _ b _ hab
    have := DFunLike.congr_fun (congrArg Prod.fst hab) 0
    simpa [f] using this

private lemma subst_X0_exp_rescale_multi (c : ℝ) :
    PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)
        (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      MvPowerSeries.formalExp (c • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.X 0
  rw [MvPowerSeries.formalExp_def, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' c) hsub,
    PowerSeries.subst_smul hsub, PowerSeries.subst_X hsub]

private lemma subst_X0_one_add_exp_inv_multi :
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

private lemma sum_antidiagonalTuple_succ_eq_sigma (r' m : ℕ) (f : (Fin (r' + 1) → ℕ) → ℝ) :
    (∑ k ∈ Finset.Nat.antidiagonalTuple (r' + 1) m, f k) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple r' s, f (Fin.snoc k' (m - s)) := by
  symm
  rw [show (∑ s ∈ Finset.range (m + 1),
        ∑ k' ∈ Finset.Nat.antidiagonalTuple r' s, f (Fin.snoc k' (m - s))) =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun s ↦ Finset.Nat.antidiagonalTuple r' s),
        f (Fin.snoc p.2 (m - p.1)) from
      (Finset.sum_sigma (Finset.range (m + 1)) (fun s ↦ Finset.Nat.antidiagonalTuple r' s)
        (fun p ↦ f (Fin.snoc p.2 (m - p.1)))).symm]
  refine Finset.sum_nbij'
    (fun p : (_ : ℕ) × (Fin r' → ℕ) ↦ Fin.snoc p.2 (m - p.1))
    (fun k ↦ ⟨∑ i : Fin r', k (Fin.castSucc i), fun i : Fin r' ↦ k (Fin.castSucc i)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc]
    simp [hp.2]
    omega
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple]
    dsimp only
    exact ⟨by omega, rfl⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hp
    ext <;> simp [hp.2]
  · intro k hk
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_castSucc] at hk
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp; omega
    · simp
  · intro _ _; rfl

private lemma multinomial_snoc_eq_choose_mul (r' m s : ℕ) (hsm : s ≤ m)
    {k' : Fin r' → ℕ} (hk' : k' ∈ Finset.Nat.antidiagonalTuple r' s) :
    Nat.multinomial (Finset.univ : Finset (Fin (r' + 1))) (Fin.snoc k' (m - s)) =
      m.choose s * Nat.multinomial (Finset.univ : Finset (Fin r')) k' := by
  have hsum_k' : ∑ i : Fin r', k' i = s := Finset.Nat.mem_antidiagonalTuple.mp hk'
  have hspec1 := Nat.multinomial_spec
    (Finset.univ : Finset (Fin (r' + 1))) (Fin.snoc k' (m - s))
  rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc] at hspec1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum_k'] at hspec1
  have hs_add : s + (m - s) = m := Nat.add_sub_cancel' hsm
  rw [hs_add] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin r')) k'
  rw [hsum_k'] at hspec2
  have hch := Nat.choose_mul_factorial_mul_factorial hsm
  have hne : (∏ i : Fin r', (k' i).factorial) * (m - s).factorial ≠ 0 :=
    Nat.mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)
  refine Nat.mul_right_cancel (Nat.pos_of_ne_zero hne) ?_
  calc
    Nat.multinomial Finset.univ (Fin.snoc k' (m - s)) *
        ((∏ i : Fin r', (k' i).factorial) * (m - s).factorial)
      = ((∏ i : Fin r', (k' i).factorial) * (m - s).factorial) *
          Nat.multinomial Finset.univ (Fin.snoc k' (m - s)) := by ring
    _ = m.factorial := hspec1
    _ = m.choose s * s.factorial * (m - s).factorial := hch.symm
    _ = m.choose s * ((∏ i : Fin r', (k' i).factorial) * Nat.multinomial Finset.univ k') *
          (m - s).factorial := by rw [← hspec2]
    _ = (m.choose s * Nat.multinomial Finset.univ k') *
          ((∏ i : Fin r', (k' i).factorial) * (m - s).factorial) := by ring

private lemma sum_range_add_one_eq_choose_two (r' : ℕ) :
    ∑ i ∈ Finset.range r', (i + 1) = (r' + 1).choose 2 := by
  induction r' with
  | zero => simp
  | succ r' ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (r' + 1) 1, Nat.choose_one_right]
    ring

private lemma formalExp_natCast_smul_X0 (r' : ℕ) :
    MvPowerSeries.formalExp ((r' : ℝ) • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) =
      (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)) ^ r' := by
  induction r' with
  | zero => simp [MvPowerSeries.formalExp_zero]
  | succ s ih =>
    have h0 : MvPowerSeries.constantCoeff
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) = 0 := by simp
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      MvPowerSeries.formalExp_add (by simp) h0, ih, pow_succ]

private lemma prod_formalExp_add_one_smul_X1 (r' : ℕ) :
    (∏ i ∈ Finset.range r',
        MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℝ)) =
      MvPowerSeries.formalExp
        ((((r' + 1).choose 2 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
          MvPowerSeries (Fin 2) ℝ) := by
  have hlin :
      (∏ i ∈ Finset.range r',
          MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ)) =
        MvPowerSeries.formalExp
          (((∑ i ∈ Finset.range r', (i + 1) : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ) := by
    induction r' with
    | zero => simp [MvPowerSeries.formalExp_zero]
    | succ s ih =>
      have hs_sum : MvPowerSeries.constantCoeff
          (((∑ i ∈ Finset.range s, (i + 1) : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ) = 0 := by simp
      have hs_next : MvPowerSeries.constantCoeff
          (((s + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ) = 0 := by simp
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ,
        Nat.cast_add (∑ i ∈ Finset.range s, (i + 1)) (s + 1), add_smul,
        ← MvPowerSeries.formalExp_add (hf := hs_sum) (hg := hs_next)]
  rw [hlin, sum_range_add_one_eq_choose_two]

/-- **Double exponential generating function of `multiSymPolyEuler`**
(Theorem 3.6 / Eq. (19) of `main.tex`, repaired using
the true scaling identity `multiGenPolyEuler_eq_mul_multiPolyEuler` with `(x ln c + ln a)` rather
than the misstated `((r - 1) x ln c + ln a)` from Theorem 3.2(ii)), for
`Real.log a + Real.log b ≠ 0`:
with `T = X 0`, `U = X 1`, `α = (x ln c + ln a) / (ln a + ln b)`, and
`β = (r' y ln c + ln a) / (ln a + ln b)`,
`multiSymPolyEulerDoubleSeries r' x y a b c` equals
`2 e^{β U} e^{r' α T} e^{r' T + C(r' + 1, 2) U} (1 - e^{-T})^{r'} /`
`((e^T + 1)^{r'} ∏_{i=0}^{r'-1} (e^T + e^{(i+1)U} - e^{T + (i+1)U}))`. -/
theorem multiSymPolyEulerDoubleSeries_eq (r' : ℕ) (x y : ℝ) {a b c : ℝ}
    (hab : Real.log a + Real.log b ≠ 0) :
    multiSymPolyEulerDoubleSeries r' x y a b c =
      2 * MvPowerSeries.formalExp
          ((((r' : ℝ) * y * Real.log c + Real.log a) / (Real.log a + Real.log b)) •
            MvPowerSeries.X (1 : Fin 2)) *
        MvPowerSeries.formalExp
          (((r' : ℝ) * ((x * Real.log c + Real.log a) /
              (Real.log a + Real.log b))) • MvPowerSeries.X (0 : Fin 2)) *
        MvPowerSeries.formalExp
          ((r' : ℝ) • MvPowerSeries.X (0 : Fin 2) +
            (((r' + 1).choose 2 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))) ^ r' *
        ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) + 1)⁻¹) ^ r' *
        ∏ i ∈ Finset.range r',
          (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) +
            MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) -
            MvPowerSeries.formalExp
              (MvPowerSeries.X (0 : Fin 2) +
                ((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)))⁻¹ := by
  let L : ℝ := Real.log a + Real.log b
  let α : ℝ := (x * Real.log c + Real.log a) / L
  let β : ℝ := ((r' : ℝ) * y * Real.log c + Real.log a) / L
  let T : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  have hT0 : MvPowerSeries.constantCoeff T = 0 := by simp [T]
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by simp [U]
  have hnegT0 : MvPowerSeries.constantCoeff (-T) = 0 := by simp [T]
  have hsubT : PowerSeries.HasSubst T := PowerSeries.HasSubst.X 0
  have hLHS :
      multiSymPolyEulerDoubleSeries r' x y a b c =
        MvPowerSeries.formalExp (β • U) *
          (PowerSeries.subst T (2 * PowerSeries.rescale ((r' : ℝ) * α) (PowerSeries.exp ℝ) *
            ((1 + PowerSeries.exp ℝ)⁻¹) ^ r') * negMultiPolylogBivar r') := by
    ext d
    rw [coeff_multiSymPolyEulerDoubleSeries, coeff_formalExp_X1_mul_bivar_multi]
    simp_rw [T, coeff_subst_X0_mul_negMultiPolylogBivar]
    rw [multiSymPolyEuler_def, sum_antidiagonalTuple_succ_eq_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd : s ≤ d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [multinomial_snoc_eq_choose_mul r' (d 1) s hsd hk', Nat.cast_mul, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    rw [multiGenPolyEuler_eq_mul_multiPolyEuler _ _ _ hab, multiPolyEuler_def,
      multiGenPolyEuler_def, ← multiPolyEulerSeries_def, multiPolyEulerSeries_eq]
    have hcomm :
        2 * PowerSeries.rescale ((r' : ℝ) * α) (PowerSeries.exp ℝ) *
            ((1 + PowerSeries.exp ℝ)⁻¹) ^ r' *
          formalMultiplePolylog (fun i : Fin r' ↦ -(k' i : ℤ))
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) =
        2 * formalMultiplePolylog (fun i : Fin r' ↦ -(k' i : ℤ))
            (1 - PowerSeries.rescale (-1) (PowerSeries.exp ℝ)) *
          PowerSeries.rescale ((r' : ℝ) * α) (PowerSeries.exp ℝ) *
          ((1 + PowerSeries.exp ℝ)⁻¹) ^ r' := by ring
    rw [hcomm]
    have hLn : L ^ (d 0) ≠ 0 := pow_ne_zero (d 0) hab
    have hch : ((d 1).choose s : ℝ) * (s.factorial : ℝ) * ((d 1 - s).factorial : ℝ) =
        ((d 1).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsd
    have hprod_k :
        (∏ i : Fin r', ((k' i).factorial : ℝ)) *
          (Nat.multinomial (Finset.univ : Finset (Fin r')) k' : ℝ) = (s.factorial : ℝ) := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin r')) k'
      rw [Finset.Nat.mem_antidiagonalTuple.mp hk'] at hs
      exact_mod_cast hs
    have hfk : (∏ i : Fin r', ((k' i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfd : ((d 1 - s).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 1 - s))
    have hf0 : ((d 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d 0))
    have hchs : ((d 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hsd))
    have hmn : (Nat.multinomial (Finset.univ : Finset (Fin r')) k' : ℝ) ≠ 0 :=
      right_ne_zero_of_mul
        (by rw [hprod_k]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))
    change ((d 1).choose s : ℝ) * (Nat.multinomial Finset.univ k' : ℝ) *
        (L ^ (d 0) * ((d 0).factorial * _) / L ^ (d 0)) * β ^ (d 1 - s) /
        ((d 0).factorial * (d 1).factorial) = _
    rw [← hch, ← hprod_k]
    dsimp only [α, L]
    field_simp [hLn, hfk, hfd, hf0, hchs, hmn]
  have hprodT :
      PowerSeries.subst T
          (2 * PowerSeries.rescale ((r' : ℝ) * α) (PowerSeries.exp ℝ) *
            ((1 + PowerSeries.exp ℝ)⁻¹) ^ r') =
        2 * MvPowerSeries.formalExp (((r' : ℝ) * α) • T) *
          ((MvPowerSeries.formalExp T + 1)⁻¹) ^ r' := by
    have hC2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    rw [← PowerSeries.coe_substAlgHom hsubT, map_mul, map_mul, map_pow,
      PowerSeries.coe_substAlgHom hsubT, hC2, PowerSeries.subst_C,
      ← map_ofNat (MvPowerSeries.C (σ := Fin 2)) 2,
      subst_X0_exp_rescale_multi, subst_X0_one_add_exp_inv_multi]
  have hden_i : ∀ i : ℕ,
      (1 - MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) *
          (1 - MvPowerSeries.formalExp (-T)))⁻¹ =
        MvPowerSeries.formalExp T *
          (MvPowerSeries.formalExp T +
            MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
            MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹ := by
    intro i
    let Ui : MvPowerSeries (Fin 2) ℝ := ((i + 1 : ℕ) : ℝ) • U
    have hUi0 : MvPowerSeries.constantCoeff Ui = 0 := by simp [Ui, U]
    have hTUi0 : MvPowerSeries.constantCoeff (T + Ui) = 0 := by simp [T, Ui, U]
    have hconst_Q :
        MvPowerSeries.constantCoeff
          (1 - MvPowerSeries.formalExp Ui * (1 - MvPowerSeries.formalExp (-T))) ≠ 0 := by
      rw [map_sub, map_one, map_mul, map_sub, map_one, MvPowerSeries.constantCoeff_formalExp hUi0,
        MvPowerSeries.constantCoeff_formalExp hnegT0]
      norm_num
    have hconst_den :
        MvPowerSeries.constantCoeff
          (MvPowerSeries.formalExp T + MvPowerSeries.formalExp Ui -
            MvPowerSeries.formalExp (T + Ui)) ≠ 0 := by
      rw [map_sub, map_add, MvPowerSeries.constantCoeff_formalExp hT0,
        MvPowerSeries.constantCoeff_formalExp hUi0, MvPowerSeries.constantCoeff_formalExp hTUi0]
      norm_num
    have hden_eq :
        MvPowerSeries.formalExp T *
            (1 - MvPowerSeries.formalExp Ui * (1 - MvPowerSeries.formalExp (-T))) =
          MvPowerSeries.formalExp T + MvPowerSeries.formalExp Ui -
            MvPowerSeries.formalExp (T + Ui) := by
      have hinvT : MvPowerSeries.formalExp T * MvPowerSeries.formalExp (-T) = 1 :=
        MvPowerSeries.formalExp_mul_neg_self hT0
      have hTUi : MvPowerSeries.formalExp (T + Ui) =
          MvPowerSeries.formalExp T * MvPowerSeries.formalExp Ui :=
        MvPowerSeries.formalExp_add hT0 hUi0
      calc
        MvPowerSeries.formalExp T *
            (1 - MvPowerSeries.formalExp Ui * (1 - MvPowerSeries.formalExp (-T)))
          = MvPowerSeries.formalExp T -
              MvPowerSeries.formalExp Ui *
                (MvPowerSeries.formalExp T -
                  MvPowerSeries.formalExp T * MvPowerSeries.formalExp (-T)) := by ring
        _ = MvPowerSeries.formalExp T -
              MvPowerSeries.formalExp Ui * (MvPowerSeries.formalExp T - 1) := by rw [hinvT]
        _ = MvPowerSeries.formalExp T + MvPowerSeries.formalExp Ui -
              MvPowerSeries.formalExp T * MvPowerSeries.formalExp Ui := by ring
        _ = MvPowerSeries.formalExp T + MvPowerSeries.formalExp Ui -
              MvPowerSeries.formalExp (T + Ui) := by rw [hTUi]
    symm
    refine (MvPowerSeries.eq_inv_iff_mul_eq_one hconst_Q).mpr ?_
    rw [mul_assoc,
      mul_comm _ (1 - MvPowerSeries.formalExp Ui * (1 - MvPowerSeries.formalExp (-T))),
      ← mul_assoc, hden_eq, MvPowerSeries.mul_inv_cancel _ hconst_den]
  have hneg_prod :
      negMultiPolylogBivar r' =
        MvPowerSeries.formalExp
            ((r' : ℝ) • T + (((r' + 1).choose 2 : ℕ) : ℝ) • U) *
          (1 - MvPowerSeries.formalExp (-T)) ^ r' *
          ∏ i ∈ Finset.range r',
            (MvPowerSeries.formalExp T +
              MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
              MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹ := by
    rw [negMultiPolylogBivar_eq r']
    have hden_i' : ∀ i : ℕ,
        ((1 : MvPowerSeries (Fin 2) ℝ) -
          MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
            (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))))⁻¹ =
          MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) *
            (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) +
              MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) -
              MvPowerSeries.formalExp
                (MvPowerSeries.X (0 : Fin 2) +
                  ((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)))⁻¹ := hden_i
    simp_rw [hden_i']
    have hsplit_prod :
        (∏ i ∈ Finset.range r',
          ((MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) *
            (1 - MvPowerSeries.formalExp (-T))) *
            (MvPowerSeries.formalExp T *
              (MvPowerSeries.formalExp T +
                MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
                MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹))) =
        (∏ _ ∈ Finset.range r', MvPowerSeries.formalExp T) *
          (∏ i ∈ Finset.range r', MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U)) *
          (∏ _ ∈ Finset.range r', (1 - MvPowerSeries.formalExp (-T))) *
          (∏ i ∈ Finset.range r',
            (MvPowerSeries.formalExp T +
              MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • U) -
              MvPowerSeries.formalExp (T + ((i + 1 : ℕ) : ℝ) • U))⁻¹) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    have h1 : MvPowerSeries.constantCoeff ((r' : ℝ) • T) = 0 := by simp [T]
    have h2 : MvPowerSeries.constantCoeff ((((r' + 1).choose 2 : ℕ) : ℝ) • U) = 0 := by
      simp [U]
    rw [hsplit_prod, Finset.prod_const, Finset.card_range, Finset.prod_const, Finset.card_range,
      ← formalExp_natCast_smul_X0 r', prod_formalExp_add_one_smul_X1 r',
      MvPowerSeries.formalExp_add h1 h2]
  rw [hLHS, hprodT, hneg_prod]
  ring

/-- Counterexample refuting the extra factor of `r - 1` on `x ln c` in Theorem 3.6
(Eq. (19), lines 409 and 423 of `main.tex`): at
`r = 3` (`r' = 2`), `x = 1, y = 0, a = 1, b = e, c = e`, comparing the `(3, 0)`-coefficients
gives `c₃ ≠ c₃ + 1`. -/
theorem multiSymPolyEulerDoubleSeries_paper_counterexample :
    multiSymPolyEulerDoubleSeries 2 1 0 1 (Real.exp 1) (Real.exp 1) ≠
      2 * MvPowerSeries.formalExp
          ((((2 : ℝ) * 0 * Real.log (Real.exp 1) + Real.log 1) /
              (Real.log 1 + Real.log (Real.exp 1))) •
            MvPowerSeries.X (1 : Fin 2)) *
        MvPowerSeries.formalExp
          (((2 : ℝ) * (((2 : ℝ) * 1 * Real.log (Real.exp 1) + Real.log 1) /
              (Real.log 1 + Real.log (Real.exp 1)))) • MvPowerSeries.X (0 : Fin 2)) *
        MvPowerSeries.formalExp
          ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) +
            (((2 + 1).choose 2 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
        (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))) ^ 2 *
        ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) + 1)⁻¹) ^ 2 *
        ∏ i ∈ Finset.range 2,
          (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) +
            MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) -
            MvPowerSeries.formalExp
              (MvPowerSeries.X (0 : Fin 2) +
                ((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)))⁻¹ := by
  intro heq
  let F_true := multiSymPolyEulerDoubleSeries 2 1 0 1 (Real.exp 1) (Real.exp 1)
  have hF_true :
      F_true =
        2 * MvPowerSeries.formalExp
            ((((2 : ℝ) * 0 * Real.log (Real.exp 1) + Real.log 1) /
                (Real.log 1 + Real.log (Real.exp 1))) •
              MvPowerSeries.X (1 : Fin 2)) *
          MvPowerSeries.formalExp
            (((2 : ℝ) * ((1 * Real.log (Real.exp 1) + Real.log 1) /
                (Real.log 1 + Real.log (Real.exp 1)))) • MvPowerSeries.X (0 : Fin 2)) *
          MvPowerSeries.formalExp
            ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) +
              (((2 + 1).choose 2 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) *
          (1 - MvPowerSeries.formalExp (-MvPowerSeries.X (0 : Fin 2))) ^ 2 *
          ((MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) + 1)⁻¹) ^ 2 *
          ∏ i ∈ Finset.range 2,
            (MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 2)) +
              MvPowerSeries.formalExp (((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)) -
              MvPowerSeries.formalExp
                (MvPowerSeries.X (0 : Fin 2) +
                  ((i + 1 : ℕ) : ℝ) • MvPowerSeries.X (1 : Fin 2)))⁻¹ :=
    multiSymPolyEulerDoubleSeries_eq 2 1 0 (by simp)
  have hrel :
      F_true =
        MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2)) * F_true := by
    have h2X0 : MvPowerSeries.constantCoeff
        ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) = 0 := by simp
    have h4 :
        MvPowerSeries.formalExp
            ((4 : ℝ) • (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ)) =
          MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2)) *
            MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2)) := by
      have h42 : (4 : ℝ) = 2 + 2 := by norm_num
      rw [h42, add_smul,
        MvPowerSeries.formalExp_add
          (f := (2 : ℝ) • MvPowerSeries.X (0 : Fin 2))
          (g := (2 : ℝ) • MvPowerSeries.X (0 : Fin 2)) h2X0 h2X0]
    calc
      F_true = _ := heq
      _ = MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2)) * F_true := by
            rw [hF_true]
            simp only [Real.log_one, Real.log_exp]
            norm_num
            rw [h4]
            ring
  have hinv0 : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ)⁻¹ ^ 2 = 1 / 4 := by
    have hc : PowerSeries.constantCoeff (1 + PowerSeries.exp ℝ) ≠ 0 := by simp
    have hmul2 : ((1 + PowerSeries.exp ℝ) ^ 2) * (((1 + PowerSeries.exp ℝ)⁻¹) ^ 2) = 1 := by
      rw [← mul_pow, PowerSeries.mul_inv_cancel _ hc, one_pow]
    have h0 := congr_arg PowerSeries.constantCoeff hmul2
    simp only [map_mul, map_pow, map_add, map_one, PowerSeries.constantCoeff_exp] at h0
    ring_nf at h0
    linarith
  have hanti0 : Finset.Nat.antidiagonalTuple (2 + 1) 0 = {0} := by
    ext f
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, funext_iff, Pi.zero_apply]
    constructor
    · intro hf i
      rw [Fin.sum_univ_succ, Fin.sum_univ_two] at hf
      fin_cases i <;> simp [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hf ⊢ <;> omega
    · intro hf
      simp [hf]
  let g0 : ℝ⟦X⟧ := 1 - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)
  let L0 : ℝ⟦X⟧ := formalMultiplePolylog (fun _ : Fin 2 ↦ (0 : ℤ)) g0
  let H0 : ℝ⟦X⟧ :=
    2 * PowerSeries.rescale (2 : ℝ) (PowerSeries.exp ℝ) * (((1 + PowerSeries.exp ℝ)⁻¹) ^ 2)
  have hF_single : ∀ k : ℕ,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k) F_true =
        PowerSeries.coeff k (L0 * H0) := by
    intro k
    have h10 : (Finsupp.single (0 : Fin 2) k) 1 = 0 := by simp
    rw [coeff_multiSymPolyEulerDoubleSeries, h10]
    simp only [Finsupp.single_eq_same, Nat.factorial_zero, Nat.cast_one, mul_one,
      multiSymPolyEuler_def, hanti0, Finset.sum_singleton, Pi.zero_apply, Nat.multinomial,
      Finset.sum_const_zero, Nat.factorial_zero, Finset.prod_const_one, Nat.div_one,
      CharP.cast_eq_zero, neg_zero, pow_zero, Real.log_one, Real.log_exp, zero_add, one_pow,
      div_one, one_mul]
    rw [multiGenPolyEuler_def, multiGenPolyEulerSeries_def]
    simp only [Real.log_one, Real.log_exp, zero_add, neg_zero, PowerSeries.rescale_zero_apply,
      PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.constantCoeff_exp, map_one,
      Nat.cast_ofNat, mul_one]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [mul_div_cancel_left₀ _ hfk]
    congr 1
    dsimp [L0, H0, g0]
    ring
  have hL0_0 : PowerSeries.coeff 0 L0 = 0 := by
    dsimp [L0]
    rw [coeff_formalMultiplePolylog_succ]
    exact Finset.sum_eq_zero fun m _ ↦ Fin.elim0 (m.1 0)
  have hL0_1 : PowerSeries.coeff 1 L0 = 0 := by
    dsimp [L0]
    rw [coeff_formalMultiplePolylog_succ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hlt := m.2 (by decide : (0 : Fin 2) < 1)
    rw [Subsingleton.elim (m.1 0) (m.1 1)] at hlt
    exact (lt_irrefl _ hlt).elim
  have hg0_0 : PowerSeries.coeff 0 g0 = 0 := by
    dsimp [g0]
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_rescale]
    simp
  have hg0_1 : PowerSeries.coeff 1 g0 = 1 := by
    simp [g0, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hL0_2 : PowerSeries.coeff 2 L0 = 1 := by
    dsimp [L0]
    rw [coeff_formalMultiplePolylog_succ]
    have huniv : (Finset.univ : Finset {m : Fin 2 → Fin 2 // StrictMono m}) =
        {⟨id, strictMono_id⟩} := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      ext i
      have hlt : (m.1 0 : ℕ) < (m.1 1 : ℕ) := m.2 (by decide : (0 : Fin 2) < 1)
      have h0lt : (m.1 0 : ℕ) < 2 := (m.1 0).2
      have h1lt : (m.1 1 : ℕ) < 2 := (m.1 1).2
      fin_cases i <;> simp <;> omega
    rw [huniv, Finset.sum_singleton]
    simp only [id_eq, Fin.val_last, zpow_zero, inv_one, Finset.prod_const_one, one_mul]
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.reduceSub, hg0_0, hg0_1]
    ring
  have hH0_0 : PowerSeries.coeff 0 H0 = 1 / 2 := by
    dsimp [H0]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_pow, hinv0,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp [map_ofNat]
    norm_num
  have hc0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 0) F_true = 0 := by
    rw [hF_single 0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hL0_0, zero_mul]
  have hc1 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) F_true = 0 := by
    rw [hF_single 1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      hL0_0, hL0_1]
    ring
  have hc2 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2) F_true = 1 / 2 := by
    rw [hF_single 2, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.reduceSub, hL0_0, hL0_1, hL0_2, hH0_0]
    ring
  have h3 := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 3)) hrel
  have hexp0 : ∀ i : ℕ,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i)
        (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
          MvPowerSeries (Fin 2) ℝ)) = (2 : ℝ) ^ i / (i.factorial : ℝ) := by
    intro i
    have hsub : PowerSeries.HasSubst ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
        MvPowerSeries (Fin 2) ℝ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst hsub]
    have hpow : ∀ n : ℕ, ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) ^ n =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) n) ((2 : ℝ) ^ n) := fun n ↦ by
      rw [smul_pow, MvPowerSeries.X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
    simp_rw [hpow, MvPowerSeries.coeff_monomial]
    rw [finsum_eq_single _ i]
    · simp [div_eq_mul_inv, mul_comm]
    · intro n hn
      have hne : Finsupp.single (0 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) i := fun h ↦ hn (by
        have := DFunLike.congr_fun h 0; simpa using this)
      rw [ite_eq_right hne.symm, smul_zero]
  rw [MvPowerSeries.coeff_mul] at h3
  let g : ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun i ↦
    (Finsupp.single 0 i, Finsupp.single 0 (3 - i))
  have hmem : ∀ i ∈ Finset.range 4, g i ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 2) 3) := by
    intro i hi
    have hi3 : i ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mem_antidiagonal]
    ext j; fin_cases j <;> simp [g]
    omega
  have hanti3 :
      (∑ p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 2) 3),
        MvPowerSeries.coeff p.1
          (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ)) *
          MvPowerSeries.coeff p.2 F_true) =
      ∑ i ∈ Finset.range 4,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i)
          (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) ℝ)) *
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (3 - i)) F_true := by
    have hinj : Set.InjOn g (Finset.range 4) := fun a _ b _ hab ↦ by
      have := DFunLike.congr_fun (congr_arg Prod.fst hab) 0
      simpa [g] using this
    calc
      (∑ p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 2) 3),
          MvPowerSeries.coeff p.1
            (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
              MvPowerSeries (Fin 2) ℝ)) *
            MvPowerSeries.coeff p.2 F_true)
        = ∑ p ∈ (Finset.range 4).image g,
            MvPowerSeries.coeff p.1
              (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
                MvPowerSeries (Fin 2) ℝ)) *
              MvPowerSeries.coeff p.2 F_true := by
            symm
            refine Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun p hp hnot ↦ ?_
            rw [Finset.mem_antidiagonal] at hp
            have hp1_1 : p.1 1 = 0 := by
              have := DFunLike.congr_fun hp 1; simp at this; omega
            have hp1_0 : p.1 0 ≤ 3 := by
              have := DFunLike.congr_fun hp 0; simp at this; omega
            exfalso; apply hnot; rw [Finset.mem_image]
            refine ⟨p.1 0, Finset.mem_range.mpr (by omega), ?_⟩
            have hp1_eq : p.1 = Finsupp.single 0 (p.1 0) := by
              ext j; fin_cases j <;> simp [hp1_1]
            refine Prod.ext hp1_eq.symm ?_
            ext j; fin_cases j
            · have := DFunLike.congr_fun hp 0; simp [g] at this ⊢; omega
            · have := DFunLike.congr_fun hp 1; simp [g] at this ⊢; omega
      _ = ∑ i ∈ Finset.range 4,
            MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i)
              (MvPowerSeries.formalExp ((2 : ℝ) • MvPowerSeries.X (0 : Fin 2) :
                MvPowerSeries (Fin 2) ℝ)) *
              MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (3 - i)) F_true := by
            rw [Finset.sum_image hinj]
  rw [hanti3] at h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hexp0, hc0, hc1, hc2,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at h3
  norm_num at h3

end MultiSymPolyEulerDoubleGF

/-! ### Explicit Alternating-Series Counterexample and Repaired Formula (Theorem 3.7) -/

section MultiSymPolyEulerExplicit

private lemma factorial_sub_one_le_prod_add_one (q : ℕ) :
    (((q - 1).factorial : ℕ) : ℝ) ≤
      ∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ) := by
  have hnat : (q - 1).factorial ≤ ∏ u ∈ Finset.range (q - 1), (q + 1 + u) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    exact Finset.prod_le_prod (fun u _ ↦ by omega)
  exact_mod_cast hnat

private lemma one_le_prod_add_one_div_factorial (q : ℕ) :
    (1 : ℝ) ≤
      |(∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)| := by
  have hfac_pos : (0 : ℝ) < ((q - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hratio : (1 : ℝ) ≤
      (∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ) :=
    (one_le_div hfac_pos).mpr (factorial_sub_one_le_prod_add_one q)
  rwa [abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (le_of_lt hfac_pos))]

/-- Counterexample showing non-summability of the inner `q`-series in Theorem 3.7
(line 495 of `main.tex`) at
`r = 2` (`r' = 1`), `k = 0`, `n = 1, p = 0`, `x = 0, a = 1, b = e, c = e`:
for `q ≥ 2`, the `q`-th term has norm `≥ q ≥ 2`, so it cannot tend to `0`. -/
theorem multiSymPolyEuler_paper_not_summable :
    ¬ Summable (fun q : ℕ ↦
      (-1 : ℝ) ^ (0 + q) * ((1 : ℕ).choose 0 : ℝ) *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)) *
        (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) + ((q : ℝ) - (0 : ℝ)) * Real.log (Real.exp 1) +
            ((q : ℝ) - (0 : ℝ) + (1 : ℝ)) * Real.log 1) /
          (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - 0)) := by
  intro hs
  have hnorm := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at hnorm
  have hge : ∀ᶠ q : ℕ in Filter.atTop,
      (2 : ℝ) ≤ ‖(-1 : ℝ) ^ (0 + q) * ((1 : ℕ).choose 0 : ℝ) *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)) *
        (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) + ((q : ℝ) - (0 : ℝ)) * Real.log (Real.exp 1) +
            ((q : ℝ) - (0 : ℝ) + (1 : ℝ)) * Real.log 1) /
          (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - 0)‖ := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun q hq ↦ ?_⟩
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
      Real.log_exp, Real.log_one, sub_zero, add_zero, div_one, Nat.sub_zero, pow_one,
      norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul]
    have hratio := one_le_prod_add_one_div_factorial q
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    calc
      (2 : ℝ) = 1 * 2 := (one_mul 2).symm
      _ ≤ |(∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
            ((q - 1).factorial : ℝ)| * (q : ℝ) :=
          mul_le_mul hratio hq_ge2 (by norm_num) (le_trans zero_le_one hratio)
  have hle0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hge
  norm_num at hle0

private lemma multiSymPolyEuler_paper_not_summable_p1 :
    ¬ Summable (fun q : ℕ ↦
      (-1 : ℝ) ^ (0 + q) * ((1 : ℕ).choose 0 : ℝ) *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)) *
        (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) + ((q : ℝ) - (0 : ℝ)) * Real.log (Real.exp 1) +
            ((q : ℝ) - (0 : ℝ) + (1 : ℝ)) * Real.log 1) /
          (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - 1)) := by
  intro hs
  have hnorm := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at hnorm
  have hge : ∀ᶠ q : ℕ in Filter.atTop,
      (1 : ℝ) ≤ ‖(-1 : ℝ) ^ (0 + q) * ((1 : ℕ).choose 0 : ℝ) *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)) *
        (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) + ((q : ℝ) - (0 : ℝ)) * Real.log (Real.exp 1) +
            ((q : ℝ) - (0 : ℝ) + (1 : ℝ)) * Real.log 1) /
          (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - 1)‖ := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun q _ ↦ ?_⟩
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
      Real.log_exp, Real.log_one, sub_zero, add_zero, div_one, Nat.sub_self, pow_zero,
      norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul]
    exact one_le_prod_add_one_div_factorial q
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hge
  norm_num at hle0

/-- Counterexample refuting the unguarded `tsum` form of Theorem 3.7 (lines 489–497 of
`main.tex`) under Lean's totalized `tsum`: at
`r = 2` (`r' = 1`), `m = 0, n = 1, x = 0, y = 0, a = 1, b = e, c = e`,
`𝒟_1^{(0)}(0, 0; 1, e, e) = 1`, whereas the paper's `tsum` formula evaluates to `0` (for `j = 0`,
the `p = 0` inner `q`-series diverges and evaluates to `0` under `tsum` while the `p = 1` term
vanishes via `Nat.stirlingSecond 1 0 = 0`, and every `j ≥ 1` term vanishes via
`Nat.stirlingSecond 0 j = 0`). -/
theorem multiSymPolyEuler_paper_tsum_ne :
    multiSymPolyEuler 1 0 1 0 0 1 (Real.exp 1) (Real.exp 1) ≠
      ∑' j : ℕ, ∑ c ∈ Finset.Nat.antidiagonalTuple 1 j,
        (∑ l ∈ Finset.range 1,
          (((1 : ℝ) * 0 * Real.log (Real.exp 1) +
              (((2 : ℕ).choose 2 : ℕ) : ℝ) * Real.log (Real.exp 1) +
              (((2 : ℕ).choose 2 + 1 : ℕ) : ℝ) * Real.log 1) /
            (Real.log 1 + Real.log (Real.exp 1))) ^ (0 - l) *
          ((c 0).factorial : ℝ) * (Nat.stirlingSecond l (c 0) : ℝ)) *
        (∑ p ∈ Finset.range 2,
          (∑' q : ℕ, ∑ k ∈ Finset.range 2,
            ((1 : ℕ).choose p : ℝ) *
              (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) +
                  ((q : ℝ) - (k : ℝ)) * Real.log (Real.exp 1) +
                  ((q : ℝ) - (k : ℝ) + (1 : ℝ)) * Real.log 1) /
                (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - p) *
              ((-1 : ℝ) ^ (k + q) * ((1 : ℕ).choose k : ℝ) *
                ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
                  ((q - 1).factorial : ℝ)) *
                (j.factorial : ℝ) * (Nat.stirlingSecond p j : ℝ)))) := by
  have hLHS : multiSymPolyEuler 1 0 1 0 0 1 (Real.exp 1) (Real.exp 1) = 1 := by
    rw [multiSymPolyEuler_one, symPolyEuler_def]
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Int.natCast_zero,
      neg_zero, Nat.sub_self, pow_zero, mul_one, genPolyEuler_one_exp_exp, polyEuler_zero_one,
      Real.log_one, Real.log_exp, zero_add, pow_one, div_self one_ne_zero]
  have hq_term : ∀ (p k : ℕ),
      (∑' q : ℕ,
        ((1 : ℕ).choose p : ℝ) *
          (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) + ((q : ℝ) - (k : ℝ)) * Real.log (Real.exp 1) +
              ((q : ℝ) - (k : ℝ) + (1 : ℝ)) * Real.log 1) /
            (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - p) *
          ((-1 : ℝ) ^ (k + q) * ((1 : ℕ).choose k : ℝ) *
            ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
              ((q - 1).factorial : ℝ)) *
            ((0 : ℕ).factorial : ℝ) * (Nat.stirlingSecond p 0 : ℝ))) = 0 := by
    intro p k
    have hst : Nat.stirlingSecond p 0 = if p = 0 then 1 else 0 := by
      cases p with
      | zero => simp
      | succ p => simp
    rcases eq_or_ne p 0 with rfl | hp0
    · rcases eq_or_ne k 0 with rfl | hk0
      · convert tsum_eq_zero_of_not_summable multiSymPolyEuler_paper_not_summable using 2
        ext q
        simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.stirlingSecond_zero,
          Nat.cast_one]
        ring
      · rcases eq_or_ne k 1 with rfl | hk1
        · have hnot1 :
              ¬ Summable (fun q : ℕ ↦
                (-1 : ℝ) ^ (1 + q) *
                  ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
                    ((q - 1).factorial : ℝ)) * ((q : ℝ) - 1)) := by
            intro hs
            have hnorm := hs.tendsto_atTop_zero.norm
            rw [norm_zero] at hnorm
            have hge : ∀ᶠ q : ℕ in Filter.atTop,
                (2 : ℝ) ≤ ‖(-1 : ℝ) ^ (1 + q) *
                  ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
                    ((q - 1).factorial : ℝ)) * ((q : ℝ) - 1)‖ := by
              rw [Filter.eventually_atTop]
              refine ⟨3, fun q hq ↦ ?_⟩
              simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one,
                one_pow, one_mul]
              have hratio := one_le_prod_add_one_div_factorial q
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)]
              calc
                (2 : ℝ) = 1 * 2 := (one_mul 2).symm
                _ ≤ |(∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
                      ((q - 1).factorial : ℝ)| * ((q : ℝ) - 1) :=
                    mul_le_mul hratio (by linarith) (by norm_num)
                      (le_trans zero_le_one hratio)
            have hle0 : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hge
            norm_num at hle0
          convert tsum_eq_zero_of_not_summable hnot1 using 2
          ext q
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.factorial_zero,
            Nat.stirlingSecond_zero, Nat.cast_one, mul_one, mul_zero, Real.log_exp,
            Real.log_one, add_zero, Nat.sub_zero, pow_one]
          ring
        · have hc : (1 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc]
    · simp [hst, hp0]
  have hs0_helper : ∀ f : ℕ → ℝ,
      (∀ q : ℕ, f q = (-1 : ℝ) ^ q *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ))) →
      (∑' q : ℕ, f q) = 0 := by
    intro f hf
    have hfeq : f = fun q : ℕ ↦ (-1 : ℝ) ^ q *
        ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ)) :=
      funext hf
    rw [hfeq]
    refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
    have hnorm := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    have hge : ∀ᶠ q : ℕ in Filter.atTop,
        (1 : ℝ) ≤ ‖(-1 : ℝ) ^ q *
          ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
            ((q - 1).factorial : ℝ))‖ := by
      rw [Filter.eventually_atTop]
      refine ⟨2, fun q _ ↦ ?_⟩
      rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs]
      have hfac_pos : (0 : ℝ) < ((q - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hratio : (1 : ℝ) ≤
          (∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) / ((q - 1).factorial : ℝ) :=
        (one_le_div hfac_pos).mpr (factorial_sub_one_le_prod_add_one q)
      rwa [abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (le_of_lt hfac_pos))]
    have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hge
    norm_num at hle0
  have hterm_j : ∀ j : ℕ,
      (∑ c ∈ Finset.Nat.antidiagonalTuple 1 j,
        (∑ l ∈ Finset.range 1,
          (((1 : ℝ) * 0 * Real.log (Real.exp 1) +
              (((2 : ℕ).choose 2 : ℕ) : ℝ) * Real.log (Real.exp 1) +
              (((2 : ℕ).choose 2 + 1 : ℕ) : ℝ) * Real.log 1) /
            (Real.log 1 + Real.log (Real.exp 1))) ^ (0 - l) *
          ((c 0).factorial : ℝ) * (Nat.stirlingSecond l (c 0) : ℝ)) *
        (∑ p ∈ Finset.range 2,
          (∑' q : ℕ, ∑ k ∈ Finset.range 2,
            ((1 : ℕ).choose p : ℝ) *
              (((1 : ℝ) ^ 2 * 0 * Real.log (Real.exp 1) +
                  ((q : ℝ) - (k : ℝ)) * Real.log (Real.exp 1) +
                  ((q : ℝ) - (k : ℝ) + (1 : ℝ)) * Real.log 1) /
                (Real.log 1 + Real.log (Real.exp 1))) ^ (1 - p) *
              ((-1 : ℝ) ^ (k + q) * ((1 : ℕ).choose k : ℝ) *
                ((∏ u ∈ Finset.range (q - 1), ((q + 1 + u : ℕ) : ℝ)) /
                  ((q - 1).factorial : ℝ)) *
                (j.factorial : ℝ) * (Nat.stirlingSecond p j : ℝ))))) = 0 := by
    intro j
    rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    cases j with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Matrix.cons_val_zero]
      rw [hs0_helper _ (fun q ↦ by
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.factorial_zero,
          Nat.stirlingSecond_zero, Nat.cast_one, mul_one, mul_zero, Real.log_exp,
          Real.log_one, add_zero, Nat.sub_zero, pow_succ']
        ring)]
      simp
    | succ j =>
      simp
  rw [hLHS]
  simp_rw [hterm_j, tsum_zero, ne_eq, one_ne_zero, not_false_eq_true]

end MultiSymPolyEulerExplicit

end Papers.arxiv_1401_6271
