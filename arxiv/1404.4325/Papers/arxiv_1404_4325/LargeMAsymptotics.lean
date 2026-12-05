module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_1404_4325.DoubleIntegralReduction
public import Papers.arxiv_1404_4325.MomentumExpansion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Large-$M$ Periodic Euler–Maclaurin Asymptotics and Spectral Integral Constraint

Periodic Euler–Maclaurin quadrature of arbitrary order for smooth $2\pi$-periodic functions,
large-$M$ convergence of $\sum_{m=1}^M S_m^{(1)}$ (Eqs. (4.12), (4.23), (4.25)) and
$\sum_{m=1}^M S_m^{(0)}$ (Eqs. (4.16), (4.18), (4.21), (4.26), (4.27), (4.29)), and proof of
Rutkevich's main scattering-phase integral constraint Eq. (4.1), under standard Lean axioms.

## Main declarations

- `abs_periodic_midpoint_sum_sub_integral_le_of_bound`,
  `abs_periodic_midpoint_sum_sub_integral_le`: arbitrary-order Euler–Maclaurin error bound for
  shifted $2\pi$-periodic sums.
- `abs_quadraticAsympTerm_sub_integral_le`,
  `abs_sum_quadraticAsympTerm_sub_double_integral_le`, `tendsto_sum_quadraticAsympTerm`:
  Eqs. (4.12), (4.23), and (4.25).
- `integral_two_pi_leadQuotient_eq`, `abs_sum_leadQuotient_sub_le`,
  `abs_leadingAsympTerm_sub_le`, `abs_sum_leadQuotient_endpoints_sub_le`,
  `abs_sum_spectralPV_sub_le`, `tendsto_sum_leadingAsympTerm`: Eqs. (4.16), (4.18), (4.21),
  (4.26), (4.27), and (4.29).
- `spectralPhase_integral_constraint`: Rutkevich's main spectral integral equation Eq. (4.1).

## Source correspondence

Corresponds to Section 4 (Eq. (4.1) and Eqs. (4.12)–(4.29), lines 416–611) of
`main.tex` (`arXiv:1404.4325v1`).

## Formalization notes

In Eq. (4.26) (line 588 of `arXiv:1404.4325v1`), the denominator under the $k$-integral is printed
as $4 - \omega(k_{2m})$ instead of $4 - \omega(k)$; `abs_sum_leadQuotient_endpoints_sub_le`
establishes the exact $-\frac{1}{2\pi}\int_0^\pi \frac{\omega'(k)\eta(k)}{4 - \omega(k)}\,
\mathrm{d}k = \frac{I(4)}{2\pi}$ convergence (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Topology Interval
open Filter MeasureTheory

namespace Papers.arxiv_1404_4325

private lemma periodic_iteratedDeriv {F : ℝ → ℝ} {T : ℝ} (m : ℕ)
    (hper : Function.Periodic F T) :
    Function.Periodic (iteratedDeriv m F) T := by
  intro x
  have hfn : (fun z : ℝ ↦ F (z + T)) = F := funext hper
  have hcomp := congrFun (iteratedDeriv_comp_add_const (n := m) (f := F) (s := T)) x
  simpa only [hfn] using hcomp.symm

private lemma iteratedDeriv_bound_of_Icc {F : ℝ → ℝ} {m : ℕ} {Mm : ℝ}
    (hper : Function.Periodic F (2 * Real.pi))
    (hMm : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv m F x| ≤ Mm) (y : ℝ) :
    |iteratedDeriv m F y| ≤ Mm := by
  have hT : 0 < 2 * Real.pi := by positivity
  let j : ℤ := ⌊y / (2 * Real.pi)⌋
  have hlo : (j : ℝ) * (2 * Real.pi) ≤ y := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hhi : y < ((j : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have hper' := (periodic_iteratedDeriv m hper).int_mul j (y - (j : ℝ) * (2 * Real.pi))
  rw [sub_add_cancel] at hper'
  rw [hper']
  exact hMm _ ⟨by linarith, by linarith⟩

/-- Arbitrary-order periodic Euler–Maclaurin bound from an explicit derivative bound on
$[0, 2\pi]$. -/
theorem abs_periodic_midpoint_sum_sub_integral_le_of_bound {F : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hper : Function.Periodic F (2 * Real.pi)) (hf : ContDiff ℝ m F) {Mm : ℝ}
    (hMm : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv m F x| ≤ Mm)
    {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    |(∑ n ∈ Finset.Icc 1 N, F (2 * Real.pi * ((n : ℝ) + α) / (N : ℝ))) -
        ((N : ℝ) / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), F y| ≤
      ((2 * Real.pi) ^ m * (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) * Mm) *
        (N : ℝ) ^ (1 - (m : ℤ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let c : ℝ := 2 * Real.pi / (N : ℝ)
  let d : ℝ := 2 * Real.pi * α / (N : ℝ)
  have hc_pos : 0 < c := by positivity
  let f : ℝ → ℝ := fun t ↦ F (c * t + d)
  have hf_cd : ContDiff ℝ m f :=
    hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hf_per : Function.Periodic f (N : ℝ) := fun t ↦ by
    dsimp only [f]
    rw [show c * (t + (N : ℝ)) + d = (c * t + d) + 2 * Real.pi by
        dsimp [c, d]; field_simp [hN_pos.ne']; ring]
    exact hper _
  have hf_shift : ∀ r : ℕ, iteratedDeriv r f (N : ℝ) = iteratedDeriv r f 0 := fun r ↦ by
    have hfn : (fun z : ℝ ↦ f (z + (N : ℝ))) = f := funext hf_per
    have hcomp := congrFun (iteratedDeriv_comp_add_const (n := r) (f := f) (s := (N : ℝ))) 0
    simpa only [zero_add, hfn] using hcomp.symm
  have hf_deriv : ∀ x : ℝ, |iteratedDeriv m f x| ≤ (2 * Real.pi / (N : ℝ)) ^ m * Mm := fun x ↦ by
    let G : ℝ → ℝ := fun u ↦ F (u + d)
    have hG : ContDiff ℝ m G := hf.comp (contDiff_id.add contDiff_const)
    have hf_eq : f = fun t ↦ G (c * t) := rfl
    rw [hf_eq, iteratedDeriv_comp_const_mul hG c]
    dsimp only [G]
    rw [iteratedDeriv_comp_add_const, abs_mul, abs_pow, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (iteratedDeriv_bound_of_Icc hper hMm _)
      (pow_nonneg hc_pos.le _)
  have hEM := Asymptotics.abs_euler_maclaurin_remainder_iteratedDeriv_le hm
    (a := (0 : ℤ)) (b := (N : ℤ)) (Mm := (2 * Real.pi / (N : ℝ)) ^ m * Mm)
    (Int.natCast_nonneg N) hf_cd fun x _ ↦ hf_deriv x
  simp only [Int.cast_zero, Int.cast_natCast, sub_zero] at hEM
  have hbd_zero : ∀ r ∈ Finset.Icc 2 m,
      ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
        (iteratedDeriv (r - 1) f (N : ℝ) - iteratedDeriv (r - 1) f 0) = 0 := fun r _ ↦ by
    rw [hf_shift (r - 1), sub_self, mul_zero]
  have hf0 : f (N : ℝ) = f 0 := by simpa using hf_per 0
  rw [hf0, sub_self, zero_div, sub_zero, Finset.sum_eq_zero hbd_zero, sub_zero] at hEM
  have hsum_eq : ∑ n ∈ Finset.Ioc (0 : ℤ) (N : ℤ), f (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, F (2 * Real.pi * ((n : ℝ) + α) / (N : ℝ)) := by
    refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
      (fun n hn ↦ Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
        by have := (Finset.mem_Icc.mp hn).2; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ⟨z.toNat, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hz).1; omega,
          by have := (Finset.mem_Ioc.mp hz).2; omega⟩,
        by have := (Finset.mem_Ioc.mp hz).1; omega⟩)
      (fun n _ ↦ by
        simp only [Int.cast_natCast, f, c, d]; congr 1; field_simp [hN_pos.ne']) |>.symm
  have hint_eq : ∫ x in (0 : ℝ)..(N : ℝ), f x =
      ((N : ℝ) / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), F y := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := F) hc_pos.ne' d
      (a := (0 : ℝ)) (b := (N : ℝ))
    simp only [mul_zero, zero_add, smul_eq_mul] at hcomp
    have hadd : c * (N : ℝ) + d = d + 2 * Real.pi := by
      dsimp [c, d]; field_simp [hN_pos.ne']; ring
    have hcinv : c⁻¹ = (N : ℝ) / (2 * Real.pi) := by dsimp [c]; rw [inv_div]
    rw [show ∫ x in (0 : ℝ)..(N : ℝ), f x = ∫ x in (0 : ℝ)..(N : ℝ), F (c * x + d) from rfl,
      hcomp, hadd, hper.intervalIntegral_add_eq d 0, zero_add, hcinv]
  have hrhs_eq : (N : ℝ) * (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) *
      ((2 * Real.pi / (N : ℝ)) ^ m * Mm) =
      ((2 * Real.pi) ^ m * (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) * Mm) *
        (N : ℝ) ^ (1 - (m : ℤ)) := by
    rw [div_pow, zpow_sub₀ hN_pos.ne', zpow_one, zpow_natCast]; ring
  rwa [hsum_eq, hint_eq, hrhs_eq] at hEM

/-- Arbitrary-order periodic Euler–Maclaurin bound for any $2\pi$-periodic $F \in C^m(\mathbb{R})$.
-/
theorem abs_periodic_midpoint_sum_sub_integral_le {F : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hper : Function.Periodic F (2 * Real.pi)) (hf : ContDiff ℝ m F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ α : ℝ,
      |(∑ n ∈ Finset.Icc 1 N, F (2 * Real.pi * ((n : ℝ) + α) / (N : ℝ))) -
          ((N : ℝ) / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), F y| ≤
        C * (N : ℝ) ^ (1 - (m : ℤ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv m le_rfl).continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi)))
  let Mm := max M 0
  have hMm : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |iteratedDeriv m F x| ≤ Mm :=
    fun x hx ↦ (hM x hx).trans (le_max_left _ _)
  have hC_nn : 0 ≤ (2 * Real.pi) ^ m *
      (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) * Mm :=
    mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg m) (by positivity))) (le_max_right _ _)
  refine ⟨_, hC_nn, fun hN α ↦ abs_periodic_midpoint_sum_sub_integral_le_of_bound
    hm hper hf hMm hN α⟩

private lemma abs_iteratedDeriv_prod_right_le {G : ℝ × ℝ → ℝ} {m : ℕ}
    (hG : ContDiff ℝ m G) (p q : ℝ) :
    |iteratedDeriv m (fun y ↦ G (p, y)) q| ≤ ‖iteratedFDeriv ℝ m G (p, q)‖ := by
  rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  refine ((iteratedFDeriv ℝ m (fun y ↦ G (p, y)) q).le_opNorm (fun _ : Fin m ↦ (1 : ℝ))).trans ?_
  simp only [norm_one, Finset.prod_const_one, mul_one]
  exact hG.contDiffAt.norm_iteratedFDeriv_prod_right_le m le_rfl

private lemma exists_uniform_periodic_midpoint_sum_bound {G : ℝ × ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hG : ContDiff ℝ m G)
    (hper : ∀ p : ℝ, Function.Periodic (fun y ↦ G (p, y)) (2 * Real.pi)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Set.Icc (0 : ℝ) Real.pi, ∀ {N : ℕ}, 1 ≤ N → ∀ α : ℝ,
      |(∑ n ∈ Finset.Icc 1 N, G (p, 2 * Real.pi * ((n : ℝ) + α) / (N : ℝ))) -
          ((N : ℝ) / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), G (p, y)| ≤
        C * (N : ℝ) ^ (1 - (m : ℤ)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hG.continuous_iteratedFDeriv le_rfl).continuousOn
      (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
  let Mm := max M 0
  have hMm : ∀ p ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      |iteratedDeriv m (fun z ↦ G (p, z)) y| ≤ Mm := fun p hp y hy ↦
    (abs_iteratedDeriv_prod_right_le hG p y).trans
      ((hM (p, y) ⟨hp, hy⟩).trans (le_max_left _ _))
  have hC_nn : 0 ≤ (2 * Real.pi) ^ m *
      (Asymptotics.bernoulliPolyBound m / (m.factorial : ℝ)) * Mm :=
    mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (Asymptotics.bernoulliPolyBound_nonneg m) (by positivity))) (le_max_right _ _)
  refine ⟨_, hC_nn, fun p hp N hN α ↦ abs_periodic_midpoint_sum_sub_integral_le_of_bound hm
    (hper p) (hG.comp (contDiff_const.prodMk contDiff_id)) (hMm p hp) hN α⟩

private lemma unperturbedMomentum_mem_Icc_pi {N l : ℕ} (hl : l ≤ N + 1) :
    unperturbedMomentum N l ∈ Set.Icc 0 Real.pi := by
  rw [unperturbedMomentum_def]
  have hden : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
  have hl' : (l : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hl
  nlinarith [Real.pi_pos]

private lemma unperturbedMomentum_odd_eq_shifted (M n : ℕ) (hn : 1 ≤ n) :
    unperturbedMomentum (2 * M) (2 * n - 1) =
      2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / ((2 * M + 1 : ℕ) : ℝ) := by
  rw [unperturbedMomentum_def]
  have hn' : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hn']; push_cast; ring

private lemma unperturbedMomentum_odd_reflect {M n : ℕ} (hn1 : M + 2 ≤ n)
    (hn2 : n ≤ 2 * M + 1) :
    unperturbedMomentum (2 * M) (2 * n - 1) =
      2 * Real.pi - unperturbedMomentum (2 * M) (2 * (2 * M + 2 - n) - 1) := by
  rw [unperturbedMomentum_def, unperturbedMomentum_def]
  have hsum : ((2 * n - 1 : ℕ) : ℝ) + ((2 * (2 * M + 2 - n) - 1 : ℕ) : ℝ) =
      2 * (2 * (M : ℝ) + 1) := by
    have heq : (2 * n - 1) + (2 * (2 * M + 2 - n) - 1) = 2 * (2 * M + 1) := by omega
    exact_mod_cast heq
  have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hden]; linarith [hsum]

private lemma unperturbedMomentum_even_reflect {M n : ℕ} (hn2 : n ≤ 2 * M) :
    2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ) =
      2 * Real.pi - unperturbedMomentum (2 * M) (2 * (2 * M + 1 - n)) := by
  rw [unperturbedMomentum_def]
  have hsum : (n : ℝ) + ((2 * M + 1 - n : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
    have heq : n + (2 * M + 1 - n) = 2 * M + 1 := by omega
    exact_mod_cast heq
  have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hden]; linarith [hsum]

private lemma sum_Icc_two_mul_add_one_odd_eq {g : ℝ → ℝ} (M : ℕ)
    (hg : ∀ q : ℝ, g (2 * Real.pi - q) = g q) :
    (∑ n ∈ Finset.Icc 1 (2 * M + 1),
        g (unperturbedMomentum (2 * M) (2 * n - 1))) =
      2 * (∑ n ∈ Finset.Icc 1 M, g (unperturbedMomentum (2 * M) (2 * n - 1))) + g Real.pi := by
  have h1 : Finset.Icc 1 (2 * M + 1) =
      Finset.Icc 1 M ∪ ({M + 1} ∪ Finset.Icc (M + 2) (2 * M + 1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint (Finset.Icc 1 M) ({M + 1} ∪ Finset.Icc (M + 2) (2 * M + 1)) := by
    rw [Finset.disjoint_left]; intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hn hm; omega
  have hd2 : Disjoint ({M + 1} : Finset ℕ) (Finset.Icc (M + 2) (2 * M + 1)) := by
    rw [Finset.disjoint_left]; intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hn hm; omega
  rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
    show 2 * (M + 1) - 1 = 2 * M + 1 by omega, unperturbedMomentum_succ_self (2 * M)]
  have href : ∑ n ∈ Finset.Icc (M + 2) (2 * M + 1),
      g (unperturbedMomentum (2 * M) (2 * n - 1)) =
      ∑ n ∈ Finset.Icc 1 M, g (unperturbedMomentum (2 * M) (2 * n - 1)) :=
    Finset.sum_bij (fun n _ ↦ 2 * M + 2 - n)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).2; omega,
        by have := (Finset.mem_Icc.mp hn).1; omega⟩)
      (fun a ha b hb h ↦ by
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)
      (fun k hk ↦ ⟨2 * M + 2 - k, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
        by have := (Finset.mem_Icc.mp hk).1; omega⟩,
        by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (fun n hn ↦ by
        rw [unperturbedMomentum_odd_reflect (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2, hg])
  rw [href]; ring

private lemma sum_Icc_two_mul_add_one_even_eq {g : ℝ → ℝ} (M : ℕ)
    (hg_sym : ∀ q : ℝ, g (2 * Real.pi - q) = g q) (hg_per : g (2 * Real.pi) = g 0) :
    (∑ n ∈ Finset.Icc 1 (2 * M + 1),
        g (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) =
      2 * (∑ m ∈ Finset.Icc 1 M, g (unperturbedMomentum (2 * M) (2 * m))) + g 0 := by
  have h1 : Finset.Icc 1 (2 * M + 1) =
      Finset.Icc 1 M ∪ (Finset.Icc (M + 1) (2 * M) ∪ {2 * M + 1}) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M) ∪ {2 * M + 1}) := by
    rw [Finset.disjoint_left]; intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hn hm; omega
  have hd2 : Disjoint (Finset.Icc (M + 1) (2 * M)) ({2 * M + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hn hm; omega
  rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hfirst : ∑ n ∈ Finset.Icc 1 M, g (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M, g (unperturbedMomentum (2 * M) (2 * m)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [unperturbedMomentum_def]; congr 1; push_cast; ring
  have hsecond : ∑ n ∈ Finset.Icc (M + 1) (2 * M),
        g (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M, g (unperturbedMomentum (2 * M) (2 * m)) :=
    Finset.sum_bij (fun n _ ↦ 2 * M + 1 - n)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).2; omega,
        by have := (Finset.mem_Icc.mp hn).1; omega⟩)
      (fun a ha b hb h ↦ by
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)
      (fun k hk ↦ ⟨2 * M + 1 - k, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
        by have := (Finset.mem_Icc.mp hk).1; omega⟩,
        by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩)
      (fun n hn ↦ by
        rw [unperturbedMomentum_even_reflect (Finset.mem_Icc.mp hn).2, hg_sym])
  have hlast : g (2 * Real.pi * (((2 * M + 1 : ℕ) : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ)) = g 0 := by
    have hne : ((2 * M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [add_zero, mul_div_cancel_right₀ _ hne, hg_per]
  rw [hfirst, hsecond, hlast]; ring

private lemma integral_two_pi_eq_two_mul_of_symm {g : ℝ → ℝ} (hg : Continuous g)
    (hsym : ∀ q : ℝ, g (2 * Real.pi - q) = g q) :
    ∫ q in (0 : ℝ)..(2 * Real.pi), g q = 2 * ∫ q in (0 : ℝ)..Real.pi, g q := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2 * Real.pi))]
  have h2nd : ∫ q in Real.pi..(2 * Real.pi), g q = ∫ q in (0 : ℝ)..Real.pi, g q := by
    have hsub := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    have hsym' : ∫ q in Real.pi..(2 * Real.pi), g (2 * Real.pi - q) =
        ∫ q in Real.pi..(2 * Real.pi), g q := intervalIntegral.integral_congr fun q _ ↦ hsym q
    rw [show 2 * Real.pi - 2 * Real.pi = (0 : ℝ) by ring,
      show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsym', hsub]
  rw [h2nd, two_mul]

private lemma quadraticAsympTerm_eq_sum_dslope {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) {M m : ℕ} (hmM : m ≤ M) :
    quadraticAsympTerm v J M m = (2 / (2 * (M : ℝ) + 1) ^ 2) * ∑ n ∈ Finset.Icc 1 M,
      (dslope (dispersionPhaseSqDeriv v J)
          (realDispersion (unperturbedMomentum (2 * M) (2 * m)))
          (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1))) -
        (dslope (dispersionPhaseProd v J)
          (realDispersion (unperturbedMomentum (2 * M) (2 * m)))
          (realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)))) ^ 2) := by
  rw [quadraticAsympTerm_def]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hne := realDispersion_unperturbedMomentum_ne hn.1 hn.2 hmM
  have hΦ2 : ∀ q : ℝ, deriv (fun t ↦ deriv realDispersion t * scatteringPhase v J t ^ 2) q =
      dispersionPhaseSqDeriv v J (realDispersion q) := fun q ↦ by
    have hfun : (fun t ↦ deriv realDispersion t * scatteringPhase v J t ^ 2) =
        fun t ↦ 2 * Real.sin t * scatteringPhase v J t ^ 2 := by
      ext t; rw [deriv_realDispersion]
    rw [hfun, deriv_realDispersion_mul_scatteringPhase_sq hv q]
  have hΦ : ∀ q : ℝ, deriv realDispersion q * scatteringPhase v J q =
      dispersionPhaseProd v J (realDispersion q) := fun q ↦ by
    rw [deriv_realDispersion, deriv_realDispersion_mul_scatteringPhase hv q]
  rw [hΦ2, hΦ2, hΦ, hΦ, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]
  have hsub : realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) -
      realDispersion (unperturbedMomentum (2 * M) (2 * m)) ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]; ring

/-- Uniform $O(M^{-2})$ replacement of `quadraticAsympTerm` by its momentum integral
(Eq. (4.12)). -/
theorem abs_quadraticAsympTerm_sub_integral_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ m ∈ Finset.Icc 1 M,
      |quadraticAsympTerm v J M m -
        (1 / (Real.pi * (2 * (M : ℝ) + 1))) *
          ∫ q in (0 : ℝ)..Real.pi,
            (dslope (dispersionPhaseSqDeriv v J)
                (realDispersion (unperturbedMomentum (2 * M) (2 * m))) (realDispersion q) -
              dslope (dispersionPhaseProd v J)
                (realDispersion (unperturbedMomentum (2 * M) (2 * m))) (realDispersion q) ^ 2)| ≤
        C / (2 * (M : ℝ) + 1) ^ 2 := by
  let Q : ℝ × ℝ → ℝ := fun p ↦
    dslope (dispersionPhaseSqDeriv v J) (realDispersion p.1) (realDispersion p.2) -
      dslope (dispersionPhaseProd v J) (realDispersion p.1) (realDispersion p.2) ^ 2
  have hQ_contDiff : ContDiff ℝ (⊤ : ℕ∞) Q := by
    have hD2 : ContDiff ℝ (⊤ : ℕ∞) (fun ab : ℝ × ℝ ↦
        dslope (dispersionPhaseSqDeriv v J) ab.1 ab.2) :=
      contDiff_dslope_of_contDiff (contDiff_dispersionPhaseSqDeriv v J)
    have hD1 : ContDiff ℝ (⊤ : ℕ∞) (fun ab : ℝ × ℝ ↦
        dslope (dispersionPhaseProd v J) ab.1 ab.2) :=
      contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)
    have hω : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (realDispersion p.1, realDispersion p.2)) :=
      (contDiff_realDispersion.comp contDiff_fst).prodMk
        (contDiff_realDispersion.comp contDiff_snd)
    exact (hD2.comp hω).sub ((hD1.comp hω).pow 2)
  have hQ_per : ∀ p : ℝ, Function.Periodic (fun q ↦ Q (p, q)) (2 * Real.pi) := fun p q ↦ by
    simp only [Q, realDispersion_add_two_pi]
  have hQ_sym : ∀ p q : ℝ, Q (p, 2 * Real.pi - q) = Q (p, q) := fun p q ↦ by
    simp only [Q, realDispersion_two_pi_sub]
  obtain ⟨C₁, hC₁, hEM⟩ := exists_uniform_periodic_midpoint_sum_bound (m := 1) le_rfl
    (hQ_contDiff.of_le (by simp)) hQ_per
  obtain ⟨M_Q, hMQ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hQ_contDiff.continuous.continuousOn (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi))
  let B_Q := max M_Q 0
  have hBQ : ∀ p ∈ Set.Icc (0 : ℝ) Real.pi, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, |Q (p, q)| ≤ B_Q :=
    fun p hp q hq ↦ (Real.norm_eq_abs (Q (p, q)) ▸ hMQ (p, q) ⟨hp, hq⟩).trans (le_max_left _ _)
  refine ⟨C₁ + B_Q, by positivity, fun {M} hM m hm ↦ ?_⟩
  rw [Finset.mem_Icc] at hm
  set k := unperturbedMomentum (2 * M) (2 * m)
  have hk_mem : k ∈ Set.Icc (0 : ℝ) Real.pi := unperturbedMomentum_mem_Icc_pi (by omega)
  have hS1_eq : quadraticAsympTerm v J M m = (2 / (2 * (M : ℝ) + 1) ^ 2) *
      ((1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 (2 * M + 1),
          Q (k, 2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / (2 * (M : ℝ) + 1))) -
        (1 / 2 : ℝ) * Q (k, Real.pi)) := by
    rw [quadraticAsympTerm_eq_sum_dslope hv hm.2]
    have hodd := sum_Icc_two_mul_add_one_odd_eq (g := fun q ↦ Q (k, q)) M (hQ_sym k)
    have hshift : (∑ n ∈ Finset.Icc 1 (2 * M + 1),
          Q (k, unperturbedMomentum (2 * M) (2 * n - 1))) =
        ∑ n ∈ Finset.Icc 1 (2 * M + 1),
          Q (k, 2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / (2 * (M : ℝ) + 1)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [unperturbedMomentum_odd_eq_shifted M n (Finset.mem_Icc.mp hn).1]; push_cast; rfl
    rw [hshift] at hodd
    have hsum_half : ∑ n ∈ Finset.Icc 1 M, Q (k, unperturbedMomentum (2 * M) (2 * n - 1)) =
        (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 (2 * M + 1),
          Q (k, 2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / (2 * (M : ℝ) + 1))) -
          (1 / 2 : ℝ) * Q (k, Real.pi) := by linarith
    change (2 / (2 * (M : ℝ) + 1) ^ 2) * ∑ n ∈ Finset.Icc 1 M,
      Q (k, unperturbedMomentum (2 * M) (2 * n - 1)) = _
    rw [hsum_half]
  have hInt_sym : ∫ q in (0 : ℝ)..(2 * Real.pi), Q (k, q) =
      2 * ∫ q in (0 : ℝ)..Real.pi, Q (k, q) :=
    integral_two_pi_eq_two_mul_of_symm (hQ_contDiff.continuous.comp
      (continuous_const.prodMk continuous_id)) (hQ_sym k)
  have hEM_k := hEM k hk_mem (N := 2 * M + 1) (by omega) (-1 / 2 : ℝ)
  simp only [sub_self, zpow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hEM_k
  have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have hdiff_eq : quadraticAsympTerm v J M m -
      (1 / (Real.pi * (2 * (M : ℝ) + 1))) * ∫ q in (0 : ℝ)..Real.pi, Q (k, q) =
      (1 / (2 * (M : ℝ) + 1) ^ 2) *
        (((∑ n ∈ Finset.Icc 1 (2 * M + 1),
            Q (k, 2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / (2 * (M : ℝ) + 1))) -
          ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ q in (0 : ℝ)..(2 * Real.pi), Q (k, q)) -
          Q (k, Real.pi)) := by
    rw [hS1_eq, hInt_sym]; field_simp [hden, Real.pi_ne_zero]; ring
  change |quadraticAsympTerm v J M m -
      (1 / (Real.pi * (2 * (M : ℝ) + 1))) * ∫ q in (0 : ℝ)..Real.pi, Q (k, q)| ≤ _
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (M : ℝ) + 1) ^ 2),
    one_div_mul_eq_div]
  have hQpi := hBQ k hk_mem Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  have htot := (abs_sub _ _).trans (add_le_add hEM_k hQpi)
  exact div_le_div_of_nonneg_right htot (sq_nonneg _)

/-- Large-$M$ approximation of $\sum_{m=1}^M S_m^{(1)}$ by the `dslope` double integrals
(Eq. (4.23)). -/
theorem abs_sum_quadraticAsympTerm_sub_double_integral_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) -
        ((1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
            dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q)) -
          (1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
            dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2))| ≤
        C / (2 * (M : ℝ) + 1) := by
  let Q : ℝ → ℝ → ℝ := fun k q ↦
    dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q) -
      dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2
  let F₁ : ℝ → ℝ := fun k ↦ ∫ q in (0 : ℝ)..Real.pi, Q k q
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Q) := by
    have hD2 := contDiff_dslope_of_contDiff (contDiff_dispersionPhaseSqDeriv v J)
    have hD1 := contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)
    have hω : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (realDispersion p.1, realDispersion p.2)) :=
      (contDiff_realDispersion.comp contDiff_fst).prodMk
        (contDiff_realDispersion.comp contDiff_snd)
    exact (hD2.comp hω).sub ((hD1.comp hω).pow 2)
  have hF₁_cd : ContDiff ℝ (⊤ : ℕ∞) F₁ := by
    have hEq : F₁ = fun k : ℝ ↦
        Real.pi * ∫ u : unitInterval, (1 : ℝ) • Q k (Real.pi * (u : ℝ)) := by
      ext k; dsimp only [F₁]
      have hmul := intervalIntegral.integral_comp_mul_left (Q k) Real.pi_ne_zero
        (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hmul; simp only [one_smul]
      rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t : ℝ ↦ Q k (Real.pi * t)),
        hmul, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    rw [hEq]
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Q p.1 (Real.pi * p.2)) Set.univ :=
      (hQ_cd.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).contDiffOn
    have hInt : ContDiff ℝ (⊤ : ℕ∞)
        (fun k : ℝ ↦ ∫ u : unitInterval, (1 : ℝ) • Q k (Real.pi * (u : ℝ))) := by
      simpa only [← contDiffOn_univ] using TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF
        (fun _ _ _ ↦ Set.mem_univ _)
    exact contDiff_const.mul hInt
  have hF₁_per : Function.Periodic F₁ (2 * Real.pi) := fun k ↦ by
    simp only [F₁, Q, realDispersion_add_two_pi]
  have hF₁_sym : ∀ k : ℝ, F₁ (2 * Real.pi - k) = F₁ k := fun k ↦ by
    simp only [F₁, Q, realDispersion_two_pi_sub]
  obtain ⟨C₀, hC₀, hS1a⟩ := abs_quadraticAsympTerm_sub_integral_le hv
  obtain ⟨C₁, hC₁, hEM⟩ := abs_periodic_midpoint_sum_sub_integral_le (m := 1) le_rfl hF₁_per
    (hF₁_cd.of_le (by simp))
  have hSplit : (1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi,
        ∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q)) -
      (1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi,
        ∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2) =
      (1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, F₁ k := by
    have hD2_cont : Continuous fun p : ℝ × ℝ ↦
        dslope (dispersionPhaseSqDeriv v J) (realDispersion p.1) (realDispersion p.2) :=
      (contDiff_dslope_of_contDiff (contDiff_dispersionPhaseSqDeriv v J)).continuous.comp
        ((continuous_realDispersion.comp continuous_fst).prodMk
          (continuous_realDispersion.comp continuous_snd))
    have hD1_cont : Continuous fun p : ℝ × ℝ ↦
        dslope (dispersionPhaseProd v J) (realDispersion p.1) (realDispersion p.2) ^ 2 :=
      ((contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)).continuous.comp
        ((continuous_realDispersion.comp continuous_fst).prodMk
          (continuous_realDispersion.comp continuous_snd))).pow 2
    have hI2 : ∀ k : ℝ, IntervalIntegrable (fun q ↦
        dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q))
        volume 0 Real.pi := fun k ↦
      (hD2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
    have hI1 : ∀ k : ℝ, IntervalIntegrable (fun q ↦
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2)
        volume 0 Real.pi := fun k ↦
      (hD1_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
    have hinner : ∀ k : ℝ, F₁ k =
        (∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q)) -
        (∫ q in (0 : ℝ)..Real.pi,
          dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2) := fun k ↦
      intervalIntegral.integral_sub (hI2 k) (hI1 k)
    have hcont_zero_pi : ∀ {G : ℝ × ℝ → ℝ}, Continuous G →
        Continuous (fun k : ℝ ↦ ∫ q in (0 : ℝ)..Real.pi, G (k, q)) := fun {G} hG ↦ by
      have hEq : (fun k : ℝ ↦ ∫ q in (0 : ℝ)..Real.pi, G (k, q)) =
          fun k : ℝ ↦ Real.pi * ∫ u : unitInterval, (1 : ℝ) • G (k, Real.pi * (u : ℝ)) := by
        ext k
        have hmul := intervalIntegral.integral_comp_mul_left (fun q ↦ G (k, q)) Real.pi_ne_zero
          (a := (0 : ℝ)) (b := 1)
        rw [mul_zero, mul_one, smul_eq_mul] at hmul; simp only [one_smul]
        rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
            (f := fun t : ℝ ↦ G (k, Real.pi * t)),
          hmul, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
      rw [hEq, continuous_iff_continuousAt]; intro k₀
      have hF : ContinuousOn (fun p : ℝ × ℝ ↦ G (p.1, Real.pi * p.2)) Set.univ :=
        (hG.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
      exact continuousAt_const.mul (TauCeti.continuousAt_integral_smul_of_continuousOn
        (g := fun _ : unitInterval ↦ (1 : ℝ)) (ι := (Subtype.val : unitInterval → ℝ))
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF fun _ ↦ Set.mem_univ _)
    have hO2 : IntervalIntegrable (fun k ↦ ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q))
        volume 0 Real.pi :=
      (hcont_zero_pi hD2_cont).intervalIntegrable 0 Real.pi
    have hO1 : IntervalIntegrable (fun k ↦ ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2)
        volume 0 Real.pi :=
      (hcont_zero_pi hD1_cont).intervalIntegrable 0 Real.pi
    simp_rw [hinner, intervalIntegral.integral_sub hO2 hO1]; ring
  rw [hSplit]
  refine ⟨C₀ / 2 + (C₁ + |F₁ 0|) / (2 * Real.pi), by positivity, fun {M} hM ↦ ?_⟩
  have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
  have hsum1 : |(∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) -
      (1 / (Real.pi * (2 * (M : ℝ) + 1))) *
        ∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m))| ≤
      C₀ / (2 * (2 * (M : ℝ) + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hS1a hM)).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hMhalf : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by linarith)
    calc (M : ℝ) * (C₀ / (2 * (M : ℝ) + 1) ^ 2)
        = (C₀ / (2 * (M : ℝ) + 1)) * ((M : ℝ) / (2 * (M : ℝ) + 1)) := by
            rw [sq, div_mul_div_comm]; ring
      _ ≤ (C₀ / (2 * (M : ℝ) + 1)) * (1 / 2) := by gcongr
      _ = C₀ / (2 * (2 * (M : ℝ) + 1)) := by field_simp [hden.ne']
  have heven := sum_Icc_two_mul_add_one_even_eq M hF₁_sym
    (by simpa using hF₁_per 0)
  have hInt_F1 : ∫ k in (0 : ℝ)..(2 * Real.pi), F₁ k = 2 * ∫ k in (0 : ℝ)..Real.pi, F₁ k :=
    integral_two_pi_eq_two_mul_of_symm hF₁_cd.continuous hF₁_sym
  have hEM_M := hEM (N := 2 * M + 1) (by omega) 0
  simp only [sub_self, zpow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hEM_M
  have hdiff2 : (1 / (Real.pi * (2 * (M : ℝ) + 1))) *
        (∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m))) -
      (1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, F₁ k =
      (1 / (2 * Real.pi * (2 * (M : ℝ) + 1))) *
        (((∑ n ∈ Finset.Icc 1 (2 * M + 1),
            F₁ (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) -
          ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ k in (0 : ℝ)..(2 * Real.pi), F₁ k) -
          F₁ 0) := by
    have hsum_F1 : ∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m)) =
        (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 (2 * M + 1),
            F₁ (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ)) - F₁ 0) := by
      linarith
    rw [hsum_F1, hInt_F1]
    field_simp [hden.ne', Real.pi_ne_zero]; ring
  have hsum2 : |(1 / (Real.pi * (2 * (M : ℝ) + 1))) *
        (∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m))) -
      (1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, F₁ k| ≤
      (C₁ + |F₁ 0|) / (2 * Real.pi * (2 * (M : ℝ) + 1)) := by
    rw [hdiff2, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi * (2 * (M : ℝ) + 1))),
      one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (by positivity)
    push_cast; exact hEM_M
  calc |(∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) -
        (1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, F₁ k|
      ≤ |(∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) -
          (1 / (Real.pi * (2 * (M : ℝ) + 1))) *
            ∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m))| +
        |(1 / (Real.pi * (2 * (M : ℝ) + 1))) *
            (∑ m ∈ Finset.Icc 1 M, F₁ (unperturbedMomentum (2 * M) (2 * m))) -
          (1 / (2 * Real.pi ^ 2)) * ∫ k in (0 : ℝ)..Real.pi, F₁ k| := abs_sub_le _ _ _
    _ ≤ C₀ / (2 * (2 * (M : ℝ) + 1)) + (C₁ + |F₁ 0|) / (2 * Real.pi * (2 * (M : ℝ) + 1)) :=
        add_le_add hsum1 hsum2
    _ = (C₀ / 2 + (C₁ + |F₁ 0|) / (2 * Real.pi)) / (2 * (M : ℝ) + 1) := by
        field_simp [hden.ne', Real.pi_ne_zero]

/-- Limit of the quadratic asymptotic sum (Eq. (4.25)):
$\lim_{M \to \infty} \sum_{m=1}^M S_m^{(1)} = \frac{1}{\pi^2}\int_0^4 \delta(\lambda_1)\,
\mathcal{P}\!\int_0^4 \frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2\,
\mathrm{d}\lambda_1$. -/
theorem tendsto_sum_quadraticAsympTerm {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) atTop
      (𝓝 ((1 / Real.pi ^ 2) *
        ∫ lam₁ in (0 : ℝ)..4, spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁)) := by
  obtain ⟨C, hC, hbd⟩ := abs_sum_quadraticAsympTerm_sub_double_integral_le hv
  have hval : (1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseSqDeriv v J) (realDispersion k) (realDispersion q)) -
      (1 / (2 * Real.pi ^ 2)) * (∫ k in (0 : ℝ)..Real.pi, ∫ q in (0 : ℝ)..Real.pi,
        dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q) ^ 2) =
      (1 / Real.pi ^ 2) *
        ∫ lam₁ in (0 : ℝ)..4, spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ := by
    rw [integral_dslope_dispersionPhaseSqDeriv_eq_zero v J, mul_zero, zero_sub, ← neg_mul,
      ← neg_half_pi_sq_double_integral_dslope_eq hv]
  have hle : ∀ᶠ M : ℕ in atTop,
      ‖(∑ m ∈ Finset.Icc 1 M, quadraticAsympTerm v J M m) -
        ((1 / Real.pi ^ 2) * ∫ lam₁ in (0 : ℝ)..4,
          spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁)‖ ≤ C / (2 * (M : ℝ) + 1) := by
    rw [eventually_atTop]
    exact ⟨1, fun M hM ↦ by rw [Real.norm_eq_abs, ← hval]; exact hbd hM⟩
  have h0 : Tendsto (fun M : ℕ ↦ C / (2 * (M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hle h0)

private lemma realDispersion_eq_ae_ne {k₀ : ℝ} :
    ∀ᵐ q : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      realDispersion q ≠ realDispersion k₀ := by
  have hIoc_eq : Set.Ioc (0 : ℝ) (2 * Real.pi) =
      Set.Ioc (0 : ℝ) Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) := by
    ext q; simp only [Set.mem_Ioc, Set.mem_union]; constructor
    · rintro ⟨h0, h2⟩; rcases le_or_gt q Real.pi with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h0, hle⟩ | ⟨hgt, h2⟩)
      · exact ⟨h0, hle.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨Real.pi_pos.trans hgt, h2⟩
  have h1 : ∀ᵐ q ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
      realDispersion q ≠ realDispersion k₀ := by
    by_cases hex : ∃ a ∈ Set.Icc (0 : ℝ) Real.pi, realDispersion a = realDispersion k₀
    · obtain ⟨a, ha, ha_eq⟩ := hex
      have hae : ∀ᵐ q : ℝ, q ≠ a := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with q hq hqa
      rw [← ha_eq]
      rcases lt_or_gt_of_ne hqa with hlt | hgt
      · exact (strictMonoOn_realDispersion ⟨hq.1.le, hq.2⟩ ha hlt).ne
      · exact (strictMonoOn_realDispersion ha ⟨hq.1.le, hq.2⟩ hgt).ne'
    · push Not at hex
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      exact hex q ⟨hq.1.le, hq.2⟩
  have h2 : ∀ᵐ q ∂(volume.restrict (Set.Ioc Real.pi (2 * Real.pi))),
      realDispersion q ≠ realDispersion k₀ := by
    by_cases hex : ∃ a ∈ Set.Icc (0 : ℝ) Real.pi, realDispersion a = realDispersion k₀
    · obtain ⟨a, ha, ha_eq⟩ := hex
      have hae : ∀ᵐ q : ℝ, q ≠ 2 * Real.pi - a := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with q hq hqa
      rw [← ha_eq, ← realDispersion_two_pi_sub q]
      have hq' : 2 * Real.pi - q ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [hq.2], by linarith [hq.1]⟩
      have hne' : 2 * Real.pi - q ≠ a := fun heq ↦ hqa (by linarith)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (strictMonoOn_realDispersion hq' ha hlt).ne
      · exact (strictMonoOn_realDispersion ha hq' hgt).ne'
    · push Not at hex
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      rw [← realDispersion_two_pi_sub q]
      exact hex (2 * Real.pi - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [ae_iff] at h1 h2 ⊢
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc] at h1 h2 ⊢
  have hsub : {q : ℝ | ¬realDispersion q ≠ realDispersion k₀} ∩ Set.Ioc 0 (2 * Real.pi) =
      ({q : ℝ | ¬realDispersion q ≠ realDispersion k₀} ∩ Set.Ioc 0 Real.pi) ∪
      ({q : ℝ | ¬realDispersion q ≠ realDispersion k₀} ∩ Set.Ioc Real.pi (2 * Real.pi)) := by
    rw [hIoc_eq, Set.inter_union_distrib_left]
  rw [hsub]
  exact measure_union_null h1 h2

/-- Integral of `leadQuotient` over $[0, 2\pi]$ (Eq. (4.18)):
$\int_0^{2\pi} R_m(q)\,\mathrm{d}q = -2 I(\omega(k_{2m}))$. -/
theorem integral_two_pi_leadQuotient_eq {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (M m : ℕ) :
    ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q =
      -2 * spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m))) := by
  let k := unperturbedMomentum (2 * M) (2 * m)
  let F₀ : ℝ → ℝ := fun q ↦ -dslope (dispersionPhaseProd v J) (realDispersion k) (realDispersion q)
  have hF₀_cont : Continuous F₀ :=
    ((contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)).continuous.comp
      (continuous_const.prodMk continuous_realDispersion)).neg
  have hInt_ae : ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q =
      ∫ q in (0 : ℝ)..(2 * Real.pi), F₀ q := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    refine integral_congr_ae ((@realDispersion_eq_ae_ne k).mono fun q hω ↦ ?_)
    dsimp only [F₀, k]
    rw [leadQuotient_def, deriv_realDispersion, deriv_realDispersion,
      deriv_realDispersion_mul_scatteringPhase hv,
      deriv_realDispersion_mul_scatteringPhase hv, dslope_of_ne _ hω, slope_def_field]
    have hsub : realDispersion q - realDispersion (unperturbedMomentum (2 * M) (2 * m)) ≠ 0 :=
      sub_ne_zero.mpr hω
    field_simp [hsub]; ring
  rw [hInt_ae, integral_two_pi_eq_two_mul_of_symm hF₀_cont (fun q ↦ by
      simp only [F₀, realDispersion_two_pi_sub])]
  dsimp only [F₀]
  rw [intervalIntegral.integral_neg, ← spectralPV_realDispersion_eq_all hv k]
  dsimp only [k]; ring

/-- Arbitrary-order uniform periodic Euler–Maclaurin bound for `leadQuotient` sums (Eq. (4.16)).
-/
theorem abs_sum_leadQuotient_sub_le {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    (μ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ m ∈ Finset.Icc 1 M,
      |(∑ n ∈ Finset.Icc 1 (2 * M + 1),
          leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1))) -
        ((2 * (M : ℝ) + 1) / (2 * Real.pi)) *
          ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q| ≤
        C / (2 * (M : ℝ) + 1) ^ μ := by
  let R : ℝ × ℝ → ℝ := fun p ↦ -dslope (dispersionPhaseProd v J)
    (realDispersion p.1) (realDispersion p.2)
  have hR_cd : ContDiff ℝ (⊤ : ℕ∞) R :=
    ((contDiff_dslope_of_contDiff (contDiff_dispersionPhaseProd v J)).comp
      ((contDiff_realDispersion.comp contDiff_fst).prodMk
        (contDiff_realDispersion.comp contDiff_snd))).neg
  have hR_per : ∀ p : ℝ, Function.Periodic (fun q ↦ R (p, q)) (2 * Real.pi) := fun p q ↦ by
    simp only [R, realDispersion_add_two_pi]
  obtain ⟨C, hC, hEM⟩ := exists_uniform_periodic_midpoint_sum_bound (m := μ + 1) (by omega)
    (hR_cd.of_le (by simp)) hR_per
  refine ⟨C, hC, fun {M} hM m hm ↦ ?_⟩
  rw [Finset.mem_Icc] at hm
  set k := unperturbedMomentum (2 * M) (2 * m)
  have hk_mem : k ∈ Set.Icc (0 : ℝ) Real.pi := unperturbedMomentum_mem_Icc_pi (by omega)
  have hsum_eq : (∑ n ∈ Finset.Icc 1 (2 * M + 1),
      leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1))) =
      ∑ n ∈ Finset.Icc 1 (2 * M + 1),
        R (k, 2 * Real.pi * ((n : ℝ) + (-1 / 2 : ℝ)) / ((2 * M + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [← unperturbedMomentum_odd_eq_shifted M n hn.1]
    have hω_ne : realDispersion (unperturbedMomentum (2 * M) (2 * n - 1)) ≠ realDispersion k := by
      rcases lt_trichotomy n (M + 1) with hn_lt | rfl | hn_gt
      · exact realDispersion_unperturbedMomentum_ne hn.1 (by omega) hm.2
      · rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega, unperturbedMomentum_succ_self (2 * M),
          realDispersion_pi]
        have hlt := strictMonoOn_realDispersion hk_mem ⟨Real.pi_pos.le, le_rfl⟩
          (by dsimp only [k]; rw [unperturbedMomentum_def]
              have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
              push_cast; rw [div_lt_iff₀ hden]
              have hm_lt : (2 * (m : ℝ)) < 2 * (M : ℝ) + 1 := by
                exact_mod_cast (by omega : 2 * m < 2 * M + 1)
              nlinarith [Real.pi_pos])
        rw [realDispersion_pi] at hlt; exact hlt.ne'
      · have hn_ref : M + 2 ≤ n := hn_gt
        rw [unperturbedMomentum_odd_reflect hn_ref hn.2, realDispersion_two_pi_sub]
        exact realDispersion_unperturbedMomentum_ne (by omega) (by omega) hm.2
    dsimp only [k] at hω_ne
    dsimp only [R, k]
    rw [leadQuotient_def, deriv_realDispersion, deriv_realDispersion,
      deriv_realDispersion_mul_scatteringPhase hv,
      deriv_realDispersion_mul_scatteringPhase hv, dslope_of_ne _ hω_ne, slope_def_field]
    have hsub := sub_ne_zero.mpr hω_ne
    field_simp [hsub]; ring
  have hint_eq : ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q =
      ∫ q in (0 : ℝ)..(2 * Real.pi), R (k, q) := by
    rw [integral_two_pi_leadQuotient_eq hv M m,
      integral_two_pi_eq_two_mul_of_symm (g := fun q ↦ R (k, q))
        (hR_cd.continuous.comp (continuous_const.prodMk continuous_id))
        (fun q ↦ by dsimp only [R]; rw [realDispersion_two_pi_sub])]
    dsimp only [R]
    rw [intervalIntegral.integral_neg, ← spectralPV_realDispersion_eq_all hv k]
    dsimp only [k]; ring
  have hEM_k := hEM k hk_mem (N := 2 * M + 1) (by omega) (-1 / 2 : ℝ)
  push_cast at hEM_k
  have hpow : ((2 * (M : ℝ) + 1) ^ (1 - ((μ : ℤ) + 1))) =
      ((2 * (M : ℝ) + 1) ^ μ)⁻¹ := by
    have h1 : (1 - ((μ : ℤ) + 1)) = -(μ : ℤ) := by omega
    rw [h1, zpow_neg, zpow_natCast]
  rw [hsum_eq, hint_eq]; push_cast
  refine hEM_k.trans_eq ?_
  rw [hpow, div_eq_mul_inv]

/-- Uniform $O(M^{-2})$ asymptotic formula for `leadingAsympTerm` (Eq. (4.21)). -/
theorem abs_leadingAsympTerm_sub_le {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ m ∈ Finset.Icc 1 M,
      |leadingAsympTerm v J M m -
        (-spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m))) / Real.pi -
          (1 / (2 * (M : ℝ) + 1)) *
            ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
              scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m))) /
              (4 - realDispersion (unperturbedMomentum (2 * M) (2 * m)))))| ≤
        C / (2 * (M : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, hRm2⟩ := abs_sum_leadQuotient_sub_le hv 1
  refine ⟨C, hC, fun {M} hM m hm ↦ ?_⟩
  rw [Finset.mem_Icc] at hm
  set k := unperturbedMomentum (2 * M) (2 * m)
  have hodd := sum_Icc_two_mul_add_one_odd_eq (g := leadQuotient v J M m) M
    (leadQuotient_two_pi_sub hv M m)
  have hRmPi : leadQuotient v J M m Real.pi =
      (deriv realDispersion k * scatteringPhase v J k) / (4 - realDispersion k) := by
    rw [leadQuotient_def, deriv_realDispersion Real.pi, Real.sin_pi, mul_zero, zero_mul, sub_zero,
      realDispersion_pi]
  have hS0 : leadingAsympTerm v J M m = (2 / (2 * (M : ℝ) + 1)) *
      ((1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 (2 * M + 1),
          leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1))) -
        (1 / 2 : ℝ) * leadQuotient v J M m Real.pi) := by
    rw [leadingAsympTerm_eq_sum_leadQuotient]; congr 1; linarith [hodd]
  have hInt := integral_two_pi_leadQuotient_eq hv M m
  have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : leadingAsympTerm v J M m -
      (-spectralPV v J (realDispersion k) / Real.pi -
        (1 / (2 * (M : ℝ) + 1)) *
          ((deriv realDispersion k * scatteringPhase v J k) / (4 - realDispersion k))) =
      (1 / (2 * (M : ℝ) + 1)) *
        ((∑ n ∈ Finset.Icc 1 (2 * M + 1),
            leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1))) -
          ((2 * (M : ℝ) + 1) / (2 * Real.pi)) *
            ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q) := by
    rw [hS0, hRmPi, hInt]; field_simp [hden, Real.pi_ne_zero]; ring
  have hbd := hRm2 hM m (Finset.mem_Icc.mpr hm)
  simp only [pow_one] at hbd
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (M : ℝ) + 1)), one_div_mul_eq_div]
  calc |(∑ n ∈ Finset.Icc 1 (2 * M + 1),
          leadQuotient v J M m (unperturbedMomentum (2 * M) (2 * n - 1))) -
        ((2 * (M : ℝ) + 1) / (2 * Real.pi)) *
          ∫ q in (0 : ℝ)..(2 * Real.pi), leadQuotient v J M m q| / (2 * (M : ℝ) + 1)
      ≤ (C / (2 * (M : ℝ) + 1)) / (2 * (M : ℝ) + 1) :=
        div_le_div_of_nonneg_right hbd (by positivity)
    _ = C / (2 * (M : ℝ) + 1) ^ 2 := by rw [div_div, sq]

/-- Convergence of the endpoint correction sum in Eq. (4.26) to
$-I(4)/(2\pi)$. -/
theorem abs_sum_leadQuotient_endpoints_sub_le {v : ℕ → ℝ} {J : ℕ}
    (hv : IsAdmissiblePotential v J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M →
      |(1 / (2 * (M : ℝ) + 1)) * (∑ m ∈ Finset.Icc 1 M,
          ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
            scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m))) /
            (4 - realDispersion (unperturbedMomentum (2 * M) (2 * m))))) +
        spectralPV v J 4 / (2 * Real.pi)| ≤
        C / (2 * (M : ℝ) + 1) := by
  let G : ℝ → ℝ := fun q ↦ (1 / 2) * realDispersion q * jostOmegaFactor v J (realDispersion q)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    (contDiff_const.mul contDiff_realDispersion).mul
      ((contDiff_jostOmegaFactor v J).comp contDiff_realDispersion)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun q ↦ by
    simp only [G, realDispersion_add_two_pi]
  have hG_sym : ∀ q : ℝ, G (2 * Real.pi - q) = G q := fun q ↦ by
    simp only [G, realDispersion_two_pi_sub]
  have hG0 : G 0 = 0 := by simp [G]
  have hInt_G : ∫ q in (0 : ℝ)..(2 * Real.pi), G q = -2 * spectralPV v J 4 := by
    rw [integral_two_pi_eq_two_mul_of_symm hG_cd.continuous hG_sym,
      spectralPV_four_eq_neg_integral hv]
    have hcongr : ∫ q in (0 : ℝ)..Real.pi,
        2 * Real.sin q * scatteringPhase v J q / (4 - realDispersion q) =
        ∫ q in (0 : ℝ)..Real.pi, G q := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun q hq ↦ ?_
      rw [deriv_realDispersion_mul_scatteringPhase hv q,
        dispersionPhaseProd_realDispersion_div_four_sub v J ⟨hq.1.le, hq.2⟩]
    rw [hcongr]; ring
  obtain ⟨C, hC, hEM⟩ := abs_periodic_midpoint_sum_sub_integral_le (m := 1) le_rfl hG_per
    (hG_cd.of_le (by simp))
  refine ⟨C / 2, by positivity, fun {M} hM ↦ ?_⟩
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M,
      ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
        scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m))) /
        (4 - realDispersion (unperturbedMomentum (2 * M) (2 * m)))) =
      ∑ m ∈ Finset.Icc 1 M, G (unperturbedMomentum (2 * M) (2 * m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hlt_pi : unperturbedMomentum (2 * M) (2 * m) < Real.pi := by
      rw [unperturbedMomentum_def]
      have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
      push_cast
      rw [div_lt_iff₀ hden]
      have hm_lt : (2 * (m : ℝ)) < 2 * (M : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * m < 2 * M + 1)
      nlinarith [Real.pi_pos]
    rw [deriv_realDispersion, deriv_realDispersion_mul_scatteringPhase hv]
    exact dispersionPhaseProd_realDispersion_div_four_sub v J
      ⟨(unperturbedMomentum_mem_Icc_pi (by omega)).1, hlt_pi⟩
  have heven := sum_Icc_two_mul_add_one_even_eq M hG_sym (by simpa using hG_per 0)
  have hsum_G : ∑ m ∈ Finset.Icc 1 M, G (unperturbedMomentum (2 * M) (2 * m)) =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (2 * M + 1),
        G (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ)) := by linarith [hG0]
  have hEM_M := hEM (N := 2 * M + 1) (by omega) 0
  simp only [sub_self, zpow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hEM_M
  have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : (1 / (2 * (M : ℝ) + 1)) * (∑ m ∈ Finset.Icc 1 M,
      G (unperturbedMomentum (2 * M) (2 * m))) + spectralPV v J 4 / (2 * Real.pi) =
      (1 / (2 * (2 * (M : ℝ) + 1))) *
        ((∑ n ∈ Finset.Icc 1 (2 * M + 1),
            G (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) -
          ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ q in (0 : ℝ)..(2 * Real.pi), G q) := by
    rw [hsum_G, hInt_G]; field_simp [hden, Real.pi_ne_zero]; ring
  rw [hsum_eq, hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * (M : ℝ) + 1))),
    one_div_mul_eq_div]
  calc |(∑ n ∈ Finset.Icc 1 (2 * M + 1),
          G (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) -
        ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ q in (0 : ℝ)..(2 * Real.pi), G q| /
        (2 * (2 * (M : ℝ) + 1))
      ≤ C / (2 * (2 * (M : ℝ) + 1)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          push_cast; exact hEM_M
    _ = (C / 2) / (2 * (M : ℝ) + 1) := by field_simp [hden]

/-- Arbitrary-order asymptotic evaluation of $\sum_{m=1}^M I(\omega(k_{2m}))$ (Eq. (4.27)):
$\sum_{m=1}^M I(\omega(k_{2m})) = -\frac{I(0)}{2} + O(M^{1 - \mu})$ for every $\mu \ge 1$. -/
theorem abs_sum_spectralPV_sub_le {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J)
    {μ : ℕ} (hμ : 1 ≤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M,
          spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m)))) -
        (-(spectralPV v J 0) / 2)| ≤
        C * (2 * (M : ℝ) + 1) ^ (1 - (μ : ℤ)) := by
  let F : ℝ → ℝ := fun k ↦ spectralPV v J (realDispersion k)
  have hF_cd : ContDiff ℝ μ F := (contDiff_spectralPV_comp_realDispersion hv).of_le (by simp)
  have hF_per : Function.Periodic F (2 * Real.pi) := periodic_spectralPV_comp_realDispersion v J
  have hF_sym : ∀ k : ℝ, F (2 * Real.pi - k) = F k := fun k ↦ by
    simp only [F, realDispersion_two_pi_sub]
  obtain ⟨C, hC, hEM⟩ := abs_periodic_midpoint_sum_sub_integral_le hμ hF_per hF_cd
  refine ⟨C / 2, by positivity, fun {M} hM ↦ ?_⟩
  have heven := sum_Icc_two_mul_add_one_even_eq M hF_sym (by simpa [F] using hF_per 0)
  have hF0 : F 0 = spectralPV v J 0 := by simp [F]
  have hInt0 : ∫ k in (0 : ℝ)..(2 * Real.pi), F k = 0 :=
    integral_spectralPV_realDispersion_eq_zero hv
  have hdiff : (∑ m ∈ Finset.Icc 1 M, F (unperturbedMomentum (2 * M) (2 * m))) -
      (-(spectralPV v J 0) / 2) =
      (1 / 2 : ℝ) * ((∑ n ∈ Finset.Icc 1 (2 * M + 1),
        F (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) -
        ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ k in (0 : ℝ)..(2 * Real.pi), F k) := by
    rw [heven, hF0, hInt0]; ring
  have hEM_M := hEM (N := 2 * M + 1) (by omega) 0
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  push_cast at hEM_M
  calc (1 / 2 : ℝ) * |(∑ n ∈ Finset.Icc 1 (2 * M + 1),
          F (2 * Real.pi * ((n : ℝ) + 0) / ((2 * M + 1 : ℕ) : ℝ))) -
        ((2 * (M : ℝ) + 1) / (2 * Real.pi)) * ∫ k in (0 : ℝ)..(2 * Real.pi), F k|
      ≤ (1 / 2 : ℝ) * (C * (2 * (M : ℝ) + 1) ^ (1 - (μ : ℤ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        push_cast; exact hEM_M
    _ = (C / 2) * (2 * (M : ℝ) + 1) ^ (1 - (μ : ℤ)) := by ring

/-- Limit of the leading asymptotic sum (Eq. (4.29)):
$\lim_{M \to \infty} \sum_{m=1}^M S_m^{(0)} = \frac{I(0) + I(4)}{2\pi}$. -/
theorem tendsto_sum_leadingAsympTerm {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) atTop
      (𝓝 ((spectralPV v J 0 + spectralPV v J 4) / (2 * Real.pi))) := by
  obtain ⟨C₁, hC₁, hSm0⟩ := abs_leadingAsympTerm_sub_le hv
  obtain ⟨C₂, hC₂, hEnd⟩ := abs_sum_leadQuotient_endpoints_sub_le hv
  obtain ⟨C₃, hC₃, hS0d⟩ := abs_sum_spectralPV_sub_le hv (μ := 2) (by norm_num)
  have hbd : ∀ᶠ M : ℕ in atTop,
      ‖(∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) -
        (spectralPV v J 0 + spectralPV v J 4) / (2 * Real.pi)‖ ≤
        (C₁ / 2 + C₂ + C₃ / Real.pi) / (2 * (M : ℝ) + 1) := by
    rw [eventually_atTop]
    refine ⟨1, fun M hM ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hden : 0 < 2 * (M : ℝ) + 1 := by positivity
    let A : ℕ → ℝ := fun m ↦
      -spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m))) / Real.pi
    let B : ℕ → ℝ := fun m ↦ (1 / (2 * (M : ℝ) + 1)) *
      ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
        scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m))) /
        (4 - realDispersion (unperturbedMomentum (2 * M) (2 * m))))
    have h1 : |(∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) -
        (∑ m ∈ Finset.Icc 1 M, A m - ∑ m ∈ Finset.Icc 1 M, B m)| ≤
        (C₁ / 2) / (2 * (M : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hSm0 hM)).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hMhalf : (M : ℝ) / (2 * (M : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hden).mpr (by linarith)
      calc (M : ℝ) * (C₁ / (2 * (M : ℝ) + 1) ^ 2)
          = (C₁ / (2 * (M : ℝ) + 1)) * ((M : ℝ) / (2 * (M : ℝ) + 1)) := by
              rw [sq, div_mul_div_comm]; ring
        _ ≤ (C₁ / (2 * (M : ℝ) + 1)) * (1 / 2) := by gcongr
        _ = (C₁ / 2) / (2 * (M : ℝ) + 1) := by ring
    have h2 : |-(∑ m ∈ Finset.Icc 1 M, B m) - spectralPV v J 4 / (2 * Real.pi)| ≤
        C₂ / (2 * (M : ℝ) + 1) := by
      have hBeq : ∑ m ∈ Finset.Icc 1 M, B m = (1 / (2 * (M : ℝ) + 1)) *
          ∑ m ∈ Finset.Icc 1 M, ((deriv realDispersion (unperturbedMomentum (2 * M) (2 * m)) *
            scatteringPhase v J (unperturbedMomentum (2 * M) (2 * m))) /
            (4 - realDispersion (unperturbedMomentum (2 * M) (2 * m)))) := by
        simp only [B, ← Finset.mul_sum]
      rw [show -(∑ m ∈ Finset.Icc 1 M, B m) - spectralPV v J 4 / (2 * Real.pi) =
          -((∑ m ∈ Finset.Icc 1 M, B m) + spectralPV v J 4 / (2 * Real.pi)) by ring,
        abs_neg, hBeq]
      exact hEnd hM
    have h3 : |(∑ m ∈ Finset.Icc 1 M, A m) - spectralPV v J 0 / (2 * Real.pi)| ≤
        (C₃ / Real.pi) / (2 * (M : ℝ) + 1) := by
      have hAeq : (∑ m ∈ Finset.Icc 1 M, A m) - spectralPV v J 0 / (2 * Real.pi) =
          -(1 / Real.pi) * ((∑ m ∈ Finset.Icc 1 M,
              spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m)))) -
            (-(spectralPV v J 0) / 2)) := by
        simp only [A, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]; ring
      have hS0d_M := hS0d hM
      rw [show (1 - ((2 : ℕ) : ℤ)) = -1 by norm_num, zpow_neg_one, ← div_eq_mul_inv] at hS0d_M
      rw [hAeq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / Real.pi), one_div_mul_eq_div]
      calc |(∑ m ∈ Finset.Icc 1 M,
              spectralPV v J (realDispersion (unperturbedMomentum (2 * M) (2 * m)))) -
            (-(spectralPV v J 0) / 2)| / Real.pi
          ≤ (C₃ / (2 * (M : ℝ) + 1)) / Real.pi := div_le_div_of_nonneg_right hS0d_M Real.pi_pos.le
        _ = (C₃ / Real.pi) / (2 * (M : ℝ) + 1) := by ring
    have hsplit : (∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) -
        (spectralPV v J 0 + spectralPV v J 4) / (2 * Real.pi) =
        ((∑ m ∈ Finset.Icc 1 M, leadingAsympTerm v J M m) -
          (∑ m ∈ Finset.Icc 1 M, A m - ∑ m ∈ Finset.Icc 1 M, B m)) +
        (((∑ m ∈ Finset.Icc 1 M, A m) - spectralPV v J 0 / (2 * Real.pi)) +
          (-(∑ m ∈ Finset.Icc 1 M, B m) - spectralPV v J 4 / (2 * Real.pi))) := by ring
    rw [hsplit]
    calc |_| ≤ |_| + |((∑ m ∈ Finset.Icc 1 M, A m) - spectralPV v J 0 / (2 * Real.pi)) +
          (-(∑ m ∈ Finset.Icc 1 M, B m) - spectralPV v J 4 / (2 * Real.pi))| := abs_add_le _ _
      _ ≤ (C₁ / 2) / (2 * (M : ℝ) + 1) +
          (|(∑ m ∈ Finset.Icc 1 M, A m) - spectralPV v J 0 / (2 * Real.pi)| +
            |-(∑ m ∈ Finset.Icc 1 M, B m) - spectralPV v J 4 / (2 * Real.pi)|) :=
          add_le_add h1 (abs_add_le _ _)
      _ ≤ (C₁ / 2) / (2 * (M : ℝ) + 1) +
          ((C₃ / Real.pi) / (2 * (M : ℝ) + 1) + C₂ / (2 * (M : ℝ) + 1)) :=
          add_le_add le_rfl (add_le_add h3 h2)
      _ = (C₁ / 2 + C₂ + C₃ / Real.pi) / (2 * (M : ℝ) + 1) := by ring
  have h0 : Tendsto (fun M : ℕ ↦ (C₁ / 2 + C₂ + C₃ / Real.pi) / (2 * (M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbd h0)

/-- **Main spectral-phase integral constraint (Eq. (4.1))**: for every admissible compactly
supported half-line potential $(v, J)$,
$\int_0^4 \delta(\lambda)\frac{\lambda - 2}{\lambda(\lambda - 4)}\,\mathrm{d}\lambda +
\frac{1}{\pi}\int_0^4 \delta(\lambda_1)\,\mathcal{P}\!\int_0^4
\frac{\delta'(\lambda_2)}{\lambda_2 - \lambda_1}\,\mathrm{d}\lambda_2\,\mathrm{d}\lambda_1
= 0$. -/
theorem spectralPhase_integral_constraint {v : ℕ → ℝ} {J : ℕ} (hv : IsAdmissiblePotential v J) :
    (∫ lam in (0 : ℝ)..4,
        spectralPhase v J lam * (lam - 2) / (lam * (lam - 4))) +
      (1 / Real.pi) * ∫ lam₁ in (0 : ℝ)..4,
        spectralPhase v J lam₁ * spectralPhaseDerivPV v J lam₁ = 0 := by
  have hsum_lim := (tendsto_sum_leadingAsympTerm hv).add (tendsto_sum_quadraticAsympTerm hv)
  have hlim0 := tendsto_nhds_unique hsum_lim (tendsto_sum_leading_add_quadratic_zero hv)
  obtain ⟨_, hI0, hI4⟩ := integrableOn_spectralPhase_div_endpoints hv
  have hsum_ep : spectralPV v J 0 + spectralPV v J 4 =
      2 * ∫ lam in (0 : ℝ)..4, spectralPhase v J lam * (lam - 2) / (lam * (lam - 4)) := by
    rw [spectralPV_zero_eq hv, spectralPV_four_eq hv, ← intervalIntegral.integral_add hI0 hI4,
      ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ lam : ℝ ∂volume, lam ∈ ({(0 : ℝ), 4} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.mpr (((Set.finite_singleton (4 : ℝ)).insert 0).measure_zero volume)
    refine ae_restrict_of_ae (hae.mono fun lam hlam ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hlam
    have h4 : lam - 4 ≠ 0 := sub_ne_zero.mpr hlam.2
    dsimp only; field_simp [hlam.1, h4]; ring
  rw [hsum_ep] at hlim0
  have hmul := congrArg (· * Real.pi) hlim0
  field_simp [Real.pi_ne_zero] at hmul ⊢
  linarith

end Papers.arxiv_1404_4325
