module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Tephnadze, "Strong convergence of
   two-dimensional Walsh-Fourier series", arXiv:1410.7205v1, https://arxiv.org/abs/1410.7205.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_7205.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharpness of the Weight in Strong Convergence of Two-Dimensional Walsh–Fourier Series

This module formalizes the sharpness counterexample and weighted weak-`L_p` series divergence from
George Tephnadze, *Strong convergence of two-dimensional Walsh-Fourier series*
(`arXiv:1410.7205v1`), under standard Lean axioms on `CantorDyadicGroup × CantorDyadicGroup`.

For every `0 < p < 1` and every nondecreasing function `Φ : ℕ → ℝ` satisfying `∀ n, 1 ≤ Φ n` and
`Tendsto Φ atTop atTop`, we construct a lacunary dyadic exponent sequence `sharpAlpha p Φ`,
frequency-localized mean-zero `p`-atoms `sharpAtom p (sharpAlpha p Φ k)`, weights
`sharpWeight p Φ k = (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(1 / 4))`, and an explicit martingale
`sharpMartingale p Φ` in `MemHardyMartingale p` whose quadratic Walsh–Fourier partial sums satisfy
`∑' n, (eWeakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) ^ p * ENNReal.ofReal (Φ (n + 1)))
/ ((n + 1) ^ (3 - 2 * p)) = ∞`.

## Main declarations

* **Lacunary exponent sequence**: `sharpAlpha`, `strictMono_sharpAlpha`, `two_add_le_sharpAlpha`,
  `two_le_sharpAlpha`, `two_pow_le_rpow_phi_sharpAlpha`, and `summable_rpow_neg_sharpAlpha`.
* **Frequency-block `p`-atoms and weights**: `sharpAtom`, `sharpAtom_eq_zero_of_notMem`,
  `abs_sharpAtom_le`, `walshCoeff2D_sharpAtom`, `isMeanZeroAtom_sharpAtom`, `isAtom_sharpAtom`,
  `stronglyMeasurable_sharpAtom`, `partialSum2D_sharpAtom`, `condExp_dyadicFiltration_sharpAtom`,
  and `sharpWeight`.
* **Counterexample martingale in `H_p(G × G)`**: `sharpMartingale`, `martingale_sharpMartingale`,
  `memHardyMartingale_sharpMartingale`, `martingaleWalshCoeff_sharpMartingale`, and
  `martingalePartialSum2D_sharpMartingale_eq`.
* **Odd-index weak-`L_p` lower bounds and weighted divergence**:
  `abs_martingalePartialSum2D_sharpMartingale_of_odd`,
  `le_weakLpNorm_martingalePartialSum2D_sharpMartingale`,
  `le_sum_weakLpNorm_sharpMartingale`,
  `tendsto_sum_weakLpNorm_sharpMartingale_atTop`,
  `not_summable_weakLpNorm_sharpMartingale`,
  `tsum_eWeakLpNorm_sharpMartingale_eq_top`,
  `exists_martingale_eWeakLpNorm_weighted_tsum_eq_top`,
  `exists_martingale_weakLpNorm_weighted_sum_tendsto_atTop`, and `nonvacuity_sharpness_half`.

## Source correspondence

* Theorem 2 (lines 343–354) of `main.tex`.
* Section 5 (*Proof of Theorem 2*, lines 637–823): lacunary growth (12) (lines 642–654), atom
  projection (13) (lines 679–698), martingale Walsh–Fourier coefficients (14) (lines 702–718),
  partial-sum decomposition (15) (lines 720–750), odd-index off-support evaluations (16) and (17)
  (lines 752–784), weak-`L_p` bound (18) (lines 787–799), and dyadic block summation (19)
  (lines 803–822).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1410_7205

open CantorDyadicGroup

local notation "G²" => CantorDyadicGroup × CantorDyadicGroup

/-! ### 1. Lacunary Dyadic Exponents -/

private theorem exists_two_pow_le_rpow_phi {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ}
    (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) (k : ℕ) :
    ∃ m : ℕ, (2 : ℝ) ^ k ≤ (Φ (2 ^ m)) ^ (p / 4) := by
  let B : ℝ := ((2 : ℝ) ^ k) ^ (4 / p)
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp hΦ_lim B).exists
  refine ⟨m, ?_⟩
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hm_pow : B ≤ Φ (2 ^ m) := hm.trans (hΦ_mono Nat.lt_two_pow_self.le)
  have hrpow : B ^ (p / 4) ≤ (Φ (2 ^ m)) ^ (p / 4) :=
    Real.rpow_le_rpow hB_pos.le hm_pow (by positivity)
  have hB_rpow : B ^ (p / 4) = (2 : ℝ) ^ k := by
    dsimp [B]
    rw [← Real.rpow_mul (by positivity),
      show (4 / p) * (p / 4) = (1 : ℝ) by field_simp [hp0.ne'], Real.rpow_one]
  rwa [hB_rpow] at hrpow

/-- Lacunary dyadic exponent sequence adapted to `(p, Φ)` for the sharpness construction. -/
noncomputable def sharpAlpha (p : ℝ) (Φ : ℕ → ℝ) : ℕ → ℕ :=
  Nat.rec (max 2 (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ 0 ≤ (Φ (2 ^ m)) ^ (p / 4)))
    (fun k prev ↦ max (prev + 1)
      (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ (k + 1) ≤ (Φ (2 ^ m)) ^ (p / 4)))

theorem sharpAlpha_def (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) :
    sharpAlpha p Φ k =
      Nat.rec (max 2 (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ 0 ≤ (Φ (2 ^ m)) ^ (p / 4)))
        (fun j prev ↦ max (prev + 1)
          (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ (j + 1) ≤ (Φ (2 ^ m)) ^ (p / 4))) k := by rfl

@[simp, grind =] theorem sharpAlpha_zero (p : ℝ) (Φ : ℕ → ℝ) :
    sharpAlpha p Φ 0 =
      max 2 (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ 0 ≤ (Φ (2 ^ m)) ^ (p / 4)) := by rfl

@[simp, grind =] theorem sharpAlpha_succ (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) :
    sharpAlpha p Φ (k + 1) =
      max (sharpAlpha p Φ k + 1)
        (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ (k + 1) ≤ (Φ (2 ^ m)) ^ (p / 4)) := by rfl

/-- The lacunary exponent sequence `sharpAlpha p Φ` is strictly increasing. -/
theorem strictMono_sharpAlpha (p : ℝ) (Φ : ℕ → ℝ) : StrictMono (sharpAlpha p Φ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [sharpAlpha_succ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- Lower bound `2 + k ≤ sharpAlpha p Φ k` for all `k : ℕ`. -/
theorem two_add_le_sharpAlpha (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) : 2 + k ≤ sharpAlpha p Φ k := by
  induction k with
  | zero => simp [sharpAlpha_zero]
  | succ j ih =>
    have hlt : sharpAlpha p Φ j < sharpAlpha p Φ (j + 1) :=
      (strictMono_sharpAlpha p Φ) (Nat.lt_succ_self j)
    omega

/-- Every exponent `sharpAlpha p Φ k` is at least `2`. -/
theorem two_le_sharpAlpha (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) : 2 ≤ sharpAlpha p Φ k :=
  le_trans (Nat.le_add_right 2 k) (two_add_le_sharpAlpha p Φ k)

private theorem epsilon_le_sharpAlpha (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) :
    (Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ k ≤ (Φ (2 ^ m)) ^ (p / 4)) ≤ sharpAlpha p Φ k := by
  cases k with
  | zero => rw [sharpAlpha_zero]; exact le_max_right _ _
  | succ j => rw [sharpAlpha_succ]; exact le_max_right _ _

/-- Geometric lower bound `(2 : ℝ) ^ k ≤ (Φ (2 ^ sharpAlpha p Φ k)) ^ (p / 4)` along the lacunary
exponents. -/
theorem two_pow_le_rpow_phi_sharpAlpha {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ Φ n)
    (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) (k : ℕ) :
    (2 : ℝ) ^ k ≤ (Φ (2 ^ sharpAlpha p Φ k)) ^ (p / 4) := by
  let m₀ := Classical.epsilon fun m : ℕ ↦ (2 : ℝ) ^ k ≤ (Φ (2 ^ m)) ^ (p / 4)
  have hm₀ : (2 : ℝ) ^ k ≤ (Φ (2 ^ m₀)) ^ (p / 4) :=
    Classical.epsilon_spec (exists_two_pow_le_rpow_phi hp0 hΦ_mono hΦ_lim k)
  have hle : 2 ^ m₀ ≤ 2 ^ sharpAlpha p Φ k :=
    Nat.pow_le_pow_right (by decide) (epsilon_le_sharpAlpha p Φ k)
  have hΦ_nonneg : 0 ≤ Φ (2 ^ m₀) := le_trans zero_le_one (hΦ_ge _)
  exact hm₀.trans (Real.rpow_le_rpow hΦ_nonneg (hΦ_mono hle) (by positivity))

private theorem rpow_neg_phi_sharpAlpha_le {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) (k : ℕ) :
    (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(p / 4)) ≤ (1 / 2 : ℝ) ^ k := by
  have hΦ_pos : 0 < Φ (2 ^ sharpAlpha p Φ k) := lt_of_lt_of_le zero_lt_one (hΦ_ge _)
  rw [Real.rpow_neg hΦ_pos.le, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_le_rpow_phi_sharpAlpha hp0 hΦ_ge hΦ_mono hΦ_lim k)

/-- Summability of `k ↦ (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(p / 4))`. -/
theorem summable_rpow_neg_sharpAlpha {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ Φ n)
    (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) :
    Summable (fun k : ℕ ↦ (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(p / 4))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_)
    (rpow_neg_phi_sharpAlpha_le hp0 hΦ_ge hΦ_mono hΦ_lim) summable_geometric_two
  exact Real.rpow_nonneg (le_trans zero_le_one (hΦ_ge _)) _

/-! ### 2. Frequency-Block `p`-Atoms and Conditional Expectations -/

/-- Dyadic frequency-block `p`-atom supported on `dyadicSquare m 0` with Walsh frequencies in
`[2 ^ m, 2 ^ (m + 1)) × [2 ^ m, 2 ^ (m + 1))`. -/
noncomputable def sharpAtom (p : ℝ) (m : ℕ) (z : G²) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) *
    (dirichletKernel (2 ^ (m + 1)) z.1 - dirichletKernel (2 ^ m) z.1) *
    (dirichletKernel (2 ^ (m + 1)) z.2 - dirichletKernel (2 ^ m) z.2)

theorem sharpAtom_def (p : ℝ) (m : ℕ) (z : G²) :
    sharpAtom p m z =
      (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) *
        (dirichletKernel (2 ^ (m + 1)) z.1 - dirichletKernel (2 ^ m) z.1) *
        (dirichletKernel (2 ^ (m + 1)) z.2 - dirichletKernel (2 ^ m) z.2) := by rfl

private theorem dirichletKernel_sub_eq_sum_Ico {a b : ℕ} (hab : a ≤ b) (x : CantorDyadicGroup) :
    dirichletKernel b x - dirichletKernel a x = ∑ i ∈ Finset.Ico a b, walsh i x := by
  rw [dirichletKernel_def, dirichletKernel_def,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ walsh i x) hab, add_sub_cancel_left]

private theorem abs_dirichletKernel_two_pow_succ_sub_le (m : ℕ) (x : CantorDyadicGroup) :
    |dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x| ≤ (2 : ℝ) ^ m := by
  rw [dirichletKernel_two_pow_succ_sub_two_pow, abs_mul, abs_walsh, one_mul,
    dirichletKernel_two_pow]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp

private theorem dirichletKernel_two_pow_succ_sub_eq_zero_of_notMem {m : ℕ} {x : CantorDyadicGroup}
    (hx : x ∉ dyadicSubgroup m) :
    dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x = 0 := by
  rw [dirichletKernel_two_pow_succ_sub_two_pow, dirichletKernel_two_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx, mul_zero]

/-- Every `sharpAtom p m` is continuous on `G × G`. -/
@[fun_prop] theorem continuous_sharpAtom (p : ℝ) (m : ℕ) : Continuous (sharpAtom p m) := by
  rw [funext (sharpAtom_def p m)]
  exact (continuous_const.mul
    (((continuous_dirichletKernel _).comp continuous_fst).sub
      ((continuous_dirichletKernel _).comp continuous_fst))).mul
    (((continuous_dirichletKernel _).comp continuous_snd).sub
      ((continuous_dirichletKernel _).comp continuous_snd))

/-- Every `sharpAtom p m` is Borel measurable on `G × G`. -/
@[fun_prop] theorem measurable_sharpAtom (p : ℝ) (m : ℕ) : Measurable (sharpAtom p m) :=
  (continuous_sharpAtom p m).measurable

/-- `sharpAtom p m` vanishes outside `dyadicSquare m 0`. -/
theorem sharpAtom_eq_zero_of_notMem (p : ℝ) (m : ℕ) {z : G²} (hz : z ∉ dyadicSquare m 0) :
    sharpAtom p m z = 0 := by
  rw [dyadicSquare_zero_right, mem_prod, not_and_or] at hz
  rw [sharpAtom_def]
  rcases hz with hz1 | hz2
  · rw [dirichletKernel_two_pow_succ_sub_eq_zero_of_notMem hz1, mul_zero, zero_mul]
  · rw [dirichletKernel_two_pow_succ_sub_eq_zero_of_notMem hz2, mul_zero]

/-- Pointwise bound `|sharpAtom p m z| ≤ (4 : ℝ) ^ ((m : ℝ) / p)` on `G × G`. -/
theorem abs_sharpAtom_le (p : ℝ) (m : ℕ) (z : G²) :
    |sharpAtom p m z| ≤ (4 : ℝ) ^ ((m : ℝ) / p) := by
  rw [sharpAtom_def, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  have h1 := abs_dirichletKernel_two_pow_succ_sub_le m z.1
  have h2 := abs_dirichletKernel_two_pow_succ_sub_le m z.2
  calc
    (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) *
        |dirichletKernel (2 ^ (m + 1)) z.1 - dirichletKernel (2 ^ m) z.1| *
        |dirichletKernel (2 ^ (m + 1)) z.2 - dirichletKernel (2 ^ m) z.2| ≤
      (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by gcongr
    _ = (2 : ℝ) ^ (2 * ((m : ℝ) / p)) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      ring
    _ = (4 : ℝ) ^ ((m : ℝ) / p) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul two_pos.le]
      norm_num

private theorem sharpAtom_eq_sum_walsh2D (p : ℝ) (m : ℕ) (z : G²) :
    sharpAtom p m z =
      ∑ i ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) * walsh2D i j z := by
  have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
  rw [sharpAtom_def, dirichletKernel_sub_eq_sum_Ico hle z.1,
    dirichletKernel_sub_eq_sum_Ico hle z.2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [walsh2D_def]

/-- Exact two-dimensional Walsh–Fourier coefficients of `sharpAtom p m`. -/
theorem walshCoeff2D_sharpAtom (p : ℝ) (m i₀ j₀ : ℕ) :
    walshCoeff2D (sharpAtom p m) i₀ j₀ =
      if 2 ^ m ≤ i₀ ∧ i₀ < 2 ^ (m + 1) ∧ 2 ^ m ≤ j₀ ∧ j₀ < 2 ^ (m + 1) then
        (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2))
      else 0 := by
  let I := Finset.Ico (2 ^ m) (2 ^ (m + 1))
  let S : Finset (ℕ × ℕ) := I ×ˢ I
  let c : ℝ := (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2))
  let F : ℕ × ℕ → G² → ℝ := fun q z ↦ c * (walsh2D q.1 q.2 z * walsh2D i₀ j₀ z)
  have hF_int : ∀ q, Integrable (F q) haarProd := fun q ↦
    (((continuous_walsh2D q.1 q.2).mul (continuous_walsh2D i₀ j₀)).const_mul c)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : (fun z ↦ sharpAtom p m z * walsh2D i₀ j₀ z) = fun z ↦ ∑ q ∈ S, F q z :=
    funext fun z ↦ by
      rw [sharpAtom_eq_sum_walsh2D]; symm; rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [F, c]; ring
  rw [walshCoeff2D_def, hexp, integral_finsetSum S fun q _ ↦ hF_int q]
  have hq_eval : ∀ q ∈ S, ∫ z, F q z ∂haarProd = if q = (i₀, j₀) then c else 0 := fun q _ ↦ by
    dsimp [F]
    rw [integral_const_mul, integral_walsh2D_mul_walsh2D]
    by_cases hq : q = (i₀, j₀)
    · subst hq; simp
    · have hne : ¬ (q.1 = i₀ ∧ q.2 = j₀) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [hq, hne]
  rw [Finset.sum_congr rfl hq_eval, Finset.sum_ite_eq' S (i₀, j₀)]
  simp only [S, I, Finset.mem_product, Finset.mem_Ico, c]
  split_ifs with h1 h2 <;> tauto

/-- Every `sharpAtom p m` is a mean-zero dyadic `p`-atom on `G × G`. -/
theorem isMeanZeroAtom_sharpAtom (p : ℝ) (m : ℕ) : IsMeanZeroAtom p (sharpAtom p m) := by
  refine IsMeanZeroAtom.of_forall_abs_le (measurable_sharpAtom p m) m 0
    (fun z hz ↦ sharpAtom_eq_zero_of_notMem p m hz) ?_ (abs_sharpAtom_le p m)
  have hind : (dyadicSquare m 0).indicator (sharpAtom p m) = sharpAtom p m := funext fun z ↦ by
    by_cases hz : z ∈ dyadicSquare m 0
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, sharpAtom_eq_zero_of_notMem p m hz]
  have h00 := walshCoeff2D_sharpAtom p m 0 0
  have hnot : ¬ (2 ^ m ≤ 0 ∧ 0 < 2 ^ (m + 1) ∧ 2 ^ m ≤ 0 ∧ 0 < 2 ^ (m + 1)) := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h00
  rw [← integral_indicator (measurableSet_dyadicSquare m 0), hind]
  simpa [walshCoeff2D_def] using h00

/-- Every `sharpAtom p m` is a dyadic `p`-atom on `G × G`. -/
theorem isAtom_sharpAtom (p : ℝ) (m : ℕ) : IsAtom p (sharpAtom p m) :=
  isAtom_iff.mpr (.inr (isMeanZeroAtom_sharpAtom p m))

/-- `sharpAtom p m` is `dyadicFiltration (m + 1)`-strongly measurable. -/
theorem stronglyMeasurable_sharpAtom (p : ℝ) (m : ℕ) :
    StronglyMeasurable[dyadicFiltration (m + 1)] (sharpAtom p m) := by
  rw [stronglyMeasurable_dyadicFiltration_iff]
  intro z w hw
  rw [mem_dyadicSquare_iff] at hw
  have hc1 : IsCosetConst (m + 1)
      (fun x ↦ dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x) :=
    (isCosetConst_dirichletKernel le_rfl).sub
      ((isCosetConst_dirichletKernel le_rfl).mono (Nat.le_succ m))
  rw [sharpAtom_def, sharpAtom_def, isCosetConst_iff.mp hc1 hw.1, isCosetConst_iff.mp hc1 hw.2]

/-- Rectangular Walsh–Fourier partial sums of `sharpAtom p m` for arbitrary `(M, N)`. -/
theorem partialSum2D_sharpAtom (p : ℝ) (m M N : ℕ) (z : G²) :
    partialSum2D M N (sharpAtom p m) z =
      (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2)) *
        (dirichletKernel (min M (2 ^ (m + 1))) z.1 - dirichletKernel (min M (2 ^ m)) z.1) *
        (dirichletKernel (min N (2 ^ (m + 1))) z.2 - dirichletKernel (min N (2 ^ m)) z.2) := by
  let c : ℝ := (2 : ℝ) ^ ((m : ℝ) * (2 / p - 2))
  have hset : ∀ K : ℕ,
      (Finset.range K).filter (fun i ↦ 2 ^ m ≤ i ∧ i < 2 ^ (m + 1)) =
        Finset.Ico (min K (2 ^ m)) (min K (2 ^ (m + 1))) := fun K ↦ by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have h1D : ∀ (K : ℕ) (x : CantorDyadicGroup),
      (∑ i ∈ Finset.range K,
        (if 2 ^ m ≤ i ∧ i < 2 ^ (m + 1) then (1 : ℝ) else 0) * walsh i x) =
        dirichletKernel (min K (2 ^ (m + 1))) x - dirichletKernel (min K (2 ^ m)) x := by
    intro K x
    have hmin : min K (2 ^ m) ≤ min K (2 ^ (m + 1)) :=
      min_le_min_left K (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
    rw [dirichletKernel_sub_eq_sum_Ico hmin x, ← hset K, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [partialSum2D_def, ← h1D M z.1, ← h1D N z.2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [walshCoeff2D_sharpAtom, walsh2D_def]
  change (if 2 ^ m ≤ i ∧ i < 2 ^ (m + 1) ∧ 2 ^ m ≤ j ∧ j < 2 ^ (m + 1) then c else 0) *
      (walsh i z.1 * walsh j z.2) =
    c * ((if 2 ^ m ≤ i ∧ i < 2 ^ (m + 1) then 1 else 0) * walsh i z.1 *
      ((if 2 ^ m ≤ j ∧ j < 2 ^ (m + 1) then 1 else 0) * walsh j z.2))
  by_cases hi : 2 ^ m ≤ i ∧ i < 2 ^ (m + 1) <;>
    by_cases hj : 2 ^ m ≤ j ∧ j < 2 ^ (m + 1)
  · simp only [hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceIte]; ring
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- Conditional expectation projection of `sharpAtom p m` onto `dyadicFiltration A`: equal to
`sharpAtom p m` when `m < A` and `0` when `A ≤ m`. -/
theorem condExp_dyadicFiltration_sharpAtom (p : ℝ) (m A : ℕ) :
    haarProd[sharpAtom p m | dyadicFiltration A] =
      if m < A then sharpAtom p m else 0 := by
  rw [condExp_dyadicFiltration_eq_partialSum2D (isMeanZeroAtom_sharpAtom p m).integrable A]
  funext z
  rw [partialSum2D_sharpAtom]
  split_ifs with hmA
  · have h1 : 2 ^ (m + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) hmA
    have h2 : 2 ^ m ≤ 2 ^ A := (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)).trans h1
    rw [min_eq_right h1, min_eq_right h2, ← sharpAtom_def]
  · have hAm : A ≤ m := not_lt.mp hmA
    have h1 : 2 ^ A ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hAm
    have h2 : 2 ^ A ≤ 2 ^ (m + 1) := h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
    rw [min_eq_left h2, min_eq_left h1, sub_self, mul_zero, zero_mul]
    rfl

/-! ### 3. Counterexample Martingale and `H_p(G × G)` Membership -/

/-- Lacunary weight `λ_k = (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(1 / 4))` in the sharpness martingale. -/
noncomputable def sharpWeight (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(1 / 4 : ℝ))

theorem sharpWeight_def (p : ℝ) (Φ : ℕ → ℝ) (k : ℕ) :
    sharpWeight p Φ k = (Φ (2 ^ sharpAlpha p Φ k)) ^ (-(1 / 4 : ℝ)) := by rfl

/-- Explicit diagonal martingale `f_A = ∑_{α_k < A} λ_k a_k` witnessing sharpness of the weight. -/
noncomputable def sharpMartingale (p : ℝ) (Φ : ℕ → ℝ) (A : ℕ) (z : G²) : ℝ :=
  ∑ k ∈ (Finset.range A).filter (fun k ↦ sharpAlpha p Φ k < A),
    sharpWeight p Φ k * sharpAtom p (sharpAlpha p Φ k) z

theorem sharpMartingale_def (p : ℝ) (Φ : ℕ → ℝ) (A : ℕ) (z : G²) :
    sharpMartingale p Φ A z =
      ∑ k ∈ (Finset.range A).filter (fun k ↦ sharpAlpha p Φ k < A),
        sharpWeight p Φ k * sharpAtom p (sharpAlpha p Φ k) z := by rfl

private theorem mem_sharpIndexSet_iff {p : ℝ} {Φ : ℕ → ℝ} {A k : ℕ} :
    k ∈ (Finset.range A).filter (fun j ↦ sharpAlpha p Φ j < A) ↔ sharpAlpha p Φ k < A := by
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hk
  have hle := two_add_le_sharpAlpha p Φ k
  omega

private theorem partialSum2D_finset_sum {ι : Type*} (s : Finset ι) {g : ι → G² → ℝ}
    (hg : ∀ k ∈ s, Integrable (g k) haarProd) (M N : ℕ) (z : G²) :
    partialSum2D M N (fun w ↦ ∑ k ∈ s, g k w) z = ∑ k ∈ s, partialSum2D M N (g k) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact partialSum2D_zero_fun M N z
  | insert a t hat ih =>
    have ha : Integrable (g a) haarProd := hg a (Finset.mem_insert_self a t)
    have ht : ∀ k ∈ t, Integrable (g k) haarProd :=
      fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have ht_sum : Integrable (fun w ↦ ∑ k ∈ t, g k w) haarProd := integrable_finsetSum t ht
    simp_rw [Finset.sum_insert hat]
    rw [partialSum2D_add ha ht_sum, ih ht]

private theorem walshCoeff2D_finset_sum {ι : Type*} (s : Finset ι) {g : ι → G² → ℝ}
    (hg : ∀ k ∈ s, Integrable (g k) haarProd) (i j : ℕ) :
    walshCoeff2D (fun w ↦ ∑ k ∈ s, g k w) i j = ∑ k ∈ s, walshCoeff2D (g k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact walshCoeff2D_zero i j
  | insert a t hat ih =>
    have ha : Integrable (g a) haarProd := hg a (Finset.mem_insert_self a t)
    have ht : ∀ k ∈ t, Integrable (g k) haarProd :=
      fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have ht_sum : Integrable (fun w ↦ ∑ k ∈ t, g k w) haarProd := integrable_finsetSum t ht
    simp_rw [Finset.sum_insert hat]
    rw [walshCoeff2D_add ha ht_sum, ih ht]

private theorem stronglyMeasurable_finset_sum_real {ι : Type*} {m : MeasurableSpace G²}
    (s : Finset ι) {g : ι → G² → ℝ} (hg : ∀ k ∈ s, StronglyMeasurable[m] (g k)) :
    StronglyMeasurable[m] (fun z ↦ ∑ k ∈ s, g k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stronglyMeasurable_const]
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

/-- `sharpMartingale p Φ` is strongly adapted to `dyadicFiltration`. -/
theorem stronglyAdapted_sharpMartingale (p : ℝ) (Φ : ℕ → ℝ) :
    MeasureTheory.StronglyAdapted dyadicFiltration (sharpMartingale p Φ) := fun A ↦ by
  rw [funext (sharpMartingale_def p Φ A)]
  refine stronglyMeasurable_finset_sum_real _ fun k hk ↦ ?_
  have hkA : sharpAlpha p Φ k + 1 ≤ A := mem_sharpIndexSet_iff.mp hk
  exact ((stronglyMeasurable_sharpAtom p (sharpAlpha p Φ k)).mono
    (dyadicFiltration.mono hkA)).const_mul _

/-- `sharpMartingale p Φ` is a `dyadicFiltration`-martingale with respect to `haarProd`. -/
theorem martingale_sharpMartingale (p : ℝ) (Φ : ℕ → ℝ) :
    MeasureTheory.Martingale (sharpMartingale p Φ) dyadicFiltration haarProd := by
  refine ⟨stronglyAdapted_sharpMartingale p Φ, fun A B hAB ↦ ?_⟩
  have hB_int : Integrable (sharpMartingale p Φ B) haarProd :=
    integrable_of_stronglyMeasurable_dyadicFiltration (stronglyAdapted_sharpMartingale p Φ B)
  have heq : haarProd[sharpMartingale p Φ B | dyadicFiltration A] = sharpMartingale p Φ A := by
    rw [condExp_dyadicFiltration_eq_partialSum2D hB_int A]
    funext z
    let S_A := (Finset.range A).filter (fun k ↦ sharpAlpha p Φ k < A)
    let S_B := (Finset.range B).filter (fun k ↦ sharpAlpha p Φ k < B)
    rw [funext (sharpMartingale_def p Φ B),
      partialSum2D_finset_sum S_B
        (fun k _ ↦ (isMeanZeroAtom_sharpAtom p (sharpAlpha p Φ k)).integrable.const_mul _),
      sharpMartingale_def]
    have hterm : ∀ k ∈ S_B,
        partialSum2D (2 ^ A) (2 ^ A)
          (fun w ↦ sharpWeight p Φ k * sharpAtom p (sharpAlpha p Φ k) w) z =
        if sharpAlpha p Φ k < A then
          sharpWeight p Φ k * sharpAtom p (sharpAlpha p Φ k) z
        else 0 := fun k _ ↦ by
      rw [partialSum2D_const_mul,
        ← congrFun (condExp_dyadicFiltration_eq_partialSum2D
          (isMeanZeroAtom_sharpAtom p (sharpAlpha p Φ k)).integrable A) z,
        condExp_dyadicFiltration_sharpAtom]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    rw [Finset.mem_filter, mem_sharpIndexSet_iff, mem_sharpIndexSet_iff]
    exact ⟨fun ⟨_, hkA⟩ ↦ hkA, fun hkA ↦ ⟨lt_of_lt_of_le hkA hAB, hkA⟩⟩
  exact EventuallyEq.of_eq heq

private theorem enorm_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ‖∑ k ∈ s, g k‖ₑ ≤ ∑ k ∈ s, ‖g k‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem finset_sum_rpow_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ι) (u : ι → ℝ≥0∞) :
    (∑ k ∈ s, u k) ^ p ≤ ∑ k ∈ s, (u k) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)

private theorem lintegral_enorm_sharpAtom_rpow_le {p : ℝ} (hp0 : 0 < p) (m : ℕ) :
    ∫⁻ z, ‖sharpAtom p m z‖ₑ ^ p ∂haarProd ≤ 1 := by
  have hind : ∀ z, ‖sharpAtom p m z‖ₑ ^ p ≤
      (dyadicSquare m 0).indicator (fun _ ↦ (4 : ℝ≥0∞) ^ m) z := fun z ↦ by
    by_cases hz : z ∈ dyadicSquare m 0
    · rw [indicator_of_mem hz]
      have habs : ‖sharpAtom p m z‖ₑ ≤ ENNReal.ofReal ((4 : ℝ) ^ ((m : ℝ) / p)) := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_sharpAtom_le p m z)
      calc
        ‖sharpAtom p m z‖ₑ ^ p ≤ (ENNReal.ofReal ((4 : ℝ) ^ ((m : ℝ) / p))) ^ p :=
          ENNReal.rpow_le_rpow habs hp0.le
        _ = ENNReal.ofReal (((4 : ℝ) ^ ((m : ℝ) / p)) ^ p) :=
          ENNReal.ofReal_rpow_of_pos (by positivity)
        _ = (4 : ℝ≥0∞) ^ m := by
          rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast,
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    · rw [indicator_of_notMem hz, sharpAtom_eq_zero_of_notMem p m hz, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp0]
  calc
    ∫⁻ z, ‖sharpAtom p m z‖ₑ ^ p ∂haarProd ≤
        ∫⁻ z, (dyadicSquare m 0).indicator (fun _ ↦ (4 : ℝ≥0∞) ^ m) z ∂haarProd :=
      lintegral_mono hind
    _ = (4 : ℝ≥0∞) ^ m * haarProd (dyadicSquare m 0) := by
      rw [lintegral_indicator (measurableSet_dyadicSquare m 0), setLIntegral_const]
    _ = 1 := by
      rw [haarProd_dyadicSquare, ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- For `0 < p < 1` and `Φ` nondecreasing and unbounded with `1 ≤ Φ`, `sharpMartingale p Φ` belongs
to the martingale Hardy space `MemHardyMartingale p`. -/
theorem memHardyMartingale_sharpMartingale {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) :
    MemHardyMartingale p (sharpMartingale p Φ) := by
  let f := sharpMartingale p Φ
  let α := sharpAlpha p Φ
  rw [memHardyMartingale_iff]
  refine ⟨hp0, martingale_sharpMartingale p Φ, ?_⟩
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_of_stronglyMeasurable_dyadicFiltration (stronglyAdapted_sharpMartingale p Φ n)
  let u : ℕ → G² → ℝ≥0∞ := fun k z ↦ ‖sharpWeight p Φ k * sharpAtom p (α k) z‖ₑ ^ p
  have hmax_le : ∀ z, eMartingaleMaximal f z ^ p ≤ ∑' k : ℕ, u k z := fun z ↦ by
    rw [eMartingaleMaximal_def, ENNReal.iSup_rpow_of_pos hp0]
    refine iSup_le fun A ↦ ?_
    let S_A := (Finset.range A).filter (fun k ↦ α k < A)
    have hfA : ‖f A z‖ₑ ≤ ∑ k ∈ S_A, ‖sharpWeight p Φ k * sharpAtom p (α k) z‖ₑ := by
      dsimp [f, S_A, α]
      rw [sharpMartingale_def]
      exact enorm_finset_sum_le _ _
    calc
      ‖f A z‖ₑ ^ p ≤ (∑ k ∈ S_A, ‖sharpWeight p Φ k * sharpAtom p (α k) z‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow hfA hp0.le
      _ ≤ ∑ k ∈ S_A, u k z := finset_sum_rpow_le hp0 hp1.le S_A _
      _ ≤ ∑' k : ℕ, u k z := sum_le_tsum S_A
  have hu_meas : ∀ k, AEMeasurable (u k) haarProd := fun k ↦
    (((measurable_sharpAtom p (α k)).const_mul _).eNorm.pow_const p).aemeasurable
  have hterm_le : ∀ k : ℕ, ∫⁻ z, u k z ∂haarProd ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hΦ_pos : 0 < Φ (2 ^ α k) := lt_of_lt_of_le zero_lt_one (hΦ_ge _)
    have hw_pos : 0 < sharpWeight p Φ k := by
      rw [sharpWeight_def]; exact Real.rpow_pos_of_pos hΦ_pos _
    have hu_eq : ∀ z, u k z =
        (ENNReal.ofReal (sharpWeight p Φ k)) ^ p * ‖sharpAtom p (α k) z‖ₑ ^ p := fun z ↦ by
      dsimp [u]
      rw [eNorm_mul, Real.eNorm_eq_ofReal hw_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    have hw_rpow : (ENNReal.ofReal (sharpWeight p Φ k)) ^ p =
        ENNReal.ofReal ((Φ (2 ^ α k)) ^ (-(p / 4))) := by
      dsimp [α]
      rw [ENNReal.ofReal_rpow_of_pos hw_pos, sharpWeight_def, ← Real.rpow_mul hΦ_pos.le]
      congr 2; ring
    calc
      ∫⁻ z, u k z ∂haarProd = (ENNReal.ofReal (sharpWeight p Φ k)) ^ p *
          ∫⁻ z, ‖sharpAtom p (α k) z‖ₑ ^ p ∂haarProd := by
        simp_rw [hu_eq]
        exact lintegral_const_mul _ ((measurable_sharpAtom p (α k)).eNorm.pow_const p)
      _ ≤ (ENNReal.ofReal (sharpWeight p Φ k)) ^ p * 1 :=
        mul_le_mul' le_rfl (lintegral_enorm_sharpAtom_rpow_le hp0 (α k))
      _ = ENNReal.ofReal ((Φ (2 ^ α k)) ^ (-(p / 4))) := by rw [mul_one, hw_rpow]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
        ENNReal.ofReal_le_ofReal (rpow_neg_phi_sharpAlpha_le hp0 hΦ_ge hΦ_mono hΦ_lim k)
  have hrpow_lt_top : eHardyMartingaleNorm p f ^ p < ∞ := by
    rw [eHardyMartingaleNorm_rpow_eq_lintegral hp0 hf_meas]
    calc
      ∫⁻ z, eMartingaleMaximal f z ^ p ∂haarProd ≤ ∫⁻ z, ∑' k : ℕ, u k z ∂haarProd :=
        lintegral_mono hmax_le
      _ = ∑' k : ℕ, ∫⁻ z, u k z ∂haarProd := lintegral_tsum hu_meas
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hid : eHardyMartingaleNorm p f = (eHardyMartingaleNorm p f ^ p) ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [hid]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hrpow_lt_top.ne

/-! ### 4. Martingale Walsh–Fourier Coefficients, Partial Sums, and Weak-`L_p` Divergence -/

private theorem sharpAlpha_block_unique {p : ℝ} {Φ : ℕ → ℝ} {k₁ k₂ i : ℕ}
    (h1 : 2 ^ sharpAlpha p Φ k₁ ≤ i ∧ i < 2 ^ (sharpAlpha p Φ k₁ + 1))
    (h2 : 2 ^ sharpAlpha p Φ k₂ ≤ i ∧ i < 2 ^ (sharpAlpha p Φ k₂ + 1)) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : sharpAlpha p Φ k₁ + 1 ≤ sharpAlpha p Φ k₂ := (strictMono_sharpAlpha p Φ) hlt
    exact absurd (h1.2.trans_le (Nat.pow_le_pow_right (by decide) hle)) (not_lt.mpr h2.1)
  · rfl
  · have hle : sharpAlpha p Φ k₂ + 1 ≤ sharpAlpha p Φ k₁ := (strictMono_sharpAlpha p Φ) hgt
    exact absurd (h2.2.trans_le (Nat.pow_le_pow_right (by decide) hle)) (not_lt.mpr h1.1)

/-- Martingale Walsh–Fourier coefficients of `sharpMartingale p Φ`: on each lacunary square
`[2 ^ α_k, 2 ^ (α_k + 1)) × [2 ^ α_k, 2 ^ (α_k + 1))`, the coefficient equals
`sharpWeight p Φ k * 2 ^ (α_k * (2 / p - 2))`, and outside the union of these squares it is `0`. -/
theorem martingaleWalshCoeff_sharpMartingale (p : ℝ) (Φ : ℕ → ℝ) (i j : ℕ) :
    (∀ k : ℕ, 2 ^ sharpAlpha p Φ k ≤ i ∧ i < 2 ^ (sharpAlpha p Φ k + 1) ∧
        2 ^ sharpAlpha p Φ k ≤ j ∧ j < 2 ^ (sharpAlpha p Φ k + 1) →
      martingaleWalshCoeff (sharpMartingale p Φ) i j =
        sharpWeight p Φ k * (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2))) ∧
    ((∀ k : ℕ, ¬ (2 ^ sharpAlpha p Φ k ≤ i ∧ i < 2 ^ (sharpAlpha p Φ k + 1) ∧
        2 ^ sharpAlpha p Φ k ≤ j ∧ j < 2 ^ (sharpAlpha p Φ k + 1))) →
      martingaleWalshCoeff (sharpMartingale p Φ) i j = 0) := by
  let A := max (Nat.log 2 i + 1) (Nat.log 2 j + 1)
  have hiA : i < 2 ^ A := (Nat.lt_pow_succ_log_self (by decide) i).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hjA : j < 2 ^ A := (Nat.lt_pow_succ_log_self (by decide) j).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let S_A := (Finset.range A).filter (fun k ↦ sharpAlpha p Φ k < A)
  have hbase : martingaleWalshCoeff (sharpMartingale p Φ) i j =
      ∑ k ∈ S_A, sharpWeight p Φ k * walshCoeff2D (sharpAtom p (sharpAlpha p Φ k)) i j := by
    rw [martingaleWalshCoeff_eq_of_lt_two_pow (martingale_sharpMartingale p Φ) hiA hjA,
      funext (sharpMartingale_def p Φ A),
      walshCoeff2D_finset_sum S_A
        (fun k _ ↦ (isMeanZeroAtom_sharpAtom p (sharpAlpha p Φ k)).integrable.const_mul _)]
    exact Finset.sum_congr rfl fun k _ ↦ walshCoeff2D_const_mul _ _ i j
  rw [hbase]
  constructor
  · intro k hk
    have hkA : sharpAlpha p Φ k < A :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt hk.1 hiA)
    have hk_mem : k ∈ S_A := mem_sharpIndexSet_iff.mpr hkA
    rw [Finset.sum_eq_single k]
    · rw [walshCoeff2D_sharpAtom, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · intro m _ hmk
      rw [walshCoeff2D_sharpAtom]
      have hnot : ¬ (2 ^ sharpAlpha p Φ m ≤ i ∧ i < 2 ^ (sharpAlpha p Φ m + 1) ∧
          2 ^ sharpAlpha p Φ m ≤ j ∧ j < 2 ^ (sharpAlpha p Φ m + 1)) :=
        fun hm ↦ hmk (sharpAlpha_block_unique ⟨hm.1, hm.2.1⟩ ⟨hk.1, hk.2.1⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    · intro hnotMem; exact absurd hk_mem hnotMem
  · intro hnone
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [walshCoeff2D_sharpAtom, ite_eq_right_iff.mpr fun h ↦ absurd h (hnone k), mul_zero]

/-- Decomposition of `martingalePartialSum2D n n (sharpMartingale p Φ)` for
`2 ^ sharpAlpha p Φ k < n < 2 ^ (sharpAlpha p Φ k + 1)` into lower completed atoms plus the active
dyadic block difference. -/
theorem martingalePartialSum2D_sharpMartingale_eq (p : ℝ) (Φ : ℕ → ℝ) (k n : ℕ)
    (hn_lo : 2 ^ sharpAlpha p Φ k < n) (hn_hi : n < 2 ^ (sharpAlpha p Φ k + 1)) (z : G²) :
    martingalePartialSum2D n n (sharpMartingale p Φ) z =
      (∑ η ∈ Finset.range k, sharpWeight p Φ η * sharpAtom p (sharpAlpha p Φ η) z) +
        sharpWeight p Φ k * (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2)) *
          (dirichletKernel n z.1 - dirichletKernel (2 ^ sharpAlpha p Φ k) z.1) *
          (dirichletKernel n z.2 - dirichletKernel (2 ^ sharpAlpha p Φ k) z.2) := by
  let α := sharpAlpha p Φ
  let A := α k + 1
  rw [martingalePartialSum2D_eq_partialSum2D (martingale_sharpMartingale p Φ) hn_hi.le hn_hi.le z]
  have hS : (Finset.range A).filter (fun η ↦ α η < A) = Finset.range (k + 1) := by
    ext η
    rw [mem_sharpIndexSet_iff, Finset.mem_range]
    change α η < α k + 1 ↔ η < k + 1
    rw [Nat.lt_succ_iff, Nat.lt_succ_iff]
    exact (strictMono_sharpAlpha p Φ).le_iff_le
  rw [funext (sharpMartingale_def p Φ A), hS,
    partialSum2D_finset_sum (Finset.range (k + 1))
      (fun η _ ↦ (isMeanZeroAtom_sharpAtom p (α η)).integrable.const_mul _),
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun η hη ↦ ?_
    have hη_lt : η < k := Finset.mem_range.mp hη
    have hle1 : 2 ^ (α η + 1) ≤ n :=
      (Nat.pow_le_pow_right (by decide) ((strictMono_sharpAlpha p Φ) hη_lt)).trans hn_lo.le
    have hle0 : 2 ^ α η ≤ n :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ (α η))).trans hle1
    rw [partialSum2D_const_mul, partialSum2D_sharpAtom, min_eq_right hle1, min_eq_right hle0,
      ← sharpAtom_def]
  · rw [partialSum2D_const_mul, partialSum2D_sharpAtom, min_eq_left hn_hi.le, min_eq_right hn_lo.le]
    ring

/-- On `(dyadicSubgroup 1)ᶜ ×ˢ (dyadicSubgroup 1)ᶜ` and for odd `n` satisfying
`2 ^ sharpAlpha p Φ k < n < 2 ^ (sharpAlpha p Φ k + 1)`, the partial sum
`martingalePartialSum2D n n (sharpMartingale p Φ) z` has exact magnitude
`sharpWeight p Φ k * 2 ^ (sharpAlpha p Φ k * (2 / p - 2))`. -/
theorem abs_martingalePartialSum2D_sharpMartingale_of_odd (p : ℝ) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ m, 1 ≤ Φ m) (k n : ℕ) (hn_lo : 2 ^ sharpAlpha p Φ k < n)
    (hn_hi : n < 2 ^ (sharpAlpha p Φ k + 1)) (hn_odd : Odd n) {z : G²}
    (hz1 : z.1 ∉ dyadicSubgroup 1) (hz2 : z.2 ∉ dyadicSubgroup 1) :
    |martingalePartialSum2D n n (sharpMartingale p Φ) z| =
      sharpWeight p Φ k * (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2)) := by
  rw [martingalePartialSum2D_sharpMartingale_eq p Φ k n hn_lo hn_hi z]
  have hI : (∑ η ∈ Finset.range k, sharpWeight p Φ η * sharpAtom p (sharpAlpha p Φ η) z) = 0 := by
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    have hnot : z ∉ dyadicSquare (sharpAlpha p Φ η) 0 := fun hz ↦ by
      rw [dyadicSquare_zero_right, mem_prod] at hz
      exact hz1 (dyadicSubgroup_antitone (le_trans (by decide : 1 ≤ 2) (two_le_sharpAlpha p Φ η))
        hz.1)
    rw [sharpAtom_eq_zero_of_notMem p (sharpAlpha p Φ η) hnot, mul_zero]
  rw [hI, zero_add]
  let m := n - 2 ^ sharpAlpha p Φ k
  have hm_eq : n = m + 2 ^ sharpAlpha p Φ k := (Nat.sub_add_cancel hn_lo.le).symm
  have hm_le : m ≤ 2 ^ sharpAlpha p Φ k := by rw [pow_succ'] at hn_hi; omega
  have hm_odd : Odd m := by
    have hα : 1 ≤ sharpAlpha p Φ k := le_trans (by decide : 1 ≤ 2) (two_le_sharpAlpha p Φ k)
    have hpow_even : 2 ^ sharpAlpha p Φ k = 2 * 2 ^ (sharpAlpha p Φ k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
    have hn_even_add : n = m + 2 * 2 ^ (sharpAlpha p Φ k - 1) := by rw [hm_eq, hpow_even]
    have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn_odd
    exact Nat.odd_iff.mpr (by omega)
  have hD : ∀ {x : CantorDyadicGroup}, x ∉ dyadicSubgroup 1 →
      |dirichletKernel n x - dirichletKernel (2 ^ sharpAlpha p Φ k) x| = 1 := fun {x} hx ↦ by
    rw [hm_eq, dirichletKernel_add_two_pow hm_le x, add_sub_cancel_left, abs_mul, abs_walsh,
      one_mul, abs_dirichletKernel_of_odd_of_notMem hm_odd hx]
  have hw_pos : 0 < sharpWeight p Φ k := by
    rw [sharpWeight_def]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hΦ_ge _)) _
  have h2_pos : 0 < (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2)) :=
    Real.rpow_pos_of_pos two_pos _
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw_pos, abs_of_pos h2_pos, hD hz1, hD hz2,
    mul_one, mul_one]

private theorem haarProdReal_compl_dyadicSubgroup_one_prod :
    haarProd.real ((dyadicSubgroup 1 : Set CantorDyadicGroup)ᶜ ×ˢ
      (dyadicSubgroup 1 : Set CantorDyadicGroup)ᶜ) = 1 / 4 := by
  have hcompl : (dyadicSubgroup 1 : Set CantorDyadicGroup)ᶜ = dyadicSecondCoset 1 := by
    rw [dyadicSecondCoset_succ 0, dyadicFirstCoset_def, dyadicFirstCoset_def,
      ← dyadicCoset_zero_right 0, dyadicCoset_zero_left, Set.compl_eq_univ_sdiff]
  rw [haarProdReal_prod, hcompl, haarReal_dyadicSecondCoset le_rfl]
  norm_num

private theorem bdd_martingalePartialSum2D (M N : ℕ) (f : ℕ → G² → ℝ) :
    ∃ B : ℝ, ∀ z, |martingalePartialSum2D M N f z| ≤ B := by
  refine ⟨∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, |martingaleWalshCoeff f i j|, fun z ↦ ?_⟩
  rw [martingalePartialSum2D_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_walsh2D, mul_one]

/-- Weak-`L_p` lower bound for `martingalePartialSum2D n n (sharpMartingale p Φ)` at odd indices
`2 ^ sharpAlpha p Φ k < n < 2 ^ (sharpAlpha p Φ k + 1)`. -/
theorem le_weakLpNorm_martingalePartialSum2D_sharpMartingale {p : ℝ} (hp0 : 0 < p) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ m, 1 ≤ Φ m) (k n : ℕ) (hn_lo : 2 ^ sharpAlpha p Φ k < n)
    (hn_hi : n < 2 ^ (sharpAlpha p Φ k + 1)) (hn_odd : Odd n) :
    (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / p) * sharpWeight p Φ k *
        (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2)) ≤
      weakLpNorm p (martingalePartialSum2D n n (sharpMartingale p Φ)) := by
  let S₁ : Set G² := (dyadicSubgroup 1 : Set CantorDyadicGroup)ᶜ ×ˢ
    (dyadicSubgroup 1 : Set CantorDyadicGroup)ᶜ
  let mag : ℝ := sharpWeight p Φ k * (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2))
  have hw_pos : 0 < sharpWeight p Φ k := by
    rw [sharpWeight_def]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hΦ_ge _)) _
  have hmag_pos : 0 < mag := mul_pos hw_pos (Real.rpow_pos_of_pos two_pos _)
  let lam : ℝ := (1 / 2 : ℝ) * mag
  have hlam_pos : 0 < lam := by positivity
  have hsub : S₁ ⊆ {z | lam < |martingalePartialSum2D n n (sharpMartingale p Φ) z|} := by
    intro z hz
    rw [Set.mem_ofPred_eq,
      abs_martingalePartialSum2D_sharpMartingale_of_odd p hΦ_ge k n hn_lo hn_hi hn_odd hz.1 hz.2]
    change (1 / 2 : ℝ) * mag < mag
    linarith
  have hle := le_weakLpNorm_of_subset hp0 hlam_pos
    (bdd_martingalePartialSum2D n n (sharpMartingale p Φ)) hsub
  rw [haarProdReal_compl_dyadicSubgroup_one_prod] at hle
  calc
    (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / p) * sharpWeight p Φ k *
        (2 : ℝ) ^ ((sharpAlpha p Φ k : ℝ) * (2 / p - 2)) =
      lam * (1 / 4 : ℝ) ^ (1 / p) := by dsimp [lam, mag]; ring
    _ ≤ weakLpNorm p (martingalePartialSum2D n n (sharpMartingale p Φ)) := hle

/-- Dyadic block lower bound for the weighted weak-`L_p` partial sum up to
`2 ^ (sharpAlpha p Φ k + 1) - 1`. -/
theorem le_sum_weakLpNorm_sharpMartingale {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ m, 1 ≤ Φ m) (hΦ_mono : Monotone Φ) (k : ℕ) :
    ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)) *
        (Φ (2 ^ sharpAlpha p Φ k)) ^ (3 / 4 : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 (2 ^ (sharpAlpha p Φ k + 1) - 1),
        (weakLpNorm p (martingalePartialSum2D n n (sharpMartingale p Φ))) ^ p * Φ n /
          ((n : ℝ) ^ (3 - 2 * p)) := by
  let α := sharpAlpha p Φ
  let f := sharpMartingale p Φ
  let term : ℕ → ℝ := fun n ↦
    (weakLpNorm p (martingalePartialSum2D n n f)) ^ p * Φ n / ((n : ℝ) ^ (3 - 2 * p))
  have hterm_nonneg : ∀ n, 0 ≤ term n := fun n ↦ by
    dsimp [term]
    have hw : 0 ≤ weakLpNorm p (martingalePartialSum2D n n f) := by
      rw [weakLpNorm_def]; exact ENNReal.toReal_nonneg
    have hΦn : 0 ≤ Φ n := le_trans zero_le_one (hΦ_ge n)
    positivity
  have hα2 : 2 ≤ α k := two_le_sharpAlpha p Φ k
  have hpow_pred : 2 * 2 ^ (α k - 1) = 2 ^ α k := by
    conv_rhs => rw [← Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hα2), pow_succ']
  let R := Finset.Ico (2 ^ (α k - 1)) (2 ^ α k)
  let OddSet := R.image (fun r ↦ 2 * r + 1)
  have hOdd_sub : OddSet ⊆ Finset.Icc 1 (2 ^ (α k + 1) - 1) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_Icc]
    have hpow_succ : 2 ^ (α k + 1) = 2 * 2 ^ α k := pow_succ' 2 (α k)
    omega
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r + 1) := fun r₁ r₂ h ↦ by dsimp at h; omega
  have hcard : (OddSet.card : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (α k : ℝ) := by
    rw [Finset.card_image_of_injective R hinj, Nat.card_Ico]
    have hsub : 2 ^ α k - 2 ^ (α k - 1) = 2 ^ (α k - 1) := by omega
    rw [hsub, Nat.cast_pow, Nat.cast_ofNat]
    have hreal : (2 : ℝ) ^ (α k : ℝ) = 2 * (2 : ℝ) ^ (α k - 1) := by
      rw [Real.rpow_natCast]
      conv_lhs => rw [← Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hα2), pow_succ']
    linarith
  let c₀ : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ p
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hΦ_ge1 : 1 ≤ Φ (2 ^ α k) := hΦ_ge _
  have hΦ_pos : 0 < Φ (2 ^ α k) := lt_of_lt_of_le zero_lt_one hΦ_ge1
  let B_term : ℝ :=
    c₀ * (Φ (2 ^ α k)) ^ (-(p / 4)) * (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)) * Φ (2 ^ α k) /
      ((2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)))
  have hterm_ge : ∀ n ∈ OddSet, B_term ≤ term n := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Ico] at hr
    have hpow_succ : 2 ^ (α k + 1) = 2 * 2 ^ α k := pow_succ' 2 (α k)
    have hn_lo : 2 ^ α k < 2 * r + 1 := by omega
    have hn_hi : 2 * r + 1 < 2 ^ (α k + 1) := by omega
    have hn_odd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hw_le := le_weakLpNorm_martingalePartialSum2D_sharpMartingale hp0 hΦ_ge k (2 * r + 1)
      hn_lo hn_hi hn_odd
    have hw_rpow : c₀ * (Φ (2 ^ α k)) ^ (-(p / 4)) * (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)) ≤
        (weakLpNorm p (martingalePartialSum2D (2 * r + 1) (2 * r + 1) f)) ^ p := by
      have hw_pos : 0 < sharpWeight p Φ k := by
        rw [sharpWeight_def]; exact Real.rpow_pos_of_pos hΦ_pos _
      have hlhs_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / p) * sharpWeight p Φ k *
          (2 : ℝ) ^ ((α k : ℝ) * (2 / p - 2)) := by positivity
      have hrp := Real.rpow_le_rpow hlhs_nonneg hw_le hp0.le
      have hlhs_eq : ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / p) * sharpWeight p Φ k *
            (2 : ℝ) ^ ((α k : ℝ) * (2 / p - 2))) ^ p =
          c₀ * (Φ (2 ^ α k)) ^ (-(p / 4)) * (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
          sharpWeight_def, ← Real.rpow_mul hΦ_pos.le,
          ← Real.rpow_mul two_pos.le,
          show -(1 / 4 : ℝ) * p = -(p / 4) by ring,
          show (α k : ℝ) * (2 / p - 2) * p = (α k : ℝ) * (2 - 2 * p) by field_simp [hp0.ne']]
        dsimp [c₀]; ring
      rwa [hlhs_eq] at hrp
    have hΦ_le : Φ (2 ^ α k) ≤ Φ (2 * r + 1) := hΦ_mono hn_lo.le
    have hden_le : ((2 * r + 1 : ℕ) : ℝ) ^ (3 - 2 * p) ≤
        (2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)) := by
      have hn_le_pow : ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (α k : ℝ) := by
        rw [Real.rpow_natCast, ← pow_succ']
        exact_mod_cast hn_hi.le
      calc
        ((2 * r + 1 : ℕ) : ℝ) ^ (3 - 2 * p) ≤ (2 * (2 : ℝ) ^ (α k : ℝ)) ^ (3 - 2 * p) :=
          Real.rpow_le_rpow (by positivity) hn_le_pow (by linarith)
        _ = (2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)) := by
          rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul two_pos.le]
    have hden_pos : 0 < ((2 * r + 1 : ℕ) : ℝ) ^ (3 - 2 * p) := by positivity
    have hw_rpow_nonneg :
        0 ≤ (weakLpNorm p (martingalePartialSum2D (2 * r + 1) (2 * r + 1) f)) ^ p :=
      le_trans (by positivity) hw_rpow
    have hnum_hi_nonneg :
        0 ≤ (weakLpNorm p (martingalePartialSum2D (2 * r + 1) (2 * r + 1) f)) ^ p *
          Φ (2 * r + 1) := mul_nonneg hw_rpow_nonneg (hΦ_pos.le.trans hΦ_le)
    dsimp [B_term, term]
    exact div_le_div₀ hnum_hi_nonneg
      (mul_le_mul hw_rpow hΦ_le hΦ_pos.le hw_rpow_nonneg) hden_pos hden_le
  have hprod_eq : (OddSet.card : ℝ) * B_term =
      ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)) *
        (Φ (2 ^ α k)) ^ (1 - p / 4) := by
    rw [hcard]
    dsimp [B_term, c₀]
    have hΦ_comb : (Φ (2 ^ α k)) ^ (-(p / 4)) * Φ (2 ^ α k) = (Φ (2 ^ α k)) ^ (1 - p / 4) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Φ (2 ^ α k))]
      rw [← Real.rpow_add hΦ_pos]
      congr 1; ring
    have h2_comb : (2 : ℝ) ^ (α k : ℝ) * (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)) =
        (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)) := by
      rw [← Real.rpow_add two_pos]
      congr 1; ring
    have h2_ne : (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h3_ne : (2 : ℝ) ^ (3 - 2 * p) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (α k : ℝ) *
          ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ p * (Φ (2 ^ α k)) ^ (-(p / 4)) *
            (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)) * Φ (2 ^ α k) /
            ((2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p)))) =
        ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p * ((Φ (2 ^ α k)) ^ (-(p / 4)) * Φ (2 ^ α k)) *
          ((2 : ℝ) ^ (α k : ℝ) * (2 : ℝ) ^ ((α k : ℝ) * (2 - 2 * p)))) /
          ((2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p))) := by ring
      _ = ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p * (Φ (2 ^ α k)) ^ (1 - p / 4) *
          (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p))) /
          ((2 : ℝ) ^ (3 - 2 * p) * (2 : ℝ) ^ ((α k : ℝ) * (3 - 2 * p))) := by
        rw [hΦ_comb, h2_comb]
      _ = ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)) *
          (Φ (2 ^ α k)) ^ (1 - p / 4) := by
        field_simp [h2_ne, h3_ne]
  have hΦ_exp : (Φ (2 ^ α k)) ^ (3 / 4 : ℝ) ≤ (Φ (2 ^ α k)) ^ (1 - p / 4) :=
    Real.rpow_le_rpow_of_exponent_le hΦ_ge1 (by linarith)
  calc
    ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)) * (Φ (2 ^ α k)) ^ (3 / 4 : ℝ) ≤
        ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)) *
          (Φ (2 ^ α k)) ^ (1 - p / 4) := by gcongr
    _ = (OddSet.card : ℝ) * B_term := hprod_eq.symm
    _ = ∑ _n ∈ OddSet, B_term := by simp
    _ ≤ ∑ n ∈ OddSet, term n := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (α k + 1) - 1), term n :=
      Finset.sum_le_sum_of_subset_of_nonneg hOdd_sub fun n _ _ ↦ hterm_nonneg n

/-- The weighted weak-`L_p` partial sums of `sharpMartingale p Φ` diverge to `+∞`. -/
theorem tendsto_sum_weakLpNorm_sharpMartingale_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ)
    (hΦ_lim : Tendsto Φ atTop atTop) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (weakLpNorm p (martingalePartialSum2D n n (sharpMartingale p Φ))) ^ p * Φ n /
        ((n : ℝ) ^ (3 - 2 * p))) atTop atTop := by
  let f := sharpMartingale p Φ
  let term : ℕ → ℝ := fun n ↦
    (weakLpNorm p (martingalePartialSum2D n n f)) ^ p * Φ n / ((n : ℝ) ^ (3 - 2 * p))
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, term n
  have hterm_nonneg : ∀ n, 0 ≤ term n := fun n ↦ by
    dsimp [term]
    have hw : 0 ≤ weakLpNorm p (martingalePartialSum2D n n f) := by
      rw [weakLpNorm_def]; exact ENNReal.toReal_nonneg
    have hΦn : 0 ≤ Φ n := le_trans zero_le_one (hΦ_ge n)
    positivity
  have hS_mono : Monotone S := fun N₁ N₂ h12 ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h12)
      fun n _ _ ↦ hterm_nonneg n
  let c₁ : ℝ := (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ p / (2 : ℝ) ^ (3 - 2 * p)
  have hc₁_pos : 0 < c₁ := by positivity
  have hpow_lim : Tendsto (fun k : ℕ ↦ 2 ^ sharpAlpha p Φ k) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ le_trans (le_trans (Nat.le_add_left k 2) (two_add_le_sharpAlpha p Φ k))
        Nat.lt_two_pow_self.le)
      tendsto_id
  have hsub_lim : Tendsto (fun k : ℕ ↦ c₁ * (Φ (2 ^ sharpAlpha p Φ k)) ^ (3 / 4 : ℝ))
      atTop atTop :=
    Tendsto.const_mul_atTop hc₁_pos
      ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp (hΦ_lim.comp hpow_lim))
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hsub_lim B).exists
  let N₀ := 2 ^ (sharpAlpha p Φ k + 1) - 1
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  exact hk.trans ((le_sum_weakLpNorm_sharpMartingale hp0 hp1 hΦ_ge hΦ_mono k).trans (hS_mono hN))

private theorem sum_range_succ_eq_sum_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, g (n + 1) = ∑ n ∈ Finset.Icc 1 N, g n := by
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  · intro m₁ _ m₂ _ h; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros; rfl

/-- Non-summability of the real-valued weighted weak-`L_p` series of `sharpMartingale p Φ`. -/
theorem not_summable_weakLpNorm_sharpMartingale {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) :
    ¬ Summable (fun n : ℕ ↦
      (weakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) (sharpMartingale p Φ))) ^ p *
        Φ (n + 1) / ((n + 1 : ℝ) ^ (3 - 2 * p))) := by
  intro hsum
  let f := sharpMartingale p Φ
  let term : ℕ → ℝ := fun n ↦
    (weakLpNorm p (martingalePartialSum2D n n f)) ^ p * Φ n / ((n : ℝ) ^ (3 - 2 * p))
  have hsum' : Summable (fun n : ℕ ↦ term (n + 1)) := by
    refine hsum.congr fun n ↦ ?_
    dsimp [term]
    rw [Nat.cast_add_one]
  have hnonneg : ∀ n : ℕ, 0 ≤ term (n + 1) := fun n ↦ by
    dsimp [term]
    have hw : 0 ≤ weakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) := by
      rw [weakLpNorm_def]; exact ENNReal.toReal_nonneg
    have hΦn : 0 ≤ Φ (n + 1) := le_trans zero_le_one (hΦ_ge _)
    positivity
  let M : ℝ := ∑' n : ℕ, term (n + 1)
  have hlim := tendsto_sum_weakLpNorm_sharpMartingale_atTop hp0 hp1 hΦ_ge hΦ_mono hΦ_lim
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hlim (M + 1)).exists
  have hle : ∑ n ∈ Finset.Icc 1 N, term n ≤ M := by
    rw [← sum_range_succ_eq_sum_Icc term N]
    exact hsum'.sum_le_tsum (Finset.range N) fun n _ ↦ hnonneg n
  linarith

/-- Extended-nonnegative weighted weak-`L_p` series divergence `= ∞` for `sharpMartingale p Φ`. -/
theorem tsum_eWeakLpNorm_sharpMartingale_eq_top {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Φ : ℕ → ℝ}
    (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ) (hΦ_lim : Tendsto Φ atTop atTop) :
    (∑' n : ℕ,
      (eWeakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) (sharpMartingale p Φ)) ^ p *
        ENNReal.ofReal (Φ (n + 1))) /
      ((n + 1 : ℝ≥0∞) ^ (3 - 2 * p))) = ∞ := by
  let f := sharpMartingale p Φ
  let termR : ℕ → ℝ := fun n ↦
    (weakLpNorm p (martingalePartialSum2D n n f)) ^ p * Φ n / ((n : ℝ) ^ (3 - 2 * p))
  let termE : ℕ → ℝ≥0∞ := fun n ↦
    (eWeakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) ^ p *
      ENNReal.ofReal (Φ (n + 1))) /
    ((n + 1 : ℝ≥0∞) ^ (3 - 2 * p))
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ termR (n + 1) := fun n ↦ by
    dsimp [termR]
    have hw : 0 ≤ weakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) := by
      rw [weakLpNorm_def]; exact ENNReal.toReal_nonneg
    have hΦn : 0 ≤ Φ (n + 1) := le_trans zero_le_one (hΦ_ge _)
    positivity
  have hterm_eq : ∀ n : ℕ, termE n = ENNReal.ofReal (termR (n + 1)) := fun n ↦ by
    dsimp [termE, termR]
    have hne_top : eWeakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) ≠ ∞ :=
      (eWeakLpNorm_lt_top_of_bdd hp0 (bdd_martingalePartialSum2D (n + 1) (n + 1) f)).ne
    have hw_nonneg : 0 ≤ weakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) := by
      rw [weakLpNorm_def]; exact ENNReal.toReal_nonneg
    have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ (3 - 2 * p) := by positivity
    rw [ENNReal.ofReal_div_of_pos hden_pos,
      ENNReal.ofReal_mul (Real.rpow_nonneg hw_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg hw_nonneg hp0.le,
      weakLpNorm_def, ENNReal.ofReal_toReal hne_top,
      ← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
      Nat.cast_add_one, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  by_contra hne_top
  let M : ℝ := (∑' n : ℕ, termE n).toReal
  have hlim := tendsto_sum_weakLpNorm_sharpMartingale_atTop hp0 hp1 hΦ_ge hΦ_mono hΦ_lim
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hlim (M + 1)).exists
  have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, termR n) ≤ ∑' n : ℕ, termE n := by
    rw [← sum_range_succ_eq_sum_Icc termR N,
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hterm_nonneg n]
    simp_rw [← hterm_eq]
    exact sum_le_tsum (Finset.range N)
  have hle_real : ∑ n ∈ Finset.Icc 1 N, termR n ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_enn
  linarith

/-! ### 5. Main Sharpness Theorems and Intended-Domain Non-Vacuity -/

/-- For every `0 < p < 1` and every nondecreasing unbounded weight `Φ : ℕ → ℝ` with `∀ n, 1 ≤ Φ n`,
there exists a martingale `f ∈ H_p(G × G)` whose `Φ`-weighted weak-`L_p` quadratic partial-sum
series equals `∞` in `ℝ≥0∞`. -/
theorem exists_martingale_eWeakLpNorm_weighted_tsum_eq_top {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ)
    (hΦ_lim : Tendsto Φ atTop atTop) :
    ∃ f : ℕ → G² → ℝ, MemHardyMartingale p f ∧
      (∑' n : ℕ,
        (eWeakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f) ^ p *
          ENNReal.ofReal (Φ (n + 1))) /
        ((n + 1 : ℝ≥0∞) ^ (3 - 2 * p))) = ∞ :=
  ⟨sharpMartingale p Φ, memHardyMartingale_sharpMartingale hp0 hp1 hΦ_ge hΦ_mono hΦ_lim,
    tsum_eWeakLpNorm_sharpMartingale_eq_top hp0 hp1 hΦ_ge hΦ_mono hΦ_lim⟩

/-- For every `0 < p < 1` and every nondecreasing unbounded weight `Φ : ℕ → ℝ` with `∀ n, 1 ≤ Φ n`,
there exists a martingale `f ∈ H_p(G × G)` whose real-valued `Φ`-weighted weak-`L_p` partial sums
diverge to `+∞` (and hence fail to be summable). -/
theorem exists_martingale_weakLpNorm_weighted_sum_tendsto_atTop {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {Φ : ℕ → ℝ} (hΦ_ge : ∀ n, 1 ≤ Φ n) (hΦ_mono : Monotone Φ)
    (hΦ_lim : Tendsto Φ atTop atTop) :
    ∃ f : ℕ → G² → ℝ, MemHardyMartingale p f ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (weakLpNorm p (martingalePartialSum2D n n f)) ^ p * Φ n /
          ((n : ℝ) ^ (3 - 2 * p))) atTop atTop ∧
      ¬ Summable (fun n : ℕ ↦
        (weakLpNorm p (martingalePartialSum2D (n + 1) (n + 1) f)) ^ p * Φ (n + 1) /
          ((n + 1 : ℝ) ^ (3 - 2 * p))) :=
  ⟨sharpMartingale p Φ, memHardyMartingale_sharpMartingale hp0 hp1 hΦ_ge hΦ_mono hΦ_lim,
    tendsto_sum_weakLpNorm_sharpMartingale_atTop hp0 hp1 hΦ_ge hΦ_mono hΦ_lim,
    not_summable_weakLpNorm_sharpMartingale hp0 hp1 hΦ_ge hΦ_mono hΦ_lim⟩

/-- Concrete intended-domain non-vacuity witness at `p = 1 / 2` and `Φ n = n + 1`. -/
theorem nonvacuity_sharpness_half :
    ∃ f : ℕ → G² → ℝ, MemHardyMartingale (1 / 2) f ∧
      (∑' n : ℕ,
        (eWeakLpNorm (1 / 2) (martingalePartialSum2D (n + 1) (n + 1) f) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) + 1)) /
        ((n + 1 : ℝ≥0∞) ^ (3 - 2 * (1 / 2 : ℝ)))) = ∞ :=
  exists_martingale_eWeakLpNorm_weighted_tsum_eq_top (by norm_num) (by norm_num)
    (Φ := fun n : ℕ ↦ (n : ℝ) + 1)
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun a b hab ↦ by dsimp; gcongr)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Papers.arxiv_1410_7205
