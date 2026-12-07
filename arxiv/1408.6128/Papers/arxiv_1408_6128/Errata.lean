module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v2), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.Attractor

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries

/-!
# Counterexamples Documenting Discrepancies in `arXiv:1408.6128v2`

This module provides compiling Lean 4 counterexamples on the canonical carriers `L2Z` and
`FbmPathSpace` (satisfying all standing assumptions of Gu (2013/2014)) for each of the three
mathematical notes documented in `Papers/arxiv-1408.6128/README.md` (`## Formalization Notes`):

1. **Note 1 (`fBm_RA12.tex`, lines 687–695; corrected by the author in `Erratum__IJBC.tex`,
   lines 110–137)**: Line 687 invokes Theorem 1 (lines 244–257), which requires compact
   absorbing balls `B(\omega)`, whereas the closed pullback absorbing ball
   `closedBall (\bar{u}(0, ω)) (absorbingRadiusRepaired κ f g lam ω)` in `L2Z = ℓ²(ℤ, ℝ)` has
   strictly positive radius `≥ 1` and is therefore closed and bounded but **not compact** in the
   `ℓ²` norm topology (`erratum1_closedBall_absorbing_not_compact`).
2. **Note 2 (`fBm_RA12.tex`, Eq. (10) at lines 396–401 and proof lines 448, 453, 458–460,
   476–483)**:
   - Noise-weight summability (Eq. (10) omits `σ_i` while lines 458–460 and 481–482 refer to
     `\max_{j \in \mathbb{Z}} |\sigma_j|`): `σ_i = 1 / (|i| + 1)` belongs to `ℓ²(ℤ, ℝ)` (`L2Z`)
     and satisfies `σ_i > 0` for all `i ∈ ℤ`, yet `∑_{i ∈ ℤ} |σ_i|` diverges
     (`erratum2_unweighted_noise_not_summable`).
   - Dissipativity without `f_i(0) = 0` (`fBm_RA12.tex`, line 453 following line 448): the
     coordinate nonlinearity `f_i(s) = -s + (if i = 0 then 1 else 0)` satisfies
     `IsDissipativeNonlinearity f 1 3 1`, yet for `κ = 1 / 16`, `lam = 1 / 4`, `g = 0`, `ω = 0`,
     and `v = (1 / 2) • basisVec 0`,
     `2 ⟪v, rodeDrift κ lam f g ω 0 v⟫ > -2 * (lam + 1) * ‖v‖ ^ 2`
     (`erratum2_line453_counterexample`).
   - Dropped initial state `|u₀|` in the intermediate proof display (`fBm_RA12.tex`, lines
     476–480, although Eq. (10) at line 397 retains `1 + |u₀|`): for `f_i(s) = -s`, `κ = 1`,
     `lam = 1`, `g = 0`, `ω = 0`, and `u₀ = basisVec 0`, the unique SLDS solution satisfies
     `‖u(0)‖ ^ 2 = 1`, whereas the printed upper bound at lines 476–480 evaluates to `0`
     (`erratum2_omitted_initial_data_counterexample`).
3. **Note 3 (`fBm_RA12.tex`, Eqs. (21)–(24), lines 619–686)**: When deriving the
   differential equation for `u(t) - \bar{u}(t)`, the paper cancels `-κ A \bar{u}(t) + g` even
   though `\bar{u}` solves `d\bar{u} + λ \bar{u} dt = dW(t)` without `-κ A \bar{u} + g`. For
   `κ = 1`, `lam = 1`, `f_i(s) = -s` (`IsDissipativeNonlinearity` with `L = 1, K = 2, p = 1`),
   `g = 10 • basisVec 0 ∈ L2Z`, and `ω = 0 ∈ subquadraticGrowthSet`, `\bar{u}(s, 0) = 0` for all
   `s`, so the paper's un-repaired absorbing radius `\varrho_{orig}(0) = 1 + ∫_{-∞}^0 e^s ‖f(0)‖ ds`
   equals `1`, whereas the true pullback trajectory `t ↦ φ(t, θ_{-t} 0, 0)` violates both the
   un-repaired Eqs. (21)–(23) bound at `t = 1` and pullback absorption into
   `closedBall 0 1` (`erratum3_omitted_forcing_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

variable {f : ℤ → ℝ → ℝ}

section ErrataCounterexamples

/-! ### Erratum 1: Non-compactness of the closed absorbing ball in `ℓ²(ℤ, ℝ)` -/

/-- **Erratum 1 counterexample**: for every parameter choice and every sample path
`ω : FbmPathSpace`, the closed absorbing ball
`closedBall (fracOU lam 0 ω) (absorbingRadiusRepaired κ f g lam ω)` in `L2Z` is not compact. -/
theorem erratum1_closedBall_absorbing_not_compact (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) :
    ¬ IsCompact (Metric.closedBall (fracOU lam 0 ω) (absorbingRadiusRepaired κ f g lam ω)) :=
  not_isCompact_closedBall_lp_two (fracOU lam 0 ω) (absorbingRadiusRepaired_pos κ f g lam ω)

/-! ### Erratum 2: Divergent noise-weight series and intermediate-bound omissions -/

private lemma harmonicZ_memℓp : Memℓp (fun i : ℤ ↦ 1 / ((|i| : ℝ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  have hp_nat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift_nat : Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp_nat
  have hnonneg : Summable (fun n : ℕ ↦ ‖1 / ((|(n : ℤ)| : ℝ) + 1)‖ ^ (2 : ℝ)) := by
    refine hshift_nat.congr fun n ↦ ?_
    have hn : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
    rw [hn, Real.rpow_two, Real.norm_of_nonneg (by positivity), one_div_pow]
  have hneg : Summable (fun n : ℕ ↦ ‖1 / ((|Int.negSucc n| : ℝ) + 1)‖ ^ (2 : ℝ)) := by
    have hsub : Summable (fun n : ℕ ↦ 1 / ((((n + 1 : ℕ) : ℝ) + 1) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hshift_nat
    refine hsub.congr fun n ↦ ?_
    have hn : (|(Int.negSucc n : ℤ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_pos (by positivity)]
    rw [hn, Real.rpow_two, Real.norm_of_nonneg (by positivity), one_div_pow]
  exact Summable.of_nat_of_neg_add_one hnonneg hneg

/-- **Erratum 2a counterexample**: there exists a noise-weight sequence `σ ∈ L2Z`
(`σ_i = 1 / (|i| + 1) > 0` for all `i ∈ ℤ`) such that `∑_{i ∈ ℤ} |σ_i|` diverges. -/
theorem erratum2_unweighted_noise_not_summable :
    ∃ σ : L2Z, (∀ i : ℤ, 0 < σ i) ∧ ¬ Summable (fun i : ℤ ↦ |σ i|) := by
  let σ : L2Z := ⟨fun i : ℤ ↦ 1 / ((|i| : ℝ) + 1), harmonicZ_memℓp⟩
  refine ⟨σ, fun i ↦ by change 0 < 1 / ((|i| : ℝ) + 1); positivity, ?_⟩
  intro hsum
  have hnat : Summable (fun n : ℕ ↦ |σ (n : ℤ)|) := hsum.comp_injective Int.ofNat_injective
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine hnat.congr fun n ↦ ?_
    change |1 / ((|(n : ℤ)| : ℝ) + 1)| = (1 : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hn : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
    rw [hn, abs_of_pos (by positivity), Nat.cast_add, Nat.cast_one]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm)

/-- Linear dissipative coordinate function `f_i(s) = -s`. -/
private def negIdNonlinearity : ℤ → ℝ → ℝ := fun _ s ↦ -s

private lemma nemytskii_negId (x : L2Z) : nemytskii negIdNonlinearity x = -x := by
  have hm : Memℓp (fun i : ℤ ↦ negIdNonlinearity i (x i)) 2 := (lp.memℓp x).neg
  ext i
  rw [nemytskii_apply hm]
  rfl

private lemma isDissipativeNonlinearity_negId :
    IsDissipativeNonlinearity negIdNonlinearity 1 2 1 where
  pos_L := zero_lt_one
  pos_K := by norm_num
  one_le_p := le_rfl
  contDiff_coord _ := contDiff_id.neg
  memℓp x := (lp.memℓp x).neg
  dissipative x y := by
    rw [nemytskii_negId, nemytskii_negId,
      show (-x - -y : L2Z) = -(x - y) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  differentiable := by
    have heq : nemytskii negIdNonlinearity = fun x : L2Z ↦ -x := funext nemytskii_negId
    rw [heq]
    exact differentiable_id.neg
  growth x := by
    have heq : nemytskii negIdNonlinearity = (-(ContinuousLinearMap.id ℝ L2Z) : L2Z →L[ℝ] L2Z) :=
      funext nemytskii_negId
    rw [heq, ContinuousLinearMap.fderiv]
    have hop : ‖(-(ContinuousLinearMap.id ℝ L2Z) : L2Z →L[ℝ] L2Z)‖ ≤ 1 := by
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le
    have hx : ‖(-(ContinuousLinearMap.id ℝ L2Z) : L2Z →L[ℝ] L2Z) x‖ = ‖x‖ := by simp
    rw [hx, Real.rpow_one]
    linarith [norm_nonneg x]

/-- Shifted dissipative coordinate function `f_i(s) = -s + (if i = 0 then 1 else 0)` with
`f_0(0) = 1 ≠ 0`. -/
private def shiftedNegIdNonlinearity : ℤ → ℝ → ℝ :=
  fun i s ↦ -s + if i = 0 then 1 else 0

private lemma indicator0_memℓp : Memℓp (fun i : ℤ ↦ if i = (0 : ℤ) then (1 : ℝ) else 0) 2 := by
  have heq : (fun i : ℤ ↦ if i = (0 : ℤ) then (1 : ℝ) else 0) = fun i ↦ (basisVec 0) i := by
    funext i; simp [basisVec_apply]
  rw [heq]
  exact lp.memℓp (basisVec 0)

private lemma nemytskii_shiftedNegId (x : L2Z) :
    nemytskii shiftedNegIdNonlinearity x = -x + basisVec 0 := by
  have hm : Memℓp (fun i : ℤ ↦ shiftedNegIdNonlinearity i (x i)) 2 :=
    (lp.memℓp x).neg.add indicator0_memℓp
  ext i
  rw [nemytskii_apply hm, lp.coeFn_add, lp.coeFn_neg, Pi.add_apply, Pi.neg_apply, basisVec_apply]
  rfl

private lemma isDissipativeNonlinearity_shiftedNegId :
    IsDissipativeNonlinearity shiftedNegIdNonlinearity 1 3 1 where
  pos_L := zero_lt_one
  pos_K := by norm_num
  one_le_p := le_rfl
  contDiff_coord i := contDiff_id.neg.add contDiff_const
  memℓp x := (lp.memℓp x).neg.add indicator0_memℓp
  dissipative x y := by
    rw [nemytskii_shiftedNegId, nemytskii_shiftedNegId,
      show (-x + basisVec 0) - (-y + basisVec 0) = -(x - y) by abel,
      inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  differentiable := by
    have heq : nemytskii shiftedNegIdNonlinearity = fun x : L2Z ↦ -x + basisVec 0 :=
      funext nemytskii_shiftedNegId
    rw [heq]
    exact differentiable_id.neg.add (differentiable_const _)
  growth x := by
    have hfd : HasFDerivAt (nemytskii shiftedNegIdNonlinearity)
        (-(ContinuousLinearMap.id ℝ L2Z)) x := by
      have heq : nemytskii shiftedNegIdNonlinearity = fun y : L2Z ↦ -y + basisVec 0 :=
        funext nemytskii_shiftedNegId
      rw [heq]
      have hid := (-(ContinuousLinearMap.id ℝ L2Z)).hasFDerivAt (x := x)
      simpa using hid.add_const (basisVec 0)
    rw [hfd.fderiv, nemytskii_shiftedNegId, Real.rpow_one]
    have htri : ‖-x + basisVec 0‖ ≤ ‖x‖ + 1 := by
      calc
        ‖-x + basisVec 0‖ ≤ ‖-x‖ + ‖basisVec 0‖ := norm_add_le _ _
        _ = ‖x‖ + 1 := by rw [norm_neg, norm_basisVec]
    have hop : ‖(-(ContinuousLinearMap.id ℝ L2Z) : L2Z →L[ℝ] L2Z)‖ ≤ 1 := by
      rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
    linarith [norm_nonneg x]

/-- **Erratum 2b counterexample**: `IsDissipativeNonlinearity` does not assume `f_i(0) = 0`, so
`2 ⟪v, f(v)⟫` need not be `≤ -2 L ‖v‖²`; consequently the intermediate differential inequality
`2 ⟪v, \tilde{G}(0, v)⟫ ≤ -2 (λ + L) ‖v‖²` at `g = 0`, `ω = 0` fails when `f_0(0) = 1`. -/
theorem erratum2_line453_counterexample :
    ∃ (f : ℤ → ℝ → ℝ), IsDissipativeNonlinearity f 1 3 1 ∧
      ∃ (κ lam : ℝ) (v : L2Z), 0 < κ ∧ 0 < lam ∧
        -2 * (lam + 1) * ‖v‖ ^ 2 < 2 * ⟪v, rodeDrift κ lam f 0 0 0 v⟫ := by
  refine ⟨shiftedNegIdNonlinearity, isDissipativeNonlinearity_shiftedNegId,
    1 / 16, 1 / 4, (1 / 2 : ℝ) • basisVec 0, by norm_num, by norm_num, ?_⟩
  let v : L2Z := (1 / 2 : ℝ) • basisVec 0
  have hv_norm : ‖v‖ = 1 / 2 := by
    dsimp [v]; rw [norm_smul, norm_basisVec]; norm_num
  have hA_le : ⟪v, opA v⟫ ≤ 4 * ‖v‖ ^ 2 := by
    calc
      ⟪v, opA v⟫ ≤ ‖v‖ * ‖opA v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (4 * ‖v‖) := mul_le_mul_of_nonneg_left (norm_opA_le v) (norm_nonneg v)
      _ = 4 * ‖v‖ ^ 2 := by ring
  have hvb : ⟪v, basisVec 0⟫ = 1 / 2 := by
    dsimp [v]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_basisVec]
    simp
  have hdrift : rodeDrift (1 / 16) (1 / 4) shiftedNegIdNonlinearity 0 0 0 v =
      -(1 / 16 : ℝ) • opA v - (5 / 4 : ℝ) • v + basisVec 0 := by
    rw [rodeDrift_def]
    have hw0 : ((0 : FbmPathSpace) (0 : ℝ)) = 0 := rfl
    rw [hw0, add_zero, map_zero, smul_zero, smul_zero, sub_zero, sub_zero, add_zero,
      nemytskii_shiftedNegId]
    ext i
    simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdrift, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right]
  change -2 * (1 / 4 + 1) * ‖v‖ ^ 2 < 2 * (-(1 / 16 : ℝ) * ⟪v, opA v⟫ - (5 / 4 : ℝ) * ⟪v, v⟫ +
    ⟪v, basisVec 0⟫)
  rw [real_inner_self_eq_norm_sq, hvb, hv_norm]
  rw [hv_norm] at hA_le
  linarith

/-- **Erratum 2c counterexample**: at `g = 0`, `ω = 0`, and `u₀ = basisVec 0`, the unique global
SLDS solution satisfies `‖u(0)‖ ^ 2 = 1`, refuting any bound omitting `‖u₀‖` and the `+ 1`
constant (which gives `0` when `g = 0` and `ω = 0`). -/
theorem erratum2_omitted_initial_data_counterexample :
    ∃ (f : ℤ → ℝ → ℝ), IsDissipativeNonlinearity f 1 2 1 ∧
      ∃ (u₀ : L2Z),
        ∃ u : ℝ → L2Z,
          IsSldsIntegralSolOn 1 1 f 0 0 u₀ 1 u ∧ ‖u 0‖ ^ 2 = 1 ∧ (0 : ℝ) < ‖u 0‖ ^ 2 := by
  let u := sldsSol (κ := 1) (lam := 1) zero_lt_one zero_lt_one
    isDissipativeNonlinearity_negId 0 (basisVec 0) 0
  refine ⟨negIdNonlinearity, isDissipativeNonlinearity_negId, basisVec 0, u, ?_⟩
  have hex := proposition_existence_repaired (κ := 1) (lam := 1) zero_lt_one zero_lt_one
    isDissipativeNonlinearity_negId 0 (basisVec 0) 0 zero_lt_one
  have hu0 : u 0 = basisVec 0 := by
    have h := ldsPhi_zero zero_lt_one zero_lt_one isDissipativeNonlinearity_negId 0 0 (basisVec 0)
    simpa [ldsPhi_def, u] using h
  refine ⟨hex.1, ?_, ?_⟩
  · rw [hu0, norm_basisVec]; norm_num
  · rw [hu0, norm_basisVec]; norm_num

/-! ### Note 3: Omitted `-κ A \bar{u} + g` terms in Eqs. (21)–(24) -/

/-- **Erratum 3 counterexample**:
Take `κ = 1`, `lam = 1`, `f = negIdNonlinearity` (`IsDissipativeNonlinearity f 1 2 1`), forcing
`g = (10 : ℝ) • basisVec 0 ∈ L2Z`, and the zero sample path `ω = 0 ∈ subquadraticGrowthSet`.
Then `\bar{u}(s, 0) = 0` and `f(\bar{u}(s, 0)) = 0` for all `s ∈ ℝ`, so:
1. The un-repaired radius `1 + ∫_{-∞}^0 e^s ‖f(\bar{u}(s, 0))‖ ds` equals `1`, and the
   un-repaired absorbing ball around `0` is `closedBall 0 1`.
2. Yet the pullback trajectory `t ↦ φ(t, θ_{-t} 0, 0)` starting at `0 ∈ {0}` is **not** absorbed by
   `closedBall 0 1` at any large time `T ≥ 0` (and violates `‖φ(1, θ_{-1} 0, 0) - 0‖ ≤ 0` already
   at `t = 1`). -/
theorem erratum3_omitted_forcing_counterexample :
    ∃ (f : ℤ → ℝ → ℝ) (hf : IsDissipativeNonlinearity f 1 2 1) (g : L2Z) (ω : FbmPathSpace),
      ω ∈ subquadraticGrowthSet ∧
      (∀ s : ℝ, fracOU 1 s ω = 0) ∧
      (1 + ∫ s in Iic (0 : ℝ), Real.exp (1 * s) * ‖nemytskii f (fracOU 1 s ω)‖) = 1 ∧
      0 < ‖ldsPhi zero_lt_one zero_lt_one hf g 1 (wienerShift (-1) ω) 0 - fracOU 1 0 ω‖ ∧
      ¬ (∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t →
          ldsPhi zero_lt_one zero_lt_one hf g t (wienerShift (-(t : ℝ)) ω) 0 ∈
            Metric.closedBall (0 : L2Z) 1) := by
  let g : L2Z := (10 : ℝ) • basisVec 0
  refine ⟨negIdNonlinearity, isDissipativeNonlinearity_negId, g, 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    change ‖(0 : L2Z)‖ ≤ 1 * (1 + t ^ 2)
    rw [norm_zero]; positivity
  · intro s
    simp [fracOU_def]
  · have h0 : ∀ s : ℝ, ‖nemytskii negIdNonlinearity (fracOU 1 s 0)‖ = 0 := fun s ↦ by
      have hou : fracOU 1 s 0 = 0 := by simp [fracOU_def]
      rw [hou, nemytskii_negId, neg_zero, norm_zero]
    simp [h0]
  · have hshift0 : wienerShift (-1 : ℝ) (0 : FbmPathSpace) = 0 := by
      ext s i; simp [wienerShift_apply]
    have hou0 : fracOU 1 0 (0 : FbmPathSpace) = 0 := by simp [fracOU_def]
    rw [hshift0, hou0, sub_zero]
    by_contra! hle0
    have heq0 : ldsPhi zero_lt_one zero_lt_one isDissipativeNonlinearity_negId g 1 0 0 = 0 :=
      norm_le_zero_iff.mp hle0
    let u := sldsSol zero_lt_one zero_lt_one isDissipativeNonlinearity_negId g 0 0
    have hex := (proposition_existence_repaired zero_lt_one zero_lt_one
      isDissipativeNonlinearity_negId g 0 0 zero_lt_one).1
    have hv_diff := (isRodeIntegralSolOn_iff_isRodeDiffSolOn isDissipativeNonlinearity_negId g 0 0
      zero_le_one _).mp ((isSldsIntegralSolOn_iff_isRodeIntegralSolOn 1 1 negIdNonlinearity g 0 0
        1 u).mp hex)
    have hvu : (fun t ↦ u t - (0 : FbmPathSpace) t) = u := funext fun _ ↦ sub_zero _
    rw [hvu] at hv_diff
    -- Along `u'(t) = g - (A + 2I) u(t)`, the functional `Φ(t) = ⟪g, u t⟫ - 1/2 ⟪u t, (A + 2I) u t⟫`
    -- has derivative `‖g - (A + 2I) u(t)‖² ≥ 0`, with `Φ(0) = 0` and `Φ'(0) = ‖g‖² = 100 > 0`.
    let B : L2Z →L[ℝ] L2Z := opA + (2 : ℝ) • ContinuousLinearMap.id ℝ L2Z
    have hB_apply : ∀ x : L2Z, B x = opA x + (2 : ℝ) • x := fun x ↦ by
      dsimp [B]
      rfl
    have hB_symm : ∀ x y : L2Z, ⟪B x, y⟫ = ⟪x, B y⟫ := fun x y ↦ by
      rw [hB_apply x, hB_apply y, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, inner_opA_symm]
      simp
    have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (g - B (u t)) (Icc 0 1) t := by
      intro t ht
      have hd := hv_diff.2.2 t ht
      have hdr : rodeDrift 1 1 negIdNonlinearity g 0 t (u t) = g - B (u t) := by
        rw [rodeDrift_def]
        have hw0 : ((0 : FbmPathSpace) t) = 0 := rfl
        rw [hw0, add_zero, map_zero, smul_zero, sub_zero, sub_zero, nemytskii_negId, hB_apply]
        ext i
        simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply,
          Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rwa [hdr] at hd
    let Φ : ℝ → ℝ := fun t ↦ ⟪g, u t⟫ - (1 / 2 : ℝ) * ⟪u t, B (u t)⟫
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
      refine (continuousOn_const.inner hv_diff.2.1).sub ?_
      exact continuousOn_const.mul (hv_diff.2.1.inner (B.continuous.comp_continuousOn hv_diff.2.1))
    have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt Φ (‖g - B (u t)‖ ^ 2) (Icc 0 1) t := by
      intro t ht
      have hu_t := hu_deriv t ht
      have hBu_t : HasDerivWithinAt (fun s ↦ B (u s)) (B (g - B (u t))) (Icc 0 1) t :=
        (B.hasFDerivAt.comp_hasDerivWithinAt t hu_t)
      have h1 : HasDerivWithinAt (fun s ↦ ⟪g, u s⟫) ⟪g, g - B (u t)⟫ (Icc 0 1) t := by
        simpa using (hasDerivWithinAt_const t (Icc 0 1) g).inner ℝ hu_t
      have h2 : HasDerivWithinAt (fun s ↦ ⟪u s, B (u s)⟫)
          (⟪u t, B (g - B (u t))⟫ + ⟪g - B (u t), B (u t)⟫) (Icc 0 1) t :=
        hu_t.inner ℝ hBu_t
      have hval : ⟪g, g - B (u t)⟫ -
          (1 / 2 : ℝ) * (⟪u t, B (g - B (u t))⟫ + ⟪g - B (u t), B (u t)⟫) =
          ‖g - B (u t)‖ ^ 2 := by
        have hs1 : ⟪u t, B (g - B (u t))⟫ = ⟪B (u t), g - B (u t)⟫ := (hB_symm (u t) _).symm
        have hs2 : ⟪g - B (u t), B (u t)⟫ = ⟪B (u t), g - B (u t)⟫ := real_inner_comm _ _
        rw [hs1, hs2, ← real_inner_self_eq_norm_sq, inner_sub_left]
        ring
      have hdiff : HasDerivWithinAt (fun s ↦ ⟪g, u s⟫ - (1 / 2 : ℝ) * ⟪u s, B (u s)⟫)
          (⟪g, g - B (u t)⟫ - (1 / 2 : ℝ) * (⟪u t, B (g - B (u t))⟫ + ⟪g - B (u t), B (u t)⟫))
          (Icc 0 1) t :=
        HasDerivWithinAt.sub h1 (h2.const_mul (1 / 2 : ℝ))
      rwa [hval] at hdiff
    have hΦ0 : Φ 0 = 0 := by
      dsimp [Φ]; rw [hv_diff.1, inner_zero_right, map_zero, inner_zero_right]; ring
    have hu1 : u 1 = 0 := by simpa [ldsPhi_def, u] using heq0
    have hΦ1 : Φ 1 = 0 := by
      dsimp [Φ]; rw [hu1, inner_zero_right, map_zero, inner_zero_right]; ring
    have hg_norm : ‖g‖ = 10 := by
      dsimp [g]; rw [norm_smul, norm_basisVec]; norm_num
    have hcont_d : ContinuousOn (fun t ↦ ‖g - B (u t)‖) (Icc 0 1) :=
      continuous_norm.comp_continuousOn
        (continuousOn_const.sub (B.continuous.comp_continuousOn hv_diff.2.1))
    have h0_val : ‖g - B (u 0)‖ = 10 := by rw [hv_diff.1, map_zero, sub_zero, hg_norm]
    have hpos_nhds : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), 5 < ‖g - B (u t)‖ := by
      have hc := hcont_d.continuousWithinAt ⟨le_rfl, zero_le_one⟩
      have hc' : Tendsto (fun t ↦ ‖g - B (u t)‖) (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 10) := by
        simpa [h0_val] using hc.tendsto
      exact hc'.eventually (lt_mem_nhds (by norm_num : (5 : ℝ) < 10))
    rw [eventually_nhdsWithin_iff] at hpos_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hpos_nhds
    have hδ : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Metric.ball (0 : ℝ) δ → 5 < ‖g - B (u t)‖ :=
      fun t ht htb ↦ hδ_ball htb ht
    let τ : ℝ := min (1 / 2) (δ / 2)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (half_pos hδ_pos)
    have hτ_le1 : τ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hmono : MonotoneOn Φ (Icc 0 1) := by
      have hanti : AntitoneOn (-Φ) (Icc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hΦ_cont.neg
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
          exact ((hΦ_deriv t (interior_subset ht)).neg.hasDerivAt
            (Icc_mem_nhds ht'.1 ht'.2)).differentiableAt.differentiableWithinAt
        · have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using ht
          have hd := (hΦ_deriv t (interior_subset ht)).neg.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
          rw [hd.deriv]
          nlinarith [sq_nonneg ‖g - B (u t)‖]
      intro a ha b hb hab
      have hle : (-Φ) b ≤ (-Φ) a := hanti ha hb hab
      change -Φ b ≤ -Φ a at hle
      linarith
    have hmvt : ∃ c ∈ Ioo 0 τ, deriv Φ c = (Φ τ - Φ 0) / (τ - 0) :=
      exists_deriv_eq_slope Φ hτ_pos (hΦ_cont.mono (Icc_subset_Icc le_rfl hτ_le1))
        (fun t ht ↦ ((hΦ_deriv t ⟨ht.1.le, ht.2.le.trans hτ_le1⟩).hasDerivAt
          (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hτ_le1))).differentiableAt.differentiableWithinAt)
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_deriv : deriv Φ c = ‖g - B (u c)‖ ^ 2 :=
      ((hΦ_deriv c ⟨hc_mem.1.le, hc_mem.2.le.trans hτ_le1⟩).hasDerivAt
        (Icc_mem_nhds hc_mem.1 (lt_of_lt_of_le hc_mem.2 hτ_le1))).deriv
    have hc_gt5 : 5 < ‖g - B (u c)‖ := by
      refine hδ c ⟨hc_mem.1.le, hc_mem.2.le.trans hτ_le1⟩ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact lt_of_lt_of_le hc_mem.2 (le_trans (min_le_right _ _) (by linarith))
    have hΦτ_pos : 0 < Φ τ := by
      have hslope_pos : 0 < (Φ τ - Φ 0) / (τ - 0) := by
        rw [← hc_eq, hc_deriv]
        nlinarith
      have := (div_pos_iff_of_pos_right (by linarith : 0 < τ - 0)).mp hslope_pos
      linarith [hΦ0]
    have hΦτ_le : Φ τ ≤ Φ 1 := hmono ⟨hτ_pos.le, hτ_le1⟩ ⟨zero_le_one, le_rfl⟩ hτ_le1
    linarith [hΦ1]
  · rintro ⟨T, hT⟩
    let t0 : ℝ≥0 := max T 1
    have ht0_ge_T : T ≤ t0 := le_max_left _ _
    have ht0_pos : (0 : ℝ) < ((t0 + 1 : ℝ≥0) : ℝ) := by positivity
    let u := sldsSol zero_lt_one zero_lt_one isDissipativeNonlinearity_negId g 0 0
    have hex := (proposition_existence_repaired zero_lt_one zero_lt_one
      isDissipativeNonlinearity_negId g 0 0 ht0_pos).1
    have hv_diff := (isRodeIntegralSolOn_iff_isRodeDiffSolOn isDissipativeNonlinearity_negId g 0 0
      ht0_pos.le _).mp ((isSldsIntegralSolOn_iff_isRodeIntegralSolOn 1 1 negIdNonlinearity g 0 0
        ((t0 + 1 : ℝ≥0) : ℝ) u).mp hex)
    have hvu : (fun t ↦ u t - (0 : FbmPathSpace) t) = u := funext fun _ ↦ sub_zero _
    rw [hvu] at hv_diff
    have hu_le1 : ∀ s ∈ Icc (t0 : ℝ) ((t0 : ℝ) + 1), ‖u s‖ ≤ 1 := by
      intro s hs
      let s_nn : ℝ≥0 := ⟨s, le_trans t0.coe_nonneg hs.1⟩
      have hs_ge : T ≤ s_nn := le_trans ht0_ge_T hs.1
      have hmem := hT s_nn hs_ge
      have hsh0 : wienerShift (-(s_nn : ℝ)) (0 : FbmPathSpace) = 0 := by
        ext r i; simp [wienerShift_apply]
      rw [hsh0, mem_closedBall, dist_zero_right] at hmem
      exact hmem
    let y : ℝ → ℝ := fun s ↦ ⟪basisVec 0, u s⟫
    have hy_cont : ContinuousOn y (Icc (t0 : ℝ) ((t0 : ℝ) + 1)) :=
      (continuousOn_const.inner hv_diff.2.1).mono
        (Icc_subset_Icc t0.coe_nonneg (by push_cast; linarith))
    have hy_deriv : ∀ s ∈ Ioo (t0 : ℝ) ((t0 : ℝ) + 1),
        HasDerivAt y ⟪basisVec 0, rodeDrift 1 1 negIdNonlinearity g 0 s (u s)⟫ s := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 ((t0 + 1 : ℝ≥0) : ℝ) :=
        ⟨le_trans t0.coe_nonneg hs.1.le, by push_cast; exact hs.2.le⟩
      have hs_Ioo : s ∈ Ioo 0 ((t0 + 1 : ℝ≥0) : ℝ) :=
        ⟨lt_of_le_of_lt t0.coe_nonneg hs.1, by push_cast; exact hs.2⟩
      have hu_at := (hv_diff.2.2 s hs_Icc).hasDerivAt (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
      simpa [y] using (hasDerivAt_const s (basisVec 0)).inner ℝ hu_at
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope y (by linarith : (t0 : ℝ) < (t0 : ℝ) + 1)
      hy_cont (fun s hs ↦ (hy_deriv s hs).differentiableAt.differentiableWithinAt)
    have hc_val : deriv y c = ⟪basisVec 0, rodeDrift 1 1 negIdNonlinearity g 0 c (u c)⟫ :=
      (hy_deriv c hc_mem).deriv
    have huc_le1 : ‖u c‖ ≤ 1 := hu_le1 c (Ioo_subset_Icc_self hc_mem)
    have hdr_ge4 : 4 ≤ ⟪basisVec 0, rodeDrift 1 1 negIdNonlinearity g 0 c (u c)⟫ := by
      rw [rodeDrift_def]
      have hw0 : ((0 : FbmPathSpace) c) = 0 := rfl
      rw [hw0, add_zero, map_zero, smul_zero, sub_zero, sub_zero, nemytskii_negId]
      have hbg : ⟪basisVec 0, g⟫ = 10 := by
        dsimp [g]; rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_basisVec]; norm_num
      have hbA : |⟪basisVec 0, opA (u c)⟫| ≤ 4 := by
        calc
          |⟪basisVec 0, opA (u c)⟫| ≤ ‖basisVec 0‖ * ‖opA (u c)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (4 * ‖u c‖) := by
                rw [norm_basisVec]
                exact mul_le_mul_of_nonneg_left (norm_opA_le (u c)) zero_le_one
          _ ≤ 4 := by linarith
      have hbu : |⟪basisVec 0, u c⟫| ≤ 1 := by
        calc
          |⟪basisVec 0, u c⟫| ≤ ‖basisVec 0‖ * ‖u c‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 := by rw [norm_basisVec]; linarith
      rw [inner_add_right, inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right,
        inner_smul_right, hbg]
      linarith [abs_le.mp hbA, abs_le.mp hbu]
    have hy_end1 : |y ((t0 : ℝ) + 1)| ≤ 1 := by
      calc
        |y ((t0 : ℝ) + 1)| ≤ ‖basisVec 0‖ * ‖u ((t0 : ℝ) + 1)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 := by
              rw [norm_basisVec, one_mul]
              exact hu_le1 ((t0 : ℝ) + 1) ⟨by linarith, le_rfl⟩
    have hy_end0 : |y (t0 : ℝ)| ≤ 1 := by
      calc
        |y (t0 : ℝ)| ≤ ‖basisVec 0‖ * ‖u (t0 : ℝ)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 := by
              rw [norm_basisVec, one_mul]
              exact hu_le1 (t0 : ℝ) ⟨le_rfl, by linarith⟩
    have hslope : (y ((t0 : ℝ) + 1) - y (t0 : ℝ)) / (((t0 : ℝ) + 1) - (t0 : ℝ)) =
        y ((t0 : ℝ) + 1) - y (t0 : ℝ) := by ring
    rw [hslope, hc_val] at hc_eq
    linarith [abs_le.mp hy_end1, abs_le.mp hy_end0]

end ErrataCounterexamples

end Papers.arxiv_1408_6128
