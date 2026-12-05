module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the Rescaling Method (`arXiv:1403.7547`, Section 4, Theorem 1)

This module formalizes Theorem 1 (`\label{theo:conver}`, lines 423–433) and Remark 6
(`\label{rem:thpr}`, line 435) of Van Tien Nguyen, *"Numerical analysis of the rescaling method
for parabolic problems with blow-up in finite time"* (`arXiv:1403.7547`,
`Num14.tex`), proving second-order $O(h^2)$ convergence of the
composite rescaled numerical solution $\mathbf{U}_{h, \tau}$ (`compositeNumericalSol` and
`compositeNumericalSolAtTime`) on $[-1, 1] \times [0, T_0]$ ($T_0 = T - \sigma > 0$). For
multi-level rescaling ($K \ge 1$), convergence holds for $q \in [1, 2)$ when $\beta = 0$ or
$q = \frac{2p}{p + 1}$, without spatial symmetry assumptions, via uniform Proposition 2
(`proposition_2_discrete_convergence_uniform`); at the base level $K = 0$, convergence holds
unconditionally for all $q \in [1, 2)$ and all $\beta \in \mathbb{R}$. We also formalize the
counterexamples showing why multi-level rescaling fails when $\beta \ne 0$ and
$q \ne \frac{2p}{p + 1}$.

## Main declarations

* `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence`: Theorem 1 (`\label{theo:conver}`) on
  the rescaling time slice $[\mu_{K-1}, \mu_K] \subseteq [0, T_0]$ from `\eqref{equ:defU}`
  ($\beta = 0$ or $q = \frac{2p}{p + 1}$).
* `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence_on_active_window`: active-level
  convergence across any $(x, t)$ whose active level time argument lies in `[0, N_j τ]`.
* `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence_full`: full-interval convergence for
  `compositeNumericalSolAtTime` on `[-1, 1] × [0, min T₀ (levelCoverageTime K_stop lam levels)]`.
* `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence_full_of_covered`: full-interval
  convergence on `[-1, 1] × [0, T₀]` when `T₀ ≤ levelCoverageTime K_stop lam levels`.
* `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence_level0`,
  `Papers.«arxiv-1403.7547».theorem_1_rescaling_convergence_full_level0`: unconditional base-level
  ($K = 0$) $O(h^2)$ convergence for all $q \in [1, 2)$ and $\beta \in \mathbb{R}$.
* `Papers.«arxiv-1403.7547».rescaledContinuousIter_pde_mismatch`,
  `Papers.«arxiv-1403.7547».counterexample_rescaled_pde_noncritical`,
  `Papers.«arxiv-1403.7547».counterexample_rescaling_truncation_noncritical`: Formalization Note #9
  counterexamples for $\beta \ne 0$ and $q \ne \frac{2p}{p + 1}$.

## Source correspondence

* `Num14.tex`:
  * Section 3.2, `\eqref{equ:u_kp1}`, `\eqref{equ:sysk}`, `\eqref{equ:defU}` (lines 255–282,
    328–347, 391–410).
  * Section 4, Theorem 1 `\label{theo:conver}`, Remarks 6 & 8 (lines 422–439).

## Formalization notes

* `Num14.tex` lines 257–258, 330–338, and 422–439: Section 4 claims Theorem 1 for general
  $q \in [1, 2)$ and $\beta \in \mathbb{R}$ ("not necessarily $q = \frac{2p}{p+1}$") by recursive
  application of Proposition 2 (`Remark 6`, line 435), relying on lines 257–258 and
  `\eqref{equ:u_kp1}` (line 330) claiming that $u^{(1)}$ solves `\eqref{equ:semiHeatEqu}`, and on
  `\eqref{equ:sysk}` (line 337). As proved in `rescaledContinuousIter_pde_mismatch` and
  `counterexample_rescaled_pde_noncritical`, when $\beta \ne 0$ and $q \ne \frac{2p}{p + 1}$,
  $u^{(1)}$ strictly fails `\eqref{equ:semiHeatEqu}` whenever $\partial_x u \ne 0$, producing an
  $\Omega(1)$ non-vanishing local truncation residual in the level-1 Euler scheme
  (`counterexample_rescaling_truncation_noncritical`). Multi-level convergence ($K \ge 1$) therefore
  requires $\beta = 0$ or $q = \frac{2p}{p + 1}$, while base-level convergence ($K = 0$) holds for
  all $q \in [1, 2)$ and $\beta \in \mathbb{R}$. Note also Remark 8 (line 439), observing that
  existence of $C^{4, 2}$ solutions of `\eqref{equ:semiHeatEqu}` when $\beta \ne 0$ and $q < 2$
  (in particular at $q = \frac{2p}{p + 1}$) remains open, whereas such solutions exist for
  $\beta = 0$ or $q \ge 2$. Uses Proposition 2's corrected smallness condition
  $\epsilon_1, \epsilon_2 \le c_0$ in place of the $o(h)$ boundary assumption.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter Finset Real Set Topology

section Theorem1

/-- Unfolding helper for `levelCoverageTime` matching its definition in `RescalingScheme`. -/
private lemma levelCoverageTime_eq (K_stop : ℕ) (lam : ℝ) {p q β h τ : ℝ}
    (levels : ℕ → RescalingLevel p q β lam h τ) :
    levelCoverageTime K_stop lam levels =
      (∑ i ∈ Finset.range K_stop, lam ^ (2 * i) * (levels i).tauStar) +
        lam ^ (2 * K_stop) * (((levels K_stop).horizonStep : ℝ) * τ) := rfl

/-- Temporal interpolation of the identically zero boundary trace vanishes identically. -/
private lemma temporalInterp_eq_zero_of_zero {N : ℕ} {τ : ℝ} {ψ : ℕ → ℝ}
    (hψ : ∀ n ≤ N, ψ n = 0) (t : ℝ) :
    temporalInterp N τ ψ t = 0 := by
  rw [temporalInterp_def]
  split_ifs with hN
  · dsimp only
    have hle : cellIndexT N τ t ≤ N - 1 := Nat.min_le_left _ _
    have h1 : ψ (cellIndexT N τ t) = 0 := hψ _ (by omega)
    have h2 : ψ (cellIndexT N τ t + 1) = 0 := hψ _ (by omega)
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · exact hψ 0 (Nat.zero_le N)

/-- Exact chain rule for `iteratedDeriv n` under scalar output multiplication and affine input
scaling `y ↦ a * g (b + c * y)`. -/
private lemma iteratedDeriv_const_mul_comp_affine (n : ℕ) (a b c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ a * g (b + c * y)) x =
      a * c ^ n * iteratedDeriv n g (b + c * x) := by
  have h0 : iteratedDeriv n (fun y ↦ a * g (b + c * y)) x =
      a * iteratedDeriv n (fun y ↦ g (b + c * y)) x :=
    iteratedDeriv_const_mul_field a (fun y ↦ g (b + c * y))
  rw [h0, mul_assoc]
  congr 1
  have hcomp : ∀ m : ℕ, ∀ y : ℝ,
      iteratedDeriv m (fun z ↦ g (b + c * z)) y =
        c ^ m * iteratedDeriv m (fun w ↦ g (b + w)) (c * y) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field]
      have hderiv := deriv_comp_mul_left (x := y) (c := c)
        (f := fun t ↦ iteratedDeriv m (fun w ↦ g (b + w)) t)
      rw [smul_eq_mul] at hderiv
      rw [hderiv, iteratedDeriv_succ, pow_succ]
      ring
  rw [hcomp n x, iteratedDeriv_comp_const_add]

/-- Every `RescalingLevel` has non-negative `tauStar`. -/
private lemma rescalingLevel_tauStar_nonneg {p q β lam h τ : ℝ} (hτ : 0 < τ)
    (L : RescalingLevel p q β lam h τ) : 0 ≤ L.tauStar :=
  le_trans (mul_nonneg (Nat.cast_nonneg _) hτ.le) L.tauStar_lower

/-- Nested domain and horizon-time-window inclusions across levels `0 ≤ k ≤ K_stop`:
`lam ^ k * L_k ≤ 1`, `0 ≤ μPrev k`, `μPrev k + lam ^ (2 * k) * (N_k τ) ≤ T₀`,
`L_k ≤ lam ^ (-(K_stop : ℤ))`, and nesting
`μPrev k + lam ^ (2 * k) * (N_k τ) ≤ μPrev j + lam ^ (2 * j) * (N_j τ)` for `j ≤ k ≤ K_stop`. -/
private lemma rescaling_domain_bounds {p q β lam h τ T₀ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hh : 0 < h) (hτ : 0 < τ)
    {K_stop : ℕ} {levels : ℕ → RescalingLevel p q β lam h τ}
    (hL0 : ((levels 0).gridHalf : ℝ) * h = 1)
    (hT0_le : ((levels 0).horizonStep : ℝ) * τ ≤ T₀)
    (hcoupled : ∀ k < K_stop, (levels k).CoupledWith (levels (k + 1)))
    (htau_cover : ∀ k < K_stop,
      (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
        ((levels k).horizonStep : ℝ) * τ) :
    (∀ k ≤ K_stop,
      lam ^ k * (((levels k).gridHalf : ℝ) * h) ≤ 1 ∧
      ((levels k).gridHalf : ℝ) * h ≤ lam ^ (-(K_stop : ℤ)) ∧
      0 ≤ (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) ∧
      (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) +
        lam ^ (2 * k) * (((levels k).horizonStep : ℝ) * τ) ≤ T₀) ∧
    (∀ j k : ℕ, j ≤ k → k ≤ K_stop →
      (∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar) ≤
        (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) ∧
      (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) +
        lam ^ (2 * k) * (((levels k).horizonStep : ℝ) * τ) ≤
        (∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar) +
          lam ^ (2 * j) * (((levels j).horizonStep : ℝ) * τ)) := by
  have hspatial_time : ∀ k ≤ K_stop,
      lam ^ k * (((levels k).gridHalf : ℝ) * h) ≤ 1 ∧
      0 ≤ (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) ∧
      (∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar) +
        lam ^ (2 * k) * (((levels k).horizonStep : ℝ) * τ) ≤ T₀ := by
    intro k hk
    induction k with
    | zero => exact ⟨by simpa using hL0.le, le_rfl, by simpa using hT0_le⟩
    | succ k ih =>
      have hk_lt : k < K_stop := Nat.lt_of_succ_le hk
      obtain ⟨ihL, ihμ0, ihμT⟩ := ih hk_lt.le
      obtain ⟨hgrid_eq, _, _, _⟩ := hcoupled k hk_lt
      have htau_nn : 0 ≤ (levels k).tauStar := rescalingLevel_tauStar_nonneg hτ (levels k)
      have hL_succ : lam ^ (k + 1) * (((levels (k + 1)).gridHalf : ℝ) * h) ≤ 1 := by
        have hcut : ((levels k).cutIndex : ℝ) ≤ ((levels k).gridHalf : ℝ) :=
          Nat.cast_le.mpr (levels k).cutIndex_le
        have heq : lam ^ (k + 1) * (((levels (k + 1)).gridHalf : ℝ) * h) =
            lam ^ k * (((levels k).cutIndex : ℝ) * h) := by
          rw [hgrid_eq, pow_succ]; field_simp [hlam0.ne']
        have hle : lam ^ k * (((levels k).cutIndex : ℝ) * h) ≤
            lam ^ k * (((levels k).gridHalf : ℝ) * h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut hh.le) (pow_nonneg hlam0.le k)
        exact heq.symm ▸ hle.trans ihL
      have hμ_succ_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar := by
        rw [Finset.sum_range_succ]
        exact add_nonneg ihμ0 (mul_nonneg (pow_nonneg hlam0.le _) htau_nn)
      have hpow : lam ^ (2 * (k + 1)) = lam ^ (2 * k) * lam ^ 2 := by rw [mul_add, mul_one, pow_add]
      have hmul : lam ^ (2 * k) *
          ((levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ)) ≤
          lam ^ (2 * k) * (((levels k).horizonStep : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (htau_cover k hk_lt) (pow_nonneg hlam0.le _)
      refine ⟨hL_succ, hμ_succ_nn, ?_⟩
      rw [Finset.sum_range_succ, hpow]
      linarith only [hmul, ihμT]
  refine ⟨fun k hk ↦ ?_, fun j k hjk hkK ↦ ?_⟩
  · obtain ⟨hLk, hμ0, hμT⟩ := hspatial_time k hk
    have hpow_le : lam ^ K_stop ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1.le hk
    have h1 : ((levels k).gridHalf : ℝ) * h ≤ (lam ^ k)⁻¹ := by
      rw [← one_div, le_div_iff₀ (pow_pos hlam0 k)]; simpa [mul_comm] using hLk
    have h2 : (lam ^ k)⁻¹ ≤ lam ^ (-(K_stop : ℤ)) := by
      rw [zpow_neg, zpow_natCast]; exact inv_anti₀ (pow_pos hlam0 K_stop) hpow_le
    exact ⟨hLk, h1.trans h2, hμ0, hμT⟩
  · induction k, hjk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ m hjm ih =>
      have hm_lt : m < K_stop := Nat.lt_of_succ_le hkK
      obtain ⟨ih_lo, ih_hi⟩ := ih hm_lt.le
      have htau_nn : 0 ≤ (levels m).tauStar := rescalingLevel_tauStar_nonneg hτ (levels m)
      have hterm : 0 ≤ lam ^ (2 * m) * (levels m).tauStar :=
        mul_nonneg (pow_nonneg hlam0.le _) htau_nn
      have hpow : lam ^ (2 * (m + 1)) = lam ^ (2 * m) * lam ^ 2 := by rw [mul_add, mul_one, pow_add]
      have hmul : lam ^ (2 * m) *
          ((levels m).tauStar + lam ^ 2 * (((levels (m + 1)).horizonStep : ℝ) * τ)) ≤
          lam ^ (2 * m) * (((levels m).horizonStep : ℝ) * τ) :=
        mul_le_mul_of_nonneg_left (htau_cover m hm_lt) (pow_nonneg hlam0.le _)
      refine ⟨by rw [Finset.sum_range_succ]; linarith only [ih_lo, hterm], ?_⟩
      rw [Finset.sum_range_succ, hpow]
      linarith only [hmul, ih_hi]

/-- Each rescaled continuous iterate `u^{(k)}` inherits the classical Dirichlet heat solution
properties (for `k = 0`, or for `β = 0`, or for `q = 2p / (p + 1)`, without evenness) and the
same uniform spatial/temporal derivative bounds `C₁, C₂` from `u` because `0 < λ < 1` contracts all
scaling factors `λ^{2k/(p-1) + mk} ≤ 1`. -/
private lemma rescaledContinuousIter_isClassical_and_bounds {p q β lam T₀ C₁ C₂ : ℝ}
    (hp : 1 < p) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧
      |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (tauStar : ℕ → ℝ) (k : ℕ)
    (hscale : k = 0 ∨ β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p)
    {Lk Tk : ℝ}
    (hLk_le : lam ^ k * Lk ≤ 1)
    (hμ0 : 0 ≤ ∑ i ∈ Finset.range k, lam ^ (2 * i) * tauStar i)
    (hμT : (∑ i ∈ Finset.range k, lam ^ (2 * i) * tauStar i) + lam ^ (2 * k) * Tk ≤ T₀) :
    let uk := rescaledContinuousIter p lam tauStar u k
    IsClassicalDirichletHeatSolution p q β Lk Tk uk ∧
      (∀ t ∈ Set.Icc 0 Tk,
        (∀ x ∈ Set.Icc (-Lk) Lk, |uk x t| ≤ C₁) ∧
        (∀ x ∈ Set.Ioo (-Lk) Lk,
          |deriv (fun y ↦ uk y t) x| ≤ C₁ ∧
          |iteratedDeriv 2 (fun y ↦ uk y t) x| ≤ C₁ ∧
          |iteratedDeriv 3 (fun y ↦ uk y t) x| ≤ C₁ ∧
          |iteratedDeriv 4 (fun y ↦ uk y t) x| ≤ C₁)) ∧
      (∀ x ∈ Set.Icc (-Lk) Lk, ∀ t ∈ Set.Ioo 0 Tk,
        |deriv (fun s ↦ uk x s) t| ≤ C₂ ∧
        |iteratedDeriv 2 (fun s ↦ uk x s) t| ≤ C₂) := by
  intro uk
  set μ : ℝ := ∑ i ∈ Finset.range k, lam ^ (2 * i) * tauStar i
  set α : ℝ := lam ^ (2 * (k : ℝ) / (p - 1))
  set rx : ℝ := lam ^ k
  set rt : ℝ := lam ^ (2 * k)
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_add_pos : 0 < p + 1 := by linarith only [hp]
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hlam0 _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one hlam0.le hlam1.le (by positivity)
  have hrx_pos : 0 < rx := pow_pos hlam0 k
  have hrx_le1 : rx ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
  have hrt_pos : 0 < rt := pow_pos hlam0 (2 * k)
  have hrt_le1 : rt ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
  have huk_eq : ∀ ξ η, uk ξ η = α * u (rx * ξ) (μ + rt * η) := fun ξ η ↦
    rescaledContinuousIter_eq hlam0 tauStar u k ξ η
  have hx_map_Icc : ∀ {ξ : ℝ}, ξ ∈ Set.Icc (-Lk) Lk → rx * ξ ∈ Set.Icc (-1 : ℝ) 1 := fun hξ ↦
    ⟨by nlinarith only [hξ.1, hrx_pos, hLk_le], by nlinarith only [hξ.2, hrx_pos, hLk_le]⟩
  have hx_map_Ioo : ∀ {ξ : ℝ}, ξ ∈ Set.Ioo (-Lk) Lk → rx * ξ ∈ Set.Ioo (-1 : ℝ) 1 := fun hξ ↦
    ⟨by nlinarith only [hξ.1, hrx_pos, hLk_le], by nlinarith only [hξ.2, hrx_pos, hLk_le]⟩
  have ht_map_Icc : ∀ {η : ℝ}, η ∈ Set.Icc 0 Tk → μ + rt * η ∈ Set.Icc 0 T₀ := fun hη ↦
    ⟨by nlinarith only [hμ0, hrt_pos, hη.1],
      by have := mul_le_mul_of_nonneg_left hη.2 hrt_pos.le; linarith only [this, hμT]⟩
  have ht_map_Ioo : ∀ {η : ℝ}, η ∈ Set.Ioo 0 Tk → μ + rt * η ∈ Set.Ioo 0 T₀ := fun hη ↦
    ⟨by nlinarith only [hμ0, hrt_pos, hη.1],
      by have := mul_lt_mul_of_pos_left hη.2 hrt_pos; linarith only [this, hμT]⟩
  have hsol : IsClassicalDirichletHeatSolution p q β Lk Tk uk := by
    refine
      { nonneg := fun ξ hξ η hη ↦ (huk_eq ξ η).symm ▸
          mul_nonneg hα_pos.le (hu.nonneg _ (hx_map_Icc hξ) _ (ht_map_Icc hη))
        contDiff_x := fun η hη ↦ ?_
        contDiff_t := fun ξ hξ ↦ ?_
        diffAt_t := fun ξ hξ η hη ↦ ?_
        pde := fun ξ hξ η hη ↦ ?_ }
    · have hfun : (fun ξ ↦ uk ξ η) = fun ξ ↦ α • (u · (μ + rt * η)) (0 + rx * ξ) := by
        ext ξ; simp only [huk_eq, smul_eq_mul, zero_add]
      rw [hfun]
      have haff : ContDiff ℝ 4 (fun ξ : ℝ ↦ 0 + rx * ξ) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      refine ContDiffOn.const_smul α
        ((hu.contDiff_x _ (ht_map_Icc hη)).comp haff.contDiffOn fun ξ hξ ↦ ?_)
      simpa only [zero_add] using hx_map_Icc hξ
    · have hfun : (fun η ↦ uk ξ η) = fun η ↦ α • (fun s ↦ u (rx * ξ) s) (μ + rt * η) := by
        ext η; simp only [huk_eq, smul_eq_mul]
      rw [hfun]
      have haff : ContDiff ℝ 2 (fun η : ℝ ↦ μ + rt * η) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact ContDiffOn.const_smul α
        ((hu.contDiff_t _ (hx_map_Icc hξ)).comp haff.contDiffOn fun η hη ↦ ht_map_Icc hη)
    · rw [show (fun s ↦ uk ξ s) = fun s ↦ α * u (rx * ξ) (μ + rt * s) from funext (huk_eq ξ)]
      have haff : HasDerivAt (fun s : ℝ ↦ μ + rt * s) rt η := by
        simpa using ((hasDerivAt_id η).const_mul rt).const_add μ
      exact (((hu.diffAt_t _ (hx_map_Icc hξ) _ (ht_map_Icc hη)).hasDerivAt.comp η haff).const_mul
        α).differentiableAt
    · have hfx : (fun y ↦ uk y η) = fun y ↦ α * u (0 + rx * y) (μ + rt * η) := by
        ext y; simp only [huk_eq, zero_add]
      have hft : (fun s ↦ uk ξ s) = fun s ↦ α * u (rx * ξ) (μ + rt * s) := funext (huk_eq ξ)
      have hdt : deriv (fun s ↦ uk ξ s) η =
          α * rt * deriv (fun s ↦ u (rx * ξ) s) (μ + rt * η) := by
        rw [hft, ← iteratedDeriv_one, ← iteratedDeriv_one]
        simpa only [pow_one] using
          iteratedDeriv_const_mul_comp_affine 1 α μ rt (fun s ↦ u (rx * ξ) s) η
      have hdx1 : deriv (fun y ↦ uk y η) ξ =
          α * rx * deriv (fun y ↦ u y (μ + rt * η)) (rx * ξ) := by
        rw [hfx, ← iteratedDeriv_one, ← iteratedDeriv_one]
        simpa only [zero_add, pow_one] using
          iteratedDeriv_const_mul_comp_affine 1 α 0 rx (fun y ↦ u y (μ + rt * η)) ξ
      have hdx2 : iteratedDeriv 2 (fun y ↦ uk y η) ξ =
          α * rx ^ 2 * iteratedDeriv 2 (fun y ↦ u y (μ + rt * η)) (rx * ξ) := by
        rw [hfx]
        simpa only [zero_add] using
          iteratedDeriv_const_mul_comp_affine 2 α 0 rx (fun y ↦ u y (μ + rt * η)) ξ
      have hrx2 : rx ^ 2 = rt := by dsimp [rx, rt]; rw [← pow_mul]; ring
      have hα_p : |α| ^ (p - 1) * α = α * rt := by
        rw [abs_of_pos hα_pos]
        dsimp [α, rt]
        nth_rw 2 [← Real.rpow_one (lam ^ (2 * (k : ℝ) / (p - 1)))]
        rw [← Real.rpow_add hα_pos, ← Real.rpow_mul hlam0.le, ← Real.rpow_natCast]
        have hexp : 2 * (k : ℝ) / (p - 1) * ((p - 1) + 1) =
            2 * (k : ℝ) / (p - 1) + ((2 * k : ℕ) : ℝ) := by
          push_cast; field_simp [hp1_pos.ne']; ring
        rw [hexp, Real.rpow_add hlam0]
      have hpde_u := hu.pde _ (hx_map_Ioo hξ) _ (ht_map_Icc hη)
      rw [hdt, hdx2, hdx1, hrx2, huk_eq]
      have hnonlin1 : |α * u (rx * ξ) (μ + rt * η)| ^ (p - 1) * (α * u (rx * ξ) (μ + rt * η)) =
          (α * rt) * (|u (rx * ξ) (μ + rt * η)| ^ (p - 1) * u (rx * ξ) (μ + rt * η)) := by
        rw [abs_mul, Real.mul_rpow (abs_nonneg α) (abs_nonneg _)]
        calc
          |α| ^ (p - 1) * |u (rx * ξ) (μ + rt * η)| ^ (p - 1) * (α * u (rx * ξ) (μ + rt * η))
              = (|α| ^ (p - 1) * α) *
                  (|u (rx * ξ) (μ + rt * η)| ^ (p - 1) * u (rx * ξ) (μ + rt * η)) := by ring
          _ = (α * rt) * (|u (rx * ξ) (μ + rt * η)| ^ (p - 1) * u (rx * ξ) (μ + rt * η)) := by
                rw [hα_p]
      rcases hscale with hk0 | hβ0 | hq_crit
      · have hα1 : α = 1 := by dsimp [α]; rw [hk0]; simp
        have hrx1 : rx = 1 := by dsimp [rx]; rw [hk0]; simp
        have hrt1 : rt = 1 := by dsimp [rt]; rw [hk0]; simp
        have hnonlin2 : β * |α * rx * deriv (fun y ↦ u y (μ + rt * η)) (rx * ξ)| ^ q =
            (α * rt) * (β * |deriv (fun y ↦ u y (μ + rt * η)) (rx * ξ)| ^ q) := by
          rw [hα1, hrx1, hrt1]; simp
        rw [hnonlin1, hnonlin2, hpde_u]; ring
      · rw [hβ0] at hpde_u ⊢; simp only [zero_mul, add_zero] at hpde_u ⊢
        rw [hnonlin1, hpde_u]; ring
      · rw [hq_crit] at hpde_u ⊢
        have hα_q : |α * rx| ^ SemilinearHeat.criticalGradientExponent p = α * rt := by
          rw [abs_mul, abs_of_pos hα_pos, abs_of_pos hrx_pos,
            SemilinearHeat.criticalGradientExponent_apply]
          dsimp [α, rx, rt]
          rw [← Real.rpow_natCast lam k, ← Real.rpow_add hlam0, ← Real.rpow_mul hlam0.le,
            ← Real.rpow_natCast lam (2 * k), ← Real.rpow_add hlam0]
          congr 1; push_cast; field_simp [hp1_pos.ne', hp_add_pos.ne']; ring
        have hnonlin2 : β * |α * rx * deriv (fun y ↦ u y (μ + rt * η)) (rx * ξ)| ^
              SemilinearHeat.criticalGradientExponent p =
            (α * rt) * (β * |deriv (fun y ↦ u y (μ + rt * η)) (rx * ξ)| ^
              SemilinearHeat.criticalGradientExponent p) := by
          rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hα_q]; ring
        rw [hnonlin1, hnonlin2, hpde_u]; ring
  have hderiv_scale : ∀ (b : ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (g : ℝ → ℝ) (z : ℝ)
      (m : ℕ) (M : ℝ), |iteratedDeriv m g (b + c * z)| ≤ M →
      |iteratedDeriv m (fun w ↦ α * g (b + c * w)) z| ≤ M := by
    intro b c hc0 hc1 g z m M hm
    rw [iteratedDeriv_const_mul_comp_affine, abs_mul,
      abs_of_nonneg (mul_nonneg hα_pos.le (pow_nonneg hc0.le m))]
    have hfac : α * c ^ m ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg hc0.le m) hα_le1).trans (pow_le_one₀ hc0.le hc1)
    exact (mul_le_of_le_one_left (abs_nonneg _) hfac).trans hm
  refine ⟨hsol, fun η hη ↦ ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩, fun ξ hξ η hη ↦ ?_⟩
  · rw [huk_eq, abs_mul, abs_of_pos hα_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα_le1).trans
      ((hu_xbd _ (ht_map_Icc hη)).1 _ (hx_map_Icc hξ))
  · have hbd := (hu_xbd _ (ht_map_Icc hη)).2 _ (hx_map_Ioo hξ)
    let gx : ℝ → ℝ := fun y ↦ u y (μ + rt * η)
    have hfx : (fun y ↦ uk y η) = fun y ↦ α * gx (0 + rx * y) := by
      ext y; simp only [huk_eq, zero_add, gx]
    have h1 := hderiv_scale 0 hrx_pos hrx_le1 gx ξ 1 C₁
      (by simpa only [zero_add, iteratedDeriv_one] using hbd.1)
    rw [hfx]
    exact ⟨by simpa only [iteratedDeriv_one] using h1,
      hderiv_scale 0 hrx_pos hrx_le1 gx ξ 2 C₁ (by simpa only [zero_add] using hbd.2.1),
      hderiv_scale 0 hrx_pos hrx_le1 gx ξ 3 C₁ (by simpa only [zero_add] using hbd.2.2.1),
      hderiv_scale 0 hrx_pos hrx_le1 gx ξ 4 C₁ (by simpa only [zero_add] using hbd.2.2.2)⟩
  · have hbd := hu_tbd _ (hx_map_Icc hξ) _ (ht_map_Ioo hη)
    let gt : ℝ → ℝ := fun s ↦ u (rx * ξ) s
    have hft : (fun s ↦ uk ξ s) = fun s ↦ α * gt (μ + rt * s) := funext (huk_eq ξ)
    have h1 := hderiv_scale μ hrt_pos hrt_le1 gt η 1 C₂
      (by simpa only [iteratedDeriv_one] using hbd.1)
    rw [hft]
    exact ⟨by simpa only [iteratedDeriv_one] using h1,
      hderiv_scale μ hrt_pos hrt_le1 gt η 2 C₂ hbd.2⟩

/-- Automatic spatial domain inclusion `lam ^ (-(j : ℤ)) * x ∈ [-L_j, L_j]` for the active
rescaling index `j = activeRescalingIndex K R x` when `x ∈ [-1, 1]`. -/
private lemma activeRescalingIndex_mem_spatial {p q β lam h τ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hh : 0 < h)
    (K : ℕ) (levels : ℕ → RescalingLevel p q β lam h τ)
    (hL0 : ((levels 0).gridHalf : ℝ) * h = 1)
    (hcoupled : ∀ k < K, (levels k).CoupledWith (levels (k + 1)))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let R := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
    let j := activeRescalingIndex K R x
    j ≤ K ∧
      lam ^ (-(j : ℤ)) * x ∈
        Set.Icc (-(((levels j).gridHalf : ℝ) * h)) (((levels j).gridHalf : ℝ) * h) := by
  intro R j
  have hspec : j ≤ K ∧ ∀ r, j < r → r ≤ K → |x| ≥ R r :=
    activeRescalingIndex_spec K R x
  refine ⟨hspec.1, ?_⟩
  cases hj : j with
  | zero =>
    simpa [hL0] using hx
  | succ m =>
    have hm_lt_j : m < activeRescalingIndex K R x := by change m < j; omega
    have hm_le_K : m ≤ K := by omega
    obtain ⟨r, hmr, hrK, hxr⟩ := exists_lt_of_lt_activeRescalingIndex K R x hm_lt_j hm_le_K
    have hr_eq : r = j := by
      by_contra hne
      have hjr : j < r := by omega
      have hge := hspec.2 r hjr hrK
      linarith only [hxr, hge]
    subst hr_eq
    have hlt_Rm1 : |x| < R (m + 1) := by rwa [hj] at hxr
    have hRm1 : R (m + 1) = lam ^ (m + 1) * ((levels m).cutIndex : ℝ) * h := by
      dsimp only [R]
      rw [rescalingLevelRadius_succ, mul_assoc]
    obtain ⟨hgrid_eq, _, _, _⟩ := hcoupled m (by omega : m < K)
    have hLm1 : ((levels (m + 1)).gridHalf : ℝ) * h =
        lam⁻¹ * ((levels m).cutIndex : ℝ) * h := by
      rw [hgrid_eq]
    have hx_abs : |x| ≤ lam ^ (m + 1) * (((levels (m + 1)).gridHalf : ℝ) * h) := by
      have h1 : lam ^ (m + 1) * ((levels m).cutIndex : ℝ) * h =
          lam * (lam ^ (m + 1) * (((levels (m + 1)).gridHalf : ℝ) * h)) := by
        rw [hLm1]
        field_simp [hlam0.ne']
      have hnonneg : 0 ≤ lam ^ (m + 1) * (((levels (m + 1)).gridHalf : ℝ) * h) := by
        positivity
      have h2 := mul_le_of_le_one_left hnonneg hlam1.le
      linarith only [hlt_Rm1, hRm1, h1, h2]
    have hpow_pos : 0 < lam ^ (-((m + 1 : ℕ) : ℤ)) := zpow_pos hlam0 _
    have habs_scaled : |lam ^ (-((m + 1 : ℕ) : ℤ)) * x| ≤
        ((levels (m + 1)).gridHalf : ℝ) * h := by
      rw [abs_mul, abs_of_pos hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left hx_abs hpow_pos.le
      have hcancel : lam ^ (-((m + 1 : ℕ) : ℤ)) *
          (lam ^ (m + 1) * (((levels (m + 1)).gridHalf : ℝ) * h)) =
          ((levels (m + 1)).gridHalf : ℝ) * h := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam0.ne', neg_add_cancel, zpow_zero,
          one_mul]
      linarith only [hmul, hcancel]
    exact abs_le.mp habs_scaled

private lemma zpow_two_mul_neg_cancel {lam : ℝ} (hlam : lam ≠ 0) (j : ℕ) (a : ℝ) :
    lam ^ (2 * j) * (lam ^ (-(2 * (j : ℤ))) * a) = a := by
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam]
  push_cast
  rw [add_neg_cancel, zpow_zero, one_mul]

private lemma zpow_neg_two_mul_cancel {lam : ℝ} (hlam : lam ≠ 0) (j : ℕ) (a : ℝ) :
    lam ^ (-(2 * (j : ℤ))) * (lam ^ (2 * j) * a) = a := by
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam]
  push_cast
  rw [neg_add_cancel, zpow_zero, one_mul]

/-- Deduces space-time interpolation non-negativity and `O(h²)` accuracy on a single
`RescalingLevel` from the nodal Proposition 2 bounds on `L_grid.sol`. -/
private lemma rescalingLevel_interp_bound {p q β lam h τ C₁ C₂ C_star eps_bd : ℝ}
    {L_grid : RescalingLevel p q β lam h τ}
    (hh : 0 < h) (hτ : 0 < τ) (hτ_le : τ ≤ h ^ 2) (hC₂ : 0 ≤ C₂)
    {uk : ℝ → ℝ → ℝ}
    (huk_sol : IsClassicalDirichletHeatSolution p q β
      ((L_grid.gridHalf : ℝ) * h) ((L_grid.horizonStep : ℝ) * τ) uk)
    (huk_xbd : ∀ t ∈ Set.Icc 0 (((L_grid.horizonStep : ℝ) * τ)),
      (∀ x ∈ Set.Icc (-((L_grid.gridHalf : ℝ) * h)) ((L_grid.gridHalf : ℝ) * h),
        |uk x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-((L_grid.gridHalf : ℝ) * h)) ((L_grid.gridHalf : ℝ) * h),
        |deriv (fun y ↦ uk y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ uk y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ uk y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ uk y t) x| ≤ C₁))
    (huk_tbd : ∀ x ∈ Set.Icc (-((L_grid.gridHalf : ℝ) * h)) ((L_grid.gridHalf : ℝ) * h),
      ∀ t ∈ Set.Ioo 0 (((L_grid.horizonStep : ℝ) * τ)),
        |deriv (fun s ↦ uk x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ uk x s) t| ≤ C₂)
    (hV_nn : ∀ n ≤ L_grid.horizonStep,
      ∀ i ∈ Finset.Icc (-(L_grid.gridHalf : ℤ)) (L_grid.gridHalf : ℤ), 0 ≤ L_grid.sol n i)
    (hV_nod : ∀ n ≤ L_grid.horizonStep,
      ∀ i ∈ Finset.Icc (-(L_grid.gridHalf : ℤ)) (L_grid.gridHalf : ℤ),
        |L_grid.sol n i - uk ((i : ℝ) * h) ((n : ℝ) * τ)| ≤
          C_star * (eps_bd * h ^ 2 + eps_bd * h ^ 2 + h ^ 2)) :
    ∀ x ∈ Set.Icc (-((L_grid.gridHalf : ℝ) * h)) ((L_grid.gridHalf : ℝ) * h),
      ∀ t ∈ Set.Icc 0 (((L_grid.horizonStep : ℝ) * τ)),
        0 ≤ rescalingLevelInterp L_grid x t ∧
        |rescalingLevelInterp L_grid x t - uk x t| ≤
          (C_star * (2 * eps_bd + 1) + C₁ / 2 + C₂) * h ^ 2 := by
  have hhor_pos : 1 ≤ L_grid.horizonStep := L_grid.stopStep_pos.trans L_grid.stopStep_le_horizon
  intro x hx t ht
  rw [rescalingLevelInterp_def]
  refine ⟨spaceTimeInterp_nonneg L_grid.gridHalf_pos hhor_pos hh hτ
    (fun n hn i hi ↦ hV_nn n hn i (Finset.mem_Icc.mpr hi)) hx ht, ?_⟩
  have hst_node : ∀ n ≤ L_grid.horizonStep,
      ∀ i ∈ Set.Icc (-(L_grid.gridHalf : ℤ)) (L_grid.gridHalf : ℤ),
        |L_grid.sol n i - uk ((i : ℝ) * h) ((n : ℝ) * τ)| ≤
          C_star * (2 * eps_bd + 1) * h ^ 2 := fun n hn i hi ↦ by
    have h1 := hV_nod n hn i (Finset.mem_Icc.mpr hi)
    have h2 : C_star * (eps_bd * h ^ 2 + eps_bd * h ^ 2 + h ^ 2) =
        C_star * (2 * eps_bd + 1) * h ^ 2 := by ring
    linarith only [h1, h2]
  have hst := spaceTimeInterp_sub_le L_grid.gridHalf_pos hhor_pos hh hτ rfl
    (fun n hn ↦ ((huk_sol.contDiff_x _ ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le⟩).of_le (by decide)))
    (fun n hn y hy ↦ ((huk_xbd _ ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le⟩).2 y hy).2.1)
    (fun y hy ↦ ⟨(huk_sol.contDiff_t y hy).continuousOn, fun s hs ↦
      ⟨huk_sol.diffAt_t y hy s (Set.Ioo_subset_Icc_self hs), (huk_tbd y hy s hs).1⟩⟩)
    hst_node hx ht
  have hτ_term : C₂ * τ ≤ C₂ * h ^ 2 := mul_le_mul_of_nonneg_left hτ_le hC₂
  linarith only [hst, hτ_term]

/-- Core Theorem 1 induction across rescaling levels `0, ..., K_stop` producing uniform
`(C_conv, h_thresh)` independent of `h, τ`, and `levels`, and proving convergence for every active
spatial/temporal level slice `K ≤ K_stop`. -/
private lemma theorem_1_core {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (K_stop : ℕ)
    (hscale : K_stop = 0 ∨ β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 →
          ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          (∀ k < K_stop, (levels k).CoupledWith (levels (k + 1))) →
          (∀ k < K_stop,
            (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
              ((levels k).horizonStep : ℝ) * τ) →
          ∀ K ≤ K_stop, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            let R := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
            let j := activeRescalingIndex K R x
            let μPrev := ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar
            lam ^ (-(2 * (j : ℤ))) * (t - μPrev) ∈
                Set.Icc 0 (((levels j).horizonStep : ℝ) * τ) →
            t ∈ Set.Icc 0 T₀ ∧ |compositeNumericalSol K levels x t - u x t| ≤ C_conv * h ^ 2 := by
  let T_max : ℝ := T₀ * lam ^ (-(2 * (K_stop : ℤ)))
  obtain ⟨C_star, h₀, c₀, _, hh₀_pos, hh₀_le1, hc₀_pos, hprop2_unif⟩ :=
    proposition_2_discrete_convergence_uniform (T_max := T_max) hp hq1 hq2 hC₁ hC₂
  let scaleP : ℝ := lam ^ (2 / (p - 1))
  have hscaleP_pos : 0 < scaleP := Real.rpow_pos_of_pos hlam0 _
  let M_bd : ℕ → ℝ := Nat.rec C_init (fun _ prev ↦
    scaleP * (C_star * (2 * prev + 1) + C₁ / 2 + C₂) + C₁ / 2 + C₂ / 2)
  let M_seq : ℕ → ℝ := fun k ↦ C_star * (2 * M_bd k + 1) + C₁ / 2 + C₂
  have hM_bd_nn : ∀ k, 0 ≤ M_bd k := fun k ↦ by
    induction k with
    | zero => exact hC_init
    | succ k ih => dsimp [M_bd]; positivity
  have hM_seq_nn : ∀ k, 0 ≤ M_seq k := fun k ↦ by have := hM_bd_nn k; dsimp [M_seq]; positivity
  let M_bd_max : ℝ := (Finset.range (K_stop + 1)).sup' Finset.nonempty_range_add_one M_bd
  have hM_bd_max_nn : 0 ≤ M_bd_max :=
    (hM_bd_nn 0).trans (Finset.le_sup' M_bd (Finset.mem_range.mpr (Nat.zero_lt_succ K_stop)))
  let h_thresh : ℝ := min h₀ (Real.sqrt (c₀ / (M_bd_max + 1)))
  have hh_thresh_pos : 0 < h_thresh :=
    lt_min hh₀_pos (Real.sqrt_pos.mpr (div_pos hc₀_pos (by linarith only [hM_bd_max_nn])))
  let C_conv : ℝ := (Finset.range (K_stop + 1)).sup' Finset.nonempty_range_add_one
    (fun r : ℕ ↦ lam ^ (-(2 * (r : ℝ) / (p - 1))) * M_seq r)
  have hC_conv_nn : 0 ≤ C_conv :=
    (mul_nonneg (Real.rpow_nonneg hlam0.le _) (hM_seq_nn 0)).trans
      (Finset.le_sup' (fun r : ℕ ↦ lam ^ (-(2 * (r : ℝ) / (p - 1))) * M_seq r)
        (Finset.mem_range.mpr (Nat.zero_lt_succ K_stop)))
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover
  have hh_le_h0 : h ≤ h₀ := hh_le.trans (min_le_left _ _)
  have hh_le_c0 : ∀ k ≤ K_stop, M_bd k * h ^ 2 ≤ c₀ := fun k hk ↦ by
    have hk_bd : M_bd k ≤ M_bd_max :=
      Finset.le_sup' M_bd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hsq : h ^ 2 ≤ c₀ / (M_bd_max + 1) := by
      rw [← Real.sq_sqrt (div_nonneg hc₀_pos.le (by positivity))]
      exact pow_le_pow_left₀ hh.le (hh_le.trans (min_le_right _ _)) 2
    have h2 : M_bd k * h ^ 2 ≤ (M_bd_max + 1) * (c₀ / (M_bd_max + 1)) :=
      mul_le_mul (by linarith only [hk_bd]) hsq (sq_nonneg h) (by positivity)
    rwa [mul_div_cancel₀ c₀ (by linarith only [hM_bd_max_nn])] at h2
  have hτ_le_h2 : τ ≤ h ^ 2 := hcfl.trans (by linarith only [sq_nonneg h])
  have hτ2_le_h2 : τ ^ 2 ≤ h ^ 2 := by
    have hh1 : h ≤ 1 := hh_le_h0.trans hh₀_le1
    have h1 : τ ≤ 1 := hτ_le_h2.trans (by nlinarith only [hh, hh1])
    exact (by nlinarith only [hτ, h1] : τ ^ 2 ≤ τ).trans hτ_le_h2
  obtain ⟨hdom, _⟩ := rescaling_domain_bounds hlam0 hlam1 hh hτ hL0 hT0_le hcoupled htau_cover
  have hlevel_cont : ∀ k ≤ K_stop,
      let Lk := ((levels k).gridHalf : ℝ) * h
      let Tk := ((levels k).horizonStep : ℝ) * τ
      let uk := rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u k
      0 < Lk ∧ 0 < Tk ∧ Tk ≤ T_max ∧
      IsClassicalDirichletHeatSolution p q β Lk Tk uk ∧
      (∀ t ∈ Set.Icc 0 Tk,
        (∀ x ∈ Set.Icc (-Lk) Lk, |uk x t| ≤ C₁) ∧
        (∀ x ∈ Set.Ioo (-Lk) Lk,
          |deriv (fun y ↦ uk y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ uk y t) x| ≤ C₁ ∧
          |iteratedDeriv 3 (fun y ↦ uk y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ uk y t) x| ≤ C₁)) ∧
      (∀ x ∈ Set.Icc (-Lk) Lk, ∀ t ∈ Set.Ioo 0 Tk,
        |deriv (fun s ↦ uk x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ uk x s) t| ≤ C₂) := by
    intro k hk
    obtain ⟨hLk_scale, _, hμ0, hμT⟩ := hdom k hk
    have hLk_pos : 0 < ((levels k).gridHalf : ℝ) * h :=
      mul_pos (Nat.cast_pos.mpr (levels k).gridHalf_pos) hh
    have hk_hor_pos : 1 ≤ (levels k).horizonStep :=
      (levels k).stopStep_pos.trans (levels k).stopStep_le_horizon
    have hTk_pos : 0 < ((levels k).horizonStep : ℝ) * τ :=
      mul_pos (Nat.cast_pos.mpr hk_hor_pos) hτ
    have hTk_max : ((levels k).horizonStep : ℝ) * τ ≤ T_max := by
      have hlam2K_pos : 0 < lam ^ (2 * K_stop) := pow_pos hlam0 (2 * K_stop)
      have h1 : lam ^ (2 * k) * (((levels k).horizonStep : ℝ) * τ) ≤ T₀ := by
        linarith only [hμ0, hμT]
      have h2 := (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hlam0.le hlam1.le (Nat.mul_le_mul_left 2 hk)) hTk_pos.le).trans h1
      dsimp only [T_max]
      rw [zpow_neg, show lam ^ (2 * (K_stop : ℤ)) = lam ^ (2 * K_stop) by norm_cast,
        ← div_eq_mul_inv, le_div_iff₀ hlam2K_pos]
      linarith only [h2]
    have hk_scale : k = 0 ∨ β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p :=
      hscale.imp_left (fun hK0 ↦ Nat.le_zero.mp (by rw [← hK0]; exact hk))
    obtain ⟨hsol, hxbd, htbd⟩ := rescaledContinuousIter_isClassical_and_bounds
      hp hlam0 hlam1 hu hu_xbd hu_tbd (fun q' ↦ (levels q').tauStar) k hk_scale
      hLk_scale hμ0 hμT
    exact ⟨hLk_pos, hTk_pos, hTk_max, hsol, hxbd, htbd⟩
  have hind : ∀ k ≤ K_stop,
      ∀ x ∈ Set.Icc (-(((levels k).gridHalf : ℝ) * h)) (((levels k).gridHalf : ℝ) * h),
        ∀ t ∈ Set.Icc 0 (((levels k).horizonStep : ℝ) * τ),
          0 ≤ rescalingLevelInterp (levels k) x t ∧
          |rescalingLevelInterp (levels k) x t -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u k x t| ≤
            M_seq k * h ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨hL0_pos, hT0_pos, hT0_max, hu0_sol, hu0_xbd, hu0_tbd⟩ := hlevel_cont 0 hk
      have h0_hor_pos : 1 ≤ (levels 0).horizonStep :=
        (levels 0).stopStep_pos.trans (levels 0).stopStep_le_horizon
      have hφ0_err' : ∀ x ∈ Set.Icc (-(((levels 0).gridHalf : ℝ) * h))
          (((levels 0).gridHalf : ℝ) * h),
          |spatialInterp (levels 0).gridHalf h (levels 0).initData x -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u 0 x 0| ≤
            M_bd 0 * h ^ 2 := fun x hx ↦ by
        rw [rescaledContinuousIter_zero]; exact hφ0_err x (by rwa [← hL0])
      have hψ0_left_err : ∀ t ∈ Set.Icc 0 (((levels 0).horizonStep : ℝ) * τ),
          |temporalInterp (levels 0).horizonStep τ (levels 0).boundaryTraceLeft t -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u 0
              (-(((levels 0).gridHalf : ℝ) * h)) t| ≤ M_bd 0 * h ^ 2 := fun t ht ↦ by
        rw [temporalInterp_eq_zero_of_zero (fun n hn ↦ (hψ0 n hn).1) t,
          rescaledContinuousIter_zero, hL0,
          (hu_bdry0 t ⟨ht.1, ht.2.trans hT0_le⟩).1, sub_self, abs_zero]
        exact mul_nonneg (hM_bd_nn 0) (sq_nonneg h)
      have hψ0_right_err : ∀ t ∈ Set.Icc 0 (((levels 0).horizonStep : ℝ) * τ),
          |temporalInterp (levels 0).horizonStep τ (levels 0).boundaryTraceRight t -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u 0
              (((levels 0).gridHalf : ℝ) * h) t| ≤ M_bd 0 * h ^ 2 := fun t ht ↦ by
        rw [temporalInterp_eq_zero_of_zero (fun n hn ↦ (hψ0 n hn).2) t,
          rescaledContinuousIter_zero, hL0,
          (hu_bdry0 t ⟨ht.1, ht.2.trans hT0_le⟩).2, sub_self, abs_zero]
        exact mul_nonneg (hM_bd_nn 0) (sq_nonneg h)
      obtain ⟨hV_nn, hV_nod, _⟩ := hprop2_unif hL0_pos hT0_pos hT0_max
        hu0_sol hu0_xbd (fun x hx t ht ↦ (hu0_tbd x hx t ht).2)
        (levels 0).gridHalf_pos h0_hor_pos hh hh_le_h0 hτ hcfl rfl le_rfl
        (mul_nonneg (hM_bd_nn 0) (sq_nonneg h)) (hh_le_c0 0 hk)
        (mul_nonneg (hM_bd_nn 0) (sq_nonneg h)) (hh_le_c0 0 hk) hφ0_nn
        (fun n hn ↦ by rw [(hψ0 n hn).1]) (fun n hn ↦ by rw [(hψ0 n hn).2])
        hφ0_err' hψ0_left_err hψ0_right_err
      rw [← (levels 0).sol_eq] at hV_nn hV_nod
      exact rescalingLevel_interp_bound hh hτ hτ_le_h2 hC₂ hu0_sol hu0_xbd hu0_tbd hV_nn hV_nod
    | succ k ih =>
      have hk_le : k ≤ K_stop := Nat.le_of_succ_le hk
      have hMk_bd := ih hk_le
      obtain ⟨hgrid_eq, hbdry_left_cpl, hbdry_right_cpl, hinit_cpl⟩ :=
        hcoupled k (Nat.lt_of_succ_le hk)
      have htau_nn : 0 ≤ (levels k).tauStar := rescalingLevel_tauStar_nonneg hτ (levels k)
      have htau_cov := htau_cover k (Nat.lt_of_succ_le hk)
      obtain ⟨hLk1_pos, hTk1_pos, hTk1_max, huk1_sol, huk1_xbd, huk1_tbd⟩ :=
        hlevel_cont (k + 1) hk
      have hk1_hor_pos : 1 ≤ (levels (k + 1)).horizonStep :=
        (levels (k + 1)).stopStep_pos.trans (levels (k + 1)).stopStep_le_horizon
      let Lk : ℝ := ((levels k).gridHalf : ℝ) * h
      let Tk : ℝ := ((levels k).horizonStep : ℝ) * τ
      let Lk1 : ℝ := ((levels (k + 1)).gridHalf : ℝ) * h
      let Tk1 : ℝ := ((levels (k + 1)).horizonStep : ℝ) * τ
      have hlam_Lk1 : lam * Lk1 = ((levels k).cutIndex : ℝ) * h := by
        dsimp [Lk1]; rw [hgrid_eq]; field_simp [hlam0.ne']
      have hlam_neg_Lk1 : lam * (-Lk1) = -(((levels k).cutIndex : ℝ) * h) := by
        rw [mul_neg, hlam_Lk1]
      have hcut_le_Lk : ((levels k).cutIndex : ℝ) * h ≤ Lk :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (levels k).cutIndex_le) hh.le
      have htau_mem : (levels k).tauStar ∈ Set.Icc 0 Tk :=
        ⟨htau_nn, by linarith only [htau_cov, mul_nonneg (sq_nonneg lam) hTk1_pos.le]⟩
      have hxi_in_Lk : ∀ {i : ℤ},
          i ∈ Finset.Icc (-((levels (k + 1)).gridHalf : ℤ)) ((levels (k + 1)).gridHalf : ℤ) →
          lam * ((i : ℝ) * h) ∈ Set.Icc (-Lk) Lk := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        have h1' : -Lk1 ≤ (i : ℝ) * h := by
          have := mul_le_mul_of_nonneg_right (show -((levels (k + 1)).gridHalf : ℝ) ≤ i by
            exact_mod_cast h1) hh.le
          simpa only [Lk1, neg_mul] using this
        have h2' : (i : ℝ) * h ≤ Lk1 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hh.le
        have hlam_lo := mul_le_mul_of_nonneg_left h1' hlam0.le
        have hlam_hi := mul_le_mul_of_nonneg_left h2' hlam0.le
        rw [mul_neg] at hlam_lo
        exact ⟨by linarith only [hlam_lo, hlam_Lk1, hcut_le_Lk],
          by linarith only [hlam_hi, hlam_Lk1, hcut_le_Lk]⟩
      have hinit_nn : ∀ i ∈ Finset.Icc (-((levels (k + 1)).gridHalf : ℤ))
          ((levels (k + 1)).gridHalf : ℤ), 0 ≤ (levels (k + 1)).initData i := fun i hi ↦ by
        rw [hinit_cpl i hi]
        exact mul_nonneg hscaleP_pos.le (hMk_bd _ (hxi_in_Lk hi) _ htau_mem).1
      have hinit_nod : ∀ i ∈ Finset.Icc (-((levels (k + 1)).gridHalf : ℤ))
          ((levels (k + 1)).gridHalf : ℤ),
          |(levels (k + 1)).initData i -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u (k + 1)
              ((i : ℝ) * h) 0| ≤ scaleP * M_seq k * h ^ 2 := fun i hi ↦ by
        rw [hinit_cpl i hi, rescaledContinuousIter_succ, mul_zero, add_zero, ← mul_sub, abs_mul,
          abs_of_pos hscaleP_pos]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (hMk_bd _ (hxi_in_Lk hi) _ htau_mem).2 hscaleP_pos.le
      have hbdry_mem : ∀ {n : ℕ}, n ≤ (levels (k + 1)).horizonStep →
          -(((levels k).cutIndex : ℝ) * h) ∈ Set.Icc (-Lk) Lk ∧
          ((levels k).cutIndex : ℝ) * h ∈ Set.Icc (-Lk) Lk ∧
          (levels k).tauStar + lam ^ 2 * (n : ℝ) * τ ∈ Set.Icc 0 Tk := by
        intro n hn
        have hx_nn : 0 ≤ ((levels k).cutIndex : ℝ) * h := by positivity
        have hlam_nt : lam ^ 2 * (n : ℝ) * τ ≤ lam ^ 2 * Tk1 := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le)
            (sq_nonneg lam)
          linarith only [this]
        exact ⟨⟨by linarith only [hcut_le_Lk], by linarith only [hx_nn, hcut_le_Lk]⟩,
          ⟨by linarith only [hx_nn, hcut_le_Lk], hcut_le_Lk⟩,
          ⟨by positivity, by linarith only [hlam_nt, htau_cov]⟩⟩
      have hbdry_left_nn : ∀ n ≤ (levels (k + 1)).horizonStep,
          0 ≤ (levels (k + 1)).boundaryTraceLeft n := fun n hn ↦ by
        rw [hbdry_left_cpl n]
        exact mul_nonneg hscaleP_pos.le
          (hMk_bd _ (hbdry_mem hn).1 _ (hbdry_mem hn).2.2).1
      have hbdry_right_nn : ∀ n ≤ (levels (k + 1)).horizonStep,
          0 ≤ (levels (k + 1)).boundaryTraceRight n := fun n hn ↦ by
        rw [hbdry_right_cpl n]
        exact mul_nonneg hscaleP_pos.le
          (hMk_bd _ (hbdry_mem hn).2.1 _ (hbdry_mem hn).2.2).1
      have hbdry_nod_of : ∀ (trace : ℕ → ℝ) (x1 x0 : ℝ),
          (∀ n, trace n = scaleP * rescalingLevelInterp (levels k) x0
            ((levels k).tauStar + lam ^ 2 * (n : ℝ) * τ)) →
          lam * x1 = x0 → x0 ∈ Set.Icc (-Lk) Lk →
          ∀ n ≤ (levels (k + 1)).horizonStep,
            |trace n - rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u
              (k + 1) x1 ((n : ℝ) * τ)| ≤ scaleP * M_seq k * h ^ 2 :=
        fun trace x1 x0 htrace hx1 hx0_mem n hn ↦ by
          rw [htrace n, rescaledContinuousIter_succ, hx1,
            show lam ^ 2 * ((n : ℝ) * τ) = lam ^ 2 * (n : ℝ) * τ by ring, ← mul_sub, abs_mul,
            abs_of_pos hscaleP_pos]
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left (hMk_bd _ hx0_mem _ (hbdry_mem hn).2.2).2 hscaleP_pos.le
      have hbdry_left_nod := hbdry_nod_of (levels (k + 1)).boundaryTraceLeft (-Lk1)
        (-(((levels k).cutIndex : ℝ) * h)) hbdry_left_cpl hlam_neg_Lk1
        (hbdry_mem (Nat.zero_le _)).1
      have hbdry_right_nod := hbdry_nod_of (levels (k + 1)).boundaryTraceRight Lk1
        (((levels k).cutIndex : ℝ) * h) hbdry_right_cpl hlam_Lk1
        (hbdry_mem (Nat.zero_le _)).2.1
      have hM_bd_succ : M_bd (k + 1) = scaleP * M_seq k + C₁ / 2 + C₂ / 2 := rfl
      have hε₁_bd : ∀ x ∈ Set.Icc (-Lk1) Lk1,
          |spatialInterp (levels (k + 1)).gridHalf h (levels (k + 1)).initData x -
            rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u (k + 1) x 0| ≤
            M_bd (k + 1) * h ^ 2 := fun x hx ↦ by
        have hsp := spatialInterp_sub_le (levels (k + 1)).gridHalf_pos hh rfl
          ((huk1_sol.contDiff_x 0 ⟨le_rfl, hTk1_pos.le⟩).of_le (by decide))
          (fun y hy ↦ ((huk1_xbd 0 ⟨le_rfl, hTk1_pos.le⟩).2 y hy).2.1)
          (fun i hi ↦ hinit_nod i (Finset.mem_Icc.mpr hi)) hx
        have hC2_sq : 0 ≤ C₂ / 2 * h ^ 2 := by positivity
        have hM_eq : M_bd (k + 1) * h ^ 2 =
            scaleP * M_seq k * h ^ 2 + C₁ * h ^ 2 / 2 + C₂ / 2 * h ^ 2 := by
          rw [hM_bd_succ]; ring
        linarith only [hsp, hC2_sq, hM_eq]
      have hε₂_bd_of : ∀ (trace : ℕ → ℝ) (x0 : ℝ), x0 ∈ Set.Icc (-Lk1) Lk1 →
          (∀ n ≤ (levels (k + 1)).horizonStep,
            |trace n - rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u
              (k + 1) x0 ((n : ℝ) * τ)| ≤ scaleP * M_seq k * h ^ 2) →
          ∀ t ∈ Set.Icc 0 Tk1,
            |temporalInterp (levels (k + 1)).horizonStep τ trace t -
              rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u (k + 1) x0 t| ≤
              M_bd (k + 1) * h ^ 2 := fun trace x0 hx0_mem hnod t ht ↦ by
        have htmp := temporalInterp_sub_le hk1_hor_pos hτ (huk1_sol.contDiff_t x0 hx0_mem)
          (fun s hs ↦ (huk1_tbd x0 hx0_mem s hs).2) hnod ht
        have hτ_bd : C₂ * τ ^ 2 / 2 ≤ C₂ / 2 * h ^ 2 := by
          have := mul_le_mul_of_nonneg_left hτ2_le_h2 hC₂; linarith only [this]
        have hC1_sq : 0 ≤ C₁ / 2 * h ^ 2 := by positivity
        have hM_eq : M_bd (k + 1) * h ^ 2 =
            scaleP * M_seq k * h ^ 2 + C₁ / 2 * h ^ 2 + C₂ / 2 * h ^ 2 := by
          rw [hM_bd_succ]; ring
        linarith only [htmp, hτ_bd, hC1_sq, hM_eq]
      have hε₂_left_bd := hε₂_bd_of (levels (k + 1)).boundaryTraceLeft (-Lk1)
        ⟨le_rfl, by linarith only [hLk1_pos]⟩ hbdry_left_nod
      have hε₂_right_bd := hε₂_bd_of (levels (k + 1)).boundaryTraceRight Lk1
        ⟨neg_le_self hLk1_pos.le, le_rfl⟩ hbdry_right_nod
      obtain ⟨hV_nn, hV_nod, _⟩ := hprop2_unif hLk1_pos hTk1_pos hTk1_max
        huk1_sol huk1_xbd (fun x hx t ht ↦ (huk1_tbd x hx t ht).2)
        (levels (k + 1)).gridHalf_pos hk1_hor_pos hh hh_le_h0 hτ hcfl
        rfl le_rfl (mul_nonneg (hM_bd_nn (k + 1)) (sq_nonneg h)) (hh_le_c0 (k + 1) hk)
        (mul_nonneg (hM_bd_nn (k + 1)) (sq_nonneg h)) (hh_le_c0 (k + 1) hk)
        hinit_nn hbdry_left_nn hbdry_right_nn hε₁_bd hε₂_left_bd hε₂_right_bd
      rw [← (levels (k + 1)).sol_eq] at hV_nn hV_nod
      exact rescalingLevel_interp_bound hh hτ hτ_le_h2 hC₂ huk1_sol huk1_xbd huk1_tbd hV_nn hV_nod
  intro K hK_le x hx t R j μPrev htj
  obtain ⟨hj_le, hxj⟩ := activeRescalingIndex_mem_spatial hlam0 hlam1 hh K levels hL0
    (fun k hk ↦ hcoupled k (hk.trans_le hK_le)) hx
  have hj_Kstop : j ≤ K_stop := hj_le.trans hK_le
  obtain ⟨_, _, hμj0, hμjT⟩ := hdom j hj_Kstop
  have hcancel := zpow_two_mul_neg_cancel hlam0.ne' j (t - μPrev)
  have ht_mem : t ∈ Set.Icc 0 T₀ := by
    have hpow_pos : 0 < lam ^ (2 * j) := pow_pos hlam0 (2 * j)
    have h1 : 0 ≤ t - μPrev := by linarith only [mul_nonneg hpow_pos.le htj.1, hcancel]
    have h2 : t - μPrev ≤ lam ^ (2 * j) * (((levels j).horizonStep : ℝ) * τ) := by
      linarith only [mul_le_mul_of_nonneg_left htj.2 hpow_pos.le, hcancel]
    exact ⟨by linarith only [hμj0, h1], by linarith only [hμjT, h2]⟩
  refine ⟨ht_mem, ?_⟩
  have hu_eq : u x t = lam ^ (-(2 * (j : ℝ) / (p - 1))) *
      rescaledContinuousIter p lam (fun q' ↦ (levels q').tauStar) u j
        (lam ^ (-(j : ℤ)) * x) (lam ^ (-(2 * (j : ℤ))) * (t - μPrev)) := by
    rw [rescaledContinuousIter_eq hlam0]
    have hpow : lam ^ (-(2 * (j : ℝ) / (p - 1))) * lam ^ (2 * (j : ℝ) / (p - 1)) = 1 := by
      rw [← Real.rpow_add hlam0, neg_add_cancel, Real.rpow_zero]
    have hx_arg : lam ^ j * (lam ^ (-(j : ℤ)) * x) = x := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hlam0.ne', add_neg_cancel, zpow_zero, one_mul]
    have ht_arg : μPrev + lam ^ (2 * j) * (lam ^ (-(2 * (j : ℤ))) * (t - μPrev)) = t := by
      rw [hcancel]; ring
    rw [← mul_assoc, hpow, one_mul, hx_arg, ht_arg]
  rw [compositeNumericalSol_def]
  dsimp only
  rw [hu_eq, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam0 _)]
  have herr_j := (hind j hj_Kstop _ hxj _ htj).2
  have hM_le : lam ^ (-(2 * (j : ℝ) / (p - 1))) * M_seq j ≤ C_conv :=
    Finset.le_sup' (fun r : ℕ ↦ lam ^ (-(2 * (r : ℝ) / (p - 1))) * M_seq r)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_Kstop))
  have h1 := mul_le_mul_of_nonneg_left herr_j
    (Real.rpow_nonneg hlam0.le (-(2 * (j : ℝ) / (p - 1))))
  rw [← mul_assoc] at h1
  have hres := h1.trans (mul_le_mul_of_nonneg_right hM_le (sq_nonneg h))
  dsimp only [j, μPrev, R] at hres ⊢
  exact hres

/-- **Theorem 1 (`\label{theo:conver}`, `Num14.tex` lines 423–433, Remarks 6 & 8 lines 435–439;
`\eqref{equ:defU}` lines 392–409)**:
let $p > 1$, $q \in [1, 2)$, $\beta \in \mathbb{R}$ with $\beta = 0$ or $q = \frac{2p}{p+1}$,
$\lambda \in (0, 1)$, $T_0 = T - \sigma > 0$, and let $u \in \mathcal{C}^{4, 2}([-1, 1] \times
[0, T_0])$ be a non-negative classical solution of `\eqref{equ:semiHeatEqu}` with
$u(\pm 1, t) = 0$ (without evenness assumptions). There exist $C_{\mathrm{conv}} \ge 0$ and
$h_{\mathrm{thresh}} > 0$ depending only on $(p, q, \beta, \lambda, T_0, C_{\mathrm{init}}, C_1,
C_2, K)$ such that for all mesh sizes $0 < h \le h_{\mathrm{thresh}}$, $0 < \tau \le h^2 / 2$, and
every coupled rescaling hierarchy `levels 0, ..., K` covering `[0, T_0]` with $I_0 h = 1$,
$\psi_{\mathrm{left}}^{(0)}, \psi_{\mathrm{right}}^{(0)} \equiv 0$, and
$|\phi_h(x) - u(x, 0)| \le C_{\mathrm{init}} h^2$, we have $[\mu_{K-1}, \mu_K] \subseteq [0, T_0]$
and $\sup_{x \in [-1, 1]} |\mathbf{U}_{h, \tau}(x, t) - u(x, t)| \le C_{\mathrm{conv}} h^2$ for all
$t \in [\mu_{K-1}, \mu_K]$. -/
theorem theorem_1_rescaling_convergence {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hscale : β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (K : ℕ) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          (∀ k < K, (levels k).CoupledWith (levels (k + 1))) →
          (∀ k < K,
            (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
              ((levels k).horizonStep : ℝ) * τ) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1,
            ∀ t ∈ Set.Icc
              (∑ i ∈ Finset.range K, lam ^ (2 * i) * (levels i).tauStar)
              (∑ i ∈ Finset.range (K + 1), lam ^ (2 * i) * (levels i).tauStar),
              t ∈ Set.Icc 0 T₀ ∧
                |compositeNumericalSol K levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hcore⟩ :=
    theorem_1_core hp hq1 hq2 hlam0 hlam1 hC_init hC₁ hC₂
      hu hu_bdry0 hu_xbd hu_tbd K (Or.inr hscale)
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover x hx t ht
  obtain ⟨_, hnest⟩ := rescaling_domain_bounds hlam0 hlam1 hh hτ hL0 hT0_le hcoupled htau_cover
  set R := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
  set j := activeRescalingIndex K R x
  have hj_le : j ≤ K := (activeRescalingIndex_spec K R x).1
  obtain ⟨hμ_lo, hμ_hi⟩ := hnest j K hj_le le_rfl
  have hK_hi : ∑ i ∈ Finset.range (K + 1), lam ^ (2 * i) * (levels i).tauStar ≤
      (∑ i ∈ Finset.range K, lam ^ (2 * i) * (levels i).tauStar) +
        lam ^ (2 * K) * (((levels K).horizonStep : ℝ) * τ) := by
    rw [Finset.sum_range_succ]
    have hτ_le : (levels K).tauStar ≤ ((levels K).horizonStep : ℝ) * τ :=
      (levels K).tauStar_upper.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (levels K).stopStep_le_horizon) hτ.le)
    linarith only [mul_le_mul_of_nonneg_left hτ_le (pow_nonneg hlam0.le (2 * K))]
  have hpow_inv_pos : 0 < lam ^ (-(2 * (j : ℤ))) := zpow_pos hlam0 _
  have htj : lam ^ (-(2 * (j : ℤ))) *
      (t - ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar) ∈
      Set.Icc 0 (((levels j).horizonStep : ℝ) * τ) := by
    refine ⟨mul_nonneg hpow_inv_pos.le (by linarith only [ht.1, hμ_lo]), ?_⟩
    have hdiff : t - ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar ≤
        lam ^ (2 * j) * (((levels j).horizonStep : ℝ) * τ) := by
      linarith only [ht.2, hK_hi, hμ_hi]
    have hmul := mul_le_mul_of_nonneg_left hdiff hpow_inv_pos.le
    have hcancel := zpow_neg_two_mul_cancel hlam0.ne' j (((levels j).horizonStep : ℝ) * τ)
    linarith only [hmul, hcancel]
  exact hcore hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover
    K le_rfl x hx t htj

/-- Active-window convergence form of Theorem 1: for any `(x, t)` with `x ∈ [-1, 1]` whose
active rescaling level `j = activeRescalingIndex K R x` evaluates at a local time in
`[0, N_j τ]`, we automatically have `t ∈ [0, T₀]` and `|U_{h,τ}(x, t) - u(x, t)| ≤ C_conv h²`. -/
theorem theorem_1_rescaling_convergence_on_active_window {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hscale : β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (K : ℕ) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          (∀ k < K, (levels k).CoupledWith (levels (k + 1))) →
          (∀ k < K,
            (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
              ((levels k).horizonStep : ℝ) * τ) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
            let R := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
            let j := activeRescalingIndex K R x
            let μPrev := ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar
            lam ^ (-(2 * (j : ℤ))) * (t - μPrev) ∈
                Set.Icc 0 (((levels j).horizonStep : ℝ) * τ) →
            t ∈ Set.Icc 0 T₀ ∧
              |compositeNumericalSol K levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hcore⟩ :=
    theorem_1_core hp hq1 hq2 hlam0 hlam1 hC_init hC₁ hC₂
      hu hu_bdry0 hu_xbd hu_tbd K (Or.inr hscale)
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover
    x hx t R j μPrev htj
  exact hcore hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover
    K le_rfl x hx t htj

/-- **Full space-time Theorem 1 (`\label{theo:conver}`, `\eqref{equ:defU}`)**: for
`compositeNumericalSolAtTime K_stop levels x t` selecting both the active time-slice level
`K(t) = activeTimeIndex K_stop lam levels t` and the active spatial level `j(x, t) ≤ K(t)`,
uniform $O(h^2)$ convergence $|\mathbf{U}_{h, \tau}(x, t) - u(x, t)| \le C_{\mathrm{conv}} h^2$
holds simultaneously across all $(x, t) \in [-1, 1] \times [0, \min(T_0,
\mathrm{levelCoverageTime}(K_{\mathrm{stop}}, \lambda, \mathrm{levels}))]$. -/
theorem theorem_1_rescaling_convergence_full {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hscale : β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (K_stop : ℕ) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          (∀ k < K_stop, (levels k).CoupledWith (levels (k + 1))) →
          (∀ k < K_stop,
            (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
              ((levels k).horizonStep : ℝ) * τ) →
          ∀ {x t : ℝ},
            (x, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ
                Set.Icc 0 (min T₀ (levelCoverageTime K_stop lam levels)) →
            |compositeNumericalSolAtTime K_stop levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hcore⟩ :=
    theorem_1_core hp hq1 hq2 hlam0 hlam1 hC_init hC₁ hC₂
      hu hu_bdry0 hu_xbd hu_tbd K_stop (Or.inr hscale)
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover x t hxt
  rcases hxt with ⟨hx, ht0, ht_min⟩
  have ht_cov : t ≤ levelCoverageTime K_stop lam levels := ht_min.trans (min_le_right _ _)
  obtain ⟨_, hnest⟩ := rescaling_domain_bounds hlam0 hlam1 hh hτ hL0 hT0_le hcoupled htau_cover
  set K := activeTimeIndex K_stop lam levels t
  obtain ⟨hK_le, hμK_le, hK_lt⟩ := activeTimeIndex_spec K_stop lam levels t ht0
  set R := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
  set j := activeRescalingIndex K R x
  have hj_le : j ≤ K := (activeRescalingIndex_spec K R x).1
  obtain ⟨hμ_lo, hμ_hi⟩ := hnest j K hj_le hK_le
  have ht_le_K_end : t ≤ (∑ i ∈ Finset.range K, lam ^ (2 * i) * (levels i).tauStar) +
      lam ^ (2 * K) * (((levels K).horizonStep : ℝ) * τ) := by
    rcases eq_or_lt_of_le hK_le with hK_eq | hK_strict
    · rw [show K = K_stop from hK_eq, ← levelCoverageTime_eq K_stop lam levels]; exact ht_cov
    · have hlt := hK_lt hK_strict
      rw [Finset.sum_range_succ] at hlt
      have hτ_le : (levels K).tauStar ≤ ((levels K).horizonStep : ℝ) * τ :=
        (levels K).tauStar_upper.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (levels K).stopStep_le_horizon) hτ.le)
      linarith only [hlt, mul_le_mul_of_nonneg_left hτ_le (pow_nonneg hlam0.le (2 * K))]
  have hpow_inv_pos : 0 < lam ^ (-(2 * (j : ℤ))) := zpow_pos hlam0 _
  have htj : lam ^ (-(2 * (j : ℤ))) *
      (t - ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar) ∈
      Set.Icc 0 (((levels j).horizonStep : ℝ) * τ) := by
    refine ⟨mul_nonneg hpow_inv_pos.le (by linarith only [hμK_le, hμ_lo]), ?_⟩
    have hdiff : t - ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar ≤
        lam ^ (2 * j) * (((levels j).horizonStep : ℝ) * τ) := by
      linarith only [ht_le_K_end, hμ_hi]
    have hmul := mul_le_mul_of_nonneg_left hdiff hpow_inv_pos.le
    have hcancel := zpow_neg_two_mul_cancel hlam0.ne' j (((levels j).horizonStep : ℝ) * τ)
    linarith only [hmul, hcancel]
  rw [compositeNumericalSolAtTime_def]
  exact (hcore hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover
    K hK_le x hx t htj).2

/-- Corollary of `theorem_1_rescaling_convergence_full` on all of `[-1, 1] × [0, T₀]` whenever
the rescaling hierarchy covers `[0, T₀]` (`T₀ ≤ levelCoverageTime K_stop lam levels`). -/
theorem theorem_1_rescaling_convergence_full_of_covered {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hscale : β = 0 ∨ q = SemilinearHeat.criticalGradientExponent p)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂)
    (K_stop : ℕ) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          (∀ k < K_stop, (levels k).CoupledWith (levels (k + 1))) →
          (∀ k < K_stop,
            (levels k).tauStar + lam ^ 2 * (((levels (k + 1)).horizonStep : ℝ) * τ) ≤
              ((levels k).horizonStep : ℝ) * τ) →
          T₀ ≤ levelCoverageTime K_stop lam levels →
          ∀ {x t : ℝ}, (x, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 T₀ →
            |compositeNumericalSolAtTime K_stop levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hfull⟩ :=
    theorem_1_rescaling_convergence_full hp hq1 hq2 hscale hlam0 hlam1
      hC_init hC₁ hC₂ hu hu_bdry0 hu_xbd hu_tbd K_stop
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err
    hcoupled htau_cover hcov x t hxt
  have hxt' : (x, t) ∈
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (min T₀ (levelCoverageTime K_stop lam levels)) := by
    rwa [min_eq_left hcov]
  exact hfull hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err hcoupled htau_cover hxt'

/-- Unconditional full base-level (`K = 0`) convergence on `[-1, 1] × [0, min T₀ (N₀ τ)]`:
holds for all `q ∈ [1, 2)` and all `β : ℝ`, with no `β = 0 ∨ q = 2p / (p + 1)` constraint. -/
theorem theorem_1_rescaling_convergence_full_level0 {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          ∀ {x t : ℝ},
            (x, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ
                Set.Icc 0 (min T₀ (levelCoverageTime 0 lam levels)) →
            |compositeNumericalSolAtTime 0 levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hcore⟩ :=
    theorem_1_core hp hq1 hq2 hlam0 hlam1 hC_init hC₁ hC₂
      hu hu_bdry0 hu_xbd hu_tbd 0 (Or.inl rfl)
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err x t ⟨hx, ht0, ht_min⟩
  have ht_cov : t ≤ ((levels 0).horizonStep : ℝ) * τ := by
    have h1 := ht_min.trans (min_le_right _ _)
    simpa [levelCoverageTime_eq] using h1
  have hK0 : activeTimeIndex 0 lam levels t = 0 :=
    Nat.le_zero.mp (activeTimeIndex_le 0 lam levels t)
  have hj0 : activeRescalingIndex 0
      (rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)) x = 0 :=
    Nat.le_zero.mp (activeRescalingIndex_spec 0 _ x).1
  rw [compositeNumericalSolAtTime_def, hK0]
  refine (hcore hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err
    (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
    0 le_rfl x hx t ?_).2
  simpa [hj0] using ⟨ht0, ht_cov⟩

/-- Unconditional base-level (`K = 0`) Theorem 1 on `[0, τ₀*]` for all `q ∈ [1, 2)` and all
`β : ℝ`, with no `β = 0 ∨ q = 2p / (p + 1)` constraint. -/
theorem theorem_1_rescaling_convergence_level0 {p q β lam T₀ C_init C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalDirichletHeatSolution p q β 1 T₀ u)
    (hu_bdry0 : ∀ t ∈ Set.Icc 0 T₀, u (-1) t = 0 ∧ u 1 t = 0)
    (hu_xbd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |u x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        |deriv (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 2 (fun y ↦ u y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ u y t) x| ≤ C₁ ∧ |iteratedDeriv 4 (fun y ↦ u y t) x| ≤ C₁))
    (hu_tbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ioo 0 T₀,
      |deriv (fun s ↦ u x s) t| ≤ C₂ ∧ |iteratedDeriv 2 (fun s ↦ u x s) t| ≤ C₂) :
    ∃ (C_conv h_thresh : ℝ), 0 ≤ C_conv ∧ 0 < h_thresh ∧
      ∀ {h τ : ℝ}, 0 < h → h ≤ h_thresh → 0 < τ → τ ≤ h ^ 2 / 2 →
        ∀ (levels : ℕ → RescalingLevel p q β lam h τ),
          ((levels 0).gridHalf : ℝ) * h = 1 → ((levels 0).horizonStep : ℝ) * τ ≤ T₀ →
          (∀ n ≤ (levels 0).horizonStep,
            (levels 0).boundaryTraceLeft n = 0 ∧ (levels 0).boundaryTraceRight n = 0) →
          (∀ i ∈ Finset.Icc (-((levels 0).gridHalf : ℤ)) ((levels 0).gridHalf : ℤ),
            0 ≤ (levels 0).initData i) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |spatialInterp (levels 0).gridHalf h (levels 0).initData x - u x 0| ≤
              C_init * h ^ 2) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc 0 (levels 0).tauStar,
            t ∈ Set.Icc 0 T₀ ∧ |compositeNumericalSol 0 levels x t - u x t| ≤ C_conv * h ^ 2 := by
  obtain ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, hfull⟩ :=
    theorem_1_rescaling_convergence_full_level0 hp hq1 hq2 hlam0 hlam1
      hC_init hC₁ hC₂ hu hu_bdry0 hu_xbd hu_tbd
  refine ⟨C_conv, h_thresh, hC_conv_nn, hh_thresh_pos, ?_⟩
  intro h τ hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err x hx t ht
  have hτ0_le : (levels 0).tauStar ≤ ((levels 0).horizonStep : ℝ) * τ :=
    (levels 0).tauStar_upper.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (levels 0).stopStep_le_horizon) hτ.le)
  have ht_T0 : t ∈ Set.Icc 0 T₀ := ⟨ht.1, ht.2.trans (hτ0_le.trans hT0_le)⟩
  have hcov : t ≤ min T₀ (levelCoverageTime 0 lam levels) :=
    le_min ht_T0.2 (by simpa [levelCoverageTime_eq] using ht.2.trans hτ0_le)
  have hK0 : activeTimeIndex 0 lam levels t = 0 :=
    Nat.le_zero.mp (activeTimeIndex_le 0 lam levels t)
  have hres := hfull hh hh_le hτ hcfl levels hL0 hT0_le hψ0 hφ0_nn hφ0_err ⟨hx, ht.1, hcov⟩
  rw [compositeNumericalSolAtTime_def, hK0] at hres
  exact ⟨ht_T0, hres⟩

end Theorem1

/-! ### 2. Formalization Note #9: Failure of Non-Critical Multi-Level Rescaling -/

section NonCriticalScalingErrata

private lemma rescaled_lin_counterexample_eq :
    rescaledContinuousIter 3 (1 / 2) (fun _ ↦ 0) (fun x t ↦ x + t) 1 =
      fun x t ↦ x / 4 + t / 8 := by
  ext x t
  simp only [rescaledContinuousIter_succ, rescaledContinuousIter_zero]
  norm_num [show (3 : ℝ) - 1 = 2 by norm_num]
  ring

/-- **Formalization Note #9 (universal PDE mismatch for level-1 rescaling, `Num14.tex` lines
257–258, 330, 422–439)**: for any $p > 1$, $q \in \mathbb{R}$ with $q \ne \frac{2p}{p + 1}$,
$\beta \ne 0$, and $0 < \lambda < 1$, if $u$ satisfies `\eqref{equ:semiHeatEqu}` at
$(\lambda \xi, \tau_0^* + \lambda^2 \eta)$ with
$\partial_x u(\lambda \xi, \tau_0^* + \lambda^2 \eta) \ne 0$,
then `u^{(1)} = rescaledContinuousIter p lam tauStar u 1` **strictly fails**
`\eqref{equ:semiHeatEqu}` at $(\xi, \eta)$. -/
theorem rescaledContinuousIter_pde_mismatch {p q β lam ξ η : ℝ}
    (hp : 1 < p) (hβ : β ≠ 0) (hq_ne : q ≠ SemilinearHeat.criticalGradientExponent p)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (tauStar : ℕ → ℝ) {u : ℝ → ℝ → ℝ}
    (hx_smooth : ContDiffAt ℝ 2 (fun y ↦ u y (tauStar 0 + lam ^ 2 * η)) (lam * ξ))
    (ht_diff : DifferentiableAt ℝ (fun s ↦ u (lam * ξ) s) (tauStar 0 + lam ^ 2 * η))
    (hpde : deriv (fun s ↦ u (lam * ξ) s) (tauStar 0 + lam ^ 2 * η) =
      iteratedDeriv 2 (fun y ↦ u y (tauStar 0 + lam ^ 2 * η)) (lam * ξ) +
      |u (lam * ξ) (tauStar 0 + lam ^ 2 * η)| ^ (p - 1) *
        u (lam * ξ) (tauStar 0 + lam ^ 2 * η) +
      β * |deriv (fun y ↦ u y (tauStar 0 + lam ^ 2 * η)) (lam * ξ)| ^ q)
    (hdx_ne : deriv (fun y ↦ u y (tauStar 0 + lam ^ 2 * η)) (lam * ξ) ≠ 0) :
    let u1 := rescaledContinuousIter p lam tauStar u 1
    ContDiffAt ℝ 2 (fun y ↦ u1 y η) ξ ∧
    DifferentiableAt ℝ (fun s ↦ u1 ξ s) η ∧
    deriv (fun s ↦ u1 ξ s) η ≠
      iteratedDeriv 2 (fun y ↦ u1 y η) ξ +
      |u1 ξ η| ^ (p - 1) * u1 ξ η +
      β * |deriv (fun y ↦ u1 y η) ξ| ^ q := by
  intro u1
  set t₀ : ℝ := tauStar 0 + lam ^ 2 * η
  set α : ℝ := lam ^ (2 / (p - 1))
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_add_pos : 0 < p + 1 := by linarith only [hp]
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hlam0 _
  have hu1_eq : ∀ y s, u1 y s = α * u (lam * y) (tauStar 0 + lam ^ 2 * s) := fun y s ↦ by
    simp [u1, rescaledContinuousIter_succ, rescaledContinuousIter_zero, α]
  have hcx : ContDiffAt ℝ 2 (fun y ↦ u1 y η) ξ := by
    rw [show (fun y ↦ u1 y η) = fun y ↦ α * ((fun z ↦ u z t₀) (lam * y)) from
      funext fun y ↦ hu1_eq y η]
    exact contDiffAt_const.mul (hx_smooth.comp ξ (contDiffAt_const.mul contDiffAt_id))
  have hct : DifferentiableAt ℝ (fun s ↦ u1 ξ s) η := by
    rw [show (fun s ↦ u1 ξ s) = fun s ↦ α * u (lam * ξ) (tauStar 0 + lam ^ 2 * s) from
      funext fun s ↦ hu1_eq ξ s]
    have haff : HasDerivAt (fun s : ℝ ↦ tauStar 0 + lam ^ 2 * s) (lam ^ 2) η := by
      simpa using ((hasDerivAt_id η).const_mul (lam ^ 2)).const_add (tauStar 0)
    exact ((ht_diff.hasDerivAt.comp η haff).const_mul α).differentiableAt
  refine ⟨hcx, hct, ?_⟩
  have hfx : (fun y ↦ u1 y η) = fun y ↦ α * u (0 + lam * y) t₀ := by
    ext y; simp only [hu1_eq, zero_add, t₀]
  have hft : (fun s ↦ u1 ξ s) = fun s ↦ α * u (lam * ξ) (tauStar 0 + lam ^ 2 * s) :=
    funext fun s ↦ hu1_eq ξ s
  have hdt : deriv (fun s ↦ u1 ξ s) η = α * lam ^ 2 * deriv (fun s ↦ u (lam * ξ) s) t₀ := by
    rw [hft, ← iteratedDeriv_one, ← iteratedDeriv_one]
    simpa only [pow_one] using
      iteratedDeriv_const_mul_comp_affine 1 α (tauStar 0) (lam ^ 2) (fun s ↦ u (lam * ξ) s) η
  have hdx1 : deriv (fun y ↦ u1 y η) ξ = α * lam * deriv (fun y ↦ u y t₀) (lam * ξ) := by
    rw [hfx, ← iteratedDeriv_one, ← iteratedDeriv_one]
    simpa only [zero_add, pow_one] using
      iteratedDeriv_const_mul_comp_affine 1 α 0 lam (fun y ↦ u y t₀) ξ
  have hdx2 : iteratedDeriv 2 (fun y ↦ u1 y η) ξ =
      α * lam ^ 2 * iteratedDeriv 2 (fun y ↦ u y t₀) (lam * ξ) := by
    rw [hfx]
    simpa only [zero_add] using
      iteratedDeriv_const_mul_comp_affine 2 α 0 lam (fun y ↦ u y t₀) ξ
  have hα_p : |α| ^ (p - 1) * α = α * lam ^ 2 := by
    rw [abs_of_pos hα_pos]
    calc (lam ^ (2 / (p - 1))) ^ (p - 1) * α = lam ^ (2 / (p - 1) * (p - 1)) * α := by
          rw [← Real.rpow_mul hlam0.le]
      _ = lam ^ 2 * α := by rw [div_mul_cancel₀ _ hp1_pos.ne', Real.rpow_two]
      _ = α * lam ^ 2 := mul_comm _ _
  have hα_lam2 : α * lam ^ 2 = lam ^ (2 * p / (p - 1)) := by
    dsimp [α]
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam0]
    congr 1; push_cast; field_simp [hp1_pos.ne']; ring
  have hα_lam_q : |α * lam| ^ q = lam ^ ((p + 1) / (p - 1) * q) := by
    rw [abs_of_pos (mul_pos hα_pos hlam0)]
    have h1 : α * lam = lam ^ ((p + 1) / (p - 1)) := by
      dsimp [α]; rw [← Real.rpow_add_one hlam0.ne']; congr 1; field_simp [hp1_pos.ne']; ring
    rw [h1, ← Real.rpow_mul hlam0.le]
  have hres : deriv (fun s ↦ u1 ξ s) η -
      (iteratedDeriv 2 (fun y ↦ u1 y η) ξ + |u1 ξ η| ^ (p - 1) * u1 ξ η +
        β * |deriv (fun y ↦ u1 y η) ξ| ^ q) =
      β * (lam ^ (2 * p / (p - 1)) - lam ^ ((p + 1) / (p - 1) * q)) *
        |deriv (fun y ↦ u y t₀) (lam * ξ)| ^ q := by
    rw [hdt, hdx2, hdx1, hu1_eq]
    have hnonlin1 : |α * u (lam * ξ) t₀| ^ (p - 1) * (α * u (lam * ξ) t₀) =
        (α * lam ^ 2) * (|u (lam * ξ) t₀| ^ (p - 1) * u (lam * ξ) t₀) := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg α) (abs_nonneg _)]
      calc
        |α| ^ (p - 1) * |u (lam * ξ) t₀| ^ (p - 1) * (α * u (lam * ξ) t₀) =
            (|α| ^ (p - 1) * α) * (|u (lam * ξ) t₀| ^ (p - 1) * u (lam * ξ) t₀) := by ring
        _ = (α * lam ^ 2) * (|u (lam * ξ) t₀| ^ (p - 1) * u (lam * ξ) t₀) := by rw [hα_p]
    have hnonlin2 : β * |α * lam * deriv (fun y ↦ u y t₀) (lam * ξ)| ^ q =
        β * lam ^ ((p + 1) / (p - 1) * q) * |deriv (fun y ↦ u y t₀) (lam * ξ)| ^ q := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hα_lam_q]; ring
    rw [hnonlin1, hnonlin2, hpde, hα_lam2]; ring
  have hlam_diff : lam ^ (2 * p / (p - 1)) - lam ^ ((p + 1) / (p - 1) * q) ≠ 0 := by
    intro h0
    have hexp := (Real.rpow_right_inj hlam0 hlam1.ne).mp (sub_eq_zero.mp h0)
    apply hq_ne
    rw [SemilinearHeat.criticalGradientExponent_apply]
    have hmul := congrArg (· * (p - 1)) hexp
    field_simp [hp1_pos.ne', hp_add_pos.ne'] at hmul ⊢
    linarith
  have hgrad_pos : 0 < |deriv (fun y ↦ u y t₀) (lam * ξ)| ^ q :=
    Real.rpow_pos_of_pos (abs_pos.mpr hdx_ne) q
  exact sub_ne_zero.mp (hres ▸ mul_ne_zero (mul_ne_zero hβ hlam_diff) hgrad_pos.ne')

/-- **Formalization Note #9 concrete PDE counterexample (`Num14.tex` lines 257–258, 330)**:
for $p = 3$, $q = 1$, $\beta = 1$, $\lambda = 1/2$, $\tau_0^* = 0$, and $u(x, t) = x + t$,
$u$ satisfies `\eqref{equ:semiHeatEqu}` at $(0, 0)$ while
$u^{(1)}(\xi, \eta) = \xi / 4 + \eta / 8$ satisfies $\partial_\eta u^{(1)}(0, 0) = 1/8 \ne 1/4$. -/
theorem counterexample_rescaled_pde_noncritical :
    let u : ℝ → ℝ → ℝ := fun x t ↦ x + t
    let u1 : ℝ → ℝ → ℝ := rescaledContinuousIter 3 (1 / 2) (fun _ ↦ 0) u 1
    ContDiffAt ℝ 2 (fun y ↦ u y 0) 0 ∧ DifferentiableAt ℝ (fun s ↦ u 0 s) 0 ∧
      deriv (fun s ↦ u 0 s) 0 =
        iteratedDeriv 2 (fun y ↦ u y 0) 0 + |u 0 0| ^ ((3 : ℝ) - 1) * u 0 0 +
          (1 : ℝ) * |deriv (fun y ↦ u y 0) 0| ^ (1 : ℝ) ∧
      ContDiffAt ℝ 2 (fun y ↦ u1 y 0) 0 ∧ DifferentiableAt ℝ (fun s ↦ u1 0 s) 0 ∧
      deriv (fun s ↦ u1 0 s) 0 = 1 / 8 ∧
      iteratedDeriv 2 (fun y ↦ u1 y 0) 0 + |u1 0 0| ^ ((3 : ℝ) - 1) * u1 0 0 +
          (1 : ℝ) * |deriv (fun y ↦ u1 y 0) 0| ^ (1 : ℝ) = 1 / 4 ∧
      deriv (fun s ↦ u1 0 s) 0 ≠
        iteratedDeriv 2 (fun y ↦ u1 y 0) 0 + |u1 0 0| ^ ((3 : ℝ) - 1) * u1 0 0 +
          (1 : ℝ) * |deriv (fun y ↦ u1 y 0) 0| ^ (1 : ℝ) := by
  intro u u1
  have hu1_eq : u1 = fun x t ↦ x / 4 + t / 8 := rescaled_lin_counterexample_eq
  have hux_deriv : deriv (fun y ↦ u y 0) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ ((hasDerivAt_id y).add_const 0).deriv
  have hudt : deriv (fun s ↦ u 0 s) 0 = 1 := ((hasDerivAt_id 0).const_add 0).deriv
  have hudx2 : iteratedDeriv 2 (fun y ↦ u y 0) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hux_deriv, deriv_const]
  have hu1x_deriv : deriv (fun y ↦ u1 y 0) = fun _ ↦ (1 / 4 : ℝ) := by
    ext y; rw [hu1_eq]; exact (((hasDerivAt_id y).div_const 4).add_const _).deriv
  have hu1dt : deriv (fun s ↦ u1 0 s) 0 = 1 / 8 := by
    rw [hu1_eq]; exact (((hasDerivAt_id 0).div_const 8).const_add _).deriv
  have hu1dx2 : iteratedDeriv 2 (fun y ↦ u1 y 0) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hu1x_deriv, deriv_const]
  have hu1_00 : u1 0 0 = 0 := by rw [hu1_eq]; norm_num
  have hu1_dx1 : deriv (fun y ↦ u1 y 0) 0 = 1 / 4 := congrFun hu1x_deriv 0
  refine ⟨contDiffAt_id.add contDiffAt_const,
    (differentiableAt_const _).add differentiableAt_id, ?_, ?_, ?_, hu1dt, ?_, ?_⟩
  · rw [hudt, hudx2, congrFun hux_deriv 0]; norm_num [u]
  · rw [hu1_eq]; exact (contDiffAt_id.div_const 4).add contDiffAt_const
  · rw [hu1_eq]; exact (differentiableAt_const _).add (differentiableAt_id.div_const 8)
  · rw [hu1dx2, hu1_00, hu1_dx1]; norm_num
  · rw [hu1dt, hu1dx2, hu1_00, hu1_dx1]; norm_num

/-- **Formalization Note #9 discrete consistency failure (`Num14.tex` lines 335–347, 422–439)**:
for $p = 3$, $q = 1$, $\beta = 1$, $\lambda = 1/2$, and $u(x, t) = x + t$, evaluating the
level-1 explicit Euler scheme (`eulerEvolutionV` for $(p, q, \beta) = (3, 1, 1)$) on the exact
nodal values of $u^{(1)}$ produces a constant $\Omega(1)$ local truncation residual of $1/8$ at
$(0, 0)$ for all $h, \tau > 0$, and an exact one-step error
$|V_{0, 1} - u^{(1)}(0, \tau)| = \tau / 8$. -/
theorem counterexample_rescaling_truncation_noncritical {I : ℕ} (hI : 1 ≤ I)
    {h τ : ℝ} (hh : 0 < h) (hτ : 0 < τ) :
    let u : ℝ → ℝ → ℝ := fun x t ↦ x + t
    let u1 : ℝ → ℝ → ℝ := rescaledContinuousIter 3 (1 / 2) (fun _ ↦ 0) u 1
    let U_exact : ℕ → ℤ → ℝ := fun n i ↦ u1 ((i : ℝ) * h) ((n : ℝ) * τ)
    let φ : ℤ → ℝ := fun i ↦ u1 ((i : ℝ) * h) 0
    let ψL : ℕ → ℝ := fun n ↦ u1 (-((I : ℝ) * h)) ((n : ℝ) * τ)
    let ψR : ℕ → ℝ := fun n ↦ u1 ((I : ℝ) * h) ((n : ℝ) * τ)
    let V : ℕ → ℤ → ℝ := eulerEvolutionV I h τ 3 1 1 φ ψL ψR
    |forwardTimeDiff τ U_exact 0 0 -
      (centralDiffX2 h (U_exact 0) 0 +
        gradientHeatReaction 3 1 1 (U_exact 0 0) (centralDiffX h (U_exact 0) 0))| = 1 / 8 ∧
    |V 1 0 - u1 0 τ| = τ / 8 := by
  intro u u1 U_exact φ ψL ψR V
  have hu1_eq : u1 = fun x t ↦ x / 4 + t / 8 := rescaled_lin_counterexample_eq
  have hdt : forwardTimeDiff τ U_exact 0 0 = 1 / 8 := by
    simp only [forwardTimeDiff_apply, U_exact, hu1_eq, Nat.cast_zero, zero_mul, Int.cast_zero]
    push_cast; field_simp [hτ.ne']; norm_num
  have hdx2 : centralDiffX2 h (U_exact 0) 0 = 0 := by
    simp only [centralDiffX2_apply, U_exact, hu1_eq, Nat.cast_zero, zero_mul, Int.cast_zero]
    push_cast; ring
  have hdx : centralDiffX h (U_exact 0) 0 = 1 / 4 := by
    simp only [centralDiffX_apply, U_exact, hu1_eq, Nat.cast_zero, zero_mul]
    push_cast; field_simp [hh.ne']; ring
  have h0_int : -(I : ℤ) < 0 ∧ 0 < (I : ℤ) := ⟨by omega, by omega⟩
  have hV00 : V 0 0 = 0 := by
    dsimp [V]
    rw [eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ h0_int]
    simp [φ, hu1_eq]
  have hV01 : V 0 1 = h / 4 := by
    dsimp [V]
    rcases eq_or_lt_of_le hI with rfl | hI1
    · rw [← Nat.cast_one (R := ℤ), eulerEvolutionV_right le_rfl]; simp [ψR, hu1_eq]
    · rw [eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ ⟨by omega, by omega⟩]; simp [φ, hu1_eq]
  have hV0m1 : V 0 (-1) = -h / 4 := by
    dsimp [V]
    rcases eq_or_lt_of_le hI with rfl | hI1
    · rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, eulerEvolutionV_left]; simp [ψL, hu1_eq]
    · rw [eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ ⟨by omega, by omega⟩]; simp [φ, hu1_eq]
  have hV10 : V 1 0 = τ / 4 := by
    have hv_step : V 1 0 = eulerStepV I h τ 3 1 1 (ψL 1) (ψR 1) (V 0) 0 := rfl
    rw [hv_step, eulerStepV_interior _ _ _ _ _ _ _ _ h0_int, hV00]
    have hdx2_V : centralDiffX2 h (V 0) 0 = 0 := by
      simp only [centralDiffX2_apply, zero_sub, zero_add, hV0m1, hV00, hV01]; ring
    have hdx_V : centralDiffX h (V 0) 0 = 1 / 4 := by
      simp only [centralDiffX_apply, zero_add, zero_sub, hV01, hV0m1]
      field_simp [hh.ne']; norm_num
    rw [hdx2_V, hdx_V]
    simp only [gradientHeatReaction_apply]
    norm_num; ring
  constructor
  · rw [hdt, hdx2, hdx]
    simp only [gradientHeatReaction_apply, U_exact, hu1_eq, Int.cast_zero, Nat.cast_zero,
      zero_mul, zero_div, add_zero]
    norm_num
  · rw [hV10, hu1_eq]
    have hdiff : τ / 4 - (0 / 4 + τ / 8) = τ / 8 := by ring
    rw [hdiff, abs_of_pos (by linarith only [hτ])]

end NonCriticalScalingErrata

end Papers.arxiv_1403_7547
