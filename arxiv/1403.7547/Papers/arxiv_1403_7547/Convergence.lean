module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.DiscreteBarrier

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the Explicit Euler Scheme (`arXiv:1403.7547`, Section 4, Proposition 2)

This module formalizes Proposition 2 (`\label{prop:1}`, lines 467–478, Remark 10 line 494, proof
lines 543–607) of Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic
problems with blow-up in finite time"* (`arXiv:1403.7547`,
`Num14.tex`), establishing $O(\epsilon_1 + \epsilon_2 + h^2)$
convergence and discrete non-negativity of the explicit Euler finite-difference scheme
`\eqref{equ:sysV}` for `\eqref{equ:sh1}` when $v \in C^{4, 2}([-L, L] \times [0, T - \eta])$ is
non-negative, both on the general two-sided grid (without spatial symmetry) and in the symmetric
case (`eulerEvolutionSymV`), under the smallness condition $\epsilon_1, \epsilon_2 \le c_0$ and
$h \le h_0$ (requiring only $\epsilon_1, \epsilon_2 = o(1)$, without any $o(h)$ constraint).

## Main declarations

* `Papers.«arxiv-1403.7547».proposition_2_discrete_convergence_fullGrid`: general non-symmetric
  Proposition 2 on `[-L, L]` for `eulerEvolutionV`.
* `Papers.«arxiv-1403.7547».proposition_2_discrete_convergence_uniform`: uniform Proposition 2
  across all `0 < L` and `0 < T₀ ≤ T_max` for `eulerEvolutionV`.
* `Papers.«arxiv-1403.7547».proposition_2_discrete_convergence`: symmetric Proposition 2
  (`\label{prop:1}`, `\eqref{equ:sysV}`) for `eulerEvolutionSymV` derived as a corollary.
* `Papers.«arxiv-1403.7547».proposition_2_discrete_convergence_tendsto`: asymptotic convergence
  corollary under $\epsilon_1 = o(1)$ and $\epsilon_2 = o(1)$ as $h \to 0^+$.

## Source correspondence

* `Num14.tex`:
  * Section 4, Proposition 2 `\label{prop:1}`, Remark 10 (lines 467–478, 494) and proof
    (lines 543–607).

## Formalization notes

* `Num14.tex` lines 470 & 604: Proposition 2 assumes $\epsilon_2 = o(1)$ as $\tau \to 0$, and
  the printed proof step at line 604 claims $1 \le \max_{0 \le i \le I} |V_{i, K} - v(x_i, t_K)|$
  at the first step $K < N$ violating `\eqref{equ:conVKN}`. As shown in
  `counterexample_line604_boundary_rate`, that proof step fails when $\epsilon_2 = \sqrt{h} = o(1)$.
  Nevertheless, Proposition 2 itself remains true under $\epsilon_1, \epsilon_2 \le c_0$ (and hence
  for all $\epsilon_1, \epsilon_2 = o(1)$): replacing the spatially varying barrier
  `\eqref{equ:reZZ}` by the spatially constant exponential barrier `flatBarrierFun A E (n * τ)`
  eliminates the gradient difference $\delta_x Z = 0$ and yields $|e_{i, n}| \le 3/4 < 1$, whence
  $|\delta_x e_{i, n}| \le 1 / h$ and $h |c_{i, n}| \le |\beta| q (C_1 + 1)^{q - 1} h^{2 - q} \le 2$
  for $q < 2$ and $h \le h_0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter Finset Real Set Topology

section Proposition2

/-- Mean-value bound on the continuous spatial central difference
`|(v(x_i+h, t) - v(x_i-h, t)) / (2h)| ≤ C₁` at any interior node `-(I : ℤ) + 1 ≤ i ≤ (I : ℤ) - 1`.
-/
private lemma centralDiffX_cont_bound {p q β L T₀ C₁ h t : ℝ}
    (hh : 0 < h) {I : ℕ} (hL_eq : L = (I : ℝ) * h)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (ht : t ∈ Set.Icc 0 T₀)
    (hvx_bd : ∀ y ∈ Set.Ioo (-L) L, |deriv (fun z ↦ v z t) y| ≤ C₁)
    {i : ℤ} (hi : i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1)) :
    |centralDiffX h (fun j ↦ v ((j : ℝ) * h) t) i| ≤ C₁ := by
  rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
  set a : ℝ := ((i : ℝ) - 1) * h
  set b : ℝ := ((i : ℝ) + 1) * h
  have hab : a < b := by dsimp [a, b]; nlinarith only [hh]
  have ha_ge : -L ≤ a := by
    have h1 : -(I : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast (by omega : -(I : ℤ) ≤ i - 1)
    rw [hL_eq]; dsimp [a]; nlinarith only [h1, hh]
  have hb_le : b ≤ L := by
    have h2 : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ (I : ℤ))
    rw [hL_eq]; dsimp [b]; nlinarith only [h2, hh]
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (-L) L := Set.Icc_subset_Icc ha_ge hb_le
  have hcont : ContinuousOn (fun y ↦ v y t) (Set.Icc a b) :=
    (hv.contDiff_x t ht).continuousOn.mono hsub_ab
  have hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt (fun z ↦ v z t) (deriv (fun z ↦ v z t) y) y := by
    intro y hy
    have hy_oo : y ∈ Set.Ioo (-L) L := ⟨ha_ge.trans_lt hy.1, hy.2.trans_le hb_le⟩
    have hy_diff : DifferentiableAt ℝ (fun z ↦ v z t) y :=
      ((hv.contDiff_x t ht).contDiffAt (Icc_mem_nhds hy_oo.1 hy_oo.2)).differentiableAt
        (by decide)
    exact hy_diff.hasDerivAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ v z t)
    (deriv (fun z ↦ v z t)) hab hcont hderiv
  have hξ_oo : ξ ∈ Set.Ioo (-L) L := ⟨ha_ge.trans_lt hξ.1, hξ.2.trans_le hb_le⟩
  have hcd_eq : centralDiffX h (fun j ↦ v ((j : ℝ) * h) t) i = (v b t - v a t) / (b - a) := by
    rw [centralDiffX_apply]
    have hp1 : (((i + 1 : ℤ) : ℝ) * h) = b := by dsimp [b]; push_cast; ring
    have hm1 : (((i - 1 : ℤ) : ℝ) * h) = a := by dsimp [a]; push_cast; ring
    have hba : b - a = 2 * h := by dsimp [a, b]; ring
    rw [hp1, hm1, hba]
  rw [hcd_eq, ← hslope]
  exact hvx_bd ξ hξ_oo

/-- Inductive positivity and flat-barrier error bound on the full two-sided grid for
`proposition_2_discrete_convergence_fullGrid` and `proposition_2_discrete_convergence_uniform`. -/
private lemma discrete_error_induction {p q β L T₀ T_max C₁ B_val C₅ A E_scale
    h_pos_bd h_pec_bd h_trunc_bd ε₁ ε₂ h τ : ℝ} {I N : ℕ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hT₀_le : T₀ ≤ T_max) (hC₁ : 0 ≤ C₁) (hC₅ : 0 ≤ C₅)
    (hB_val_def : B_val = p * (C₁ + 1) ^ (p - 1))
    (hA_def : A = B_val + 1)
    (hE_scale_def : E_scale = Real.exp (A * T_max))
    (hh_pos_bd_def : h_pos_bd =
      ((2 : ℝ) ^ q / (|β| * (C₁ + 1) ^ (q - 1) + 1)) ^ (1 / (2 - q)))
    (hh_pec_bd_def : h_pec_bd =
      (2 / (|β| * q * (C₁ + 1) ^ (q - 1) + 1)) ^ (1 / (2 - q)))
    (hh_trunc_bd_def : h_trunc_bd = 1 / Real.sqrt (4 * E_scale * C₅ + 1))
    (hI : 1 ≤ I) (hh : 0 < h) (hh_le1 : h ≤ 1)
    (hh_pos_le : h ≤ h_pos_bd) (hh_pec_le : h ≤ h_pec_bd) (hh_trunc_le : h ≤ h_trunc_bd)
    (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    (hL_eq : L = (I : ℝ) * h) (hNT₀ : (N : ℝ) * τ ≤ T₀)
    (hε₁ : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1 / (4 * E_scale))
    (hε₂ : 0 ≤ ε₂) (hε₂_le : ε₂ ≤ 1 / (4 * E_scale))
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-L) L, |v x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-L) L, |deriv (fun y ↦ v y t) x| ≤ C₁))
    {φ : ℤ → ℝ} {ψ_left ψ_right : ℕ → ℝ}
    (hφ_nonneg : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i)
    (hψ_left_nn : ∀ n ≤ N, 0 ≤ ψ_left n)
    (hψ_right_nn : ∀ n ≤ N, 0 ≤ ψ_right n)
    (hnod_init : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), |φ i - v ((i : ℝ) * h) 0| ≤ ε₁)
    (hnod_left : ∀ n ≤ N, |ψ_left n - v (-L) ((n : ℝ) * τ)| ≤ ε₂)
    (hnod_right : ∀ n ≤ N, |ψ_right n - v L ((n : ℝ) * τ)| ≤ ε₂)
    (hv_trunc : ∀ n < N, ∀ i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
      |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i -
        (|v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) * v ((i : ℝ) * h) ((n : ℝ) * τ) +
          β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q)| ≤
        C₅ * h ^ 2) :
    ∀ m ≤ N, ∀ n ≤ m, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
      0 ≤ eulerEvolutionV I h τ p q β φ ψ_left ψ_right n i ∧
        |eulerEvolutionV I h τ p q β φ ψ_left ψ_right n i - v ((i : ℝ) * h) ((n : ℝ) * τ)| ≤
          flatBarrierFun A (ε₁ + ε₂ + C₅ * h ^ 2) ((n : ℝ) * τ) := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have h2q_pos : 0 < 2 - q := sub_pos.mpr hq2
  have hB_nn : 0 ≤ B_val := by rw [hB_val_def]; positivity
  have hA_pos : 0 < A := by rw [hA_def]; linarith only [hB_nn]
  have hE_scale_pos : 0 < E_scale := by rw [hE_scale_def]; positivity
  set E : ℝ := ε₁ + ε₂ + C₅ * h ^ 2 with hE_def
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hCE : C₅ * h ^ 2 ≤ E := by dsimp [E]; linarith only [hε₁, hε₂]
  have hE_scale_trunc : E_scale * (C₅ * h ^ 2) ≤ 1 / 4 := by
    have hden_pos : 0 < 4 * E_scale * C₅ + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (4 * E_scale * C₅ + 1) := Real.sqrt_pos.mpr hden_pos
    have hsq_le : h ^ 2 ≤ 1 / (4 * E_scale * C₅ + 1) := by
      have h1 : h ^ 2 ≤ h_trunc_bd ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_pos hh, abs_of_nonneg (hh.le.trans hh_trunc_le)]
          exact hh_trunc_le)
      have h2 : h_trunc_bd ^ 2 = 1 / (4 * E_scale * C₅ + 1) := by
        rw [hh_trunc_bd_def, div_pow, one_pow, Real.sq_sqrt hden_pos.le]
      linarith only [h1, h2]
    have h4 : (4 * E_scale * C₅ + 1) * h ^ 2 ≤ 1 := (le_div_iff₀' hden_pos).mp hsq_le
    linarith only [h4, sq_nonneg h]
  have hE_scale_E : E_scale * E ≤ 3 / 4 := by
    have h1 : E_scale * ε₁ ≤ 1 / 4 := by
      calc
        E_scale * ε₁ ≤ E_scale * (1 / (4 * E_scale)) :=
          mul_le_mul_of_nonneg_left hε₁_le hE_scale_pos.le
        _ = 1 / 4 := by field_simp [hE_scale_pos.ne']
    have h2 : E_scale * ε₂ ≤ 1 / 4 := by
      calc
        E_scale * ε₂ ≤ E_scale * (1 / (4 * E_scale)) :=
          mul_le_mul_of_nonneg_left hε₂_le hE_scale_pos.le
        _ = 1 / 4 := by field_simp [hE_scale_pos.ne']
    have heq : E_scale * E = E_scale * ε₁ + E_scale * ε₂ + E_scale * (C₅ * h ^ 2) := by
      dsimp [E]; ring
    linarith only [heq, h1, h2, hE_scale_trunc]
  generalize hV_def : eulerEvolutionV I h τ p q β φ ψ_left ψ_right = V
  generalize hZ_def : (fun (n : ℕ) (_ : ℤ) ↦ flatBarrierFun A E ((n : ℝ) * τ)) = Z
  have hZ_upper : ∀ n ≤ N, ∀ i : ℤ, Z n i ≤ E_scale * E := by
    intro n hn i
    rw [← hZ_def]
    dsimp only
    rw [flatBarrierFun_apply]
    have ht_le : A * ((n : ℝ) * τ) ≤ A * T_max := by
      have : (n : ℝ) * τ ≤ T_max :=
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hNT₀).trans hT₀_le
      exact mul_le_mul_of_nonneg_left this hA_pos.le
    have hexp_le : Real.exp (A * ((n : ℝ) * τ)) ≤ E_scale := by
      rw [hE_scale_def]
      exact Real.exp_le_exp.mpr ht_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hexp_le hE_nn
  have hZ_lt1 : ∀ n ≤ N, ∀ i : ℤ, Z n i ≤ 3 / 4 := fun n hn i ↦
    (hZ_upper n hn i).trans hE_scale_E
  have hh_pos_mesh : β < 0 → 0 < C₁ + 1 →
      |β| * (C₁ + 1) ^ (q - 1) * h ^ (2 - q) ≤ (2 : ℝ) ^ q := by
    intro hβ _
    have hden_pos : 0 < |β| * (C₁ + 1) ^ (q - 1) + 1 := by positivity
    have hquot_pos : 0 < (2 : ℝ) ^ q / (|β| * (C₁ + 1) ^ (q - 1) + 1) := by positivity
    have h1 : h ^ (2 - q) ≤ h_pos_bd ^ (2 - q) :=
      Real.rpow_le_rpow hh.le hh_pos_le h2q_pos.le
    have h2 : h_pos_bd ^ (2 - q) = (2 : ℝ) ^ q / (|β| * (C₁ + 1) ^ (q - 1) + 1) := by
      rw [hh_pos_bd_def, ← Real.rpow_mul hquot_pos.le, one_div_mul_cancel h2q_pos.ne',
        Real.rpow_one]
    have h3 : (|β| * (C₁ + 1) ^ (q - 1) + 1) * h ^ (2 - q) ≤ (2 : ℝ) ^ q :=
      (le_div_iff₀' hden_pos).mp (h1.trans_eq h2)
    have h4 : 0 ≤ h ^ (2 - q) := Real.rpow_nonneg hh.le _
    linarith only [h3, h4, hβ]
  have hh_pec_mesh : |β| * q * (C₁ + 1) ^ (q - 1) * h ^ (2 - q) ≤ 2 := by
    have hden_pos : 0 < |β| * q * (C₁ + 1) ^ (q - 1) + 1 := by positivity
    have hquot_pos : 0 < 2 / (|β| * q * (C₁ + 1) ^ (q - 1) + 1) := by positivity
    have h1 : h ^ (2 - q) ≤ h_pec_bd ^ (2 - q) :=
      Real.rpow_le_rpow hh.le hh_pec_le h2q_pos.le
    have h2 : h_pec_bd ^ (2 - q) = 2 / (|β| * q * (C₁ + 1) ^ (q - 1) + 1) := by
      rw [hh_pec_bd_def, ← Real.rpow_mul hquot_pos.le, one_div_mul_cancel h2q_pos.ne',
        Real.rpow_one]
    have h3 : (|β| * q * (C₁ + 1) ^ (q - 1) + 1) * h ^ (2 - q) ≤ 2 :=
      (le_div_iff₀' hden_pos).mp (h1.trans_eq h2)
    have h4 : 0 ≤ h ^ (2 - q) := Real.rpow_nonneg hh.le _
    linarith only [h3, h4]
  let e : ℕ → ℤ → ℝ := fun n i ↦ V n i - v ((i : ℝ) * h) ((n : ℝ) * τ)
  intro m hm
  induction m with
  | zero =>
    intro n hn i hi
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    have hV0_cases : V 0 i =
        if i = -(I : ℤ) then ψ_left 0 else if i = (I : ℤ) then ψ_right 0 else
          if -(I : ℤ) < i ∧ i < (I : ℤ) then φ i else 0 := by
      rw [← hV_def, eulerEvolutionV_zero]
    refine ⟨?_, ?_⟩
    · rw [hV0_cases]
      split_ifs
      · exact hψ_left_nn 0 hm
      · exact hψ_right_nn 0 hm
      · exact hφ_nonneg i hi
      · exact le_rfl
    · have h0_err : |V 0 i - v ((i : ℝ) * h) (((0 : ℕ) : ℝ) * τ)| ≤ E := by
        rw [hV0_cases]
        rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
        by_cases hnegI : i = -(I : ℤ)
        · subst hnegI
          simp only [↓reduceIte, Nat.cast_zero, zero_mul, Int.cast_neg]
          have hnegL : -((I : ℤ) : ℝ) * h = -L := by rw [hL_eq]; push_cast; ring
          rw [hnegL]
          have h1 : |ψ_left 0 - v (-L) 0| ≤ ε₂ := by simpa using hnod_left 0 hm
          have h2 : ε₂ ≤ E := by
            dsimp [E]; linarith only [hε₁, mul_nonneg hC₅ (sq_nonneg h)]
          linarith only [h1, h2]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnegI]
          by_cases hposI : i = (I : ℤ)
          · subst hposI
            simp only [↓reduceIte, Nat.cast_zero, zero_mul]
            have hposL : ((I : ℤ) : ℝ) * h = L := by rw [hL_eq]; norm_cast
            rw [hposL]
            have h1 : |ψ_right 0 - v L 0| ≤ ε₂ := by simpa using hnod_right 0 hm
            have h2 : ε₂ ≤ E := by
              dsimp [E]; linarith only [hε₁, mul_nonneg hC₅ (sq_nonneg h)]
            linarith only [h1, h2]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hposI]
            have hint : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hint h]
            have h1 : |φ i - v ((i : ℝ) * h) (((0 : ℕ) : ℝ) * τ)| ≤ ε₁ := by
              simpa using hnod_init i hi
            have h2 : ε₁ ≤ E := by
              dsimp [E]; linarith only [hε₂, mul_nonneg hC₅ (sq_nonneg h)]
            linarith only [h1, h2]
      have h3 : E ≤ flatBarrierFun A E (((0 : ℕ) : ℝ) * τ) := by
        rw [flatBarrierFun_apply]
        simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, le_rfl]
      linarith only [h0_err, h3]
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have hprev := ih hm_le
    have hVm_sup : gridSupNorm I (V m) ≤ C₁ + 1 := by
      rw [gridSupNorm_le_iff]
      intro i hi
      obtain ⟨_, he_bd⟩ := hprev m le_rfl i hi
      have hZ_le : flatBarrierFun A E ((m : ℝ) * τ) ≤ 3 / 4 := by
        have hZ_eq : flatBarrierFun A E ((m : ℝ) * τ) = Z m i := by rw [← hZ_def]
        rw [hZ_eq]
        exact hZ_lt1 m hm_le i
      have hx_mem : (i : ℝ) * h ∈ Set.Icc (-L) L := by
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        have h1' : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
        have h2' : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast h2
        rw [hL_eq]; constructor <;> nlinarith only [h1', h2', hh]
      have htm_mem : (m : ℝ) * τ ∈ Set.Icc 0 T₀ :=
        ⟨mul_nonneg (Nat.cast_nonneg m) hτ.le,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) hτ.le).trans hNT₀⟩
      have hv_le : |v ((i : ℝ) * h) ((m : ℝ) * τ)| ≤ C₁ :=
        (hvx_bd ((m : ℝ) * τ) htm_mem).1 ((i : ℝ) * h) hx_mem
      have htri : |V m i| ≤ |e m i| + |v ((i : ℝ) * h) ((m : ℝ) * τ)| := by
        simpa [e] using abs_add_le (e m i) (v ((i : ℝ) * h) ((m : ℝ) * τ))
      linarith only [htri, he_bd, hZ_le, hv_le]
    have hpos_succ : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V (m + 1) i := by
      rw [← hV_def, eulerEvolutionV_succ]
      exact eulerStepV_nonneg hh hτ.le hcfl hq1 (hψ_left_nn (m + 1) hm) (hψ_right_nn (m + 1) hm)
        (fun i hi ↦ by rw [hV_def]; exact (hprev m le_rfl i hi).1)
        (by rw [hV_def]; exact hVm_sup) hh_pos_mesh
    have hpos_all : ∀ n ≤ m + 1, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V n i := by
      intro n hn i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hn) with hlt | rfl
      · exact (hprev n (Nat.le_of_lt_succ hlt) i hi).1
      · exact hpos_succ i hi
    let b : ℕ → ℤ → ℝ := fun n i ↦
      if n ≤ m then
        let u_d := V n i
        let u_c := v ((i : ℝ) * h) ((n : ℝ) * τ)
        if u_d = u_c then 0 else (u_d ^ p - u_c ^ p) / (u_d - u_c)
      else 0
    let c : ℕ → ℤ → ℝ := fun n i ↦
      if n ≤ m ∧ -(I : ℤ) + 1 ≤ i ∧ i ≤ (I : ℤ) - 1 then
        let g_d := centralDiffX h (V n) i
        let g_c := centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i
        if g_d = g_c then 0 else β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c)
      else 0
    have hb_bd : ∀ n < m + 1, ∀ i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
        0 ≤ b n i ∧ b n i ≤ B_val := by
      intro n hn i hi
      have hnm : n ≤ m := Nat.lt_succ_iff.mp hn
      dsimp only [b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h]
      set u_d := V n i
      set u_c := v ((i : ℝ) * h) ((n : ℝ) * τ)
      split_ifs with heq
      · exact ⟨le_rfl, hB_nn⟩
      · have hi_full : i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ) := by
          rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_mem : (i : ℝ) * h ∈ Set.Icc (-L) L := by
          rcases Finset.mem_Icc.mp hi_full with ⟨h1, h2⟩
          have h1' : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
          have h2' : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast h2
          rw [hL_eq]; constructor <;> nlinarith only [h1', h2', hh]
        have ht_mem : (n : ℝ) * τ ∈ Set.Icc 0 T₀ :=
          ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnm.trans hm_le)) hτ.le).trans hNT₀⟩
        have hud0 : 0 ≤ u_d := (hprev n hnm i hi_full).1
        have huc0 : 0 ≤ u_c := hv.nonneg _ hx_mem _ ht_mem
        have huc_bd : |u_c| ≤ C₁ := (hvx_bd _ ht_mem).1 _ hx_mem
        have huc_le : u_c ≤ C₁ + 1 := by linarith only [(abs_le.mp huc_bd).2]
        have he_bd : |u_d - u_c| ≤ 1 := by
          have hZ_eq : flatBarrierFun A E ((n : ℝ) * τ) = Z n i := by rw [← hZ_def]
          have h1 := (hprev n hnm i hi_full).2
          rw [hZ_eq] at h1
          exact h1.trans ((hZ_lt1 n (hnm.trans hm_le) i).trans (by norm_num))
        have hud_le : u_d ≤ C₁ + 1 := by
          have hdiff : u_d - u_c ≤ 1 := (abs_le.mp he_bd).2
          linarith only [hdiff, (abs_le.mp huc_bd).2]
        have hnonneg : 0 ≤ (u_d ^ p - u_c ^ p) / (u_d - u_c) := by
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · exact div_nonneg_of_nonpos
              (sub_nonpos.mpr (Real.rpow_le_rpow hud0 hlt.le hp_pos.le))
              (sub_nonpos.mpr hlt.le)
          · exact div_nonneg
              (sub_nonneg.mpr (Real.rpow_le_rpow huc0 hgt.le hp_pos.le))
              (sub_nonneg.mpr hgt.le)
        have hlip := rpow_sub_rpow_le_of_nonneg hp.le hud0 hud_le huc0 huc_le
        have habs_quot : |(u_d ^ p - u_c ^ p) / (u_d - u_c)| ≤ B_val := by
          rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq)), hB_val_def]
          exact hlip
        exact ⟨hnonneg, (abs_le.mp habs_quot).2⟩
    have hc_cfl : ∀ n < m + 1, h * gridSupNorm I (c n) ≤ 2 := by
      intro n hn
      have hnm : n ≤ m := Nat.lt_succ_iff.mp hn
      have hsup : h * gridSupNorm I (c n) ≤ 2 := by
        have hle : gridSupNorm I (c n) ≤ 2 / h := by
          rw [gridSupNorm_le_iff]
          intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
          by_cases hleft : i = -(I : ℤ)
          · dsimp only [c]
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, abs_zero]
            exact div_nonneg zero_le_two hh.le
          · by_cases hright : i = (I : ℤ)
            · dsimp only [c]
              rw [ite_eq_right_iff.mpr fun h ↦ by omega, abs_zero]
              exact div_nonneg zero_le_two hh.le
            · have hi_int : i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              set g_d := centralDiffX h (V n) i
              set g_c := centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i
              have hc_val : c n i =
                  if g_d = g_c then 0 else β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c) := by
                dsimp only [c]
                exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnm, by omega, by omega⟩ h
              rw [hc_val]
              by_cases heq : g_d = g_c
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, abs_zero]
                exact div_nonneg zero_le_two hh.le
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
                have htm_mem : (n : ℝ) * τ ∈ Set.Icc 0 T₀ :=
                  ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
                    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnm.trans hm_le)) hτ.le).trans
                      hNT₀⟩
                have hgc_bd : |g_c| ≤ C₁ :=
                  centralDiffX_cont_bound hh hL_eq hv htm_mem (hvx_bd _ htm_mem).2 hi_int
                have hdiff_le : |g_d - g_c| ≤ 1 / h := by
                  have h2h : 0 < 2 * h := mul_pos two_pos hh
                  have he_p : |e n (i + 1)| ≤ 1 := by
                    have h1 := (hprev n hnm (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
                    have hZ_eq : flatBarrierFun A E ((n : ℝ) * τ) = Z n (i + 1) := by
                      rw [← hZ_def]
                    rw [hZ_eq] at h1
                    exact h1.trans ((hZ_lt1 n (hnm.trans hm_le) (i + 1)).trans (by norm_num))
                  have he_m : |e n (i - 1)| ≤ 1 := by
                    have h1 := (hprev n hnm (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
                    have hZ_eq : flatBarrierFun A E ((n : ℝ) * τ) = Z n (i - 1) := by
                      rw [← hZ_def]
                    rw [hZ_eq] at h1
                    exact h1.trans ((hZ_lt1 n (hnm.trans hm_le) (i - 1)).trans (by norm_num))
                  have heq_d : g_d - g_c = (e n (i + 1) - e n (i - 1)) / (2 * h) := by
                    simp only [g_d, g_c, centralDiffX_apply, e]
                    ring
                  rw [heq_d, abs_div, abs_of_pos h2h, div_le_div_iff₀ h2h hh]
                  have habs_sub : |e n (i + 1) - e n (i - 1)| ≤ |e n (i + 1)| + |e n (i - 1)| :=
                    abs_sub _ _
                  nlinarith only [habs_sub, he_p, he_m, hh]
                set B_h : ℝ := (C₁ + 1) / h
                have hC1_h : C₁ + 1 / h ≤ B_h := by
                  dsimp [B_h]
                  rw [add_div, add_le_add_iff_right, le_div_iff₀ hh]
                  have : C₁ * h ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hh_le1 hC₁
                  linarith only [this]
                have hgc_le : |g_c| ≤ B_h := by
                  have : 0 ≤ 1 / h := div_nonneg zero_le_one hh.le
                  linarith only [hgc_bd, hC1_h, this]
                have hgd_le : |g_d| ≤ B_h := by
                  have htri : |g_d| ≤ |g_d - g_c| + |g_c| := by
                    simpa using abs_add_le (g_d - g_c) g_c
                  linarith only [htri, hdiff_le, hgc_bd, hC1_h]
                have hlip := abs_rpow_sub_abs_rpow_le hq1 hgd_le hgc_le
                have hquot : |β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c)| ≤
                    |β| * q * B_h ^ (q - 1) := by
                  rw [abs_div, abs_mul, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))]
                  calc
                    |β| * |(|g_d| ^ q - |g_c| ^ q)|
                        ≤ |β| * (q * B_h ^ (q - 1) * |g_d - g_c|) :=
                          mul_le_mul_of_nonneg_left hlip (abs_nonneg β)
                    _ = |β| * q * B_h ^ (q - 1) * |g_d - g_c| := by ring
                have hpow_eq : h * B_h ^ (q - 1) = (C₁ + 1) ^ (q - 1) * h ^ (2 - q) := by
                  dsimp [B_h]
                  rw [Real.div_rpow (by positivity) hh.le]
                  have hhh : h / h ^ (q - 1) = h ^ (2 - q) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg hh.le]
                    nth_rw 1 [← Real.rpow_one h]
                    rw [← Real.rpow_add hh]
                    congr 1; ring
                  calc
                    h * ((C₁ + 1) ^ (q - 1) / h ^ (q - 1))
                        = (C₁ + 1) ^ (q - 1) * (h / h ^ (q - 1)) := by ring
                    _ = (C₁ + 1) ^ (q - 1) * h ^ (2 - q) := by rw [hhh]
                have hmul_le : h * |β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c)| ≤ 2 := by
                  calc
                    h * |β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c)|
                        ≤ h * (|β| * q * B_h ^ (q - 1)) :=
                          mul_le_mul_of_nonneg_left hquot hh.le
                    _ = |β| * q * (h * B_h ^ (q - 1)) := by ring
                    _ = |β| * q * (C₁ + 1) ^ (q - 1) * h ^ (2 - q) := by rw [hpow_eq]; ring
                    _ ≤ 2 := hh_pec_mesh
                exact (le_div_iff₀' hh).mpr hmul_le
        exact (le_div_iff₀' hh).mp hle
      exact hsup
    have hsuper_both : ∀ n < m + 1, ∀ i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
        |forwardTimeDiff τ e n i - centralDiffX2 h (e n) i -
          b n i * e n i - c n i * centralDiffX h (e n) i| ≤
        forwardTimeDiff τ Z n i - centralDiffX2 h (Z n) i -
          b n i * Z n i - c n i * centralDiffX h (Z n) i := by
      intro n hn i hi
      have hnm : n ≤ m := Nat.lt_succ_iff.mp hn
      rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
      have hint : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
      have hV_nn : 0 ≤ V n i := (hprev n hnm i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      have hV_eq : forwardTimeDiff τ V n i =
          centralDiffX2 h (V n) i +
            (|V n i| ^ (p - 1) * V n i + β * |centralDiffX h (V n) i| ^ q) := by
        rw [← hV_def]
        simpa only [gradientHeatReaction_apply] using
          forwardTimeDiff_eulerEvolutionV_interior hτ.ne' φ ψ_left ψ_right n hint
      have hp_prod : |V n i| ^ (p - 1) * V n i = (V n i) ^ p := by
        rw [abs_of_nonneg hV_nn]
        by_cases hv0 : V n i = 0
        · rw [hv0]; simp [hp_pos.ne']
        · have hvn_pos : 0 < V n i := lt_of_le_of_ne hV_nn (Ne.symm hv0)
          nth_rw 2 [← Real.rpow_one (V n i)]
          rw [← Real.rpow_add hvn_pos]; congr 1; ring
      have hvp_prod : |v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) *
          v ((i : ℝ) * h) ((n : ℝ) * τ) = (v ((i : ℝ) * h) ((n : ℝ) * τ)) ^ p := by
        have hx_mem : (i : ℝ) * h ∈ Set.Icc (-L) L := by
          have h1' : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : -(I : ℤ) ≤ i)
          have h2' : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast (by omega : i ≤ (I : ℤ))
          rw [hL_eq]; constructor <;> nlinarith only [h1', h2', hh]
        have ht_mem : (n : ℝ) * τ ∈ Set.Icc 0 T₀ :=
          ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hnm.trans hm_le)) hτ.le).trans hNT₀⟩
        have hv_nn := hv.nonneg _ hx_mem _ ht_mem
        rw [abs_of_nonneg hv_nn]
        by_cases hv0 : v ((i : ℝ) * h) ((n : ℝ) * τ) = 0
        · rw [hv0]; simp [hp_pos.ne']
        · have hv_pos : 0 < v ((i : ℝ) * h) ((n : ℝ) * τ) := lt_of_le_of_ne hv_nn (Ne.symm hv0)
          nth_rw 2 [← Real.rpow_one (v ((i : ℝ) * h) ((n : ℝ) * τ))]
          rw [← Real.rpow_add hv_pos]; congr 1; ring
      have hb_eq : (V n i) ^ p - (v ((i : ℝ) * h) ((n : ℝ) * τ)) ^ p = b n i * e n i := by
        set u_d := V n i
        set u_c := v ((i : ℝ) * h) ((n : ℝ) * τ)
        have hb_val : b n i = if u_d = u_c then 0 else (u_d ^ p - u_c ^ p) / (u_d - u_c) := by
          dsimp only [b]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hnm h
        rw [hb_val]
        dsimp only [e]
        by_cases heq : u_d = u_c
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
          exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm
      have hc_eq : β * |centralDiffX h (V n) i| ^ q -
          β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q =
          c n i * centralDiffX h (e n) i := by
        have hlin_cd : centralDiffX h (e n) i =
            centralDiffX h (V n) i -
              centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i :=
          centralDiffX_sub h (V n) (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i
        rw [hlin_cd]
        set g_d := centralDiffX h (V n) i
        set g_c := centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i
        have hc_val : c n i =
            if g_d = g_c then 0 else β * (|g_d| ^ q - |g_c| ^ q) / (g_d - g_c) := by
          dsimp only [c]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnm, hi_lo, hi_hi⟩ h
        rw [hc_val]
        by_cases heq : g_d = g_c
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, ← mul_sub]
          exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm
      have hlin_dt : forwardTimeDiff τ e n i =
          forwardTimeDiff τ V n i -
            forwardTimeDiff τ (fun r j ↦ v ((j : ℝ) * h) ((r : ℝ) * τ)) n i :=
        forwardTimeDiff_sub τ V (fun r j ↦ v ((j : ℝ) * h) ((r : ℝ) * τ)) n i
      have hlin_dx2 : centralDiffX2 h (e n) i =
          centralDiffX2 h (V n) i -
            centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i :=
        centralDiffX2_sub h (V n) (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i
      have herr_id : forwardTimeDiff τ e n i - centralDiffX2 h (e n) i -
          b n i * e n i - c n i * centralDiffX h (e n) i =
          -(forwardTimeDiff τ (fun r j ↦ v ((j : ℝ) * h) ((r : ℝ) * τ)) n i -
            centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i -
            (|v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) * v ((i : ℝ) * h) ((n : ℝ) * τ) +
              β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q)) := by
        linarith only [hV_eq, hp_prod, hvp_prod, hb_eq, hc_eq, hlin_dt, hlin_dx2]
      have hA_ge : B_val + 1 ≤ A := by rw [hA_def]
      have hbar_i := flatBarrier_discrete_supersolution hE_nn hC₅ hCE hτ
        (hb_bd n hn i hi).1 (hb_bd n hn i hi).2 hA_ge (h := h) (c_ni := c n i) n i
      dsimp only at hbar_i
      have hZn : (fun _ : ℤ ↦ flatBarrierFun A E ((n : ℝ) * τ)) = Z n := congrFun hZ_def n
      have hZni : flatBarrierFun A E ((n : ℝ) * τ) = Z n i := congrFun hZn i
      rw [hZ_def, hZn, hZni] at hbar_i
      rw [herr_id, abs_neg]
      exact (hv_trunc n (hn.trans_le hm) i hi).trans hbar_i
    have hinit_Z : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), |e 0 i| ≤ Z 0 i := by
      intro i hi
      have hZ_eq : flatBarrierFun A E (((0 : ℕ) : ℝ) * τ) = Z 0 i := by rw [← hZ_def]
      simpa only [e, hZ_eq] using (hprev 0 (Nat.zero_le m) i hi).2
    have hbdry_left_Z : ∀ n ≤ m + 1, |e n (-(I : ℤ))| ≤ Z n (-(I : ℤ)) := by
      intro n hn
      have hVI : V n (-(I : ℤ)) = ψ_left n := by
        rw [← hV_def, eulerEvolutionV_left]
      have hLI : ((-(I : ℤ) : ℤ) : ℝ) * h = -L := by
        rw [hL_eq]; push_cast; ring
      have hZ_eq : flatBarrierFun A E ((n : ℝ) * τ) = Z n (-(I : ℤ)) := by
        rw [← hZ_def]
      dsimp [e]; rw [hVI, hLI]
      have h1 := hnod_left n (hn.trans hm)
      have h2 : ε₂ ≤ E := by
        dsimp [E]; linarith only [hε₁, mul_nonneg hC₅ (sq_nonneg h)]
      have h3 : E ≤ flatBarrierFun A E ((n : ℝ) * τ) := by
        rw [flatBarrierFun_apply]
        have h1exp : 1 ≤ Real.exp (A * ((n : ℝ) * τ)) := Real.one_le_exp (by positivity)
        have hmul := mul_le_mul_of_nonneg_left h1exp hE_nn
        simpa only [mul_one] using hmul
      rw [← hZ_eq]
      linarith only [h1, h2, h3]
    have hbdry_right_Z : ∀ n ≤ m + 1, |e n (I : ℤ)| ≤ Z n (I : ℤ) := by
      intro n hn
      have hVI : V n (I : ℤ) = ψ_right n := by
        rw [← hV_def, eulerEvolutionV_right hI]
      have hLI : ((I : ℤ) : ℝ) * h = L := by rw [hL_eq]; norm_cast
      have hZ_eq : flatBarrierFun A E ((n : ℝ) * τ) = Z n (I : ℤ) := by
        rw [← hZ_def]
      dsimp [e]; rw [hVI, hLI]
      have h1 := hnod_right n (hn.trans hm)
      have h2 : ε₂ ≤ E := by
        dsimp [E]; linarith only [hε₁, mul_nonneg hC₅ (sq_nonneg h)]
      have h3 : E ≤ flatBarrierFun A E ((n : ℝ) * τ) := by
        rw [flatBarrierFun_apply]
        have h1exp : 1 ≤ Real.exp (A * ((n : ℝ) * τ)) := Real.one_le_exp (by positivity)
        have hmul := mul_le_mul_of_nonneg_left h1exp hE_nn
        simpa only [mul_one] using hmul
      rw [← hZ_eq]
      linarith only [h1, h2, h3]
    have hdiff_plus :
        ∀ n ≤ m + 1, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ Z n i - e n i := by
      refine fullGrid_nonneg_of_discrete_supersolution hI hh hτ hcfl
        (fun n hn i hi ↦ (hb_bd n hn i hi).1) hc_cfl (fun n hn i hi ↦ ?_)
        (fun i hi ↦ sub_nonneg.mpr ((abs_le.mp (hinit_Z i hi)).2))
        (fun n hn ↦ sub_nonneg.mpr ((abs_le.mp (hbdry_left_Z n hn)).2))
        (fun n hn ↦ sub_nonneg.mpr ((abs_le.mp (hbdry_right_Z n hn)).2))
      have h1 := (abs_le.mp (hsuper_both n hn i hi)).2
      rw [forwardTimeDiff_sub τ Z e n i, centralDiffX2_sub h (Z n) (e n) i,
        centralDiffX_sub h (Z n) (e n) i]
      linarith only [h1]
    have hdiff_minus :
        ∀ n ≤ m + 1, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ Z n i + e n i := by
      refine fullGrid_nonneg_of_discrete_supersolution hI hh hτ hcfl
        (fun n hn i hi ↦ (hb_bd n hn i hi).1) hc_cfl (fun n hn i hi ↦ ?_)
        (fun i hi ↦ by linarith only [(abs_le.mp (hinit_Z i hi)).1])
        (fun n hn ↦ by linarith only [(abs_le.mp (hbdry_left_Z n hn)).1])
        (fun n hn ↦ by linarith only [(abs_le.mp (hbdry_right_Z n hn)).1])
      have h1 := (abs_le.mp (hsuper_both n hn i hi)).1
      have hlin_ft : forwardTimeDiff τ (fun r j ↦ Z r j + e r j) n i =
          forwardTimeDiff τ Z n i + forwardTimeDiff τ e n i := by
        simp only [forwardTimeDiff_apply]; ring
      have hlin_dx2 : centralDiffX2 h (fun j ↦ Z n j + e n j) i =
          centralDiffX2 h (Z n) i + centralDiffX2 h (e n) i := by
        simp only [centralDiffX2_apply]; ring
      have hlin_dx : centralDiffX h (fun j ↦ Z n j + e n j) i =
          centralDiffX h (Z n) i + centralDiffX h (e n) i := by
        simp only [centralDiffX_apply]; ring
      rw [hlin_ft, hlin_dx2, hlin_dx]
      linarith only [h1]
    intro n hn i hi
    refine ⟨hpos_all n hn i hi, ?_⟩
    have hm_i : 0 ≤ Z n i + e n i := hdiff_minus n hn i hi
    have hp_i : 0 ≤ Z n i - e n i := hdiff_plus n hn i hi
    have habs : |e n i| ≤ Z n i := abs_le.mpr
      ⟨by linarith only [hm_i], by linarith only [hp_i]⟩
    simpa only [e, ← hZ_def] using habs

/-- **Uniform Proposition 2 across bounded time domains (full two-sided grid)**: the constants
`C_star > 0`, `h₀ ∈ (0, 1]`, and `c₀ > 0` depend only on `(p, q, β, T_max, C₁, C₂)` uniformly over
all `0 < L` and `0 < T₀ ≤ T_max` for `eulerEvolutionV`, without symmetry assumptions or
any `C_star * (ε₁ + ε₂ + h^2) ≤ h` condition. -/
theorem proposition_2_discrete_convergence_uniform {p q β T_max C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ (C_star h₀ c₀ : ℝ), 0 < C_star ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {L T₀ : ℝ} {v : ℝ → ℝ → ℝ},
        0 < L → 0 < T₀ → T₀ ≤ T_max →
        IsClassicalDirichletHeatSolution p q β L T₀ v →
        (∀ t ∈ Set.Icc 0 T₀,
          (∀ x ∈ Set.Icc (-L) L, |v x t| ≤ C₁) ∧
          (∀ x ∈ Set.Ioo (-L) L,
            |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
            |iteratedDeriv 2 (fun y ↦ v y t) x| ≤ C₁ ∧
            |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
            |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁)) →
        (∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
          |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂) →
        ∀ {I N : ℕ} {h τ ε₁ ε₂ : ℝ},
          1 ≤ I → 1 ≤ N → 0 < h → h ≤ h₀ → 0 < τ → τ ≤ h ^ 2 / 2 →
          L = (I : ℝ) * h → (N : ℝ) * τ ≤ T₀ →
          0 ≤ ε₁ → ε₁ ≤ c₀ → 0 ≤ ε₂ → ε₂ ≤ c₀ →
          ∀ {φ : ℤ → ℝ} {ψ_left ψ_right : ℕ → ℝ},
            (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i) →
            (∀ n ≤ N, 0 ≤ ψ_left n) →
            (∀ n ≤ N, 0 ≤ ψ_right n) →
            (∀ x ∈ Set.Icc (-L) L, |spatialInterp I h φ x - v x 0| ≤ ε₁) →
            (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ_left t - v (-L) t| ≤ ε₂) →
            (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ_right t - v L t| ≤ ε₂) →
            let V := eulerEvolutionV I h τ p q β φ ψ_left ψ_right
            (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V n i) ∧
            (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
              |V n i - v ((i : ℝ) * h) ((n : ℝ) * τ)| ≤ C_star * (ε₁ + ε₂ + h ^ 2)) ∧
            (∀ n ≤ N, ∀ x ∈ Set.Icc (-L) L,
              |spatialInterp I h (V n) x - v x ((n : ℝ) * τ)| ≤
                C_star * (ε₁ + ε₂ + h ^ 2)) := by
  set B_grad : ℝ := 2 * C₁ + 2 with hB_grad_def
  set C₅ : ℝ := C₂ / 4 + C₁ / 12 + |β| * q * B_grad ^ (q - 1) * (C₁ / 6) with hC₅_def
  set B_val : ℝ := p * (C₁ + 1) ^ (p - 1) with hB_val_def
  set A : ℝ := B_val + 1 with hA_def
  have hC₅ : 0 ≤ C₅ := by dsimp [C₅, B_grad]; positivity
  have hB_val_nn : 0 ≤ B_val := by dsimp [B_val]; positivity
  have hA_pos : 0 < A := by dsimp [A]; linarith only [hB_val_nn]
  set E_scale : ℝ := Real.exp (A * T_max) with hE_scale_def
  have hE_scale_pos : 0 < E_scale := by rw [hE_scale_def]; positivity
  set c₀ : ℝ := 1 / (4 * E_scale) with hc₀_def
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  set C_star : ℝ := E_scale * max 1 C₅ + C₁ / 2 + 1 with hC_star_def
  have hC_star_pos : 0 < C_star := by
    have : 0 ≤ E_scale * max 1 C₅ :=
      mul_nonneg hE_scale_pos.le (le_trans zero_le_one (le_max_left 1 C₅))
    linarith only [hC_star_def, hC₁, this]
  set h_pos_bd : ℝ :=
    ((2 : ℝ) ^ q / (|β| * (C₁ + 1) ^ (q - 1) + 1)) ^ (1 / (2 - q)) with hh_pos_bd_def
  set h_pec_bd : ℝ :=
    (2 / (|β| * q * (C₁ + 1) ^ (q - 1) + 1)) ^ (1 / (2 - q)) with hh_pec_bd_def
  set h_trunc_bd : ℝ := 1 / Real.sqrt (4 * E_scale * C₅ + 1) with hh_trunc_bd_def
  have hh_pos_bd : 0 < h_pos_bd := by dsimp [h_pos_bd]; positivity
  have hh_pec_bd : 0 < h_pec_bd := by dsimp [h_pec_bd]; positivity
  have hh_trunc_bd : 0 < h_trunc_bd := by dsimp [h_trunc_bd]; positivity
  set h₀ : ℝ := min 1 (min h_pos_bd (min h_pec_bd h_trunc_bd)) with hh₀_def
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min hh_pos_bd (lt_min hh_pec_bd hh_trunc_bd))
  refine ⟨C_star, h₀, c₀, hC_star_pos, hh₀_pos, min_le_left _ _, hc₀_pos, ?_⟩
  intro L T₀ v _hL _hT₀ hT₀_le hv hvx_bd hvt_bd I N h τ ε₁ ε₂
    hI hN hh hh₀ hτ hcfl hL_eq hNT₀ hε₁ hε₁_le hε₂ hε₂_le φ ψ_left ψ_right
    hφ_nonneg hψ_left_nn hψ_right_nn hφ_err hψ_left_err hψ_right_err V
  have hh_le1 : h ≤ 1 := hh₀.trans (min_le_left _ _)
  have hh_pos_le : h ≤ h_pos_bd := hh₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_pec_le : h ≤ h_pec_bd :=
    hh₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_trunc_le : h ≤ h_trunc_bd :=
    hh₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hnod_init : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), |φ i - v ((i : ℝ) * h) 0| ≤ ε₁ := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    have hx_mem : (i : ℝ) * h ∈ Set.Icc (-L) L := by
      have h1' : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_lo
      have h2' : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast hi_hi
      rw [hL_eq]; constructor <;> nlinarith only [h1', h2', hh]
    rw [← spatialInterp_node_eq hI hh φ hi]
    exact hφ_err ((i : ℝ) * h) hx_mem
  have hnod_left : ∀ n ≤ N, |ψ_left n - v (-L) ((n : ℝ) * τ)| ≤ ε₂ := by
    intro n hn
    have ht_mem : (n : ℝ) * τ ∈ Set.Icc 0 ((N : ℝ) * τ) :=
      ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le⟩
    rw [← temporalInterp_node_eq hN hτ ψ_left hn]
    exact hψ_left_err ((n : ℝ) * τ) ht_mem
  have hnod_right : ∀ n ≤ N, |ψ_right n - v L ((n : ℝ) * τ)| ≤ ε₂ := by
    intro n hn
    have ht_mem : (n : ℝ) * τ ∈ Set.Icc 0 ((N : ℝ) * τ) :=
      ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le⟩
    rw [← temporalInterp_node_eq hN hτ ψ_right hn]
    exact hψ_right_err ((n : ℝ) * τ) ht_mem
  have hv_trunc : ∀ n < N, ∀ i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
      |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i -
        (|v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) * v ((i : ℝ) * h) ((n : ℝ) * τ) +
          β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q)| ≤
        C₅ * h ^ 2 :=
    fun n hn i hi ↦ fullGrid_truncation_error_bound hq1 hC₁ hC₂ le_rfl hh hh_le1 hτ hcfl
      hL_eq hNT₀ hv
      (fun t ht x hx ↦
        let hx_bd := (hvx_bd t ht).2 x hx
        ⟨hx_bd.1, hx_bd.2.2.1, hx_bd.2.2.2⟩)
      hvt_bd hn hi
  have hfinal := discrete_error_induction hp hq1 hq2 hT₀_le hC₁ hC₅
    hB_val_def hA_def hE_scale_def hh_pos_bd_def hh_pec_bd_def hh_trunc_bd_def
    hI hh hh_le1 hh_pos_le hh_pec_le hh_trunc_le hτ hcfl hL_eq hNT₀
    hε₁ (by rwa [← hc₀_def]) hε₂ (by rwa [← hc₀_def]) hv
    (fun t ht ↦ ⟨(hvx_bd t ht).1, fun x hx ↦ ((hvx_bd t ht).2 x hx).1⟩)
    hφ_nonneg hψ_left_nn hψ_right_nn hnod_init hnod_left hnod_right hv_trunc N le_rfl
  set E : ℝ := ε₁ + ε₂ + C₅ * h ^ 2 with hE_def
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hZ_upper : ∀ n ≤ N, flatBarrierFun A E ((n : ℝ) * τ) ≤ E_scale * E := by
    intro n hn
    rw [flatBarrierFun_apply]
    have ht_le : A * ((n : ℝ) * τ) ≤ A * T_max := by
      have : (n : ℝ) * τ ≤ T_max :=
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hNT₀).trans hT₀_le
      exact mul_le_mul_of_nonneg_left this hA_pos.le
    have hexp_le : Real.exp (A * ((n : ℝ) * τ)) ≤ E_scale := by
      rw [hE_scale_def]
      exact Real.exp_le_exp.mpr ht_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hexp_le hE_nn
  have hE_scale_le : E_scale * E ≤ E_scale * max 1 C₅ * (ε₁ + ε₂ + h ^ 2) := by
    have hE_le : E ≤ max 1 C₅ * (ε₁ + ε₂ + h ^ 2) := by
      have h1 : ε₁ + ε₂ ≤ max 1 C₅ * (ε₁ + ε₂) :=
        le_mul_of_one_le_left (add_nonneg hε₁ hε₂) (le_max_left 1 C₅)
      have h2 : C₅ * h ^ 2 ≤ max 1 C₅ * h ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C₅) (sq_nonneg h)
      have heq : max 1 C₅ * (ε₁ + ε₂ + h ^ 2) = max 1 C₅ * (ε₁ + ε₂) + max 1 C₅ * h ^ 2 := by
        ring
      dsimp [E]
      linarith only [h1, h2, heq]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE_le hE_scale_pos.le
  have hEE_le_Cstar : E_scale * E ≤ C_star * (ε₁ + ε₂ + h ^ 2) := by
    have hrem : 0 ≤ (C₁ / 2 + 1) * (ε₁ + ε₂ + h ^ 2) := by positivity
    have heq : C_star * (ε₁ + ε₂ + h ^ 2) =
        E_scale * max 1 C₅ * (ε₁ + ε₂ + h ^ 2) + (C₁ / 2 + 1) * (ε₁ + ε₂ + h ^ 2) := by
      rw [hC_star_def]; ring
    linarith only [hE_scale_le, hrem, heq]
  refine ⟨fun n hn i hi ↦ (hfinal n hn i hi).1, fun n hn i hi ↦ ?_, fun n hn x hx ↦ ?_⟩
  · exact ((hfinal n hn i hi).2.trans (hZ_upper n hn)).trans hEE_le_Cstar
  · have htn_mem : (n : ℝ) * τ ∈ Set.Icc 0 T₀ :=
      ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans hNT₀⟩
    have hsp := spatialInterp_sub_le (I := I) (h := h) (L := L) (M_xx := C₁)
      (ε := E_scale * E) hI hh hL_eq ((hv.contDiff_x _ htn_mem).of_le (by decide))
      (fun y hy ↦ ((hvx_bd _ htn_mem).2 y hy).2.1)
      (fun i hi ↦ (hfinal n hn i (Finset.mem_Icc.mpr hi)).2.trans (hZ_upper n hn)) hx
    have hmul1 : (C₁ / 2) * h ^ 2 ≤ (C₁ / 2) * (ε₁ + ε₂ + h ^ 2) := by
      have : h ^ 2 ≤ ε₁ + ε₂ + h ^ 2 := by linarith only [hε₁, hε₂]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1_nn : 0 ≤ 1 * (ε₁ + ε₂ + h ^ 2) := by positivity
    have heq : C_star * (ε₁ + ε₂ + h ^ 2) =
        E_scale * max 1 C₅ * (ε₁ + ε₂ + h ^ 2) + (C₁ / 2) * (ε₁ + ε₂ + h ^ 2) +
          1 * (ε₁ + ε₂ + h ^ 2) := by
      rw [hC_star_def]; ring
    have heq1 : C₁ * h ^ 2 / 2 = (C₁ / 2) * h ^ 2 := by ring
    linarith only [hsp, hE_scale_le, hmul1, h1_nn, heq, heq1]

/-- **General non-symmetric Proposition 2 (`\label{prop:1}`, Remark 10, `Num14.tex` lines
467–478 & 494)**: let $p > 1$, $q \in [1, 2)$, $\beta \in \mathbb{R}$, $L > 0$, $T_0 > 0$, and let
$v \in C^{4, 2}([-L, L] \times [0, T_0])$ be a non-negative classical solution of
`\eqref{equ:sh1}` (without spatial symmetry). There exist constants $C_* > 0$, $h_0 \in (0, 1]$,
and $c_0 > 0$ such that for any grid $I \ge 1$, $N \ge 1$ with $h = L / I \le h_0$,
$0 < \tau \le h^2 / 2$, $N \tau \le T_0$, any $0 \le \epsilon_1, \epsilon_2 \le c_0$, and any
non-negative initial grid data $\boldsymbol{\phi}$ and non-negative two-sided boundary traces
$\psi_{\mathrm{left}}, \psi_{\mathrm{right}}$ satisfying
$\sup_{x \in [-L, L]} |\mathrm{spatialInterp}(I, h, \boldsymbol{\phi}, x) - v(x, 0)| \le
\epsilon_1$,
$\sup_{t \in [0, N \tau]} |\mathrm{temporalInterp}(N, \tau, \psi_{\mathrm{left}}, t) - v(-L, t)|
\le \epsilon_2$, and
$\sup_{t \in [0, N \tau]} |\mathrm{temporalInterp}(N, \tau, \psi_{\mathrm{right}}, t) - v(L, t)|
\le \epsilon_2$, the discrete solution
$\mathbf{V}_n = \mathrm{eulerEvolutionV}(I, h, \tau, p, q, \beta, \boldsymbol{\phi},
\psi_{\mathrm{left}}, \psi_{\mathrm{right}}, n)$
is non-negative and satisfies $O(\epsilon_1 + \epsilon_2 + h^2)$ nodal and spatial-interpolation
convergence for all $n \le N$. -/
theorem proposition_2_discrete_convergence_fullGrid {p q β L T₀ C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2) (hL : 0 < L) (hT₀ : 0 < T₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-L) L, |v x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-L) L,
        |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 2 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁))
    (hvt_bd : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
      |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂) :
    ∃ (C_star h₀ c₀ : ℝ), 0 < C_star ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {I N : ℕ} {h τ ε₁ ε₂ : ℝ},
        1 ≤ I → 1 ≤ N → 0 < h → h ≤ h₀ → 0 < τ → τ ≤ h ^ 2 / 2 →
        L = (I : ℝ) * h → (N : ℝ) * τ ≤ T₀ →
        0 ≤ ε₁ → ε₁ ≤ c₀ → 0 ≤ ε₂ → ε₂ ≤ c₀ →
        ∀ {φ : ℤ → ℝ} {ψ_left ψ_right : ℕ → ℝ},
          (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i) →
          (∀ n ≤ N, 0 ≤ ψ_left n) →
          (∀ n ≤ N, 0 ≤ ψ_right n) →
          (∀ x ∈ Set.Icc (-L) L, |spatialInterp I h φ x - v x 0| ≤ ε₁) →
          (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ_left t - v (-L) t| ≤ ε₂) →
          (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ_right t - v L t| ≤ ε₂) →
          let V := eulerEvolutionV I h τ p q β φ ψ_left ψ_right
          (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V n i) ∧
          (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
            |V n i - v ((i : ℝ) * h) ((n : ℝ) * τ)| ≤ C_star * (ε₁ + ε₂ + h ^ 2)) ∧
          (∀ n ≤ N, ∀ x ∈ Set.Icc (-L) L,
            |spatialInterp I h (V n) x - v x ((n : ℝ) * τ)| ≤
              C_star * (ε₁ + ε₂ + h ^ 2)) := by
  obtain ⟨C_star, h₀, c₀, hCs, hh₀, hh₀1, hc₀, hunif⟩ :=
    proposition_2_discrete_convergence_uniform (T_max := T₀) hp hq1 hq2 hC₁ hC₂
  exact ⟨C_star, h₀, c₀, hCs, hh₀, hh₀1, hc₀, hunif hL hT₀ le_rfl hv hvx_bd hvt_bd⟩

/-- **Proposition 2 (`\label{prop:1}`, `Num14.tex` lines 467–478, proof lines 543–607)**:
let $p > 1$, $q \in [1, 2)$, $\beta \in \mathbb{R}$, $L > 0$, $T_0 > 0$, and let
$v \in C^{4, 2}([-L, L] \times [0, T_0])$ be a non-negative even-in-$x$ classical solution of
`\eqref{equ:sh1}`. There exist constants $C_* > 0$, $h_0 \in (0, 1]$, and $c_0 > 0$ such that for
any grid $I \ge 1$, $N \ge 1$ with $h = L / I \le h_0$, $0 < \tau \le h^2 / 2$, $N \tau \le T_0$,
any $0 \le \epsilon_1, \epsilon_2 \le c_0$ (in particular whenever $\epsilon_1, \epsilon_2 = o(1)$),
any non-negative even initial grid data $\boldsymbol{\phi}$, and any non-negative boundary trace
$\psi$ satisfying
$\sup_{x \in [-L, L]} |\mathrm{spatialInterp}(I, h, \boldsymbol{\phi}, x) - v(x, 0)| \le
\epsilon_1$ and
$\sup_{t \in [0, N \tau]} |\mathrm{temporalInterp}(N, \tau, \psi, t) - v(L, t)| \le \epsilon_2$,
the symmetric discrete solution
$\mathbf{V}_n = \mathrm{eulerEvolutionSymV}(I, h, \tau, p, q, \beta, \boldsymbol{\phi}, \psi, n)$
satisfies:
1. $0 \le V_{i, n}$ for all $n \le N$ and $-I \le i \le I$ (Lemma 4),
2. $|V_{i, n} - v(x_i, t_n)| \le C_* (\epsilon_1 + \epsilon_2 + h^2)$ for all $n \le N$ and
   $-I \le i \le I$,
3. $\sup_{x \in [-L, L]} |\mathrm{spatialInterp}(I, h, \mathbf{V}_n, x) - v(x, t_n)| \le
   C_* (\epsilon_1 + \epsilon_2 + h^2)$ for all $n \le N$, and
4. `IsEvenGridVec I (V n)` for all $n \le N$ (Lemma 3). -/
theorem proposition_2_discrete_convergence {p q β L T₀ C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2) (hL : 0 < L) (hT₀ : 0 < T₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hv_even : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Icc 0 T₀, v (-x) t = v x t)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-L) L, |v x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-L) L,
        |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 2 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁))
    (hvt_bd : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
      |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂) :
    ∃ (C_star h₀ c₀ : ℝ), 0 < C_star ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < c₀ ∧
      ∀ {I N : ℕ} {h τ ε₁ ε₂ : ℝ},
        1 ≤ I → 1 ≤ N → 0 < h → h ≤ h₀ → 0 < τ → τ ≤ h ^ 2 / 2 →
        L = (I : ℝ) * h → (N : ℝ) * τ ≤ T₀ →
        0 ≤ ε₁ → ε₁ ≤ c₀ → 0 ≤ ε₂ → ε₂ ≤ c₀ →
        ∀ {φ : ℤ → ℝ} {ψ : ℕ → ℝ},
          IsEvenGridVec I φ →
          (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i) →
          (∀ n ≤ N, 0 ≤ ψ n) →
          (∀ x ∈ Set.Icc (-L) L, |spatialInterp I h φ x - v x 0| ≤ ε₁) →
          (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ t - v L t| ≤ ε₂) →
          let V := eulerEvolutionSymV I h τ p q β φ ψ
          (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V n i) ∧
          (∀ n ≤ N, ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ),
            |V n i - v ((i : ℝ) * h) ((n : ℝ) * τ)| ≤ C_star * (ε₁ + ε₂ + h ^ 2)) ∧
          (∀ n ≤ N, ∀ x ∈ Set.Icc (-L) L,
            |spatialInterp I h (V n) x - v x ((n : ℝ) * τ)| ≤
              C_star * (ε₁ + ε₂ + h ^ 2)) ∧
          (∀ n ≤ N, IsEvenGridVec I (V n)) := by
  obtain ⟨C_star, h₀, c₀, hCs, hh₀, hh₀1, hc₀, hfull⟩ :=
    proposition_2_discrete_convergence_fullGrid hp hq1 hq2 hL hT₀ hC₁ hC₂ hv hvx_bd hvt_bd
  refine ⟨C_star, h₀, c₀, hCs, hh₀, hh₀1, hc₀, ?_⟩
  intro I N h τ ε₁ ε₂ hI hN hh hh₀_le hτ hcfl hL_eq hNT₀ hε₁ hε₁_le hε₂ hε₂_le φ ψ
    hφ_even hφ_nonneg hψ_nonneg hφ_err hψ_err
  have hψ_left_err : ∀ t ∈ Set.Icc 0 ((N : ℝ) * τ),
      |temporalInterp N τ ψ t - v (-L) t| ≤ ε₂ := by
    intro t ht
    have ht0 : t ∈ Set.Icc 0 T₀ := ⟨ht.1, ht.2.trans hNT₀⟩
    have heven : v (-L) t = v L t :=
      hv_even L ⟨by linarith only [hL], le_rfl⟩ t ht0
    rw [heven]
    exact hψ_err t ht
  obtain ⟨hnn, hnod, hsp⟩ := hfull hI hN hh hh₀_le hτ hcfl hL_eq hNT₀ hε₁ hε₁_le hε₂ hε₂_le
    hφ_nonneg hψ_nonneg hψ_nonneg hφ_err hψ_left_err hψ_err
  refine ⟨?_, ?_, ?_, fun n _ ↦ ?_⟩
  · intro n hn i hi
    rw [eulerEvolutionSymV_def]
    exact hnn n hn i hi
  · intro n hn i hi
    rw [eulerEvolutionSymV_def]
    exact hnod n hn i hi
  · intro n hn x hx
    rw [eulerEvolutionSymV_def]
    exact hsp n hn x hx
  · exact isEvenGridVec_eulerEvolutionSymV hI h τ p q β hφ_even ψ n

/-- **Asymptotic convergence corollary of Proposition 2 (`\label{prop:1}`)**: whenever the
initial and boundary approximation errors satisfy $\epsilon_1(k), \epsilon_2(k) \to 0$ as the
mesh $h_k \to 0^+$ (with no $o(h)$ requirement), the discrete Euler trajectory is eventually
non-negative and converges uniformly on $[-L, L] \times \{0, \dots, N_k \tau_k\}$ at rate
$O(\epsilon_1(k) + \epsilon_2(k) + h_k^2) \to 0$. -/
theorem proposition_2_discrete_convergence_tendsto {p q β L T₀ C₁ C₂ : ℝ}
    (hp : 1 < p) (hq1 : 1 ≤ q) (hq2 : q < 2) (hL : 0 < L) (hT₀ : 0 < T₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hv_even : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Icc 0 T₀, v (-x) t = v x t)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀,
      (∀ x ∈ Set.Icc (-L) L, |v x t| ≤ C₁) ∧
      (∀ x ∈ Set.Ioo (-L) L,
        |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 2 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
        |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁))
    (hvt_bd : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
      |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂)
    {I N : ℕ → ℕ} {h τ ε₁ ε₂ : ℕ → ℝ} {φ : ℕ → ℤ → ℝ} {ψ : ℕ → ℕ → ℝ}
    (hI : ∀ k, 1 ≤ I k) (hN : ∀ k, 1 ≤ N k)
    (hh_pos : ∀ k, 0 < h k) (hτ_pos : ∀ k, 0 < τ k) (hcfl : ∀ k, τ k ≤ (h k) ^ 2 / 2)
    (hL_eq : ∀ k, L = ((I k : ℝ) * h k)) (hNT₀ : ∀ k, (N k : ℝ) * τ k ≤ T₀)
    (hε₁_nn : ∀ k, 0 ≤ ε₁ k) (hε₂_nn : ∀ k, 0 ≤ ε₂ k)
    (hφ_even : ∀ k, IsEvenGridVec (I k) (φ k))
    (hφ_nn : ∀ k, ∀ i ∈ Finset.Icc (-((I k : ℤ))) (I k : ℤ), 0 ≤ φ k i)
    (hψ_nn : ∀ k, ∀ n ≤ N k, 0 ≤ ψ k n)
    (hφ_err : ∀ k, ∀ x ∈ Set.Icc (-L) L, |spatialInterp (I k) (h k) (φ k) x - v x 0| ≤ ε₁ k)
    (hψ_err : ∀ k, ∀ t ∈ Set.Icc 0 ((N k : ℝ) * τ k),
      |temporalInterp (N k) (τ k) (ψ k) t - v L t| ≤ ε₂ k)
    (hh_tendsto : Tendsto h atTop (𝓝 0))
    (hε₁_tendsto : Tendsto ε₁ atTop (𝓝 0))
    (hε₂_tendsto : Tendsto ε₂ atTop (𝓝 0)) :
    ∃ C_star > 0,
      (∀ᶠ k in atTop,
        let V := eulerEvolutionSymV (I k) (h k) (τ k) p q β (φ k) (ψ k)
        (∀ n ≤ N k, ∀ i ∈ Finset.Icc (-((I k : ℤ))) (I k : ℤ), 0 ≤ V n i) ∧
        (∀ n ≤ N k, ∀ x ∈ Set.Icc (-L) L,
          |spatialInterp (I k) (h k) (V n) x - v x ((n : ℝ) * τ k)| ≤
            C_star * (ε₁ k + ε₂ k + (h k) ^ 2))) ∧
      Tendsto (fun k ↦ C_star * (ε₁ k + ε₂ k + (h k) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C_star, h₀, c₀, hCs, hh₀, _, hc₀, hprop⟩ :=
    proposition_2_discrete_convergence hp hq1 hq2 hL hT₀ hC₁ hC₂ hv hv_even hvx_bd hvt_bd
  have hfh : ∀ᶠ k in atTop, h k ≤ h₀ :=
    (hh_tendsto.eventually (eventually_le_nhds hh₀)).mono fun k hk ↦ hk
  have hfε₁ : ∀ᶠ k in atTop, ε₁ k ≤ c₀ :=
    (hε₁_tendsto.eventually (eventually_le_nhds hc₀)).mono fun k hk ↦ hk
  have hfε₂ : ∀ᶠ k in atTop, ε₂ k ≤ c₀ :=
    (hε₂_tendsto.eventually (eventually_le_nhds hc₀)).mono fun k hk ↦ hk
  refine ⟨C_star, hCs, ?_, ?_⟩
  · filter_upwards [hfh, hfε₁, hfε₂] with k hk_h hk_ε₁ hk_ε₂
    obtain ⟨hnn, _, hsp, _⟩ := hprop (hI k) (hN k) (hh_pos k) hk_h (hτ_pos k) (hcfl k)
      (hL_eq k) (hNT₀ k) (hε₁_nn k) hk_ε₁ (hε₂_nn k) hk_ε₂
      (hφ_even k) (hφ_nn k) (hψ_nn k) (hφ_err k) (hψ_err k)
    exact ⟨hnn, hsp⟩
  · have hsum : Tendsto (fun k ↦ ε₁ k + ε₂ k + (h k) ^ 2) atTop (𝓝 (0 + 0 + 0 ^ 2)) :=
      (hε₁_tendsto.add hε₂_tendsto).add (hh_tendsto.pow 2)
    simpa using (tendsto_const_nhds.mul hsum)

end Proposition2

end Papers.arxiv_1403_7547
