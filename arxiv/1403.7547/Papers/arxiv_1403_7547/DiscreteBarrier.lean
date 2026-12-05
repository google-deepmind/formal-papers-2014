module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.RescalingScheme

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barrier Supersolution, Truncation Bounds, and Line-604 Counterexample (`arXiv:1403.7547`, Sec. 4)

This module provides the barrier comparison, local truncation, and nodal interpolation ingredients
for Section 4 of Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic
problems with blow-up in finite time"* (`arXiv:1403.7547`,
`Num14.tex`), together with an explicit counterexample to the
proof step at `Num14.tex` line 604 under $\epsilon_2 = o(1)$.

## Main declarations

* `Papers.«arxiv-1403.7547».counterexample_line604_boundary_rate`: explicit counterexample to
  `Num14.tex` line 604 for `eulerEvolutionSymV` with `K = 1 < N`, `φ ≡ 0` (`ε₁ = 0`),
  `ψ 0 = 0`, and `ψ (n + 1) = √h` (`ε₂ = √h = o(1)`).
* `Papers.«arxiv-1403.7547».IsClassicalDirichletHeatSolution`: $C^{4, 2}$ non-negative
  solution of `\eqref{equ:sh1}`.
* `Papers.«arxiv-1403.7547».barrierFun`,
  `Papers.«arxiv-1403.7547».barrier_discrete_supersolution`: exponential barrier
  $z(x, t) = E e^{A t + x^2}$ (`\eqref{equ:reZZ}`, lines 572–596).
* `Papers.«arxiv-1403.7547».flatBarrierFun`,
  `Papers.«arxiv-1403.7547».flatBarrier_discrete_supersolution`: spatially flat exponential
  barrier $z(t) = E e^{A t}$ satisfying the discrete supersolution inequality uniformly for all
  $i \in \mathbb{Z}$ and arbitrary gradient coefficients $c_{i, n}$.
* `Papers.«arxiv-1403.7547».fullGrid_truncation_error_bound`: $O(h^2)$ local truncation bound on
  the two-sided interior grid $-I + 1 \le i \le I - 1$.

## Source correspondence

* `Num14.tex`:
  * Section 4, Problem `\eqref{equ:sh1}` & Proposition 2 `\label{prop:1}` (lines 441–478).
  * Section 4, Proof of Proposition 2, barrier construction `\eqref{equ:reZZ}` (lines 543–607).

## Formalization notes

* `Num14.tex` lines 470 & 604: Proposition 2 assumes $\epsilon_2 = o(1)$ as $\tau \to 0$, and
  line 604 claims $1 \le \max_{0 \le i \le I} |V_{i, K} - v(x_i, t_K)|$ at the first step $K < N$
  violating `\eqref{equ:conVKN}`. With $\phi \equiv 0$ ($\epsilon_1 = 0 = o(h)$), $\psi_0 = 0$,
  and $\psi_{n + 1} = \sqrt{h}$ ($\epsilon_2 = \sqrt{h} = o(1)$), step $n = 0$ has $V_0 \equiv 0$
  and satisfies `\eqref{equ:conVKN}`, while at $K = 1 < N$ we have
  $\max_{|i| \le I} |V_{i, 1} - 0| = \sqrt{h} < 1$ yet
  $|\delta_x V_{I - 1, 1}| - |\delta_x 0| = (2\sqrt{h})^{-1} > 1$, falsifying line 604.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter Finset Real Set Topology

/-! ### 1. Counterexample to the Line-604 Step Under $\epsilon_2 = o(1)$ -/

section Line604Counterexample

private lemma spaceTimeInterp_const_x_eq_temporalInterp {N : ℕ} (hN : 1 ≤ N) {τ : ℝ}
    (ψ : ℕ → ℝ) (t : ℝ) :
    spaceTimeInterp 1 N 1 τ (fun n _ ↦ ψ n) 0 t = temporalInterp N τ ψ t := by
  rw [spaceTimeInterp_def, temporalInterp_def]
  simp only [le_rfl, ↓reduceIte, hN]
  have hcell : cellIndexX 1 1 0 = 0 := by
    rw [cellIndexX_def]
    norm_num
  rw [hcell]
  push_cast
  ring

/-- Non-negativity of `temporalInterp` on `[0, N τ]` when `ψ ≥ 0` on `{0, ..., N}`. -/
lemma temporalInterp_nonneg {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {ψ : ℕ → ℝ} (hψ : ∀ n ≤ N, 0 ≤ ψ n) {t : ℝ} (ht : t ∈ Set.Icc 0 ((N : ℝ) * τ)) :
    0 ≤ temporalInterp N τ ψ t := by
  rw [← spaceTimeInterp_const_x_eq_temporalInterp hN ψ t]
  exact spaceTimeInterp_nonneg (I := 1) le_rfl hN zero_lt_one hτ
    (fun n hn _ _ ↦ hψ n hn) ⟨by norm_num, by norm_num⟩ ht

/-- Sup-norm contraction of `temporalInterp` on `[0, N τ]`:
`|temporalInterp N τ ψ t| ≤ M` whenever `|ψ n| ≤ M` for all `n ≤ N`. -/
lemma abs_temporalInterp_le {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {ψ : ℕ → ℝ} {M : ℝ} (hψ : ∀ n ≤ N, |ψ n| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((N : ℝ) * τ)) :
    |temporalInterp N τ ψ t| ≤ M := by
  rw [← spaceTimeInterp_const_x_eq_temporalInterp hN ψ t]
  exact abs_spaceTimeInterp_le (I := 1) le_rfl hN zero_lt_one hτ
    (fun n hn ↦ gridSupNorm_le_iff.mpr fun _ _ ↦ hψ n hn) ⟨by norm_num, by norm_num⟩ ht

/-- **Proof-step counterexample (`Num14.tex` lines 470 & 604)**:
for $L = 1$, $v \equiv 0$, $I \ge 5$ ($h = 1/I \le 1/5 < 1/4$), $N \ge 2$, $0 < \tau \le h^2 / 2$,
initial data $\phi \equiv 0$ ($\epsilon_1 = 0 = o(h)$), and boundary trace $\psi_0 = 0$,
$\psi_{n + 1} = \sqrt{h}$ ($\epsilon_2 = \sqrt{h} = o(1)$), the discrete trajectory
$\mathbf{V} = \mathrm{eulerEvolutionSymV}(I, h, \tau, p, q, \beta, \phi, \psi)$ has
$\mathbf{V}_0 \equiv 0$ (satisfying `\eqref{equ:conVKN}` at $n = 0$), while at $K = 1 < N$:
$\max_{-I \le i \le I} |V_{i, 1} - v(x_i, t_1)| = \sqrt{h} < 1$, **yet** at $i = I - 1$,
$|\delta_x V_{I - 1, 1}| - |\delta_x v(x_{I - 1}, t_1)| = \frac{1}{2\sqrt{h}} > 1$.
Hence `\eqref{equ:conVKN}` fails at $K = 1 < N$, falsifying the lower bound
$1 \le \max_{0 \le i \le I} |V_{i, K} - v(x_i, t_K)|$ printed on line 604. -/
theorem counterexample_line604_boundary_rate {I N : ℕ} (hI : 5 ≤ I) (hN : 2 ≤ N)
    {τ p q β : ℝ} (hp : 1 < p) (hq : 1 ≤ q) (hτ0 : 0 < τ)
    (hτ : τ ≤ (1 / (I : ℝ)) ^ 2 / 2) :
    let h : ℝ := 1 / (I : ℝ)
    let φ : ℤ → ℝ := fun _ ↦ 0
    let ψ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.sqrt h
    let V : ℕ → ℤ → ℝ := eulerEvolutionSymV I h τ p q β φ ψ
    IsEvenGridVec I φ ∧
      (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |spatialInterp I h φ x - 0| ≤ 0) ∧
      (∀ n ≤ N, 0 ≤ ψ n) ∧
      (∀ t ∈ Set.Icc 0 ((N : ℝ) * τ), |temporalInterp N τ ψ t - 0| ≤ Real.sqrt h) ∧
      (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), |V 0 i - 0| < 1) ∧
      (∀ i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
        abs (|centralDiffX h (V 0) i| - |centralDiffX h (fun _ ↦ 0) i|) < 1) ∧
      (∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), |V 1 i - 0| ≤ Real.sqrt h) ∧
      Real.sqrt h < 1 ∧
      1 < |centralDiffX h (V 1) ((I : ℤ) - 1)| -
        |centralDiffX h (fun _ ↦ 0) ((I : ℤ) - 1)| := by
  intro h φ ψ V
  have hI1 : 1 ≤ I := by omega
  have hN1 : 1 ≤ N := by omega
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos zero_lt_one hI_pos
  have hh_lt : h < 1 / 4 := by
    dsimp [h]
    rw [div_lt_div_iff₀ hI_pos (by norm_num : (0 : ℝ) < 4)]
    have : (5 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
    linarith
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hsqrt_lt : Real.sqrt h < 1 / 2 := by
    have : Real.sqrt h < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hh_pos.le hh_lt
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hψ_nn : ∀ n ≤ N, 0 ≤ ψ n := by
    intro n _
    dsimp [ψ]
    split_ifs <;> positivity
  have hψ_abs : ∀ n ≤ N, |ψ n| ≤ Real.sqrt h := by
    intro n _
    dsimp [ψ]
    split_ifs
    · simp [hsqrt_pos.le]
    · rw [abs_of_pos hsqrt_pos]
  have hV0_zero : V 0 = fun _ ↦ 0 := by
    ext i
    dsimp [V]
    rw [eulerEvolutionSymV_def, eulerEvolutionV_zero]
    split_ifs <;> simp [φ, ψ]
  have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hq_ne : q ≠ 0 := by linarith
  have hV1_interior : ∀ i : ℤ, -(I : ℤ) < i → i < (I : ℤ) → V 1 i = 0 := by
    intro i hi1 hi2
    dsimp [V]
    rw [eulerEvolutionSymV_def, eulerEvolutionV_succ]
    change eulerStepV I h τ p q β (ψ 1) (ψ 1) (V 0) i = 0
    rw [eulerStepV_interior h τ p q β (ψ 1) (ψ 1) (V 0) ⟨hi1, hi2⟩, hV0_zero]
    simp [centralDiffX2_apply, centralDiffX_apply, gradientHeatReaction_apply,
      Real.zero_rpow hp1_ne, Real.zero_rpow hq_ne]
  have hV1_nn : ∀ i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V 1 i := by
    dsimp [V]
    rw [eulerEvolutionSymV_def, eulerEvolutionV_succ]
    refine eulerStepV_nonneg hh_pos hτ0.le hτ hq (hψ_nn 1 (by omega)) (hψ_nn 1 (by omega))
      (fun i _ ↦ by
        have h0 : eulerEvolutionV I h τ p q β φ ψ ψ 0 i = 0 := by
          simpa [V, eulerEvolutionSymV_def] using congrFun hV0_zero i
        exact h0.ge)
      (M₀ := 0)
      (by
        rw [gridSupNorm_le_iff]
        intro i _
        have h0 : eulerEvolutionV I h τ p q β φ ψ ψ 0 i = 0 := by
          simpa [V, eulerEvolutionSymV_def] using congrFun hV0_zero i
        rw [h0, abs_zero])
      (fun _ hM0 ↦ absurd hM0 (lt_irrefl 0))
  have hV1_left : V 1 (-(I : ℤ)) = Real.sqrt h := by
    dsimp [V]
    rw [eulerEvolutionSymV_def, eulerEvolutionV_left]
    simp [ψ]
  have hV1_right : V 1 (I : ℤ) = Real.sqrt h := by
    dsimp [V]
    rw [eulerEvolutionSymV_def, eulerEvolutionV_right hI1]
    simp [ψ]
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, ?_, hψ_nn, ?_, ?_, ?_, ?_, by linarith, ?_⟩
  · intro x _
    rw [spatialInterp_def]
    simp [hI1, φ]
  · intro t ht
    have hnn := temporalInterp_nonneg hN1 hτ0 hψ_nn ht
    have hle := abs_temporalInterp_le hN1 hτ0 hψ_abs ht
    rw [sub_zero, abs_of_nonneg hnn]
    rwa [abs_of_nonneg hnn] at hle
  · intro i _
    rw [hV0_zero]
    norm_num
  · intro i _
    rw [hV0_zero]
    simp [centralDiffX_apply]
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    rw [sub_zero, abs_of_nonneg (hV1_nn i hi)]
    by_cases hleft : i = -(I : ℤ)
    · subst hleft
      rw [hV1_left]
    · by_cases hright : i = (I : ℤ)
      · subst hright
        rw [hV1_right]
      · rw [hV1_interior i (by omega) (by omega)]
        exact hsqrt_pos.le
  · have hcd0 : centralDiffX h (fun _ ↦ 0) ((I : ℤ) - 1) = 0 := by
      simp [centralDiffX_apply]
    have hV1_top : V 1 ((I : ℤ) - 1 + 1) = Real.sqrt h := by
      rw [show (I : ℤ) - 1 + 1 = (I : ℤ) by omega, hV1_right]
    have hV1_bot : V 1 ((I : ℤ) - 1 - 1) = 0 := by
      rw [show (I : ℤ) - 1 - 1 = (I : ℤ) - 2 by omega]
      exact hV1_interior ((I : ℤ) - 2) (by omega) (by omega)
    rw [hcd0, abs_zero, sub_zero, centralDiffX_apply, hV1_top, hV1_bot, sub_zero,
      abs_of_pos (div_pos hsqrt_pos (mul_pos two_pos hh_pos)), one_lt_div (mul_pos two_pos hh_pos)]
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
    nlinarith

end Line604Counterexample

/-! ### 2. Lipschitz Power Bounds and Exponential Barrier Operator (`\eqref{equ:reZZ}`) -/

section BarrierEstimates

/-- Mean-value Lipschitz bound for $r \mapsto r^p$ ($p \ge 1$) on $[0, B]$:
$|a^p - b^p| \le p B^{p - 1} |a - b|$ for $0 \le a, b \le B$. -/
lemma rpow_sub_rpow_le_of_nonneg {p B a b : ℝ} (hp : 1 ≤ p)
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    |a ^ p - b ^ p| ≤ p * B ^ (p - 1) * |a - b| := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1_nn : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ B →
      v ^ p - u ^ p ≤ p * B ^ (p - 1) * (v - u) := by
    intro u v hu huv hvB
    by_cases hu0 : u = 0
    · subst hu0
      rw [Real.zero_rpow hp_pos.ne', sub_zero, sub_zero]
      have hv_pos : 0 < v := huv
      have hv1 : v ^ (1 : ℝ) = v := Real.rpow_one v
      have hv_eq : v ^ p = v * v ^ (p - 1) := by
        calc
          v ^ p = v ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
          _ = v ^ (1 : ℝ) * v ^ (p - 1) := Real.rpow_add hv_pos _ _
          _ = v * v ^ (p - 1) := by rw [hv1]
      have hv_pow_le : v ^ (p - 1) ≤ B ^ (p - 1) :=
        Real.rpow_le_rpow hv_pos.le hvB hp1_nn
      calc
        v ^ p = 1 * v ^ (p - 1) * v := by rw [hv_eq]; ring
        _ ≤ p * B ^ (p - 1) * v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hp hv_pow_le (Real.rpow_nonneg hv_pos.le _) hp_pos.le) hv_pos.le
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (Set.Icc u v) := fun r hr ↦
        (Real.continuousAt_rpow_const r p (Or.inl (hu_pos.trans_le hr.1).ne')).continuousWithinAt
      have hderiv : ∀ c ∈ Set.Ioo u v,
          HasDerivAt (fun r : ℝ ↦ r ^ p) (p * c ^ (p - 1)) c := fun c hc ↦
        ((hasDerivAt_id c).rpow_const (Or.inl (hu_pos.trans hc.1).ne')).congr_deriv (by dsimp; ring)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ p)
        (fun r ↦ p * r ^ (p - 1)) huv hcont hderiv
      have hc_pos : 0 < c := hu_pos.trans hc.1
      have hcB : c ≤ B := hc.2.le.trans hvB
      have hvu_pos : 0 < v - u := sub_pos.mpr huv
      have heq : v ^ p - u ^ p = p * c ^ (p - 1) * (v - u) := by
        rw [eq_div_iff hvu_pos.ne'] at hslope
        linarith
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le hcB hp1_nn) hp_pos.le)
        hvu_pos.le
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab.le hp_pos.le)),
      abs_of_nonneg (sub_nonneg.mpr hab.le)]
    exact haux ha0 hab hbB
  · simp
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba.le hp_pos.le)),
      abs_of_nonneg (sub_nonneg.mpr hba.le)]
    exact haux hb0 hba haB

/-- Mean-value Lipschitz bound for $x \mapsto |x|^q$ ($q \ge 1$) on $[-B, B]$:
$\big||x|^q - |y|^q\big| \le q B^{q - 1} |x - y|$ for $|x|, |y| \le B$. -/
lemma abs_rpow_sub_abs_rpow_le {q B x y : ℝ} (hq : 1 ≤ q)
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    abs (|x| ^ q - |y| ^ q) ≤ q * B ^ (q - 1) * |x - y| := by
  have h1 := rpow_sub_rpow_le_of_nonneg hq (abs_nonneg x) hx (abs_nonneg y) hy
  have h2 : abs (|x| - |y|) ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hB0 : 0 ≤ B := (abs_nonneg x).trans hx
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hq0 (Real.rpow_nonneg hB0 _)))

/-- Discrete exponential barrier function $z(x, t) = E e^{A t + x^2}$ (`Num14.tex` line 573). -/
def barrierFun (A E x t : ℝ) : ℝ :=
  E * Real.exp (A * t + x ^ 2)

theorem barrierFun_def (A E x t : ℝ) :
    barrierFun A E x t = E * Real.exp (A * t + x ^ 2) := rfl

@[simp, grind =]
theorem barrierFun_apply (A E x t : ℝ) :
    barrierFun A E x t = E * Real.exp (A * t + x ^ 2) := rfl

/-- **Barrier comparison inequality `\eqref{equ:reZZ}` (`Num14.tex` lines 572–596)**:
for $z(x, t) = E e^{A t + x^2}$ with $E \ge h^2 > 0$, $0 < h \le 1$, $0 < \tau \le h^2 / 2$,
$0 \le b_{i, n} \le B_0$, and $|c_{i, n}| \le C_0$, there exist $K_0 > 0$ depending only on
$L, B_0, C_0$ such that choosing $A = C_5 + K_0 + 1$ yields
$\delta_t z(x_i, t_n) - \delta_x^2 z(x_i, t_n) - b_{i, n} z(x_i, t_n) -
c_{i, n} \delta_x z(x_i, t_n) \ge C_5 h^2$ for all $0 \le i \le I - 1$. -/
lemma barrier_discrete_supersolution {L_max B₀ C₀ C₅ : ℝ}
    (hL_max : 0 < L_max) (hB₀ : 0 ≤ B₀) (hC₀ : 0 ≤ C₀) (hC₅ : 0 ≤ C₅) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L : ℝ} {I : ℕ} {h τ E : ℝ}, L ≤ L_max → 1 ≤ I → 0 < h → h ≤ 1 →
      0 < τ → L = (I : ℝ) * h → h ^ 2 ≤ E →
      ∀ {b c : ℤ → ℝ}, (∀ i ∈ Finset.Icc (0 : ℤ) ((I : ℤ) - 1), 0 ≤ b i ∧ b i ≤ B₀) →
        (∀ i ∈ Finset.Icc (0 : ℤ) ((I : ℤ) - 1), |c i| ≤ C₀) →
        ∀ {t : ℝ}, 0 ≤ t → ∀ (i : ℤ), i ∈ Finset.Icc (0 : ℤ) ((I : ℤ) - 1) →
          let Z : ℕ → ℤ → ℝ := fun m j ↦ barrierFun A E ((j : ℝ) * h) (t + (m : ℝ) * τ)
          C₅ * h ^ 2 ≤ forwardTimeDiff τ Z 0 i - halfCentralDiffX2 h (Z 0) i -
            b i * Z 0 i - c i * halfCentralDiffX h (Z 0) i := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2)
  have hf4 : ContDiff ℝ (4 : ℕ) f :=
    (Real.contDiff_exp.comp (contDiff_id.pow 2)).of_le (le_top : ((4 : ℕ) : WithTop ℕ∞) ≤ ⊤)
  have hf2 : ContDiff ℝ (2 : ℕ) f := hf4.of_le (by decide)
  have hcomp : IsCompact (Set.Icc (-(L_max + 1)) (L_max + 1)) := isCompact_Icc
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn
    (hf2.continuous_iteratedDeriv 2 le_rfl).continuousOn
  obtain ⟨M₄, hM₄⟩ := hcomp.exists_bound_of_continuousOn
    (hf4.continuous_iteratedDeriv 4 le_rfl).continuousOn
  simp only [Real.norm_eq_abs] at hM₂ hM₄
  let M₂' : ℝ := max M₂ 0
  let M₄' : ℝ := max M₄ 0
  let G₁ : ℝ := (2 * L_max + 1) * Real.exp (2 * L_max + 1)
  have hA_raw_pos : 0 < C₅ + (M₂' + M₄' / 12) + B₀ + C₀ * G₁ + 1 := by positivity
  generalize hA_eq : C₅ + (M₂' + M₄' / 12) + B₀ + C₀ * G₁ + 1 = A at hA_raw_pos
  refine ⟨A, hA_raw_pos, ?_⟩
  intro L I h τ E hL_le hI hh hh1 hτ hL_eq hE b c hb hc t ht i hi Z
  have hi0 : 0 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiI : i ≤ (I : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
  set x : ℝ := (i : ℝ) * h
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxL_local : x ≤ L := by
    have : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast (by omega : i ≤ (I : ℤ))
    rw [hL_eq]; nlinarith only [this, hh]
  have hxL : x ≤ L_max := hxL_local.trans hL_le
  have hL : 0 < L_max := hL_max
  have hE_pos : 0 < E := lt_of_lt_of_le (sq_pos_of_pos hh) hE
  have hZ0_pos : 0 < Z 0 i := mul_pos hE_pos (Real.exp_pos _)
  have hZ0_ge_h2 : h ^ 2 ≤ Z 0 i := by
    have hexp1 : 1 ≤ Real.exp (A * (t + (0 : ℕ) * τ) + x ^ 2) :=
      Real.one_le_exp (by positivity)
    dsimp [Z, barrierFun]
    nlinarith only [hexp1, hE, hE_pos]
  have hdt : A * Z 0 i ≤ forwardTimeDiff τ Z 0 i := by
    simp only [forwardTimeDiff_apply, Z, barrierFun, Nat.cast_zero, zero_mul, add_zero]
    have h1_mul : (1 : ℕ) * τ = τ := by norm_num
    rw [h1_mul]
    have hsplit : E * Real.exp (A * (t + τ) + x ^ 2) =
        E * Real.exp (A * t + x ^ 2) * Real.exp (A * τ) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hsplit]
    have hexp_ge : A * τ + 1 ≤ Real.exp (A * τ) := by
      linarith only [Real.add_one_le_exp (A * τ)]
    rw [le_div_iff₀ hτ]
    nlinarith only [hexp_ge, hτ, mul_pos hE_pos (Real.exp_pos (A * t + x ^ 2))]
  have hdx_bound : |halfCentralDiffX h (Z 0) i| ≤ G₁ * Z 0 i := by
    by_cases hiz : i = 0
    · simp only [halfCentralDiffX_apply, hiz, ↓reduceIte, abs_zero]
      exact mul_nonneg (by positivity) (mul_pos hE_pos (Real.exp_pos _)).le
    · simp only [halfCentralDiffX_apply, hiz, ↓reduceIte, centralDiffX_apply, Z, barrierFun,
        Nat.cast_zero, zero_mul, add_zero]
      have hzp : E * Real.exp (A * t + (((i + 1 : ℤ) : ℝ) * h) ^ 2) =
          (E * Real.exp (A * t + x ^ 2)) * Real.exp (2 * x * h + h ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [x]; push_cast; ring
      have hzm : E * Real.exp (A * t + (((i - 1 : ℤ) : ℝ) * h) ^ 2) =
          (E * Real.exp (A * t + x ^ 2)) * Real.exp (-2 * x * h + h ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [x]; push_cast; ring
      rw [hzp, hzm]
      have hdiff_eq : ((E * Real.exp (A * t + x ^ 2)) * Real.exp (2 * x * h + h ^ 2) -
          (E * Real.exp (A * t + x ^ 2)) * Real.exp (-2 * x * h + h ^ 2)) / (2 * h) =
          (E * Real.exp (A * t + x ^ 2)) *
            ((Real.exp (2 * x * h + h ^ 2) - 1) - (Real.exp (-2 * x * h + h ^ 2) - 1)) /
              (2 * h) := by ring
      have hbase_pos : 0 < E * Real.exp (A * t + x ^ 2) := mul_pos hE_pos (Real.exp_pos _)
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hbase_pos,
        abs_of_pos (mul_pos two_pos hh)]
      have hexp_lip : ∀ s : ℝ, |s| ≤ 2 * L_max + 1 →
          |Real.exp s - 1| ≤ Real.exp (2 * L_max + 1) * |s| := by
        intro s hs
        by_cases hsz : s = 0
        · subst hsz; simp
        · have hcont : ContinuousOn Real.exp (Set.uIcc 0 s) := Real.continuous_exp.continuousOn
          have hder : ∀ w ∈ Set.uIoo 0 s, HasDerivAt Real.exp (Real.exp w) w := fun w _ ↦
            Real.hasDerivAt_exp w
          obtain ⟨w, hw, hsl⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp
            (min_lt_max.mpr (Ne.symm hsz)) hcont hder
          have hw_and_eq : w ≤ 2 * L_max + 1 ∧ Real.exp s - 1 = Real.exp w * s := by
            rcases le_total 0 s with hs0 | hs0
            · rw [min_eq_left hs0, max_eq_right hs0] at hw hsl
              rw [Real.exp_zero, sub_zero, eq_div_iff hsz] at hsl
              exact ⟨hw.2.le.trans ((le_abs_self s).trans hs), by linarith only [hsl]⟩
            · rw [min_eq_right hs0, max_eq_left hs0] at hw hsl
              rw [Real.exp_zero, zero_sub, eq_div_iff (neg_ne_zero.mpr hsz)] at hsl
              have hle0 : w ≤ 0 := hw.2.le
              exact ⟨by linarith only [hle0, hL], by linarith only [hsl]⟩
          rw [hw_and_eq.2, abs_mul, abs_of_pos (Real.exp_pos w)]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw_and_eq.1) (abs_nonneg s)
      have hs1 : |2 * x * h + h ^ 2| ≤ (2 * L_max + 1) * h := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith only [hxL, hh, hh1]
      have hs2 : |-2 * x * h + h ^ 2| ≤ (2 * L_max + 1) * h := by
        rw [abs_le]
        constructor <;> nlinarith only [hx0, hxL, hh, hh1, hL]
      have h1 := hexp_lip (2 * x * h + h ^ 2) (hs1.trans (by nlinarith only [hL, hh, hh1]))
      have h2 := hexp_lip (-2 * x * h + h ^ 2) (hs2.trans (by nlinarith only [hL, hh, hh1]))
      have hnum : |(Real.exp (2 * x * h + h ^ 2) - 1) - (Real.exp (-2 * x * h + h ^ 2) - 1)| ≤
          2 * h * G₁ := by
        calc
          |(Real.exp (2 * x * h + h ^ 2) - 1) - (Real.exp (-2 * x * h + h ^ 2) - 1)|
              ≤ |Real.exp (2 * x * h + h ^ 2) - 1| + |Real.exp (-2 * x * h + h ^ 2) - 1| :=
            abs_sub _ _
          _ ≤ Real.exp (2 * L_max + 1) * ((2 * L_max + 1) * h) +
                Real.exp (2 * L_max + 1) * ((2 * L_max + 1) * h) :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left hs1 (Real.exp_pos _).le))
              (h2.trans (mul_le_mul_of_nonneg_left hs2 (Real.exp_pos _).le))
          _ = 2 * h * G₁ := by dsimp [G₁]; ring
      rw [div_le_iff₀ (mul_pos two_pos hh)]
      nlinarith only [hnum, hbase_pos, hh]
  have hdx2_bound : |halfCentralDiffX2 h (Z 0) i| ≤ (M₂' + M₄' / 12) * Z 0 i := by
    have hcd2_eq : halfCentralDiffX2 h (Z 0) i =
        (E * Real.exp (A * (t + (0 : ℕ) * τ))) * ((f (x - h) - 2 * f x + f (x + h)) / h ^ 2) := by
      by_cases hiz : i = 0
      · simp only [halfCentralDiffX2_apply, hiz, ↓reduceIte, Z, barrierFun, f, x, Int.cast_zero,
          Int.cast_one, one_mul, zero_mul, zero_sub, zero_add, Nat.cast_zero, add_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, mul_one]
        have hneg : Real.exp ((-h) ^ 2) = Real.exp (h ^ 2) := by ring_nf
        have hsplit : E * Real.exp (A * t + h ^ 2) = E * Real.exp (A * t) * Real.exp (h ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
        rw [hneg, hsplit]; ring
      · simp only [halfCentralDiffX2_apply, hiz, ↓reduceIte, centralDiffX2_apply, Z, barrierFun,
          f, x, Nat.cast_zero, zero_mul, add_zero]
        have h1 : E * Real.exp (A * t + (((i - 1 : ℤ) : ℝ) * h) ^ 2) =
            E * Real.exp (A * t) * Real.exp (((i : ℝ) * h - h) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        have h2 : E * Real.exp (A * t + (((i : ℝ) * h) ^ 2)) =
            E * Real.exp (A * t) * Real.exp (((i : ℝ) * h) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
        have h3 : E * Real.exp (A * t + (((i + 1 : ℤ) : ℝ) * h) ^ 2) =
            E * Real.exp (A * t) * Real.exp (((i : ℝ) * h + h) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        rw [h1, h2, h3]; ring
    have hsub_mem : Set.Icc (x - h) (x + h) ⊆ Set.Icc (-(L_max + 1)) (L_max + 1) :=
      Set.Icc_subset_Icc (by linarith only [hx0, hh, hh1, hL]) (by linarith only [hxL, hh, hh1])
    have htay := centralDiffX2_sub_deriv_le (f := f) (x := x) (h := h) (M := M₄') hh
      (hf4.contDiffOn.mono hsub_mem)
      (fun y hy ↦ (hM₄ y (hsub_mem (Set.Ioo_subset_Icc_self hy))).trans (le_max_left M₄ 0))
    have hx_mem : x ∈ Set.Icc (-(L_max + 1)) (L_max + 1) :=
      ⟨by linarith only [hx0, hL], by linarith only [hxL]⟩
    have hf2_le : |iteratedDeriv 2 f x| ≤ M₂' :=
      (hM₂ x hx_mem).trans (le_max_left M₂ 0)
    have hfd_le : |(f (x - h) - 2 * f x + f (x + h)) / h ^ 2| ≤ M₂' + M₄' / 12 := by
      have htri : |(f (x - h) - 2 * f x + f (x + h)) / h ^ 2| ≤
          |(f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x| +
            |iteratedDeriv 2 f x| := by
        have h := abs_add_le
          ((f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x)
          (iteratedDeriv 2 f x)
        rwa [sub_add_cancel] at h
      have hM₄_nn : 0 ≤ M₄' := le_max_right M₄ 0
      have hh2_le : M₄' * h ^ 2 / 12 ≤ M₄' / 12 := by
        have : h ^ 2 ≤ 1 := by nlinarith only [hh, hh1]
        nlinarith only [this, hM₄_nn]
      linarith only [htri, htay, hf2_le, hh2_le]
    rw [hcd2_eq, abs_mul, abs_of_pos (mul_pos hE_pos (Real.exp_pos _))]
    have hEexp_le : E * Real.exp (A * (t + (0 : ℕ) * τ)) ≤ Z 0 i := by
      dsimp [Z, barrierFun, x]
      rw [Real.exp_add, ← mul_assoc]
      have hexp1 : 1 ≤ Real.exp (((i : ℝ) * h) ^ 2) := Real.one_le_exp (sq_nonneg _)
      have hfac_pos : 0 < E * Real.exp (A * (t + (0 : ℕ) * τ)) :=
        mul_pos hE_pos (Real.exp_pos _)
      nlinarith only [hexp1, hfac_pos]
    have hM_nn : 0 ≤ M₂' + M₄' / 12 :=
      add_nonneg (le_max_right M₂ 0) (div_nonneg (le_max_right M₄ 0) (by norm_num))
    exact ((mul_le_mul_of_nonneg_left hfd_le (mul_pos hE_pos (Real.exp_pos _)).le).trans
      (mul_le_mul_of_nonneg_right hEexp_le hM_nn)).trans_eq (mul_comm _ _)
  have hb_term : b i * Z 0 i ≤ B₀ * Z 0 i :=
    mul_le_mul_of_nonneg_right (hb i hi).2 hZ0_pos.le
  have hc_term : c i * halfCentralDiffX h (Z 0) i ≤ C₀ * G₁ * Z 0 i := by
    calc
      c i * halfCentralDiffX h (Z 0) i ≤ |c i * halfCentralDiffX h (Z 0) i| := le_abs_self _
      _ = |c i| * |halfCentralDiffX h (Z 0) i| := abs_mul _ _
      _ ≤ C₀ * (G₁ * Z 0 i) := mul_le_mul (hc i hi) hdx_bound (abs_nonneg _) hC₀
      _ = C₀ * G₁ * Z 0 i := by ring
  have hZ_lower : (A - (M₂' + M₄' / 12) - B₀ - C₀ * G₁) * Z 0 i ≤
      forwardTimeDiff τ Z 0 i - halfCentralDiffX2 h (Z 0) i - b i * Z 0 i -
        c i * halfCentralDiffX h (Z 0) i := by
    have h1 := (abs_le.mp hdx2_bound).2
    linarith only [hdt, h1, hb_term, hc_term]
  have hA_diff : A - (M₂' + M₄' / 12) - B₀ - C₀ * G₁ = C₅ + 1 := by linarith only [hA_eq]
  rw [hA_diff] at hZ_lower
  nlinarith only [hZ_lower, hZ0_pos, hC₅, hZ0_ge_h2]

/-- Spatially flat exponential barrier function `z(t) = E e^{A t}`. -/
def flatBarrierFun (A E t : ℝ) : ℝ :=
  E * Real.exp (A * t)

theorem flatBarrierFun_def (A E t : ℝ) :
    flatBarrierFun A E t = E * Real.exp (A * t) := rfl

@[simp, grind =]
theorem flatBarrierFun_apply (A E t : ℝ) :
    flatBarrierFun A E t = E * Real.exp (A * t) := rfl

theorem flatBarrierFun_nonneg {A E t : ℝ} (hE : 0 ≤ E) :
    0 ≤ flatBarrierFun A E t :=
  mul_nonneg hE (Real.exp_pos _).le

/-- **Flat barrier discrete supersolution inequality**: for the spatially constant barrier
$Z_{i, n} = E e^{A n \tau}$ with $E \ge C_5 h^2$, $C_5 \ge 0$, $\tau > 0$,
$0 \le b_{i, n} \le B$, and $B + 1 \le A$, the discrete parabolic operator satisfies
$\delta_t Z_{i, n} - \delta_x^2 Z_{i, n} - b_{i, n} Z_{i, n} - c_{i, n} \delta_x Z_{i, n}
\ge C_5 h^2$ for every $n \in \mathbb{N}$, every $i \in \mathbb{Z}$, and arbitrary
$c_{i, n} \in \mathbb{R}$ (since $\delta_x Z = \delta_x^2 Z = 0$). -/
lemma flatBarrier_discrete_supersolution {A E B_val C₅ h τ b_ni c_ni : ℝ}
    (hE : 0 ≤ E) (hC₅ : 0 ≤ C₅) (hCE : C₅ * h ^ 2 ≤ E) (hτ : 0 < τ)
    (hb0 : 0 ≤ b_ni) (hbB : b_ni ≤ B_val) (hA : B_val + 1 ≤ A)
    (n : ℕ) (i : ℤ) :
    let Z : ℕ → ℤ → ℝ := fun m _ ↦ flatBarrierFun A E ((m : ℝ) * τ)
    C₅ * h ^ 2 ≤ forwardTimeDiff τ Z n i - centralDiffX2 h (Z n) i -
      b_ni * Z n i - c_ni * centralDiffX h (Z n) i := by
  intro Z
  have hB_nn : 0 ≤ B_val := hb0.trans hbB
  have hA_pos : 0 < A := by linarith only [hB_nn, hA]
  have hdx : centralDiffX h (Z n) i = 0 := by
    simp [centralDiffX_apply, Z]
  have hdx2 : centralDiffX2 h (Z n) i = 0 := by
    simp only [centralDiffX2_apply, Z]
    ring
  have hZn_ge_E : E ≤ Z n i := by
    dsimp [Z]
    have hexp1 : 1 ≤ Real.exp (A * ((n : ℝ) * τ)) := Real.one_le_exp (by positivity)
    nlinarith only [hexp1, hE]
  have hZn_nn : 0 ≤ Z n i := hE.trans hZn_ge_E
  have hdt : A * Z n i ≤ forwardTimeDiff τ Z n i := by
    simp only [forwardTimeDiff_apply, Z, flatBarrierFun_apply]
    have hsplit : E * Real.exp (A * (((n + 1 : ℕ) : ℝ) * τ)) =
        E * Real.exp (A * ((n : ℝ) * τ)) * Real.exp (A * τ) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hsplit]
    have hexp_ge : A * τ + 1 ≤ Real.exp (A * τ) := by
      linarith only [Real.add_one_le_exp (A * τ)]
    rw [le_div_iff₀ hτ]
    have hbase_nn : 0 ≤ E * Real.exp (A * ((n : ℝ) * τ)) := mul_nonneg hE (Real.exp_pos _).le
    nlinarith only [hexp_ge, hτ, hbase_nn]
  have hb_term : b_ni * Z n i ≤ B_val * Z n i :=
    mul_le_mul_of_nonneg_right hbB hZn_nn
  rw [hdx, hdx2, mul_zero, sub_zero, sub_zero]
  have hC₅_nn : 0 ≤ C₅ := hC₅
  nlinarith only [hdt, hb_term, hA, hZn_ge_E, hCE, hZn_nn, hC₅_nn]

end BarrierEstimates

/-! ### 3. Classical Dirichlet Solution, Local Truncation, and Nodal Interpolation -/

section LocalTruncation

/-- Classical $C^{4, 2}$ non-negative solution of `\eqref{equ:sh1}` on $[-L, L] \times [0, T_0]$
(`Num14.tex` lines 442–451, 467–471, Remark 10 line 494). -/
structure IsClassicalDirichletHeatSolution (p q β L T₀ : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Icc 0 T₀, 0 ≤ v x t
  contDiff_x : ∀ t ∈ Set.Icc 0 T₀, ContDiffOn ℝ 4 (fun x ↦ v x t) (Set.Icc (-L) L)
  contDiff_t : ∀ x ∈ Set.Icc (-L) L, ContDiffOn ℝ 2 (fun t ↦ v x t) (Set.Icc 0 T₀)
  diffAt_t : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ (fun s ↦ v x s) t
  pde : ∀ x ∈ Set.Ioo (-L) L, ∀ t ∈ Set.Icc 0 T₀,
    deriv (fun s ↦ v x s) t =
      iteratedDeriv 2 (fun y ↦ v y t) x +
        |v x t| ^ (p - 1) * v x t + β * |deriv (fun y ↦ v y t) x| ^ q

/-- For an even function on `[-L, L]` with `L > 0`, its spatial derivative at `0` vanishes. -/
private lemma deriv_zero_of_even_on_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-L) L, f (-x) = f x) :
    deriv f 0 = 0 := by
  have hev : (fun x ↦ f (-x)) =ᶠ[𝓝 (0 : ℝ)] f := by
    filter_upwards [Icc_mem_nhds (by linarith : -L < 0) hL] with x hx
    exact heven x hx
  have h1 : deriv (fun x ↦ f (-x)) 0 = deriv f 0 := hev.deriv_eq
  by_cases hd : DifferentiableAt ℝ f 0
  · have hd0 : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa using hd.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ f (-x)) (deriv f 0 * (-1)) 0 :=
      hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have h2 : deriv (fun x ↦ f (-x)) 0 = -deriv f 0 := by
      rw [hcomp.deriv]; ring
    linarith
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Full-grid local discretization truncation bound for a $C^{4, 2}$ solution $v$ of
`\eqref{equ:sh1}` at all interior nodes $-I + 1 \le i \le I - 1$, $n < N$ (without symmetry). -/
lemma fullGrid_truncation_error_bound {p q β L T₀ C₁ C₂ B_val h τ : ℝ}
    (hq1 : 1 ≤ q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB_ge : 2 * C₁ + 2 ≤ B_val) (hh : 0 < h) (hh1 : h ≤ 1)
    (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    {I N : ℕ} (hL_eq : L = (I : ℝ) * h) (hNT₀ : (N : ℝ) * τ ≤ T₀)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-L) L,
      |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
      |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
      |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁)
    (hvt_bd : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
      |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂)
    {n : ℕ} (hn : n < N) {i : ℤ} (hi : i ∈ Finset.Icc (-(I : ℤ) + 1) ((I : ℤ) - 1)) :
    |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i -
      (|v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) * v ((i : ℝ) * h) ((n : ℝ) * τ) +
        β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q)| ≤
      (C₂ / 4 + C₁ / 12 + |β| * q * B_val ^ (q - 1) * (C₁ / 6)) * h ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hB_pos : 0 < B_val := by linarith
  have hi_lo : -(I : ℤ) + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi_hi : i ≤ (I : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
  set xi : ℝ := (i : ℝ) * h
  set tn : ℝ := (n : ℝ) * τ
  have hxi_sub_lo : -L ≤ xi - h := by
    have : -(I : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast (by omega : -(I : ℤ) ≤ i - 1)
    rw [hL_eq]; dsimp [xi]; nlinarith
  have hxi_sub_hi : xi + h ≤ L := by
    have : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ (I : ℤ))
    rw [hL_eq]; dsimp [xi]; nlinarith
  have hxi_gt_negL : -L < xi := by linarith only [hxi_sub_lo, hh]
  have hxi_lt_L : xi < L := by linarith only [hxi_sub_hi, hh]
  have htn_nn : 0 ≤ tn := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have htn1_le : tn + τ ≤ T₀ := by
    have : ((n + 1 : ℕ) : ℝ) * τ ≤ (N : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ.le
    dsimp [tn]; push_cast at this; linarith
  have htn_mem : tn ∈ Set.Icc 0 T₀ := ⟨htn_nn, by linarith⟩
  have hxi_mem : xi ∈ Set.Icc (-L) L := ⟨hxi_gt_negL.le, hxi_lt_L.le⟩
  have hxi_ioo : xi ∈ Set.Ioo (-L) L := ⟨hxi_gt_negL, hxi_lt_L⟩
  have hsub_x : Set.Icc (xi - h) (xi + h) ⊆ Set.Icc (-L) L :=
    Set.Icc_subset_Icc hxi_sub_lo hxi_sub_hi
  have hsub_x_oo : Set.Ioo (xi - h) (xi + h) ⊆ Set.Ioo (-L) L := fun y hy ↦
    ⟨by linarith only [hxi_sub_lo, hy.1], by linarith only [hy.2, hxi_sub_hi]⟩
  have hdt_err : |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      deriv (fun s ↦ v xi s) tn| ≤ C₂ / 4 * h ^ 2 := by
    have hsub_t : Set.Icc tn (tn + τ) ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc htn_nn htn1_le
    have h1 := forwardTimeDiff_sub_deriv_le (f := fun s ↦ v xi s) (t := tn) (τ := τ) (M := C₂)
      hτ ((hv.contDiff_t xi hxi_mem).mono hsub_t) (hv.diffAt_t xi hxi_mem tn htn_mem)
      (fun s hs ↦ hvt_bd xi hxi_mem s ⟨htn_nn.trans_lt hs.1, hs.2.trans_le htn1_le⟩)
    have htn1_eq : ((n + 1 : ℕ) : ℝ) * τ = tn + τ := by dsimp [tn]; push_cast; ring
    simp only [forwardTimeDiff_apply, htn1_eq]
    have hτh2 : C₂ * τ / 2 ≤ C₂ / 4 * h ^ 2 := by nlinarith
    exact h1.trans hτh2
  have hdx2_err : |centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
      iteratedDeriv 2 (fun y ↦ v y tn) xi| ≤ C₁ / 12 * h ^ 2 := by
    have h1 := centralDiffX2_sub_deriv_le (f := fun y ↦ v y tn) (x := xi) (h := h) (M := C₁)
      hh ((hv.contDiff_x tn htn_mem).mono hsub_x)
      (fun y hy ↦ (hvx_bd tn htn_mem y (hsub_x_oo hy)).2.2)
    have heq_fd : centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i =
        (v (xi - h) tn - 2 * v xi tn + v (xi + h) tn) / h ^ 2 := by
      simp only [centralDiffX2_apply, xi]
      have h1x : (((i + 1 : ℤ) : ℝ) * h) = (i : ℝ) * h + h := by push_cast; ring
      have h2x : (((i - 1 : ℤ) : ℝ) * h) = (i : ℝ) * h - h := by push_cast; ring
      rw [h1x, h2x]
    rw [heq_fd]
    linarith
  have hdx_err : |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i -
      deriv (fun y ↦ v y tn) xi| ≤ C₁ / 6 * h ^ 2 := by
    have h1 := centralDiffX_sub_deriv_le (f := fun y ↦ v y tn) (x := xi) (h := h) (M := C₁)
      hh (((hv.contDiff_x tn htn_mem).of_le (by decide)).mono hsub_x)
      (fun y hy ↦ (hvx_bd tn htn_mem y (hsub_x_oo hy)).2.1)
    have heq_fd : centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i =
        (v (xi + h) tn - v (xi - h) tn) / (2 * h) := by
      simp only [centralDiffX_apply, xi]
      have h1x : (((i + 1 : ℤ) : ℝ) * h) = (i : ℝ) * h + h := by push_cast; ring
      have h2x : (((i - 1 : ℤ) : ℝ) * h) = (i : ℝ) * h - h := by push_cast; ring
      rw [h1x, h2x]
    rw [heq_fd]
    linarith
  have hgrad_err : |β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
      β * |deriv (fun y ↦ v y tn) xi| ^ q| ≤
      |β| * q * B_val ^ (q - 1) * (C₁ / 6 * h ^ 2) := by
    rw [← mul_sub, abs_mul]
    have hd_le : |deriv (fun y ↦ v y tn) xi| ≤ B_val :=
      ((hvx_bd tn htn_mem xi hxi_ioo).1).trans (by linarith)
    have hfd_le : |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ≤ B_val := by
      have htri : |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ≤
          |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i - deriv (fun y ↦ v y tn) xi| +
            |deriv (fun y ↦ v y tn) xi| := by
        simpa using abs_add_le
          (centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i - deriv (fun y ↦ v y tn) xi)
          (deriv (fun y ↦ v y tn) xi)
      have hh2_le : C₁ / 6 * h ^ 2 ≤ C₁ := by
        have : h ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith [(hvx_bd tn htn_mem xi hxi_ioo).1]
    have hlip := (abs_rpow_sub_abs_rpow_le hq1 hfd_le hd_le).trans
      (mul_le_mul_of_nonneg_left hdx_err (by positivity))
    exact (mul_le_mul_of_nonneg_left hlip (abs_nonneg β)).trans (le_of_eq (by ring))
  have hpde := hv.pde xi hxi_ioo tn htn_mem
  have hcomb : forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
      (|v xi tn| ^ (p - 1) * v xi tn +
        β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q) =
      (forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn) -
      (centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi) -
      (β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q) := by
    linarith
  rw [hcomb]
  have htri1 : |(forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn) -
      (centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi) -
      (β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q)| ≤
      |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn| +
      |centralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi| +
      |β * |centralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

/-- Local discretization truncation bound for a $C^{4, 2}$ even solution $v$ of `\eqref{equ:sh1}`
at interior half-grid nodes $0 \le i \le I - 1$, $n < N$. -/
private lemma truncation_error_bound {p q β L T₀ C₁ C₂ B_val h τ : ℝ}
    (hq1 : 1 ≤ q) (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB_ge : 2 * C₁ + 2 ≤ B_val) (hh : 0 < h) (hh1 : h ≤ 1)
    (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    {I N : ℕ} (hL_eq : L = (I : ℝ) * h) (hNT₀ : (N : ℝ) * τ ≤ T₀)
    {v : ℝ → ℝ → ℝ} (hv : IsClassicalDirichletHeatSolution p q β L T₀ v)
    (hv_even : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Icc 0 T₀, v (-x) t = v x t)
    (hvx_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Ioo (-L) L,
      |deriv (fun y ↦ v y t) x| ≤ C₁ ∧
      |iteratedDeriv 3 (fun y ↦ v y t) x| ≤ C₁ ∧
      |iteratedDeriv 4 (fun y ↦ v y t) x| ≤ C₁)
    (hvt_bd : ∀ x ∈ Set.Icc (-L) L, ∀ t ∈ Set.Ioo 0 T₀,
      |iteratedDeriv 2 (fun s ↦ v x s) t| ≤ C₂)
    {n : ℕ} (hn : n < N) {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) ((I : ℤ) - 1)) :
    |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i -
      (|v ((i : ℝ) * h) ((n : ℝ) * τ)| ^ (p - 1) * v ((i : ℝ) * h) ((n : ℝ) * τ) +
        β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) ((n : ℝ) * τ)) i| ^ q)| ≤
      (C₂ / 4 + C₁ / 12 + |β| * q * B_val ^ (q - 1) * (C₁ / 6)) * h ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hB_pos : 0 < B_val := by linarith
  have hi0 : 0 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiI : i ≤ (I : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
  have hI1 : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ I)
  have hh_le_L : h ≤ L := by rw [hL_eq]; nlinarith only [hI1, hh]
  set xi : ℝ := (i : ℝ) * h
  set tn : ℝ := (n : ℝ) * τ
  have hxi_nn : 0 ≤ xi := by dsimp [xi]; positivity
  have hxi_lt_L : xi < L := by
    have : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ (I : ℤ))
    rw [hL_eq]; dsimp [xi]; nlinarith
  have htn_nn : 0 ≤ tn := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have htn1_le : tn + τ ≤ T₀ := by
    have : ((n + 1 : ℕ) : ℝ) * τ ≤ (N : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hτ.le
    dsimp [tn]; push_cast at this; linarith
  have htn_mem : tn ∈ Set.Icc 0 T₀ := ⟨htn_nn, by linarith⟩
  have hxi_mem : xi ∈ Set.Icc (-L) L := ⟨by linarith, by linarith⟩
  have hxi_ioo : xi ∈ Set.Ioo (-L) L := ⟨by linarith, hxi_lt_L⟩
  have hxi_sub_hi : xi + h ≤ L := by
    have : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ (I : ℤ))
    rw [hL_eq]; dsimp [xi]; nlinarith
  have hsub_x : Set.Icc (xi - h) (xi + h) ⊆ Set.Icc (-L) L :=
    Set.Icc_subset_Icc (by linarith only [hh_le_L, hxi_nn]) hxi_sub_hi
  have hsub_x_oo : Set.Ioo (xi - h) (xi + h) ⊆ Set.Ioo (-L) L := fun y hy ↦
    ⟨by linarith only [hh_le_L, hxi_nn, hy.1], by linarith only [hy.2, hxi_sub_hi]⟩
  have hdt_err : |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      deriv (fun s ↦ v xi s) tn| ≤ C₂ / 4 * h ^ 2 := by
    have hsub_t : Set.Icc tn (tn + τ) ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc htn_nn htn1_le
    have h1 := forwardTimeDiff_sub_deriv_le (f := fun s ↦ v xi s) (t := tn) (τ := τ) (M := C₂)
      hτ ((hv.contDiff_t xi hxi_mem).mono hsub_t) (hv.diffAt_t xi hxi_mem tn htn_mem)
      (fun s hs ↦ hvt_bd xi hxi_mem s ⟨htn_nn.trans_lt hs.1, hs.2.trans_le htn1_le⟩)
    have htn1_eq : ((n + 1 : ℕ) : ℝ) * τ = tn + τ := by dsimp [tn]; push_cast; ring
    simp only [forwardTimeDiff_apply, htn1_eq]
    have hτh2 : C₂ * τ / 2 ≤ C₂ / 4 * h ^ 2 := by nlinarith
    exact h1.trans hτh2
  have hdx2_err : |halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
      iteratedDeriv 2 (fun y ↦ v y tn) xi| ≤ C₁ / 12 * h ^ 2 := by
    have h1 := centralDiffX2_sub_deriv_le (f := fun y ↦ v y tn) (x := xi) (h := h) (M := C₁)
      hh ((hv.contDiff_x tn htn_mem).mono hsub_x)
      (fun y hy ↦ (hvx_bd tn htn_mem y (hsub_x_oo hy)).2.2)
    have heq_fd : halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i =
        (v (xi - h) tn - 2 * v xi tn + v (xi + h) tn) / h ^ 2 := by
      by_cases hiz : i = 0
      · simp only [halfCentralDiffX2_apply, hiz, ↓reduceIte, xi, Int.cast_zero, zero_mul,
          zero_sub, zero_add, Int.cast_one, one_mul]
        have hneg : v (-h) tn = v h tn :=
          hv_even h ⟨by linarith, by linarith⟩ tn htn_mem
        rw [hneg]; ring
      · simp only [halfCentralDiffX2_apply, hiz, ↓reduceIte, centralDiffX2_apply, xi]
        have h1x : (((i + 1 : ℤ) : ℝ) * h) = (i : ℝ) * h + h := by push_cast; ring
        have h2x : (((i - 1 : ℤ) : ℝ) * h) = (i : ℝ) * h - h := by push_cast; ring
        rw [h1x, h2x]
    rw [heq_fd]
    linarith
  have hdx_err : |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i -
      deriv (fun y ↦ v y tn) xi| ≤ C₁ / 6 * h ^ 2 := by
    by_cases hiz : i = 0
    · subst hiz
      have hd0 : deriv (fun y ↦ v y tn) 0 = 0 :=
        deriv_zero_of_even_on_Icc hL (fun y hy ↦ hv_even y hy tn htn_mem)
      simp only [halfCentralDiffX_apply, ↓reduceIte, Int.cast_zero, zero_mul, xi, hd0,
        sub_zero, abs_zero]
      positivity
    · have h1 := centralDiffX_sub_deriv_le (f := fun y ↦ v y tn) (x := xi) (h := h) (M := C₁)
        hh (((hv.contDiff_x tn htn_mem).of_le (by decide)).mono hsub_x)
        (fun y hy ↦ (hvx_bd tn htn_mem y (hsub_x_oo hy)).2.1)
      have heq_fd : halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i =
          (v (xi + h) tn - v (xi - h) tn) / (2 * h) := by
        simp only [halfCentralDiffX_apply, hiz, ↓reduceIte, centralDiffX_apply, xi]
        have h1x : (((i + 1 : ℤ) : ℝ) * h) = (i : ℝ) * h + h := by push_cast; ring
        have h2x : (((i - 1 : ℤ) : ℝ) * h) = (i : ℝ) * h - h := by push_cast; ring
        rw [h1x, h2x]
      rw [heq_fd]
      linarith
  have hgrad_err : |β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
      β * |deriv (fun y ↦ v y tn) xi| ^ q| ≤
      |β| * q * B_val ^ (q - 1) * (C₁ / 6 * h ^ 2) := by
    rw [← mul_sub, abs_mul]
    have hd_le : |deriv (fun y ↦ v y tn) xi| ≤ B_val :=
      ((hvx_bd tn htn_mem xi hxi_ioo).1).trans (by linarith)
    have hfd_le : |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ≤ B_val := by
      have htri : |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ≤
          |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i - deriv (fun y ↦ v y tn) xi| +
            |deriv (fun y ↦ v y tn) xi| := by
        simpa using abs_add_le
          (halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i - deriv (fun y ↦ v y tn) xi)
          (deriv (fun y ↦ v y tn) xi)
      have hh2_le : C₁ / 6 * h ^ 2 ≤ C₁ := by
        have : h ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith [(hvx_bd tn htn_mem xi hxi_ioo).1]
    have hlip := (abs_rpow_sub_abs_rpow_le hq1 hfd_le hd_le).trans
      (mul_le_mul_of_nonneg_left hdx_err (by positivity))
    exact (mul_le_mul_of_nonneg_left hlip (abs_nonneg β)).trans (le_of_eq (by ring))
  have hpde := hv.pde xi hxi_ioo tn htn_mem
  have hcomb : forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
      halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
      (|v xi tn| ^ (p - 1) * v xi tn +
        β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q) =
      (forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn) -
      (halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi) -
      (β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q) := by
    linarith
  rw [hcomb]
  have htri1 : |(forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn) -
      (halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi) -
      (β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q)| ≤
      |forwardTimeDiff τ (fun m j ↦ v ((j : ℝ) * h) ((m : ℝ) * τ)) n i -
        deriv (fun s ↦ v xi s) tn| +
      |halfCentralDiffX2 h (fun j ↦ v ((j : ℝ) * h) tn) i -
        iteratedDeriv 2 (fun y ↦ v y tn) xi| +
      |β * |halfCentralDiffX h (fun j ↦ v ((j : ℝ) * h) tn) i| ^ q -
        β * |deriv (fun y ↦ v y tn) xi| ^ q| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

/-- Nodal exactness of `spatialInterp` at grid points `x_i = i * h` for `-I ≤ i ≤ I`. -/
lemma spatialInterp_node_eq {I : ℕ} (hI : 1 ≤ I) {h : ℝ} (hh : 0 < h)
    (φ : ℤ → ℝ) {i : ℤ} (hi : i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ)) :
    spatialInterp I h φ ((i : ℝ) * h) = φ i := by
  rw [spatialInterp_eq_spaceTimeInterp hI le_rfl hh zero_lt_one (fun _ j ↦ φ j)
    ((i : ℝ) * h) (Nat.zero_le 1)]
  simpa using spaceTimeInterp_node hI le_rfl hh zero_lt_one (fun _ j ↦ φ j)
    (Finset.mem_Icc.mp hi) (Nat.zero_le 1)

/-- Nodal exactness of `temporalInterp` at time nodes `t_n = n * τ` for `n ≤ N`. -/
lemma temporalInterp_node_eq {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    (ψ : ℕ → ℝ) {n : ℕ} (hn : n ≤ N) :
    temporalInterp N τ ψ ((n : ℝ) * τ) = ψ n := by
  rw [temporalInterp_def]
  simp only [hN, ↓reduceIte]
  rw [cellIndexT_def]
  have hdiv : ((n : ℝ) * τ) / τ = (n : ℝ) := mul_div_cancel_right₀ _ hτ.ne'
  rw [hdiv, Int.floor_natCast, Int.toNat_natCast]
  rcases eq_or_ne n N with rfl | hnN
  · rw [Nat.min_eq_left (Nat.sub_le n 1)]
    have hN1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    have hw0 : (((n - 1 : ℕ) : ℝ) * τ + τ - (n : ℝ) * τ) / τ = 0 := by
      have : ((n - 1 : ℕ) : ℝ) * τ + τ = (n : ℝ) * τ := by
        calc ((n - 1 : ℕ) : ℝ) * τ + τ = (((n - 1 : ℕ) : ℝ) + 1) * τ := by ring
          _ = (n : ℝ) * τ := by rw [hN1]
      rw [this, sub_self, zero_div]
    have hw1 : ((n : ℝ) * τ - ((n - 1 : ℕ) : ℝ) * τ) / τ = 1 := by
      have : (n : ℝ) * τ - ((n - 1 : ℕ) : ℝ) * τ = τ := by
        calc (n : ℝ) * τ - ((n - 1 : ℕ) : ℝ) * τ =
            (((n - 1 : ℕ) : ℝ) + 1) * τ - ((n - 1 : ℕ) : ℝ) * τ := by rw [hN1]
          _ = τ := by ring
      rw [this, div_self hτ.ne']
    rw [hw0, hw1, zero_mul, one_mul, zero_add, Nat.sub_add_cancel hN]
  · rw [Nat.min_eq_right (by omega : n ≤ N - 1)]
    have hw0 : ((n : ℝ) * τ + τ - (n : ℝ) * τ) / τ = 1 := by
      rw [add_sub_cancel_left, div_self hτ.ne']
    have hw1 : ((n : ℝ) * τ - (n : ℝ) * τ) / τ = 0 := by rw [sub_self, zero_div]
    rw [hw0, hw1, one_mul, zero_mul, add_zero]

end LocalTruncation

end Papers.arxiv_1403_7547
