module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Sun, Gang Zhu, Chao Shen, Xuan Li,
   Zhangdui Zhong, "A Low-Complexity Algorithm for Throughput Maximization in Wireless Powered
   Communication Networks", arXiv:1403.3665 (v1), https://arxiv.org/abs/1403.3665. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# SISO Wireless Powered Communication Network System Model

This module formalizes the harvest-then-transmit SISO wireless powered communication network
(WPCN) system model and achievable user throughput function from Section II of
`arXiv:1403.3665v1`.

## Main declarations

- `WpcnParams`: physical channel, noise, energy-harvesting efficiency, and transmit-power
  parameters of a $K$-user SISO WPCN.
- `WpcnParams.ofChannelAmplitudes`: construction of `WpcnParams` from complex quasi-static
  flat-fading channel gains $\tilde{h}_i, \tilde{g}_i \in \mathbb{C}$.
- `WpcnParams.snrFactor`: effective user SNR gain factor
  $\gamma_i = \xi_i h_i g_i P_{\max} / (\Gamma \sigma_i^2)$.
- `userThroughput`: achievable uplink throughput
  $R(\gamma, \tau_0, \tau) = \tau \log_2(1 + \gamma \tau_0 / \tau)$.
- `signalThroughput_le_userThroughput`: energy-harvesting upper bound on achievable throughput.
- `strictMonoOn_userThroughput_left`, `strictMonoOn_userThroughput_right`,
  `concaveOn_userThroughput`, `strictConcaveOn_userThroughput_segment`, and
  `continuousOn_userThroughput`: monotonicity, joint/directional concavity, and continuity.
- `TimeSimplex` and `ulSimplex`: normalized frame time-allocation simplices.

## Source correspondence

- `IGBSG_V7.tex:93-131` (Section II, Fig. 1, Eqs. (1)–(5))
- `IGBSG_V7.tex:198-201` (uplink simplex $\mathcal{T}(\tau_0)$)
-/

public section

namespace Papers.arxiv_1403_3665

open scoped BigOperators

/-- Physical parameters of a $K$-user SISO wireless powered communication network operating under
the harvest-then-transmit TDMA protocol (`IGBSG_V7.tex:93-131`). -/
@[ext]
structure WpcnParams (K : ℕ) where
  /-- Energy harvesting efficiency $\xi_i \in (0, 1)$ at user $U_i$. -/
  ξ : Fin K → ℝ
  /-- Downlink power gain $h_i > 0$ from the hybrid AP to user $U_i$. -/
  h : Fin K → ℝ
  /-- Uplink power gain $g_i > 0$ from user $U_i$ to the hybrid AP. -/
  g : Fin K → ℝ
  /-- Additive Gaussian noise variance $\sigma_i^2 > 0$ at the hybrid AP in slot $i$. -/
  σSq : Fin K → ℝ
  /-- Maximum hybrid AP downlink transmit power $P_{\max} > 0$. -/
  pMax : ℝ
  /-- Modulation-and-coding SNR gap $\Gamma > 0$. -/
  snrGap : ℝ
  /-- Strict positivity of energy harvesting efficiencies. -/
  hξ₀ : ∀ i, 0 < ξ i
  /-- Strict upper bound $\xi_i < 1$ on energy harvesting efficiencies. -/
  hξ₁ : ∀ i, ξ i < 1
  /-- Strict positivity of downlink channel power gains. -/
  hh : ∀ i, 0 < h i
  /-- Strict positivity of uplink channel power gains. -/
  hg : ∀ i, 0 < g i
  /-- Strict positivity of receiver noise variances. -/
  hσ : ∀ i, 0 < σSq i
  /-- Strict positivity of maximum downlink transmit power. -/
  hpMax : 0 < pMax
  /-- Strict positivity of the SNR gap. -/
  hGamma : 0 < snrGap

/-- Construct `WpcnParams` from complex quasi-static flat-fading downlink and uplink channel
coefficients $\tilde{h}_i, \tilde{g}_i \in \mathbb{C}$ via $h_i = \|\tilde{h}_i\|^2$ and
$g_i = \|\tilde{g}_i\|^2$ (`IGBSG_V7.tex:108-113`). -/
noncomputable def WpcnParams.ofChannelAmplitudes {K : ℕ}
    (ξ : Fin K → ℝ) (hTilde gTilde : Fin K → ℂ) (σSq : Fin K → ℝ)
    (pMax snrGap : ℝ)
    (hξ₀ : ∀ i, 0 < ξ i) (hξ₁ : ∀ i, ξ i < 1)
    (hhTilde : ∀ i, hTilde i ≠ 0) (hgTilde : ∀ i, gTilde i ≠ 0)
    (hσ : ∀ i, 0 < σSq i) (hpMax : 0 < pMax) (hGamma : 0 < snrGap) : WpcnParams K where
  ξ := ξ
  h := fun i ↦ ‖hTilde i‖ ^ 2
  g := fun i ↦ ‖gTilde i‖ ^ 2
  σSq := σSq
  pMax := pMax
  snrGap := snrGap
  hξ₀ := hξ₀
  hξ₁ := hξ₁
  hh := fun i ↦ sq_pos_of_pos (norm_pos_iff.mpr (hhTilde i))
  hg := fun i ↦ sq_pos_of_pos (norm_pos_iff.mpr (hgTilde i))
  hσ := hσ
  hpMax := hpMax
  hGamma := hGamma

/-- Every user count $K$ admits a non-degenerate `WpcnParams K` instance. -/
theorem WpcnParams.nonempty (K : ℕ) : Nonempty (WpcnParams K) :=
  ⟨{
    ξ := fun _ ↦ (1 : ℝ) / 2
    h := fun _ ↦ 1
    g := fun _ ↦ 1
    σSq := fun _ ↦ 1
    pMax := 1
    snrGap := 1
    hξ₀ := fun _ ↦ by norm_num
    hξ₁ := fun _ ↦ by norm_num
    hh := fun _ ↦ by norm_num
    hg := fun _ ↦ by norm_num
    hσ := fun _ ↦ by norm_num
    hpMax := by norm_num
    hGamma := by norm_num
  }⟩

/-- Two-user asymmetric WPCN benchmark configuration with user distances $d_1 = 5\text{ m}$ and
$d_2 = 10\text{ m}$, path-loss gains $h_i = g_i = 10^{-3} d_i^{-2}$, and $\xi_i = 1/2$
(`IGBSG_V7.tex:330-332`, `IGBSG_V7.tex:365-366`). -/
noncomputable def WpcnParams.benchmarkTwoUser : WpcnParams 2 where
  ξ := fun _ ↦ (1 : ℝ) / 2
  h := fun i ↦ if i = 0 then (1 : ℝ) / 25000 else (1 : ℝ) / 100000
  g := fun i ↦ if i = 0 then (1 : ℝ) / 25000 else (1 : ℝ) / 100000
  σSq := fun _ ↦ (1 : ℝ) / 10 ^ 13
  pMax := (1 : ℝ) / 1000
  snrGap := (19 : ℝ) / 2
  hξ₀ := fun _ ↦ by norm_num
  hξ₁ := fun _ ↦ by norm_num
  hh := fun i ↦ by fin_cases i <;> norm_num
  hg := fun i ↦ by fin_cases i <;> norm_num
  hσ := fun _ ↦ by norm_num
  hpMax := by norm_num
  hGamma := by norm_num

/-- Effective user SNR gain factor $\gamma_i = \frac{\xi_i h_i g_i P_{\max}}{\Gamma \sigma_i^2}$
(`IGBSG_V7.tex:130`). -/
@[expose] noncomputable def WpcnParams.snrFactor {K : ℕ} (P : WpcnParams K) (i : Fin K) : ℝ :=
  P.ξ i * P.h i * P.g i * P.pMax / (P.snrGap * P.σSq i)

theorem WpcnParams.snrFactor_def {K : ℕ} (P : WpcnParams K) (i : Fin K) :
    P.snrFactor i = P.ξ i * P.h i * P.g i * P.pMax / (P.snrGap * P.σSq i) := rfl

/-- The effective SNR gain factor $\gamma_i$ is strictly positive for every user $i$. -/
theorem WpcnParams.snrFactor_pos {K : ℕ} (P : WpcnParams K) (i : Fin K) :
    0 < P.snrFactor i := by
  rw [WpcnParams.snrFactor_def]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (P.hξ₀ i) (P.hh i)) (P.hg i)) P.hpMax)
    (mul_pos P.hGamma (P.hσ i))

/-- Upper bound $\tau_0 \xi_i h_i P_{\max}$ on energy harvested by user $U_i$ during downlink
time fraction $\tau_0$ (`IGBSG_V7.tex:111`). -/
@[expose] noncomputable def harvestedEnergyBound {K : ℕ} (P : WpcnParams K) (τ₀ : ℝ) (i : Fin K) :
    ℝ :=
  τ₀ * P.ξ i * P.h i * P.pMax

theorem harvestedEnergyBound_def {K : ℕ} (P : WpcnParams K) (τ₀ : ℝ) (i : Fin K) :
    harvestedEnergyBound P τ₀ i = τ₀ * P.ξ i * P.h i * P.pMax := rfl

/-- Achievable uplink throughput of user $U_i$ given uplink slot duration $\tau_i$ and harvested
energy $E_i$, using average transmit power $P_i = E_i / \tau_i$ (`IGBSG_V7.tex:119-128`). -/
@[expose] noncomputable def signalThroughput {K : ℕ} (P : WpcnParams K) (τ_i E_i : ℝ) (i : Fin K) :
    ℝ :=
  τ_i * Real.logb 2 (1 + P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i))

theorem signalThroughput_def {K : ℕ} (P : WpcnParams K) (τ_i E_i : ℝ) (i : Fin K) :
    signalThroughput P τ_i E_i i =
      τ_i * Real.logb 2 (1 + P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i)) := rfl

/-- Single-user achievable throughput function
$R(\gamma, \tau_0, \tau) = \tau \log_2(1 + \gamma \tau_0 / \tau)$ in bps/Hz
(`IGBSG_V7.tex:127-128`). At $\tau = 0$, Lean's division convention $x / 0 = 0$ yields
$0 \cdot \log_2(1) = 0$, matching the continuous limit as $\tau \to 0^+$. -/
@[expose] noncomputable def userThroughput (γ τ₀ τ : ℝ) : ℝ :=
  τ * Real.logb 2 (1 + γ * τ₀ / τ)

theorem userThroughput_def (γ τ₀ τ : ℝ) :
    userThroughput γ τ₀ τ = τ * Real.logb 2 (1 + γ * τ₀ / τ) := rfl

@[simp]
theorem userThroughput_zero_left (γ τ : ℝ) : userThroughput γ 0 τ = 0 := by
  simp [userThroughput_def]

@[simp]
theorem userThroughput_zero_right (γ τ₀ : ℝ) : userThroughput γ τ₀ 0 = 0 := by
  simp [userThroughput_def]

/-- Energy-harvesting throughput inequality (`IGBSG_V7.tex:127-128`): when harvested energy
satisfies $0 \le E_i \le \tau_0 \xi_i h_i P_{\max}$, the signal throughput is bounded above by
$R(\gamma_i, \tau_0, \tau_i)$. -/
theorem signalThroughput_le_userThroughput {K : ℕ} (P : WpcnParams K) {i : Fin K} {τ₀ τ_i E_i : ℝ}
    (hτ_i : 0 ≤ τ_i) (hE₀ : 0 ≤ E_i) (hE_ub : E_i ≤ harvestedEnergyBound P τ₀ i) :
    signalThroughput P τ_i E_i i ≤ userThroughput (P.snrFactor i) τ₀ τ_i := by
  rcases hτ_i.eq_or_lt with rfl | hτ_pos
  · simp [signalThroughput_def]
  rw [signalThroughput_def, userThroughput_def, WpcnParams.snrFactor_def,
    harvestedEnergyBound_def] at *
  refine mul_le_mul_of_nonneg_left ?_ hτ_pos.le
  have hden_pos : 0 < P.snrGap * P.σSq i := mul_pos P.hGamma (P.hσ i)
  have harg₁ : 0 < 1 + P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i) := by
    have : 0 ≤ P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i) :=
      div_nonneg (mul_nonneg (P.hg i).le (div_nonneg hE₀ hτ_pos.le)) hden_pos.le
    linarith
  refine Real.logb_le_logb_of_le (by norm_num) harg₁ ?_
  have hmul : P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i) ≤
      P.ξ i * P.h i * P.g i * P.pMax / (P.snrGap * P.σSq i) * τ₀ / τ_i := by
    have hE_div : E_i / τ_i ≤ τ₀ * P.ξ i * P.h i * P.pMax / τ_i :=
      div_le_div_of_nonneg_right hE_ub hτ_pos.le
    have hg_mul : P.g i * (E_i / τ_i) ≤ P.g i * (τ₀ * P.ξ i * P.h i * P.pMax / τ_i) :=
      mul_le_mul_of_nonneg_left hE_div (P.hg i).le
    have hdiv : P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i) ≤
        P.g i * (τ₀ * P.ξ i * P.h i * P.pMax / τ_i) / (P.snrGap * P.σSq i) :=
      div_le_div_of_nonneg_right hg_mul hden_pos.le
    calc
      P.g i * (E_i / τ_i) / (P.snrGap * P.σSq i)
        ≤ P.g i * (τ₀ * P.ξ i * P.h i * P.pMax / τ_i) / (P.snrGap * P.σSq i) := hdiv
      _ = P.ξ i * P.h i * P.g i * P.pMax / (P.snrGap * P.σSq i) * τ₀ / τ_i := by ring
  linarith

/-- Nonnegativity of `userThroughput` on the nonnegative quadrant. -/
theorem userThroughput_nonneg {γ τ₀ τ : ℝ} (hγ : 0 ≤ γ) (hτ₀ : 0 ≤ τ₀) (hτ : 0 ≤ τ) :
    0 ≤ userThroughput γ τ₀ τ := by
  rw [userThroughput_def]
  have h1 : 1 ≤ 1 + γ * τ₀ / τ := by
    have : 0 ≤ γ * τ₀ / τ := div_nonneg (mul_nonneg hγ hτ₀) hτ
    linarith
  have hlog : 0 ≤ Real.logb 2 (1 + γ * τ₀ / τ) :=
    Real.logb_nonneg (by norm_num) h1
  exact mul_nonneg hτ hlog

/-- Strict positivity of `userThroughput` for strictly positive $\gamma, \tau_0, \tau$. -/
theorem userThroughput_pos {γ τ₀ τ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) (hτ : 0 < τ) :
    0 < userThroughput γ τ₀ τ := by
  rw [userThroughput_def]
  have h1 : 1 < 1 + γ * τ₀ / τ := by
    have : 0 < γ * τ₀ / τ := div_pos (mul_pos hγ hτ₀) hτ
    linarith
  have hlog : 0 < Real.logb 2 (1 + γ * τ₀ / τ) :=
    Real.logb_pos (by norm_num) h1
  exact mul_pos hτ hlog

/-- Positive homogeneity of degree $1$ of `userThroughput` in $(\tau_0, \tau)$. -/
theorem userThroughput_smul (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) (τ₀ τ : ℝ) :
    userThroughput γ (c * τ₀) (c * τ) = c * userThroughput γ τ₀ τ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  rw [userThroughput_def, userThroughput_def]
  have hdiv : γ * (c * τ₀) / (c * τ) = γ * τ₀ / τ := by
    have hc_ne : c ≠ 0 := hc_pos.ne'
    calc
      γ * (c * τ₀) / (c * τ) = (c * (γ * τ₀)) / (c * τ) := by ring
      _ = γ * τ₀ / τ := mul_div_mul_left _ _ hc_ne
  rw [hdiv]
  ring

/-- Perspective representation
$R(\gamma, \tau_0, \tau) = \tau \log_2(1 + \gamma (\tau_0 / \tau))$. -/
theorem userThroughput_eq_perspective (γ τ₀ τ : ℝ) :
    userThroughput γ τ₀ τ = τ * Real.logb 2 (1 + γ * (τ₀ / τ)) := by
  rw [userThroughput_def, mul_div_assoc]

/-- For $\gamma > 0$ and $\tau > 0$, $\tau_0 \mapsto R(\gamma, \tau_0, \tau)$ is strictly
increasing on $[0, \infty)$. -/
theorem strictMonoOn_userThroughput_left {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    StrictMonoOn (fun τ₀ ↦ userThroughput γ τ₀ τ) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [userThroughput_def, userThroughput_def]
  refine mul_lt_mul_of_pos_left ?_ hτ
  have harg₁ : 0 < 1 + γ * x / τ := by
    have : 0 ≤ γ * x / τ := div_nonneg (mul_nonneg hγ.le hx) hτ.le
    linarith
  have harg_lt : 1 + γ * x / τ < 1 + γ * y / τ := by
    have : γ * x / τ < γ * y / τ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hγ) hτ
    linarith
  exact Real.logb_lt_logb (by norm_num) harg₁ harg_lt

/-- For $\gamma > 0$ and $\tau_0 > 0$, $\tau \mapsto R(\gamma, \tau_0, \tau)$ is strictly
increasing on $[0, \infty)$ (`IGBSG_V7.tex:275`). -/
theorem strictMonoOn_userThroughput_right {γ τ₀ : ℝ} (hγ : 0 < γ) (hτ₀ : 0 < τ₀) :
    StrictMonoOn (fun τ ↦ userThroughput γ τ₀ τ) (Set.Ici (0 : ℝ)) := by
  set c : ℝ := γ * τ₀
  have hc : 0 < c := mul_pos hγ hτ₀
  set φ : ℝ → ℝ := fun x ↦ x * Real.log (1 + c / x)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ (Real.log (1 + c / x) - c / (x + c)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hxc_pos : 0 < x + c := add_pos hx hc
    have harg_pos : 0 < 1 + c / x := add_pos zero_lt_one (div_pos hc hx)
    have h1 : HasDerivAt (fun t ↦ c / t) (-c / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hx_ne).const_mul c
      have hfun : (fun t ↦ c * t⁻¹) = (fun t ↦ c / t) := funext fun t ↦ (div_eq_mul_inv c t).symm
      rw [hfun] at hinv
      convert hinv using 1
      ring
    have h2 : HasDerivAt (fun t ↦ 1 + c / t) (-c / x ^ 2) x := by
      simpa using h1.const_add 1
    have h3 : HasDerivAt (fun t ↦ Real.log (1 + c / t)) ((-c / x ^ 2) / (1 + c / x)) x :=
      h2.log harg_pos.ne'
    have h4 : HasDerivAt (fun t ↦ t * Real.log (1 + c / t))
        (1 * Real.log (1 + c / x) + x * ((-c / x ^ 2) / (1 + c / x))) x :=
      (hasDerivAt_id x).mul h3
    convert h4 using 1
    field_simp [hx_ne, hxc_pos.ne']
    ring
  have hderiv_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < Real.log (1 + c / x) - c / (x + c) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hxc_pos : 0 < x + c := add_pos hx_pos hc
    have hinv_pos : 0 < x / (x + c) := div_pos hx_pos hxc_pos
    have hinv_ne : x / (x + c) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hxc_pos.ne'] at h
      linarith
    have hlog_lt := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
    have hlog_inv : Real.log (1 + c / x) = -Real.log (x / (x + c)) := by
      have h1 : 1 + c / x = (x / (x + c))⁻¹ := by
        field_simp [hx_pos.ne', hxc_pos.ne']
      rw [h1, Real.log_inv]
    have hsub : -c / (x + c) = x / (x + c) - 1 := by
      field_simp [hxc_pos.ne']
      ring
    have hrew : Real.log (1 + c / x) - c / (x + c) =
        (x / (x + c) - 1) - Real.log (x / (x + c)) := by
      rw [hlog_inv, ← hsub]
      ring
    linarith
  have hmono_pos : StrictMonoOn φ (Set.Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [(hderiv x hx).deriv]
        exact hderiv_pos x hx)
  intro x hx y hy hxy
  dsimp only
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [userThroughput_zero_right]
    exact userThroughput_pos hγ hτ₀ hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt := hmono_pos hx_pos (lt_trans hx_pos hxy) hxy
  rw [userThroughput_def, userThroughput_def]
  simp only [Real.logb]
  calc
    x * (Real.log (1 + γ * τ₀ / x) / Real.log 2) = φ x / Real.log 2 := by
      simp only [φ, c]; ring
    _ < φ y / Real.log 2 := div_lt_div_of_pos_right hlt hlog2
    _ = y * (Real.log (1 + γ * τ₀ / y) / Real.log 2) := by
      simp only [φ, c]; ring

/-- The single-variable utility function $t \mapsto \log_2(1 + \gamma t)$ is strictly concave on
$[0, \infty)$ for $\gamma > 0$. -/
theorem strictConcaveOn_logb_one_add_mul {γ : ℝ} (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.logb 2 (1 + γ * t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < 1 + γ * x := by
    have : 0 ≤ γ * x := mul_nonneg hγ.le hx
    linarith
  have hy' : 0 < 1 + γ * y := by
    have : 0 ≤ γ * y := mul_nonneg hγ.le hy
    linarith
  have hne' : 1 + γ * x ≠ 1 + γ * y := by
    intro h
    apply hxy
    exact mul_left_cancel₀ hγ.ne' (by linarith)
  have hlog := strictConcaveOn_log_Ioi.2 hx' hy' hne' ha hb hab
  have hcomb : a * (1 + γ * x) + b * (1 + γ * y) = 1 + γ * (a * x + b * y) := by
    calc
      a * (1 + γ * x) + b * (1 + γ * y) = (a + b) + γ * (a * x + b * y) := by ring
      _ = 1 + γ * (a * x + b * y) := by rw [hab]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, smul_eq_mul] at hlog ⊢
  rw [hcomb] at hlog
  calc
    a * (Real.log (1 + γ * x) / Real.log 2) + b * (Real.log (1 + γ * y) / Real.log 2)
      = (a * Real.log (1 + γ * x) + b * Real.log (1 + γ * y)) / Real.log 2 := by ring
    _ < Real.log (1 + γ * (a * x + b * y)) / Real.log 2 :=
      div_lt_div_of_pos_right hlog hlog2

/-- Core perspective inequality: for $\gamma > 0$, $(a_1, b_1), (a_2, b_2) \in \mathbb{R}_{> 0}^2$,
and $\theta \in (0, 1)$, concavity holds with strict inequality whenever $a_1 b_2 \neq a_2 b_1$. -/
private theorem perspective_logb_combo {γ a₁ b₁ a₂ b₂ θ : ℝ} (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    θ * userThroughput γ a₁ b₁ + (1 - θ) * userThroughput γ a₂ b₂ ≤
      userThroughput γ (θ * a₁ + (1 - θ) * a₂) (θ * b₁ + (1 - θ) * b₂) ∧
    (a₁ * b₂ ≠ a₂ * b₁ →
      θ * userThroughput γ a₁ b₁ + (1 - θ) * userThroughput γ a₂ b₂ <
        userThroughput γ (θ * a₁ + (1 - θ) * a₂) (θ * b₁ + (1 - θ) * b₂)) := by
  set B : ℝ := θ * b₁ + (1 - θ) * b₂
  have hB : 0 < B := add_pos (mul_pos hθ₀ hb₁) (mul_pos (sub_pos.mpr hθ₁) hb₂)
  set w₁ : ℝ := θ * b₁ / B
  set w₂ : ℝ := (1 - θ) * b₂ / B
  have hw₁ : 0 < w₁ := div_pos (mul_pos hθ₀ hb₁) hB
  have hw₂ : 0 < w₂ := div_pos (mul_pos (sub_pos.mpr hθ₁) hb₂) hB
  have hw_sum : w₁ + w₂ = 1 := by
    simp only [w₁, w₂, B]
    field_simp [hB.ne']
  set t₁ : ℝ := a₁ / b₁
  set t₂ : ℝ := a₂ / b₂
  have ht₁ : t₁ ∈ Set.Ici (0 : ℝ) := div_nonneg ha₁.le hb₁.le
  have ht₂ : t₂ ∈ Set.Ici (0 : ℝ) := div_nonneg ha₂.le hb₂.le
  have hwt : w₁ * t₁ + w₂ * t₂ = (θ * a₁ + (1 - θ) * a₂) / B := by
    simp only [w₁, w₂, t₁, t₂]
    field_simp [hb₁.ne', hb₂.ne', hB.ne']
  have hsc := strictConcaveOn_logb_one_add_mul hγ
  have hconc := hsc.concaveOn
  have hle_inner := hconc.2 ht₁ ht₂ hw₁.le hw₂.le hw_sum
  simp only [smul_eq_mul] at hle_inner
  rw [hwt] at hle_inner
  have hle : θ * userThroughput γ a₁ b₁ + (1 - θ) * userThroughput γ a₂ b₂ ≤
      userThroughput γ (θ * a₁ + (1 - θ) * a₂) B := by
    have h1 := mul_le_mul_of_nonneg_left hle_inner hB.le
    rw [userThroughput_eq_perspective, userThroughput_eq_perspective, userThroughput_eq_perspective]
    calc
      θ * (b₁ * Real.logb 2 (1 + γ * t₁)) + (1 - θ) * (b₂ * Real.logb 2 (1 + γ * t₂))
        = B * (w₁ * Real.logb 2 (1 + γ * t₁) + w₂ * Real.logb 2 (1 + γ * t₂)) := by
          simp only [w₁, w₂]
          field_simp [hB.ne']
      _ ≤ B * Real.logb 2 (1 + γ * ((θ * a₁ + (1 - θ) * a₂) / B)) := h1
  refine ⟨hle, fun hneq ↦ ?_⟩
  have ht_ne : t₁ ≠ t₂ := by
    intro heq
    apply hneq
    simp only [t₁, t₂] at heq
    exact (div_eq_div_iff hb₁.ne' hb₂.ne').mp heq
  have hlt_inner := hsc.2 ht₁ ht₂ ht_ne hw₁ hw₂ hw_sum
  simp only [smul_eq_mul] at hlt_inner
  rw [hwt] at hlt_inner
  have h1 := mul_lt_mul_of_pos_left hlt_inner hB
  rw [userThroughput_eq_perspective, userThroughput_eq_perspective, userThroughput_eq_perspective]
  calc
    θ * (b₁ * Real.logb 2 (1 + γ * t₁)) + (1 - θ) * (b₂ * Real.logb 2 (1 + γ * t₂))
      = B * (w₁ * Real.logb 2 (1 + γ * t₁) + w₂ * Real.logb 2 (1 + γ * t₂)) := by
        simp only [w₁, w₂]
        field_simp [hB.ne']
    _ < B * Real.logb 2 (1 + γ * ((θ * a₁ + (1 - θ) * a₂) / B)) := h1

/-- Joint concavity of $R(\gamma, \tau_0, \tau)$ on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$
for every $\gamma \ge 0$ (`IGBSG_V7.tex:155`, `IGBSG_V7.tex:416`). -/
theorem concaveOn_userThroughput {γ : ℝ} (hγ : 0 ≤ γ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ userThroughput γ p.1 p.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp [userThroughput_def]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha1 : a < 1 := by linarith
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  change 0 ≤ x1 at hx1
  change 0 ≤ x2 at hx2
  change 0 ≤ y1 at hy1
  change 0 ≤ y2 at hy2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rcases hx1.eq_or_lt with hx1_eq | hx1_pos
  · rw [← hx1_eq]
    simp only [userThroughput_zero_left, mul_zero, zero_add]
    rcases hy1.eq_or_lt with hy1_eq | hy1_pos
    · rw [← hy1_eq]
      simp [userThroughput_def]
    rcases hy2.eq_or_lt with hy2_eq | hy2_pos
    · rw [← hy2_eq]
      simp only [userThroughput_zero_right, mul_zero, add_zero]
      exact userThroughput_nonneg hγ_pos.le
        (mul_nonneg (sub_nonneg.mpr ha1.le) hy1_pos.le) (mul_nonneg ha_pos.le hx2)
    have hsmul : (1 - a) * userThroughput γ y1 y2 =
        userThroughput γ ((1 - a) * y1) ((1 - a) * y2) :=
      (userThroughput_smul γ (sub_nonneg.mpr ha1.le) y1 y2).symm
    rw [hsmul]
    exact (strictMonoOn_userThroughput_right hγ_pos
      (mul_pos (sub_pos.mpr ha1) hy1_pos)).monotoneOn
      (mul_nonneg (sub_nonneg.mpr ha1.le) hy2_pos.le)
      (add_nonneg (mul_nonneg ha_pos.le hx2) (mul_nonneg (sub_nonneg.mpr ha1.le) hy2_pos.le))
      (by linarith [mul_nonneg ha_pos.le hx2])
  rcases hx2.eq_or_lt with hx2_eq | hx2_pos
  · rw [← hx2_eq]
    simp only [userThroughput_zero_right, mul_zero, zero_add]
    rcases hy2.eq_or_lt with hy2_eq | hy2_pos
    · rw [← hy2_eq]
      simp only [userThroughput_zero_right, mul_zero]
      exact le_rfl
    have hsmul : (1 - a) * userThroughput γ y1 y2 =
        userThroughput γ ((1 - a) * y1) ((1 - a) * y2) :=
      (userThroughput_smul γ (sub_nonneg.mpr ha1.le) y1 y2).symm
    rw [hsmul]
    exact (strictMonoOn_userThroughput_left hγ_pos
      (mul_pos (sub_pos.mpr ha1) hy2_pos)).monotoneOn
      (mul_nonneg (sub_nonneg.mpr ha1.le) hy1)
      (add_nonneg (mul_nonneg ha_pos.le hx1_pos.le) (mul_nonneg (sub_nonneg.mpr ha1.le) hy1))
      (by linarith [mul_nonneg ha_pos.le hx1_pos.le])
  rcases hy1.eq_or_lt with hy1_eq | hy1_pos
  · rw [← hy1_eq]
    simp only [userThroughput_zero_left, mul_zero, add_zero]
    have hsmul : a * userThroughput γ x1 x2 = userThroughput γ (a * x1) (a * x2) :=
      (userThroughput_smul γ ha_pos.le x1 x2).symm
    rw [hsmul]
    exact (strictMonoOn_userThroughput_right hγ_pos (mul_pos ha_pos hx1_pos)).monotoneOn
      (mul_nonneg ha_pos.le hx2_pos.le)
      (add_nonneg (mul_nonneg ha_pos.le hx2_pos.le) (mul_nonneg (sub_nonneg.mpr ha1.le) hy2))
      (by linarith [mul_nonneg (sub_nonneg.mpr ha1.le) hy2])
  rcases hy2.eq_or_lt with hy2_eq | hy2_pos
  · rw [← hy2_eq]
    simp only [userThroughput_zero_right, mul_zero, add_zero]
    have hsmul : a * userThroughput γ x1 x2 = userThroughput γ (a * x1) (a * x2) :=
      (userThroughput_smul γ ha_pos.le x1 x2).symm
    rw [hsmul]
    exact (strictMonoOn_userThroughput_left hγ_pos (mul_pos ha_pos hx2_pos)).monotoneOn
      (mul_nonneg ha_pos.le hx1_pos.le)
      (add_nonneg (mul_nonneg ha_pos.le hx1_pos.le) (mul_nonneg (sub_nonneg.mpr ha1.le) hy1_pos.le))
      (by linarith [mul_nonneg (sub_nonneg.mpr ha1.le) hy1_pos.le])
  exact (perspective_logb_combo hγ_pos hx1_pos hx2_pos hy1_pos hy2_pos ha_pos ha1).1

/-- Strict concavity of $R(\gamma, \cdot, \cdot)$ along any segment in $\mathbb{R}_{> 0}^2$ not
collinear with the origin (`IGBSG_V7.tex:155`, `IGBSG_V7.tex:416`). -/
theorem strictConcaveOn_userThroughput_segment {γ a₁ b₁ a₂ b₂ θ : ℝ} (hγ : 0 < γ)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hnonray : a₁ * b₂ ≠ a₂ * b₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    θ * userThroughput γ a₁ b₁ + (1 - θ) * userThroughput γ a₂ b₂ <
      userThroughput γ (θ * a₁ + (1 - θ) * a₂) (θ * b₁ + (1 - θ) * b₂) :=
  (perspective_logb_combo hγ ha₁ hb₁ ha₂ hb₂ hθ₀ hθ₁).2 hnonray

/-- Elementary sublinear logarithm bound $\log(1 + t) \le 2\sqrt{t}$ for $t \ge 0$. -/
private theorem log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have hsq : 1 + t ≤ (1 + Real.sqrt t) ^ 2 := by
    have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    nlinarith [Real.sqrt_nonneg t]
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 + Real.sqrt t := by linarith [Real.sqrt_nonneg t]
  have hlog1 : Real.log (1 + t) ≤ Real.log ((1 + Real.sqrt t) ^ 2) :=
    Real.log_le_log hpos1 hsq
  have hlog2 : Real.log ((1 + Real.sqrt t) ^ 2) = 2 * Real.log (1 + Real.sqrt t) := by
    rw [Real.log_pow]
    norm_num
  have hlog3 : Real.log (1 + Real.sqrt t) ≤ Real.sqrt t := by
    linarith [Real.log_le_sub_one_of_pos hpos2]
  linarith

/-- Joint continuity of $R(\gamma, \tau_0, \tau)$ on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$
(including the boundary lines $\tau_0 = 0$ and $\tau = 0$). -/
theorem continuousOn_userThroughput {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ userThroughput γ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro ⟨a₀, b₀⟩ ⟨ha₀, hb₀⟩ ε hε
  change 0 ≤ a₀ at ha₀
  change 0 ≤ b₀ at hb₀
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · refine ⟨1, zero_lt_one, fun ⟨a, b⟩ _ _ ↦ ?_⟩
    simp [userThroughput_def, hε]
  rcases hb₀.eq_or_lt with hb₀_eq | hb₀_pos
  · subst hb₀_eq
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set C : ℝ := 2 * Real.sqrt (γ * (a₀ + 1)) / Real.log 2 + 1
    have hC : 0 < C := by
      have : 0 ≤ 2 * Real.sqrt (γ * (a₀ + 1)) / Real.log 2 :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hlog2.le
      linarith
    set δ : ℝ := min 1 ((ε / (2 * C)) ^ 2)
    have hδ : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (by linarith)))
    refine ⟨δ, hδ, fun ⟨a, b⟩ ⟨ha, hb⟩ hdist ↦ ?_⟩
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    have hda : |a - a₀| < δ := lt_of_le_of_lt (le_max_left _ _) hdist
    have hdb : |b - 0| < δ := lt_of_le_of_lt (le_max_right _ _) hdist
    have ha_lt : a < a₀ + 1 := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hda (min_le_left _ _))).2]
    have hb_lt : b < (ε / (2 * C)) ^ 2 := by
      have := (abs_lt.mp (lt_of_lt_of_le hdb (min_le_right _ _))).2
      linarith
    simp only [userThroughput_zero_right, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (userThroughput_nonneg hγ_pos.le ha hb)]
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [hε]
    rw [userThroughput_def]
    have ht_nonneg : 0 ≤ γ * a / b := div_nonneg (mul_nonneg hγ_pos.le ha) hb_pos.le
    have hlog_le : Real.logb 2 (1 + γ * a / b) ≤ 2 * Real.sqrt (γ * a / b) / Real.log 2 := by
      simp only [Real.logb]
      exact div_le_div_of_nonneg_right (log_one_add_le_two_sqrt ht_nonneg) hlog2.le
    have hsqrt_prod : b * Real.sqrt (γ * a / b) = Real.sqrt b * Real.sqrt (γ * a) := by
      rw [Real.sqrt_div (mul_nonneg hγ_pos.le ha), mul_div_assoc']
      have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb_pos.le
      have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
      calc
        b * Real.sqrt (γ * a) / Real.sqrt b
          = (Real.sqrt b * Real.sqrt b) * Real.sqrt (γ * a) / Real.sqrt b := by rw [hsb]
        _ = (Real.sqrt b * Real.sqrt (γ * a)) * Real.sqrt b / Real.sqrt b := by ring
        _ = Real.sqrt b * Real.sqrt (γ * a) := mul_div_cancel_right₀ _ hsb_ne
    have hsqrt_b : Real.sqrt b < ε / (2 * C) := by
      have h1 : Real.sqrt b < Real.sqrt ((ε / (2 * C)) ^ 2) :=
        Real.sqrt_lt_sqrt hb_pos.le hb_lt
      rwa [Real.sqrt_sq (div_pos hε (by linarith)).le] at h1
    have hsqrt_ga : Real.sqrt (γ * a) ≤ Real.sqrt (γ * (a₀ + 1)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha_lt.le hγ_pos.le)
    calc
      b * Real.logb 2 (1 + γ * a / b)
        ≤ b * (2 * Real.sqrt (γ * a / b) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le hb_pos.le
      _ = Real.sqrt b * (2 * Real.sqrt (γ * a) / Real.log 2) := by
          calc
            b * (2 * Real.sqrt (γ * a / b) / Real.log 2)
              = 2 * (b * Real.sqrt (γ * a / b)) / Real.log 2 := by ring
            _ = 2 * (Real.sqrt b * Real.sqrt (γ * a)) / Real.log 2 := by rw [hsqrt_prod]
            _ = Real.sqrt b * (2 * Real.sqrt (γ * a) / Real.log 2) := by ring
      _ ≤ Real.sqrt b * C := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg b)
          have hdiv_le : 2 * Real.sqrt (γ * a) / Real.log 2 ≤
              2 * Real.sqrt (γ * (a₀ + 1)) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ga zero_le_two) hlog2.le
          linarith
      _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right hsqrt_b hC
      _ = ε / 2 := by field_simp [hC.ne']
      _ < ε := half_lt_self hε
  · have harg_pos : 0 < 1 + γ * a₀ / b₀ := by
      have : 0 ≤ γ * a₀ / b₀ := div_nonneg (mul_nonneg hγ_pos.le ha₀) hb₀_pos.le
      linarith
    have harg_cont : ContinuousAt (fun p : ℝ × ℝ ↦ 1 + γ * p.1 / p.2) (a₀, b₀) :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_fst).div
        continuousAt_snd hb₀_pos.ne')
    have hlog_cont :
        ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (1 + γ * p.1 / p.2)) (a₀, b₀) :=
      ContinuousAt.comp (g := Real.log) (f := fun p : ℝ × ℝ ↦ 1 + γ * p.1 / p.2)
        (Real.continuousAt_log harg_pos.ne') harg_cont
    have hdiv_cont :
        ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (1 + γ * p.1 / p.2) / Real.log 2) (a₀, b₀) :=
      hlog_cont.div_const (Real.log 2)
    have hcont_at : ContinuousAt (fun p : ℝ × ℝ ↦ userThroughput γ p.1 p.2) (a₀, b₀) :=
      ContinuousAt.mul (f := fun p : ℝ × ℝ ↦ p.2)
        (g := fun p : ℝ × ℝ ↦ Real.log (1 + γ * p.1 / p.2) / Real.log 2)
        continuousAt_snd hdiv_cont
    rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun p _ hp ↦ h hp⟩

/-- Joint time-allocation simplex
$\{(\tau_0, \bm{\tau}) \in \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}^K \mid
\tau_0 + \sum_{i=1}^K \tau_i \le 1\}$ (`IGBSG_V7.tex:139-140`, `IGBSG_V7.tex:194`). -/
@[expose] def TimeSimplex (K : ℕ) : Set (ℝ × (Fin K → ℝ)) :=
  {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i : Fin K, p.2 i ≤ 1}

theorem mem_timeSimplex_iff {K : ℕ} {p : ℝ × (Fin K → ℝ)} :
    p ∈ TimeSimplex K ↔ 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i : Fin K, p.2 i ≤ 1 :=
  Iff.rfl

/-- Uplink time-allocation simplex for a fixed downlink WPT fraction $\tau_0$:
$\mathcal{T}(\tau_0) = \{\bm{\tau} \in [0, 1]^K \mid \mathbf{1}^T \bm{\tau} \le 1 - \tau_0\}$
(`IGBSG_V7.tex:200`). -/
@[expose] def ulSimplex (K : ℕ) (τ₀ : ℝ) : Set (Fin K → ℝ) :=
  {τ | (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∑ i : Fin K, τ i ≤ 1 - τ₀}

theorem mem_ulSimplex_iff {K : ℕ} {τ₀ : ℝ} {τ : Fin K → ℝ} :
    τ ∈ ulSimplex K τ₀ ↔ (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ ∑ i : Fin K, τ i ≤ 1 - τ₀ :=
  Iff.rfl

/-- Convexity of the joint time-allocation simplex `TimeSimplex K`. -/
theorem convex_timeSimplex (K : ℕ) : Convex ℝ (TimeSimplex K) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxi, hxsum⟩
  rcases hy with ⟨hy0, hyi, hysum⟩
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0), fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hxi i)) (mul_nonneg hb (hyi i))
  · change a * x.1 + b * y.1 + ∑ i : Fin K, (a * x.2 i + b * y.2 i) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      a * x.1 + b * y.1 + (a * ∑ i, x.2 i + b * ∑ i, y.2 i)
        = a * (x.1 + ∑ i, x.2 i) + b * (y.1 + ∑ i, y.2 i) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hxsum ha)
          (mul_le_mul_of_nonneg_left hysum hb)
      _ = 1 := by linarith

/-- Convexity of the uplink slice $\mathcal{T}(\tau_0)$ (`IGBSG_V7.tex:427-435`). -/
theorem convex_ulSimplex (K : ℕ) (τ₀ : ℝ) : Convex ℝ (ulSimplex K τ₀) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxi, hxsum⟩
  rcases hy with ⟨hyi, hysum⟩
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine ⟨add_nonneg (mul_nonneg ha (hxi i).1) (mul_nonneg hb (hyi i).1), ?_⟩
    calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxi i).2 ha) (mul_le_mul_of_nonneg_left (hyi i).2 hb)
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      a * ∑ i, x i + b * ∑ i, y i ≤ a * (1 - τ₀) + b * (1 - τ₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hxsum ha) (mul_le_mul_of_nonneg_left hysum hb)
      _ = 1 - τ₀ := by linear_combination (1 - τ₀) * hab

/-- Nonemptiness of $\mathcal{T}(\tau_0)$ whenever $\tau_0 \le 1$ (witnessed by $\mathbf{0}$). -/
theorem nonempty_ulSimplex (K : ℕ) {τ₀ : ℝ} (hτ₀ : τ₀ ≤ 1) : (ulSimplex K τ₀).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp only [Finset.sum_const_zero]; linarith⟩

/-- Compactness of $\mathcal{T}(\tau_0)$ as a closed subset of the compact cube $[0, 1]^K$. -/
theorem isCompact_ulSimplex (K : ℕ) (τ₀ : ℝ) : IsCompact (ulSimplex K τ₀) := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_sum : Continuous (fun τ : Fin K → ℝ ↦ ∑ i : Fin K, τ i) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have hclosed : IsClosed {τ : Fin K → ℝ | ∑ i : Fin K, τ i ≤ 1 - τ₀} :=
    isClosed_le hcont_sum continuous_const
  have heq : ulSimplex K τ₀ =
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) ∩
        {τ : Fin K → ℝ | ∑ i : Fin K, τ i ≤ 1 - τ₀} := by
    ext τ
    simp only [ulSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left]
  rw [heq]
  exact hcube.inter_right hclosed

end Papers.arxiv_1403_3665
