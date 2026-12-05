module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsien-Pu Chen, Laszlo B. Kish, Claes-Goran
   Granqvist, Gabor Schmera, "On the "cracking" scheme in the paper "A directional coupler
   attack against the Kish key distribution system" by Gunn, Allison and Abbott",
   arXiv:1405.2034, https://arxiv.org/abs/1405.2034, DOI: https://doi.org/10.2478/mms-2014-0033.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_1405_2034.WaveModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lumped-Impedance Circuit, Spectral, Orthogonality, and DC-Artifact Analysis

This module formalizes Figures 2–5 and Sections 2.1–2.3 and 3.4 (Eqs. (6)–(23)) of Chen, Kish,
Granqvist, and Schmera (`arXiv:1405.2034`).

## Main definitions

* `Papers.arxiv_1405_2034.KLJNLoop`: passive lumped-impedance KLJN circuit (Fig. 3,
  `paper.md:77-83`) with Alice's resistance `R_A > 0` at `x = 0`, Bob's resistance `R_B > 0`
  at `x = D`, and passive cable impedance `Z_c : ℂ` (`0 ≤ Z_c.re`).
* `Papers.arxiv_1405_2034.KLJNLoop.current`, `nodeVoltage1`, `nodeVoltage2`: exact Kirchhoff
  loop current (directed from Bob/node 2 to Alice/node 1) and end-node voltages.
* `Papers.arxiv_1405_2034.KLJNLoop.currentPSD`, `voltage1PSD`, `voltage2PSD`, `crossPSD1`,
  `crossPSD2`: exact power spectral densities and voltage-current cross-spectral densities under
  uncorrelated Johnson–Nyquist thermal noise sources `S_{U_A} = α R_A`, `S_{U_B} = α R_B`.

## Main results

* `Papers.arxiv_1405_2034.KLJNLoop.kvl_ohm_unique`: uniqueness of the KVL + Ohm solution, plus
  `literal_eq14_eq16_sign_counterexample` documenting the sign convention between `U₁₂ = U₁ - U₂`
  and `U₂ + R_B I = U_B` in Eqs. (13)–(16) (`paper.md:77,136-154`).
* `Papers.arxiv_1405_2034.KLJNLoop.frequencyDomain_separator_bob`,
  `KLJNLoop.frequencyDomain_separator_alice`, `timeDomain_separator_bob`,
  `timeDomain_separator_alice`: exact frequency- and time-domain lossless separator identities
  (Eqs. 11–18, `paper.md:124-166`).
* `Papers.arxiv_1405_2034.KLJNLoop.voltage1PSD_sub_voltage2PSD`: exact end-voltage PSD
  imbalance `S_{U_1} - S_{U_2} = α ‖Z_c‖² (R_A - R_B) / ‖R_A + R_B + Z_c‖²` (foundation of
  Eqs. 7 and 24).
* `Papers.arxiv_1405_2034.KLJNLoop.crossPSD1_re_eq_zero_of_lossless` and
  `integral_nodeVoltage2_mul_star_current_re_eq_zero`: exact lossless voltage-current active-power
  orthogonality (Eq. 20, `paper.md:183`).
* `Papers.arxiv_1405_2034.variance_add_eq_variance_sub_of_covariance_eq_zero` and
  `integral_norm_sq_lossless_separator_node1_alice`: repaired Pythagorean sign-invariance
  identity for Eq. (21), paired with `literal_eq21_sign_typo_disproof` (`paper.md:189`).
* `Papers.arxiv_1405_2034.integral_nodeVoltage2_mul_star_lossy_integral_re_eq_zero` and
  `integral_norm_sq_lossy_separator_node2`: exact lossy-cable integral orthogonality and separator
  PSD shift (Section 2.3, Eqs. 22–23, `paper.md:207-216`), together with time-domain periodic
  orthogonality `integral_mul_deriv_eq_zero_of_periodic`.
* `Papers.arxiv_1405_2034.hasLaw_linearComb_gaussianReal`: Gaussian closure for linear
  combinations of independent thermal noise sources (Section 2.2 `paper.md:174`, Section 3.2).
* `Papers.arxiv_1405_2034.dc_lossless_voltage_drop_eq_zero` and
  `dc_lossy_separator_enhancement`: Section 3.4 / Fig. 5 parasitic DC current analysis.
* `Papers.arxiv_1405_2034.circuitModel_nonvacuity_witness`: unconditional intended-domain
  witness inhabiting `KLJNLoop` and orthogonal Gaussian `L²` noise modes on `ℝ × ℝ`.
-/

public section

namespace Papers.arxiv_1405_2034

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

/-! ### Lumped-impedance KLJN loop and Kirchhoff's laws (Figs. 2–3, Eqs. 11–18) -/

/-- Passive lumped-impedance KLJN series loop (Fig. 3, `paper.md:77-83`): Alice's resistor
`R_A > 0` at node 1 (`x = 0`), Bob's resistor `R_B > 0` at node 2 (`x = D`), connected by a cable
of passive impedance `Z_c : ℂ` (`0 ≤ Z_c.re`). -/
@[ext]
structure KLJNLoop where
  /-- Alice's termination resistance at `x = 0` (`R_A > 0`). -/
  R_A : ℝ
  /-- Bob's termination resistance at `x = D` (`R_B > 0`). -/
  R_B : ℝ
  /-- Cable impedance `Z_c` (e.g. `j ω L_c` lossless, `R_c` resistive, or `R_c + j ω L_c`). -/
  Z_c : ℂ
  /-- Positivity of Alice's resistance. -/
  hR_A : 0 < R_A
  /-- Positivity of Bob's resistance. -/
  hR_B : 0 < R_B
  /-- Passivity of the cable impedance (`Re Z_c ≥ 0`). -/
  hZ_re : 0 ≤ Z_c.re

namespace KLJNLoop

/-- Lossless purely inductive cable loop `Z_c = j ω L_c` (Fig. 2b, Section 2.2). -/
noncomputable def lossless (R_A R_B : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (ω L_c : ℝ) : KLJNLoop where
  R_A := R_A
  R_B := R_B
  Z_c := Complex.I * ((ω * L_c : ℝ) : ℂ)
  hR_A := hA
  hR_B := hB
  hZ_re := by simp

/-- Loss-dominated purely resistive cable loop `Z_c = R_c` (Fig. 2c, Section 2.3). -/
def lossy (R_A R_B R_c : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c) : KLJNLoop where
  R_A := R_A
  R_B := R_B
  Z_c := (R_c : ℂ)
  hR_A := hA
  hR_B := hB
  hZ_re := by simpa using hRc

/-- Swapping Alice's and Bob's resistors (`(R_A, R_B) ↦ (R_B, R_A)`), representing the opposing
mixed key-exchange bit state. -/
def swap (c : KLJNLoop) : KLJNLoop where
  R_A := c.R_B
  R_B := c.R_A
  Z_c := c.Z_c
  hR_A := c.hR_B
  hR_B := c.hR_A
  hZ_re := c.hZ_re

@[simp]
theorem lossless_R_A (R_A R_B : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (ω L_c : ℝ) :
    (lossless R_A R_B hA hB ω L_c).R_A = R_A := by rfl

@[simp]
theorem lossless_R_B (R_A R_B : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (ω L_c : ℝ) :
    (lossless R_A R_B hA hB ω L_c).R_B = R_B := by rfl

@[simp]
theorem lossless_Z_c (R_A R_B : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (ω L_c : ℝ) :
    (lossless R_A R_B hA hB ω L_c).Z_c = Complex.I * ((ω * L_c : ℝ) : ℂ) := by rfl

@[simp]
theorem lossy_R_A (R_A R_B R_c : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c) :
    (lossy R_A R_B R_c hA hB hRc).R_A = R_A := by rfl

@[simp]
theorem lossy_R_B (R_A R_B R_c : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c) :
    (lossy R_A R_B R_c hA hB hRc).R_B = R_B := by rfl

@[simp]
theorem lossy_Z_c (R_A R_B R_c : ℝ) (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c) :
    (lossy R_A R_B R_c hA hB hRc).Z_c = (R_c : ℂ) := by rfl

@[simp]
theorem swap_R_A (c : KLJNLoop) : c.swap.R_A = c.R_B := by rfl

@[simp]
theorem swap_R_B (c : KLJNLoop) : c.swap.R_B = c.R_A := by rfl

@[simp]
theorem swap_Z_c (c : KLJNLoop) : c.swap.Z_c = c.Z_c := by rfl

/-- Total series loop impedance `R_A + R_B + Z_c`. -/
def totalImpedance (c : KLJNLoop) : ℂ := (c.R_A : ℂ) + (c.R_B : ℂ) + c.Z_c

/-- The real part of `totalImpedance` is strictly positive. -/
theorem totalImpedance_re_pos (c : KLJNLoop) : 0 < c.totalImpedance.re := by
  simp only [totalImpedance, Complex.add_re, Complex.ofReal_re]
  linarith [c.hR_A, c.hR_B, c.hZ_re]

/-- The total loop impedance is nonzero. -/
theorem totalImpedance_ne_zero (c : KLJNLoop) : c.totalImpedance ≠ 0 := by
  intro h
  have hre : c.totalImpedance.re = 0 := by rw [h]; simp
  linarith [c.totalImpedance_re_pos]

/-- The squared norm `‖totalImpedance‖²` is strictly positive. -/
theorem norm_sq_totalImpedance_pos (c : KLJNLoop) : 0 < ‖c.totalImpedance‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr c.totalImpedance_ne_zero) 2

/-- Swapping Alice and Bob leaves the total loop impedance unchanged. -/
theorem totalImpedance_swap (c : KLJNLoop) : c.swap.totalImpedance = c.totalImpedance := by
  simp only [totalImpedance, swap_R_A, swap_R_B, swap_Z_c]
  ring

/-- Series loop current `I = (U_B - U_A) / (R_A + R_B + Z_c)` directed from Bob (node 2, `x = D`)
to Alice (node 1, `x = 0`). -/
noncomputable def current (c : KLJNLoop) (U_A U_B : ℂ) : ℂ :=
  (U_B - U_A) / c.totalImpedance

/-- Node 1 voltage `U₁` at Alice's end (`x = 0`). -/
noncomputable def nodeVoltage1 (c : KLJNLoop) (U_A U_B : ℂ) : ℂ :=
  (((c.R_B : ℂ) + c.Z_c) * U_A + (c.R_A : ℂ) * U_B) / c.totalImpedance

/-- Node 2 voltage `U₂` at Bob's end (`x = D`). -/
noncomputable def nodeVoltage2 (c : KLJNLoop) (U_A U_B : ℂ) : ℂ :=
  ((c.R_B : ℂ) * U_A + ((c.R_A : ℂ) + c.Z_c) * U_B) / c.totalImpedance

/-- Kirchhoff's Voltage Law at Alice's side: `U₁ - R_A I = U_A` (frequency-domain Eq. 18). -/
theorem kvl_alice (c : KLJNLoop) (U_A U_B : ℂ) :
    c.nodeVoltage1 U_A U_B - (c.R_A : ℂ) * c.current U_A U_B = U_A := by
  have hZ := c.totalImpedance_ne_zero
  simp only [nodeVoltage1, current]
  rw [show ((c.R_B : ℂ) + c.Z_c) * U_A + (c.R_A : ℂ) * U_B =
      c.totalImpedance * U_A + (c.R_A : ℂ) * (U_B - U_A) by simp only [totalImpedance]; ring]
  field_simp [hZ]
  ring

/-- Kirchhoff's Voltage Law at Bob's side: `U₂ + R_B I = U_B` (Eq. 16, `paper.md:154`). -/
theorem kvl_bob (c : KLJNLoop) (U_A U_B : ℂ) :
    c.nodeVoltage2 U_A U_B + (c.R_B : ℂ) * c.current U_A U_B = U_B := by
  have hZ := c.totalImpedance_ne_zero
  simp only [nodeVoltage2, current]
  rw [show (c.R_B : ℂ) * U_A + ((c.R_A : ℂ) + c.Z_c) * U_B =
      c.totalImpedance * U_B - (c.R_B : ℂ) * (U_B - U_A) by simp only [totalImpedance]; ring]
  field_simp [hZ]
  ring

/-- Ohm's law across the cable impedance: `U₂ - U₁ = Z_c I`. -/
theorem ohm_cable (c : KLJNLoop) (U_A U_B : ℂ) :
    c.nodeVoltage2 U_A U_B - c.nodeVoltage1 U_A U_B = c.Z_c * c.current U_A U_B := by
  have hZ := c.totalImpedance_ne_zero
  simp only [nodeVoltage1, nodeVoltage2, current]
  field_simp [hZ]
  ring

/-- Uniqueness of the Kirchhoff/Ohm solution `(U₁, U₂, I)` for given generator voltages
`(U_A, U_B)`. -/
theorem kvl_ohm_unique (c : KLJNLoop) {U_A U_B u1 u2 i : ℂ}
    (h1 : u1 - (c.R_A : ℂ) * i = U_A) (h2 : u2 + (c.R_B : ℂ) * i = U_B)
    (h12 : u2 - u1 = c.Z_c * i) :
    u1 = c.nodeVoltage1 U_A U_B ∧ u2 = c.nodeVoltage2 U_A U_B ∧ i = c.current U_A U_B := by
  have hZ := c.totalImpedance_ne_zero
  have hi : i = c.current U_A U_B := by
    have hsum : c.totalImpedance * i = U_B - U_A := by
      simp only [totalImpedance]
      linear_combination h2 - h1 - h12
    simp only [current]
    exact eq_div_of_mul_eq hZ (by rw [mul_comm]; exact hsum)
  refine ⟨?_, ?_, hi⟩
  · linear_combination h1 + (c.R_A : ℂ) * hi - c.kvl_alice U_A U_B
  · linear_combination h2 - (c.R_B : ℂ) * hi - c.kvl_bob U_A U_B

/-! ### Frequency-domain and time-domain lossless separator (Eqs. 11–18) -/

/-- Exact frequency-domain Bob-side separator (Eqs. 11–16, `paper.md:124-154`): for a lossless
inductive cable `Z_c = j ω L_c`, substituting `v₊ = D R_B / L_c` and the spatial difference
`(U₂ - U₁) / D` yields `j ω U₂ + v₊ (U₂ - U₁) / D = j ω U_B` identically. -/
theorem frequencyDomain_separator_bob {R_A R_B D ω L_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (hD : D ≠ 0) (hL : L_c ≠ 0) (U_A U_B : ℂ) :
    Complex.I * (ω : ℂ) * (lossless R_A R_B hA hB ω L_c).nodeVoltage2 U_A U_B +
      (phaseVelocityRight D R_B L_c : ℂ) *
        (((lossless R_A R_B hA hB ω L_c).nodeVoltage2 U_A U_B -
          (lossless R_A R_B hA hB ω L_c).nodeVoltage1 U_A U_B) / (D : ℂ)) =
      Complex.I * (ω : ℂ) * U_B := by
  set c := lossless R_A R_B hA hB ω L_c
  have hL' : (L_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [ofReal_phaseVelocityRight_mul_div_length hD, c.ohm_cable U_A U_B]
  have hZc : c.Z_c = Complex.I * (ω : ℂ) * (L_c : ℂ) := by
    simp only [c, lossless_Z_c, Complex.ofReal_mul]
    ring
  rw [hZc]
  have hterm : (R_B : ℂ) * (Complex.I * (ω : ℂ) * (L_c : ℂ) * c.current U_A U_B) / (L_c : ℂ) =
      Complex.I * (ω : ℂ) * ((R_B : ℂ) * c.current U_A U_B) := by
    field_simp [hL']
  rw [hterm, ← mul_add]
  have hbob : c.nodeVoltage2 U_A U_B + (R_B : ℂ) * c.current U_A U_B = U_B := c.kvl_bob U_A U_B
  rw [hbob]

/-- Divided form of Eqs. (12)–(16) (`paper.md:130-154`): for `ω ≠ 0`,
`U₂ + (v₊ / (j ω)) * ((U₂ - U₁) / D) = U_B`. -/
theorem frequencyDomain_separator_bob_div {R_A R_B D ω L_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (hD : D ≠ 0) (hω : ω ≠ 0) (hL : L_c ≠ 0) (U_A U_B : ℂ) :
    (lossless R_A R_B hA hB ω L_c).nodeVoltage2 U_A U_B +
      ((phaseVelocityRight D R_B L_c : ℂ) / (Complex.I * (ω : ℂ))) *
        (((lossless R_A R_B hA hB ω L_c).nodeVoltage2 U_A U_B -
          (lossless R_A R_B hA hB ω L_c).nodeVoltage1 U_A U_B) / (D : ℂ)) = U_B := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  apply mul_left_cancel₀ hIω
  have h := frequencyDomain_separator_bob (ω := ω) hA hB hD hL U_A U_B
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hIω]
  exact h

/-- Exact frequency-domain Alice-side separator (Eq. 18, `paper.md:166`):
`j ω U₁ - v₋ (U₂ - U₁) / D = j ω U_A`. -/
theorem frequencyDomain_separator_alice {R_A R_B D ω L_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (hD : D ≠ 0) (hL : L_c ≠ 0) (U_A U_B : ℂ) :
    Complex.I * (ω : ℂ) * (lossless R_A R_B hA hB ω L_c).nodeVoltage1 U_A U_B -
      (phaseVelocityLeft D R_A L_c : ℂ) *
        (((lossless R_A R_B hA hB ω L_c).nodeVoltage2 U_A U_B -
          (lossless R_A R_B hA hB ω L_c).nodeVoltage1 U_A U_B) / (D : ℂ)) =
      Complex.I * (ω : ℂ) * U_A := by
  set c := lossless R_A R_B hA hB ω L_c
  have hL' : (L_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [ofReal_phaseVelocityLeft_mul_div_length hD, c.ohm_cable U_A U_B]
  have hZc : c.Z_c = Complex.I * (ω : ℂ) * (L_c : ℂ) := by
    simp only [c, lossless_Z_c, Complex.ofReal_mul]
    ring
  rw [hZc]
  have hterm : (R_A : ℂ) * (Complex.I * (ω : ℂ) * (L_c : ℂ) * c.current U_A U_B) / (L_c : ℂ) =
      Complex.I * (ω : ℂ) * ((R_A : ℂ) * c.current U_A U_B) := by
    field_simp [hL']
  rw [hterm, ← mul_sub]
  have halice : c.nodeVoltage1 U_A U_B - (R_A : ℂ) * c.current U_A U_B = U_A := c.kvl_alice U_A U_B
  rw [halice]

/-- Disproof of the literal sign combination in Eqs. (13)–(16) (`paper.md:77,136-154`): when
`U₁₂ = U₁ - U₂` is plugged into `I₁₂ = U₁₂ / (j ω L_c)` (giving current from node 1 to node 2),
KVL yields `U₂ - R_B I₁₂ = U_B`, so `U₂ + R_B I₁₂ ≠ U_B` whenever `U_A ≠ U_B` and `ω L_c ≠ 0`. -/
theorem literal_eq14_eq16_sign_counterexample :
    (lossless 1000 10000 (by norm_num) (by norm_num) 1 1).nodeVoltage2 0 1 +
      ((10000 : ℝ) : ℂ) *
        (((lossless 1000 10000 (by norm_num) (by norm_num) 1 1).nodeVoltage1 0 1 -
          (lossless 1000 10000 (by norm_num) (by norm_num) 1 1).nodeVoltage2 0 1) /
          (lossless 1000 10000 (by norm_num) (by norm_num) 1 1).Z_c) ≠ 1 := by
  set c := lossless 1000 10000 (by norm_num) (by norm_num) 1 1
  intro heq
  have hZ : c.Z_c ≠ 0 := by
    simp only [c, lossless_Z_c, mul_one, Complex.ofReal_one]
    exact Complex.I_ne_zero
  have hI : (c.nodeVoltage1 0 1 - c.nodeVoltage2 0 1) / c.Z_c = -c.current 0 1 := by
    have hohm := c.ohm_cable 0 1
    have hneg : c.nodeVoltage1 0 1 - c.nodeVoltage2 0 1 = -(c.Z_c * c.current 0 1) := by
      linear_combination -hohm
    rw [hneg, neg_div, mul_div_cancel_left₀ _ hZ]
  have hbob : c.nodeVoltage2 0 1 + ((10000 : ℝ) : ℂ) * c.current 0 1 = 1 := c.kvl_bob 0 1
  have hzero : (2 : ℂ) * (((10000 : ℝ) : ℂ) * c.current 0 1) = 0 := by
    rw [hI] at heq
    linear_combination hbob - heq
  have hcur : c.current 0 1 = 0 := by
    have hRB : ((10000 : ℝ) : ℂ) ≠ 0 := by norm_num
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h2)).resolve_left hRB
  simp only [current, sub_zero] at hcur
  exact (div_ne_zero one_ne_zero c.totalImpedance_ne_zero) hcur

end KLJNLoop

/-- Exact time-domain Bob-side lossless separator (Eq. 17, `paper.md:160`): for differentiable
waveforms obeying KVL `U_B = U₂ + R_B I` and Faraday's inductor law `U₂ - U₁ = L_c I'`,
`U₂' + v₊ (U₂ - U₁) / D = U_B'`. -/
theorem timeDomain_separator_bob {U_B U₁ U₂ I : ℝ → ℝ} {D R_B L_c t u₂' i' : ℝ}
    (hD : D ≠ 0) (hL : L_c ≠ 0)
    (hkvl : ∀ τ, U_B τ = U₂ τ + R_B * I τ)
    (hU₂ : HasDerivAt U₂ u₂' t) (hI : HasDerivAt I i' t)
    (hFaraday : U₂ t - U₁ t = L_c * i') :
    u₂' + phaseVelocityRight D R_B L_c * ((U₂ t - U₁ t) / D) = deriv U_B t := by
  have hB : HasDerivAt U_B (u₂' + R_B * i') t := by
    have hfun : U_B = fun τ ↦ U₂ τ + R_B * I τ := funext hkvl
    rw [hfun]
    exact hU₂.fun_add (hI.const_mul R_B)
  rw [hB.deriv, phaseVelocityRight_mul_div_length hD, hFaraday]
  field_simp [hL]

/-- Exact time-domain Alice-side lossless separator (Eq. 18, `paper.md:166`): for differentiable
waveforms obeying KVL `U_A = U₁ - R_A I` and Faraday's inductor law `U₂ - U₁ = L_c I'`,
`U₁' - v₋ (U₂ - U₁) / D = U_A'`. -/
theorem timeDomain_separator_alice {U_A U₁ U₂ I : ℝ → ℝ} {D R_A L_c t u₁' i' : ℝ}
    (hD : D ≠ 0) (hL : L_c ≠ 0)
    (hkvl : ∀ τ, U_A τ = U₁ τ - R_A * I τ)
    (hU₁ : HasDerivAt U₁ u₁' t) (hI : HasDerivAt I i' t)
    (hFaraday : U₂ t - U₁ t = L_c * i') :
    u₁' - phaseVelocityLeft D R_A L_c * ((U₂ t - U₁ t) / D) = deriv U_A t := by
  have hA : HasDerivAt U_A (u₁' - R_A * i') t := by
    have hfun : U_A = fun τ ↦ U₁ τ - R_A * I τ := funext hkvl
    rw [hfun]
    exact hU₁.fun_sub (hI.const_mul R_A)
  rw [hA.deriv, phaseVelocityLeft_mul_div_length hD, hFaraday]
  field_simp [hL]

/-! ### Exact spectral / `L²` power spectral densities and orthogonality (Eqs. 7, 19–24) -/

namespace KLJNLoop

/-- Exact current power spectral density `S_I = α (R_A + R_B) / ‖R_A + R_B + Z_c‖²`. -/
noncomputable def currentPSD (c : KLJNLoop) (α : ℝ) : ℝ :=
  α * (c.R_A + c.R_B) / ‖c.totalImpedance‖ ^ 2

/-- Exact Node-1 voltage power spectral density
`S_{U_1} = α (‖R_B + Z_c‖² R_A + R_A² R_B) / ‖R_A + R_B + Z_c‖²`. -/
noncomputable def voltage1PSD (c : KLJNLoop) (α : ℝ) : ℝ :=
  α * (‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 * c.R_A + c.R_A ^ 2 * c.R_B) / ‖c.totalImpedance‖ ^ 2

/-- Exact Node-2 voltage power spectral density
`S_{U_2} = α (R_B² R_A + ‖R_A + Z_c‖² R_B) / ‖R_A + R_B + Z_c‖²`. -/
noncomputable def voltage2PSD (c : KLJNLoop) (α : ℝ) : ℝ :=
  α * (c.R_B ^ 2 * c.R_A + ‖(c.R_A : ℂ) + c.Z_c‖ ^ 2 * c.R_B) / ‖c.totalImpedance‖ ^ 2

/-- Exact complex cross-spectral density `⟨U₁, I⟩ = -α R_A Z_c / ‖R_A + R_B + Z_c‖²`. -/
noncomputable def crossPSD1 (c : KLJNLoop) (α : ℝ) : ℂ :=
  -((α * c.R_A : ℝ) : ℂ) * c.Z_c / ((‖c.totalImpedance‖ ^ 2 : ℝ) : ℂ)

/-- Exact complex cross-spectral density `⟨U₂, I⟩ = α R_B Z_c / ‖R_A + R_B + Z_c‖²`. -/
noncomputable def crossPSD2 (c : KLJNLoop) (α : ℝ) : ℂ :=
  ((α * c.R_B : ℝ) : ℂ) * c.Z_c / ((‖c.totalImpedance‖ ^ 2 : ℝ) : ℂ)

/-- Positivity of `currentPSD` for positive Johnson–Nyquist scale `α > 0`. -/
theorem currentPSD_pos (c : KLJNLoop) {α : ℝ} (hα : 0 < α) : 0 < c.currentPSD α :=
  div_pos (mul_pos hα (add_pos c.hR_A c.hR_B)) c.norm_sq_totalImpedance_pos

/-- Positivity of `voltage1PSD` for `α > 0`. -/
theorem voltage1PSD_pos (c : KLJNLoop) {α : ℝ} (hα : 0 < α) : 0 < c.voltage1PSD α := by
  have h1 : 0 ≤ ‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 * c.R_A := mul_nonneg (sq_nonneg _) c.hR_A.le
  have h2 : 0 < c.R_A ^ 2 * c.R_B := mul_pos (sq_pos_of_pos c.hR_A) c.hR_B
  exact div_pos (mul_pos hα (by linarith)) c.norm_sq_totalImpedance_pos

/-- Positivity of `voltage2PSD` for `α > 0`. -/
theorem voltage2PSD_pos (c : KLJNLoop) {α : ℝ} (hα : 0 < α) : 0 < c.voltage2PSD α := by
  have h1 : 0 < c.R_B ^ 2 * c.R_A := mul_pos (sq_pos_of_pos c.hR_B) c.hR_A
  have h2 : 0 ≤ ‖(c.R_A : ℂ) + c.Z_c‖ ^ 2 * c.R_B := mul_nonneg (sq_nonneg _) c.hR_B.le
  exact div_pos (mul_pos hα (by linarith)) c.norm_sq_totalImpedance_pos

/-- Current PSD is invariant under swapping Alice's and Bob's resistors. -/
theorem currentPSD_swap (c : KLJNLoop) (α : ℝ) : c.swap.currentPSD α = c.currentPSD α := by
  rw [currentPSD, currentPSD, totalImpedance_swap, swap_R_A, swap_R_B, add_comm]

/-- Swapping Alice and Bob exchanges `voltage1PSD` and `voltage2PSD`. -/
theorem voltage1PSD_swap (c : KLJNLoop) (α : ℝ) : c.swap.voltage1PSD α = c.voltage2PSD α := by
  rw [voltage1PSD, voltage2PSD, totalImpedance_swap, swap_R_A, swap_R_B, swap_Z_c]
  ring

/-- Swapping Alice and Bob exchanges `voltage2PSD` and `voltage1PSD`. -/
theorem voltage2PSD_swap (c : KLJNLoop) (α : ℝ) : c.swap.voltage2PSD α = c.voltage1PSD α := by
  rw [voltage2PSD, voltage1PSD, totalImpedance_swap, swap_R_A, swap_R_B, swap_Z_c]
  ring

/-- Exact end-voltage PSD difference for an arbitrary passive complex cable impedance `Z_c`
(foundation of Eqs. 7 and 24):
`S_{U_1} - S_{U_2} = α ‖Z_c‖² (R_A - R_B) / ‖R_A + R_B + Z_c‖²`.
Notice that all `O(Re Z_c)` terms cancel identically. -/
theorem voltage1PSD_sub_voltage2PSD (c : KLJNLoop) (α : ℝ) :
    c.voltage1PSD α - c.voltage2PSD α =
      α * ‖c.Z_c‖ ^ 2 * (c.R_A - c.R_B) / ‖c.totalImpedance‖ ^ 2 := by
  have hnormA : ‖(c.R_A : ℂ) + c.Z_c‖ ^ 2 = c.R_A ^ 2 + 2 * c.R_A * c.Z_c.re + ‖c.Z_c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    ring
  have hnormB : ‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 = c.R_B ^ 2 + 2 * c.R_B * c.Z_c.re + ‖c.Z_c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    ring
  simp only [voltage1PSD, voltage2PSD, hnormA, hnormB]
  ring

/-- In the ideal zero-impedance limit (`Z_c = 0`, Rel. 6, `paper.md:87`), both end voltages share
the exact symmetric parallel-resistance PSD `α R_A R_B / (R_A + R_B)`. -/
theorem voltage1PSD_zero_impedance (c : KLJNLoop) (hZ : c.Z_c = 0) (α : ℝ) :
    c.voltage1PSD α = α * (c.R_A * c.R_B) / (c.R_A + c.R_B) := by
  have hsum : c.R_A + c.R_B ≠ 0 := (add_pos c.hR_A c.hR_B).ne'
  have htot : ‖c.totalImpedance‖ ^ 2 = (c.R_A + c.R_B) ^ 2 := by
    rw [totalImpedance, hZ, add_zero, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hB : ‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 = c.R_B ^ 2 := by
    rw [hZ, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [voltage1PSD, htot, hB]
  field_simp [hsum]
  ring

/-- In the lossless case (`Z_c.re = 0`), the Node-1 voltage-current active power `(crossPSD1 α).re`
vanishes identically (Eq. 20, `paper.md:183`). -/
theorem crossPSD1_re_eq_zero_of_lossless (c : KLJNLoop) (hloss : c.Z_c.re = 0) (α : ℝ) :
    (c.crossPSD1 α).re = 0 := by
  simp only [crossPSD1, Complex.div_ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, hloss, mul_zero, neg_zero, zero_mul, sub_zero, zero_div]

/-- In the lossless case (`Z_c.re = 0`), the Node-2 voltage-current active power `(crossPSD2 α).re`
vanishes identically (Eq. 20, `paper.md:183`). -/
theorem crossPSD2_re_eq_zero_of_lossless (c : KLJNLoop) (hloss : c.Z_c.re = 0) (α : ℝ) :
    (c.crossPSD2 α).re = 0 := by
  simp only [crossPSD2, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, hloss, mul_zero, zero_mul, sub_zero, zero_div]

/-- Exact lossless Node-1 Pythagorean identity (repaired Eq. 21, `paper.md:189`): for any lossless
cable (`Z_c.re = 0`), `S_{U_1} + R_A² S_I = α R_A` identically (with zero approximation error in
`L_c`). -/
theorem voltage1PSD_add_RA_sq_mul_currentPSD_of_lossless (c : KLJNLoop) (hloss : c.Z_c.re = 0)
    (α : ℝ) :
    c.voltage1PSD α + c.R_A ^ 2 * c.currentPSD α = α * c.R_A := by
  have hden := c.norm_sq_totalImpedance_pos.ne'
  have htot : ‖c.totalImpedance‖ ^ 2 = (c.R_A + c.R_B) ^ 2 + c.Z_c.im ^ 2 := by
    rw [totalImpedance, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hloss, add_zero, zero_add]
    ring
  have hB : ‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 = c.R_B ^ 2 + c.Z_c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hloss, add_zero, zero_add]
    ring
  have hden' : (c.R_A + c.R_B) ^ 2 + c.Z_c.im ^ 2 ≠ 0 := htot ▸ hden
  rw [voltage1PSD, currentPSD, htot, hB]
  field_simp [hden']
  ring

/-- Exact Node-1 voltage PSD for a loss-dominated purely resistive cable `Z_c = R_c`. -/
theorem voltage1PSD_lossy {R_A R_B R_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c)
    (α : ℝ) :
    (lossy R_A R_B R_c hA hB hRc).voltage1PSD α =
      α * ((R_B + R_c) ^ 2 * R_A + R_A ^ 2 * R_B) /
        ‖(lossy R_A R_B R_c hA hB hRc).totalImpedance‖ ^ 2 := by
  have hnorm : ‖((lossy R_A R_B R_c hA hB hRc).R_B : ℂ) +
      (lossy R_A R_B R_c hA hB hRc).Z_c‖ ^ 2 = (R_B + R_c) ^ 2 := by
    simp only [lossy_R_B, lossy_Z_c, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [voltage1PSD, hnorm, lossy_R_A, lossy_R_B]

/-- Exact Node-2 voltage PSD for a loss-dominated purely resistive cable `Z_c = R_c`. -/
theorem voltage2PSD_lossy {R_A R_B R_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c)
    (α : ℝ) :
    (lossy R_A R_B R_c hA hB hRc).voltage2PSD α =
      α * (R_B ^ 2 * R_A + (R_A + R_c) ^ 2 * R_B) /
        ‖(lossy R_A R_B R_c hA hB hRc).totalImpedance‖ ^ 2 := by
  have hnorm : ‖((lossy R_A R_B R_c hA hB hRc).R_A : ℂ) +
      (lossy R_A R_B R_c hA hB hRc).Z_c‖ ^ 2 = (R_A + R_c) ^ 2 := by
    simp only [lossy_R_A, lossy_Z_c, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [voltage2PSD, hnorm, lossy_R_A, lossy_R_B]

/-- Exact lossless Node-2 Pythagorean identity (Eq. 16 variance): for any lossless cable
(`Z_c.re = 0`), `S_{U_2} + R_B² S_I = α R_B` identically. -/
theorem voltage2PSD_add_RB_sq_mul_currentPSD_of_lossless (c : KLJNLoop) (hloss : c.Z_c.re = 0)
    (α : ℝ) :
    c.voltage2PSD α + c.R_B ^ 2 * c.currentPSD α = α * c.R_B := by
  have h := c.swap.voltage1PSD_add_RA_sq_mul_currentPSD_of_lossless hloss α
  rw [voltage1PSD_swap, currentPSD_swap, swap_R_A] at h
  exact h

end KLJNLoop

/-! ### Genuine `L²` complex-mode Bochner-integral realization of the spectral identities -/

private lemma integral_mul_star_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun z ↦ X z * star (Y z)) P := by
  have hYstar : MemLp (fun z ↦ star (Y z)) 2 P :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hY
  exact hX.integrable_mul hYstar

private lemma integral_mul_star_self_eq_norm_sq {Ω : Type*} {X : Ω → ℂ} :
    (fun z ↦ X z * star (X z)) = fun z ↦ ((‖X z‖ ^ 2 : ℝ) : ℂ) := by
  funext z
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact cross-correlation Bochner integral for complex linear combinations of two orthogonal
`L²` Johnson–Nyquist noise modes `U_A, U_B : Ω → ℂ`. -/
theorem integral_mul_star_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_A U_B : Ω → ℂ} {vA vB : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = vA) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = vB)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) (a b c' d : ℂ) :
    ∫ z, (a * U_A z + b * U_B z) * star (c' * U_A z + d * U_B z) ∂P =
      a * star c' * (vA : ℂ) + b * star d * (vB : ℂ) := by
  have hAA : Integrable (fun z ↦ U_A z * star (U_A z)) P := integral_mul_star_of_memLp hA hA
  have hBB : Integrable (fun z ↦ U_B z * star (U_B z)) P := integral_mul_star_of_memLp hB hB
  have hAB : Integrable (fun z ↦ U_A z * star (U_B z)) P := integral_mul_star_of_memLp hA hB
  have hBA : Integrable (fun z ↦ U_B z * star (U_A z)) P := integral_mul_star_of_memLp hB hA
  have horth_rev : ∫ z, U_B z * star (U_A z) ∂P = 0 := by
    have hstar : (fun z ↦ U_B z * star (U_A z)) =
        fun z ↦ (starRingEnd ℂ) (U_A z * star (U_B z)) := by
      funext z
      rw [← Complex.star_def]
      simp [mul_comm]
    rw [hstar, integral_conj, horth, map_zero]
  let f1 : Ω → ℂ := fun z ↦ (a * star c') * (U_A z * star (U_A z))
  let f2 : Ω → ℂ := fun z ↦ (a * star d) * (U_A z * star (U_B z))
  let f3 : Ω → ℂ := fun z ↦ (b * star c') * (U_B z * star (U_A z))
  let f4 : Ω → ℂ := fun z ↦ (b * star d) * (U_B z * star (U_B z))
  have hf1 : Integrable f1 P := hAA.const_mul _
  have hf2 : Integrable f2 P := hAB.const_mul _
  have hf3 : Integrable f3 P := hBA.const_mul _
  have hf4 : Integrable f4 P := hBB.const_mul _
  have hexp : (fun z ↦ (a * U_A z + b * U_B z) * star (c' * U_A z + d * U_B z)) =
      fun z ↦ (f1 z + f2 z) + (f3 z + f4 z) := by
    funext z
    simp only [f1, f2, f3, f4, star_add, star_mul']
    ring
  rw [hexp,
    integral_add (hf1.fun_add hf2) (hf3.fun_add hf4),
    integral_add hf1 hf2,
    integral_add hf3 hf4]
  simp only [f1, f2, f3, f4, integral_const_mul, horth, horth_rev, mul_zero, add_zero, zero_add]
  have hAeq : ∫ z, U_A z * star (U_A z) ∂P = (vA : ℂ) := by
    rw [integral_mul_star_self_eq_norm_sq]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hA.norm.integrable_sq
    simpa only [Complex.ofRealCLM_apply, hvA] using hcomm
  have hBeq : ∫ z, U_B z * star (U_B z) ∂P = (vB : ℂ) := by
    rw [integral_mul_star_self_eq_norm_sq]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hB.norm.integrable_sq
    simpa only [Complex.ofRealCLM_apply, hvB] using hcomm
  rw [hAeq, hBeq]

/-- Exact mean-square Bochner integral for a complex linear combination of two orthogonal `L²`
noise modes `U_A, U_B : Ω → ℂ`. -/
theorem integral_norm_sq_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_A U_B : Ω → ℂ} {vA vB : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = vA) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = vB)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) (a b : ℂ) :
    ∫ z, ‖a * U_A z + b * U_B z‖ ^ 2 ∂P = ‖a‖ ^ 2 * vA + ‖b‖ ^ 2 * vB := by
  have h := integral_mul_star_linearComb hA hB hvA hvB horth a b a b
  have hAB : MemLp (fun z ↦ a * U_A z + b * U_B z) 2 P :=
    (hA.const_mul a).add (hB.const_mul b)
  have hcast : ((∫ z, ‖a * U_A z + b * U_B z‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ z, (a * U_A z + b * U_B z) * star (a * U_A z + b * U_B z) ∂P := by
    rw [integral_mul_star_self_eq_norm_sq]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hAB.norm.integrable_sq
    simpa only [Complex.ofRealCLM_apply] using hcomm.symm
  have hre := congrArg Complex.re (hcast.trans h)
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using hre

/-- Mean-square Bochner integral of the loop current equals `c.currentPSD α`. -/
theorem integral_norm_sq_current {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, ‖c.current (U_A z) (U_B z)‖ ^ 2 ∂P = c.currentPSD α := by
  have hlin : (fun z ↦ ‖c.current (U_A z) (U_B z)‖ ^ 2) =
      fun z ↦ ‖(-1 / c.totalImpedance) * U_A z + (1 / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z; simp only [KLJNLoop.current]; congr 2; ring
  rw [hlin, integral_norm_sq_linearComb hA hB hvA hvB horth]
  simp only [KLJNLoop.currentPSD, norm_div, norm_neg, norm_one, div_pow, one_pow]
  ring

/-- Mean-square Bochner integral of Node-1 voltage equals `c.voltage1PSD α`. -/
theorem integral_norm_sq_nodeVoltage1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, ‖c.nodeVoltage1 (U_A z) (U_B z)‖ ^ 2 ∂P = c.voltage1PSD α := by
  have hlin : (fun z ↦ ‖c.nodeVoltage1 (U_A z) (U_B z)‖ ^ 2) =
      fun z ↦ ‖(((c.R_B : ℂ) + c.Z_c) / c.totalImpedance) * U_A z +
        ((c.R_A : ℂ) / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z; simp only [KLJNLoop.nodeVoltage1]; congr 2; ring
  rw [hlin, integral_norm_sq_linearComb hA hB hvA hvB horth]
  simp only [KLJNLoop.voltage1PSD, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring

/-- Mean-square Bochner integral of Node-2 voltage equals `c.voltage2PSD α`. -/
theorem integral_norm_sq_nodeVoltage2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, ‖c.nodeVoltage2 (U_A z) (U_B z)‖ ^ 2 ∂P = c.voltage2PSD α := by
  have hlin : (fun z ↦ ‖c.nodeVoltage2 (U_A z) (U_B z)‖ ^ 2) =
      fun z ↦ ‖((c.R_B : ℂ) / c.totalImpedance) * U_A z +
        (((c.R_A : ℂ) + c.Z_c) / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z; simp only [KLJNLoop.nodeVoltage2]; congr 2; ring
  rw [hlin, integral_norm_sq_linearComb hA hB hvA hvB horth]
  simp only [KLJNLoop.voltage2PSD, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring

/-- Exact Bochner cross-correlation `∫ U₁ · I* ∂P = c.crossPSD1 α`. -/
theorem integral_nodeVoltage1_mul_star_current {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, c.nodeVoltage1 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z)) ∂P =
      c.crossPSD1 α := by
  have hlin : (fun z ↦ c.nodeVoltage1 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z))) =
      fun z ↦ ((((c.R_B : ℂ) + c.Z_c) / c.totalImpedance) * U_A z +
        ((c.R_A : ℂ) / c.totalImpedance) * U_B z) *
        star ((-1 / c.totalImpedance) * U_A z + (1 / c.totalImpedance) * U_B z) := by
    funext z
    simp only [KLJNLoop.nodeVoltage1, KLJNLoop.current]
    congr 1 <;> [ring; (congr 1; ring)]
  rw [hlin, integral_mul_star_linearComb hA hB hvA hvB horth]
  have hmul : c.totalImpedance * star c.totalImpedance = ((‖c.totalImpedance‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hZne : c.totalImpedance ≠ 0 := c.totalImpedance_ne_zero
  have hZstar : star c.totalImpedance ≠ 0 := star_ne_zero.mpr hZne
  simp only [KLJNLoop.crossPSD1, ← hmul, star_div₀, star_neg, star_one, Complex.ofReal_mul]
  field_simp [hZne, hZstar]
  ring

/-- Exact Bochner cross-correlation `∫ U₂ · I* ∂P = c.crossPSD2 α`. -/
theorem integral_nodeVoltage2_mul_star_current {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, c.nodeVoltage2 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z)) ∂P =
      c.crossPSD2 α := by
  have hlin : (fun z ↦ c.nodeVoltage2 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z))) =
      fun z ↦ (((c.R_B : ℂ) / c.totalImpedance) * U_A z +
        (((c.R_A : ℂ) + c.Z_c) / c.totalImpedance) * U_B z) *
        star ((-1 / c.totalImpedance) * U_A z + (1 / c.totalImpedance) * U_B z) := by
    funext z
    simp only [KLJNLoop.nodeVoltage2, KLJNLoop.current]
    congr 1 <;> [ring; (congr 1; ring)]
  rw [hlin, integral_mul_star_linearComb hA hB hvA hvB horth]
  have hmul : c.totalImpedance * star c.totalImpedance = ((‖c.totalImpedance‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hZne : c.totalImpedance ≠ 0 := c.totalImpedance_ne_zero
  have hZstar : star c.totalImpedance ≠ 0 := star_ne_zero.mpr hZne
  simp only [KLJNLoop.crossPSD2, ← hmul, star_div₀, star_neg, star_one, Complex.ofReal_mul]
  field_simp [hZne, hZstar]
  ring

/-- Exact active-power orthogonality at Node 2 for a lossless cable (`Z_c.re = 0`):
`Re ∫ U₂ · I* ∂P = 0` (Eq. 20, `paper.md:183`). -/
theorem integral_nodeVoltage2_mul_star_current_re_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : KLJNLoop) (hloss : c.Z_c.re = 0) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    (∫ z, c.nodeVoltage2 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z)) ∂P).re = 0 := by
  rw [integral_nodeVoltage2_mul_star_current c hA hB hvA hvB horth,
    c.crossPSD2_re_eq_zero_of_lossless hloss]

/-- Exact mean-square power of Eve's lossless separator `U₁ + R_g I` for any real guessed
resistance `R_g`: `∫ ‖U₁ + R_g I‖² ∂P = S_{U_1} + R_g² S_I`. -/
theorem integral_norm_sq_lossless_separator_node1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) (hloss : c.Z_c.re = 0) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) (R_g : ℝ) :
    ∫ z, ‖c.nodeVoltage1 (U_A z) (U_B z) + (R_g : ℂ) * c.current (U_A z) (U_B z)‖ ^ 2 ∂P =
      c.voltage1PSD α + R_g ^ 2 * c.currentPSD α := by
  have hlin : (fun z ↦ ‖c.nodeVoltage1 (U_A z) (U_B z) +
        (R_g : ℂ) * c.current (U_A z) (U_B z)‖ ^ 2) =
      fun z ↦ ‖(((c.R_B : ℂ) - (R_g : ℂ) + c.Z_c) / c.totalImpedance) * U_A z +
        (((c.R_A : ℂ) + (R_g : ℂ)) / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z; simp only [KLJNLoop.nodeVoltage1, KLJNLoop.current]; congr 2; ring
  rw [hlin, integral_norm_sq_linearComb hA hB hvA hvB horth]
  have h1 : ‖(c.R_B : ℂ) - (R_g : ℂ) + c.Z_c‖ ^ 2 = (c.R_B - R_g) ^ 2 + c.Z_c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hloss, add_zero, sub_self, zero_add]
    ring
  have h2 : ‖(c.R_A : ℂ) + (R_g : ℂ)‖ ^ 2 = (c.R_A + R_g) ^ 2 := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hB : ‖(c.R_B : ℂ) + c.Z_c‖ ^ 2 = c.R_B ^ 2 + c.Z_c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hloss, add_zero, zero_add]
    ring
  simp only [KLJNLoop.voltage1PSD, KLJNLoop.currentPSD, norm_div, div_pow, h1, h2, hB]
  ring

/-- Repaired Eq. (21) (`paper.md:189`): when Eve plugs Alice's resistance `R_A` into the lossless
Node-1 separator `U₁ + R_A I`, the mean-square output equals `α R_A = ∫ ‖U_A‖² ∂P` identically
(matching Alice's thermal noise generator, regardless of the sign on `± R_A I`). -/
theorem integral_norm_sq_lossless_separator_node1_alice {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : KLJNLoop) (hloss : c.Z_c.re = 0) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, ‖c.nodeVoltage1 (U_A z) (U_B z) + (c.R_A : ℂ) * c.current (U_A z) (U_B z)‖ ^ 2 ∂P =
      α * c.R_A := by
  rw [integral_norm_sq_lossless_separator_node1 c hloss hA hB hvA hvB horth c.R_A,
    c.voltage1PSD_add_RA_sq_mul_currentPSD_of_lossless hloss]

/-- Exact mean-square power of Eve's lossless separator `U₂ + R_g I` at Node 2 for any real guessed
resistance `R_g`: `∫ ‖U₂ + R_g I‖² ∂P = S_{U_2} + R_g² S_I` (exact additive shift by the
swap-invariant current noise `R_g² S_I > 0`, feeding Section 2.4). -/
theorem integral_norm_sq_lossless_separator_node2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNLoop) (hloss : c.Z_c.re = 0) {U_A U_B : Ω → ℂ} {α : ℝ}
    (hA : MemLp U_A 2 P) (hB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * c.R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * c.R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) (R_g : ℝ) :
    ∫ z, ‖c.nodeVoltage2 (U_A z) (U_B z) + (R_g : ℂ) * c.current (U_A z) (U_B z)‖ ^ 2 ∂P =
      c.voltage2PSD α + R_g ^ 2 * c.currentPSD α := by
  have hlin : (fun z ↦ ‖c.nodeVoltage2 (U_A z) (U_B z) +
        (R_g : ℂ) * c.current (U_A z) (U_B z)‖ ^ 2) =
      fun z ↦ ‖(((c.R_B : ℂ) - (R_g : ℂ)) / c.totalImpedance) * U_A z +
        (((c.R_A : ℂ) + (R_g : ℂ) + c.Z_c) / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z; simp only [KLJNLoop.nodeVoltage2, KLJNLoop.current]; congr 2; ring
  rw [hlin, integral_norm_sq_linearComb hA hB hvA hvB horth]
  have h1 : ‖(c.R_B : ℂ) - (R_g : ℂ)‖ ^ 2 = (c.R_B - R_g) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖(c.R_A : ℂ) + (R_g : ℂ) + c.Z_c‖ ^ 2 = (c.R_A + R_g) ^ 2 + c.Z_c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hloss, add_zero, zero_add]
    ring
  have hA' : ‖(c.R_A : ℂ) + c.Z_c‖ ^ 2 = c.R_A ^ 2 + c.Z_c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      hloss, add_zero, zero_add]
    ring
  simp only [KLJNLoop.voltage2PSD, KLJNLoop.currentPSD, norm_div, div_pow, h1, h2, hA']
  ring

/-! ### Real `L²` Pythagorean sign-invariance and Eq. (21) sign-typo disproof -/

/-- Disproof of the literal second equality of Eq. (21) (`paper.md:189`),
`⟨U₁²⟩ + R_A² ⟨I²⟩ = ⟨U₁²⟩ - R_A² ⟨I²⟩`: whenever `R_A ≠ 0` and `⟨I²⟩ > 0`, the two sides are
strictly unequal. The intended statement (line 186 / Fig. 4) is the sign-invariance of
`Var(U₁ ± R_A I)`, proved in `variance_add_eq_variance_sub_of_covariance_eq_zero`. -/
theorem literal_eq21_sign_typo_disproof {vU vI R_A : ℝ} (hR : R_A ≠ 0) (hvI : 0 < vI) :
    vU + R_A ^ 2 * vI ≠ vU - R_A ^ 2 * vI := by
  have hpos : 0 < R_A ^ 2 * vI := mul_pos (sq_pos_of_ne_zero hR) hvI
  linarith

/-- Probabilistic Pythagorean sign-invariance (repaired Eq. 21 & Fig. 4, `paper.md:186-197`):
if real `L²` random variables `U` and `I` are uncorrelated (`cov[U, I; P] = 0`, Eq. 20), then
`Var[U + R I] = Var[U] + R² Var[I] = Var[U - R I]`. -/
theorem variance_add_eq_variance_sub_of_covariance_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U I : Ω → ℝ}
    (hU : MemLp U 2 P) (hI : MemLp I 2 P) (horth : cov[U, I; P] = 0) (R : ℝ) :
    Var[fun ω ↦ U ω + R * I ω; P] = Var[U; P] + R ^ 2 * Var[I; P] ∧
      Var[fun ω ↦ U ω + R * I ω; P] = Var[fun ω ↦ U ω - R * I ω; P] := by
  have hRI : MemLp (fun ω ↦ R * I ω) 2 P := hI.const_mul R
  have hcov : cov[U, fun ω ↦ R * I ω; P] = 0 := by
    rw [covariance_const_mul_right, horth, mul_zero]
  have hadd : Var[fun ω ↦ U ω + R * I ω; P] = Var[U; P] + R ^ 2 * Var[I; P] := by
    have h1 := variance_add hU hRI
    rw [hcov, mul_zero, add_zero, variance_const_mul] at h1
    exact h1
  have hsub : Var[fun ω ↦ U ω - R * I ω; P] = Var[U; P] + R ^ 2 * Var[I; P] := by
    have h1 := variance_sub hU hRI
    rw [hcov, mul_zero, sub_zero, variance_const_mul] at h1
    exact h1
  exact ⟨hadd, hadd.trans hsub.symm⟩

/-! ### Section 2.3: Loss-dominated cable integral orthogonality & separator PSD (Eqs. 22–23) -/

/-- Exact frequency-domain orthogonality for a purely resistive (loss-dominated) cable
(`Z_c = R_c`, `paper.md:216`): even when `U₂` and `I` have nonzero correlation `Re ⟨U₂, I⟩ ≠ 0`,
`U₂` and the frequency-domain time integral `(U₂ - U₁) / (j ω L_c)` are strictly orthogonal
(`Re ⟨U₂, (U₂ - U₁) / (j ω L_c)⟩ = 0`). -/
theorem integral_nodeVoltage2_mul_star_lossy_integral_re_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R_A R_B R_c ω L_c α : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c)
    {U_A U_B : Ω → ℂ} (hmA : MemLp U_A 2 P) (hmB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    (∫ z, (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_A z) (U_B z) *
      star (((KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_A z) (U_B z) -
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage1 (U_A z) (U_B z)) /
        (Complex.I * (ω : ℂ) * (L_c : ℂ))) ∂P).re = 0 := by
  set c := KLJNLoop.lossy R_A R_B R_c hA hB hRc
  have hfactor : (fun z ↦ c.nodeVoltage2 (U_A z) (U_B z) *
        star ((c.nodeVoltage2 (U_A z) (U_B z) - c.nodeVoltage1 (U_A z) (U_B z)) /
          (Complex.I * (ω : ℂ) * (L_c : ℂ)))) =
      fun z ↦ star ((R_c : ℂ) / (Complex.I * (ω : ℂ) * (L_c : ℂ))) *
        (c.nodeVoltage2 (U_A z) (U_B z) * star (c.current (U_A z) (U_B z))) := by
    funext z
    rw [c.ohm_cable (U_A z) (U_B z)]
    have hZc : c.Z_c = (R_c : ℂ) := rfl
    rw [hZc, mul_div_right_comm, star_mul']
    ring
  rw [hfactor, integral_const_mul,
    integral_nodeVoltage2_mul_star_current c hmA hmB hvA hvB horth]
  have hcross_im : (c.crossPSD2 α).im = 0 := by
    simp only [KLJNLoop.crossPSD2, c, KLJNLoop.lossy_Z_c, Complex.div_ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_div]
  have hcoeff_re : (star ((R_c : ℂ) / (Complex.I * (ω : ℂ) * (L_c : ℂ)))).re = 0 := by
    rw [Complex.star_def, Complex.conj_re]
    have hden : Complex.I * (ω : ℂ) * (L_c : ℂ) = (((ω * L_c : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul]; ring
    rw [hden, div_mul_eq_div_div, Complex.div_I, ← Complex.ofReal_div]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, neg_zero, mul_zero, zero_mul, sub_zero]
  rw [Complex.mul_re, hcoeff_re, hcross_im]
  ring

/-- Exact power spectral density of GAA's separator Eq. (22) (`paper.md:207`) on a loss-dominated
resistive cable (`Z_c = R_c`): for any guessed resistance `R_g` and nonzero `ω, L_c`,
`∫ ‖U₂ + (R_g / (j ω L_c)) (U₂ - U₁)‖² ∂P = S_{U_2} + (R_g R_c / (ω L_c))² S_I`. -/
theorem integral_norm_sq_lossy_separator_node2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R_A R_B R_c ω L_c α R_g : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c)
    (hω : ω ≠ 0) (hL : L_c ≠ 0) {U_A U_B : Ω → ℂ}
    (hmA : MemLp U_A 2 P) (hmB : MemLp U_B 2 P)
    (hvA : ∫ z, ‖U_A z‖ ^ 2 ∂P = α * R_A) (hvB : ∫ z, ‖U_B z‖ ^ 2 ∂P = α * R_B)
    (horth : ∫ z, U_A z * star (U_B z) ∂P = 0) :
    ∫ z, ‖(KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_A z) (U_B z) +
        ((R_g : ℂ) / (Complex.I * (ω : ℂ) * (L_c : ℂ))) *
          ((KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_A z) (U_B z) -
            (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage1 (U_A z) (U_B z))‖ ^ 2 ∂P =
      (KLJNLoop.lossy R_A R_B R_c hA hB hRc).voltage2PSD α +
        (R_g * R_c / (ω * L_c)) ^ 2 * (KLJNLoop.lossy R_A R_B R_c hA hB hRc).currentPSD α := by
  set c := KLJNLoop.lossy R_A R_B R_c hA hB hRc
  set γ : ℝ := R_g * R_c / (ω * L_c) with hγ_def
  have hcoeff : ((R_g : ℂ) / (Complex.I * (ω : ℂ) * (L_c : ℂ))) * (R_c : ℂ) =
      -((γ : ℂ) * Complex.I) := by
    have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hL' : (L_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    simp only [hγ_def, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hω', hL', Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hlin : (fun z ↦ ‖c.nodeVoltage2 (U_A z) (U_B z) +
        ((R_g : ℂ) / (Complex.I * (ω : ℂ) * (L_c : ℂ))) *
          (c.nodeVoltage2 (U_A z) (U_B z) - c.nodeVoltage1 (U_A z) (U_B z))‖ ^ 2) =
      fun z ↦ ‖(((c.R_B : ℂ) + (γ : ℂ) * Complex.I) / c.totalImpedance) * U_A z +
        (((c.R_A : ℂ) + (R_c : ℂ) - (γ : ℂ) * Complex.I) / c.totalImpedance) * U_B z‖ ^ 2 := by
    funext z
    rw [c.ohm_cable (U_A z) (U_B z)]
    have hZc : c.Z_c = (R_c : ℂ) := rfl
    rw [hZc, ← mul_assoc, hcoeff]
    simp only [KLJNLoop.nodeVoltage2, KLJNLoop.current, hZc]
    congr 2
    ring
  rw [hlin, integral_norm_sq_linearComb hmA hmB hvA hvB horth]
  have h1 : ‖(c.R_B : ℂ) + (γ : ℂ) * Complex.I‖ ^ 2 = c.R_B ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h2 : ‖(c.R_A : ℂ) + (R_c : ℂ) - (γ : ℂ) * Complex.I‖ ^ 2 =
      (c.R_A + R_c) ^ 2 + γ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hA' : ‖(c.R_A : ℂ) + c.Z_c‖ ^ 2 = (c.R_A + R_c) ^ 2 := by
    have hZc : c.Z_c = (R_c : ℂ) := rfl
    rw [hZc, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [KLJNLoop.voltage2PSD, KLJNLoop.currentPSD, norm_div, norm_div, div_pow, div_pow, h1, h2, hA']
  simp only [c, KLJNLoop.lossy_R_A, KLJNLoop.lossy_R_B]
  ring

/-- Time-domain periodic orthogonality supporting Eq. (23) (`paper.md:213-216`): any `C¹`
`T`-periodic real signal `f` is orthogonal to its derivative `f'` over `[0, T]`
(equivalently, any zero-mean periodic signal is orthogonal to its periodic antiderivative). -/
theorem integral_mul_deriv_eq_zero_of_periodic {f f' : ℝ → ℝ} {T : ℝ}
    (hper : f T = f 0)
    (hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable (fun t ↦ f t * f' t) volume 0 T) :
    ∫ t in (0 : ℝ)..T, f t * f' t = 0 := by
  have hF : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ f s ^ 2 / 2) (f t * f' t) t := by
    intro t ht
    have hpow := (hderiv t ht).pow 2
    have hdiv := hpow.div_const 2
    convert hdiv using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hper, sub_self]

/-! ### Gaussian law preservation for linear combinations (Section 2.2 `paper.md:174`, §3.2) -/

/-- Exact Gaussian closure for linear combinations of independent centered real Gaussian noise
sources (Section 2.2, `paper.md:174`): if `U_A ~ N(0, vA)` and `U_B ~ N(0, vB)` are independent,
then `a * U_A + b * U_B ~ N(0, a² vA + b² vB)`. -/
theorem hasLaw_linearComb_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_A U_B : Ω → ℝ} {vA vB : ℝ≥0}
    (hIndep : IndepFun U_A U_B P)
    (hA : HasLaw U_A (gaussianReal 0 vA) P) (hB : HasLaw U_B (gaussianReal 0 vB) P)
    (a b : ℝ) :
    HasLaw (fun ω ↦ a * U_A ω + b * U_B ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * vA +
        NNReal.mk (b ^ 2) (sq_nonneg b) * vB)) P := by
  have hA' : HasLaw (fun ω ↦ a * U_A ω)
      (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a) * vA)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul hA a
  have hB' : HasLaw (fun ω ↦ b * U_B ω)
      (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b) * vB)) P := by
    simpa only [mul_zero] using gaussianReal_const_mul hB b
  have hIndep' : IndepFun (fun ω ↦ a * U_A ω) (fun ω ↦ b * U_B ω) P :=
    hIndep.comp (measurable_const_mul a) (measurable_const_mul b)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hIndep' hA' hB'
  rw [zero_add] at hmap
  exact ⟨hA'.aemeasurable.add hB'.aemeasurable, hmap⟩

/-! ### Section 3.4: Parasitic DC / low-frequency currents (Fig. 5, `paper.md:254-273`) -/

/-- For a lossless inductive cable (`Z_c(0) = 0`) with a parasitic DC source `U_DC` at Alice's side
(`U_A = U_DC, U_B = 0`), the DC voltage drop between the two cable ends is identically zero
(`paper.md:271-272`). -/
theorem dc_lossless_voltage_drop_eq_zero {R_A R_B L_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (U_DC : ℝ) :
    (KLJNLoop.lossless R_A R_B hA hB 0 L_c).nodeVoltage1 (U_DC : ℂ) 0 -
      (KLJNLoop.lossless R_A R_B hA hB 0 L_c).nodeVoltage2 (U_DC : ℂ) 0 = 0 := by
  set c := KLJNLoop.lossless R_A R_B hA hB 0 L_c
  have hZc : c.Z_c = 0 := by simp [c, KLJNLoop.lossless_Z_c]
  have hohm := c.ohm_cable (U_DC : ℂ) 0
  rw [hZc, zero_mul] at hohm
  linear_combination -hohm

/-- For a lossy resistive cable (`Z_c = R_c > 0`) with a parasitic DC source `U_DC ≠ 0` at Alice's
side (Fig. 5, `paper.md:256-272`), Ohm's law produces a strictly nonzero DC voltage drop
`U₁_DC - U₂_DC = R_c U_DC / (R_A + R_B + R_c)`. -/
theorem dc_lossy_voltage_drop_eq {R_A R_B R_c : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c)
    (U_DC : ℝ) :
    (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage1 (U_DC : ℂ) 0 -
      (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_DC : ℂ) 0 =
      ((R_c * U_DC / (R_A + R_B + R_c) : ℝ) : ℂ) := by
  set c := KLJNLoop.lossy R_A R_B R_c hA hB hRc
  have hdenC : c.totalImpedance = ((R_A + R_B + R_c : ℝ) : ℂ) := by
    simp [c, KLJNLoop.lossy_R_A, KLJNLoop.lossy_R_B, KLJNLoop.lossy_Z_c,
      KLJNLoop.totalImpedance, Complex.ofReal_add]
  have hohm := c.ohm_cable (U_DC : ℂ) 0
  have hcur : c.current (U_DC : ℂ) 0 = -((U_DC : ℂ) / ((R_A + R_B + R_c : ℝ) : ℂ)) := by
    simp only [KLJNLoop.current, zero_sub, hdenC, neg_div]
  have hZc : c.Z_c = (R_c : ℂ) := rfl
  rw [hZc, hcur] at hohm
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  linear_combination -hohm

/-- Nonvanishing of the parasitic DC drop for `R_c > 0` and `U_DC ≠ 0`. -/
theorem dc_lossy_voltage_drop_ne_zero {R_A R_B R_c U_DC : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (hRc : 0 < R_c) (hU : U_DC ≠ 0) :
    (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).nodeVoltage1 (U_DC : ℂ) 0 -
      (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).nodeVoltage2 (U_DC : ℂ) 0 ≠ 0 := by
  rw [dc_lossy_voltage_drop_eq hA hB hRc.le U_DC, Complex.ofReal_ne_zero]
  exact div_ne_zero (mul_ne_zero hRc.ne' hU) (by linarith)

/-- Location sensitivity of the parasitic DC node voltage (Fig. 5, `paper.md:261`): for a mixed
bit state (`R_A ≠ R_B`) and `U_DC ≠ 0`, Bob's DC end voltage `U₂_DC` takes strictly distinct
values under `(R_A, R_B)` versus `(R_B, R_A)`. -/
theorem dc_lossy_node2_distinguishes_swap {R_A R_B R_c U_DC : ℝ} (hA : 0 < R_A) (hB : 0 < R_B)
    (hRc : 0 ≤ R_c) (hneq : R_A ≠ R_B) (hU : U_DC ≠ 0) :
    (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_DC : ℂ) 0 ≠
      (KLJNLoop.lossy R_A R_B R_c hA hB hRc).swap.nodeVoltage2 (U_DC : ℂ) 0 := by
  set c := KLJNLoop.lossy R_A R_B R_c hA hB hRc
  intro heq
  have hden : c.totalImpedance ≠ 0 := c.totalImpedance_ne_zero
  simp only [KLJNLoop.nodeVoltage2, KLJNLoop.totalImpedance_swap, mul_zero, add_zero] at heq
  have hnum : (c.R_B : ℂ) * (U_DC : ℂ) = (c.swap.R_B : ℂ) * (U_DC : ℂ) :=
    (div_left_inj₀ hden).mp heq
  have hU' : (U_DC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU
  have hR : (c.R_B : ℂ) = (c.swap.R_B : ℂ) := mul_right_cancel₀ hU' hnum
  have hR' : R_B = R_A := Complex.ofReal_injective hR
  exact hneq hR'.symm

/-- Enhancement of parasitic DC drop by GAA's time-derivative operator (`paper.md:272`):
for a constant DC voltage (`∂_t U_DC = 0`), the time-derivative term vanishes while the spatial
voltage-drop term persists scaled by `R_B / L_c`:
`0 + v₊ (U₂_DC - U₁_DC) / D = -(R_B R_c U_DC) / (L_c (R_A + R_B + R_c))`. -/
theorem dc_lossy_separator_enhancement {R_A R_B R_c D L_c U_DC : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 ≤ R_c) (hD : D ≠ 0) (hL : L_c ≠ 0) :
    (0 : ℂ) + (phaseVelocityRight D R_B L_c : ℂ) *
      (((KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_DC : ℂ) 0 -
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage1 (U_DC : ℂ) 0) / (D : ℂ)) =
      -((R_B * R_c * U_DC / (L_c * (R_A + R_B + R_c)) : ℝ) : ℂ) := by
  have hdrop := dc_lossy_voltage_drop_eq hA hB hRc U_DC
  have hrev : (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage2 (U_DC : ℂ) 0 -
      (KLJNLoop.lossy R_A R_B R_c hA hB hRc).nodeVoltage1 (U_DC : ℂ) 0 =
      -((R_c * U_DC / (R_A + R_B + R_c) : ℝ) : ℂ) := by
    linear_combination -hdrop
  rw [zero_add, ofReal_phaseVelocityRight_mul_div_length hD, hrev]
  have hL' : (L_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hsum' : ((R_A + R_B + R_c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [hL', hsum']

/-! ### Unconditional non-degenerate intended-domain witness -/

/-- Unconditional intended-domain non-vacuity witness: GAA's resistor values (`R_A = 1 kΩ`,
`R_B = 10 kΩ`, `R_A ≠ R_B`) on a lossless inductive loop (`ω = 10000`, `L_c = 10⁻⁶`) together with
concrete orthogonal `L²` Gaussian noise modes `U_A, U_B : ℝ × ℝ → ℂ` on the product Gaussian
probability measure `(N(0, 1000) × N(0, 10000))` simultaneously satisfy all hypotheses of the
spectral and orthogonality theorems. -/
theorem circuitModel_nonvacuity_witness :
    ∃ (c : KLJNLoop) (P : Measure (ℝ × ℝ)) (U_A U_B : ℝ × ℝ → ℂ),
      IsProbabilityMeasure P ∧ c.R_A ≠ c.R_B ∧ c.Z_c.re = 0 ∧ c.Z_c ≠ 0 ∧
      MemLp U_A 2 P ∧ MemLp U_B 2 P ∧
      (∫ z, ‖U_A z‖ ^ 2 ∂P = 1 * c.R_A) ∧
      (∫ z, ‖U_B z‖ ^ 2 ∂P = 1 * c.R_B) ∧
      (∫ z, U_A z * star (U_B z) ∂P = 0) := by
  let c : KLJNLoop := KLJNLoop.lossless 1000 10000 (by norm_num) (by norm_num) 10000 (1 / 10 ^ 6)
  let vA : ℝ≥0 := ⟨1000, by norm_num⟩
  let vB : ℝ≥0 := ⟨10000, by norm_num⟩
  let μA : Measure ℝ := gaussianReal 0 vA
  let μB : Measure ℝ := gaussianReal 0 vB
  let P : Measure (ℝ × ℝ) := μA.prod μB
  let U_A : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ)
  let U_B : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ)
  have hmemA_real : MemLp (fun x : ℝ ↦ x) 2 μA := memLp_id_gaussianReal 2
  have hmemB_real : MemLp (fun y : ℝ ↦ y) 2 μB := memLp_id_gaussianReal 2
  have hmemA : MemLp U_A 2 P := by
    have hcomp : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 P :=
      hmemA_real.comp_measurePreserving (measurePreserving_fst (μ := μA) (ν := μB))
    exact Complex.ofRealCLM.comp_memLp' hcomp
  have hmemB : MemLp U_B 2 P := by
    have hcomp : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 P :=
      hmemB_real.comp_measurePreserving (measurePreserving_snd (μ := μA) (ν := μB))
    exact Complex.ofRealCLM.comp_memLp' hcomp
  have hintA_sq : ∫ x, x ^ 2 ∂μA = (vA : ℝ) := by
    have hv := variance_eq_sub (μ := μA) hmemA_real
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hv
    simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero] at hv
    exact hv.symm
  have hintB_sq : ∫ y, y ^ 2 ∂μB = (vB : ℝ) := by
    have hv := variance_eq_sub (μ := μB) hmemB_real
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hv
    simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero] at hv
    exact hv.symm
  have hA_int : Integrable (fun x : ℝ ↦ x ^ 2) μA := hmemA_real.integrable_sq
  have hB_int : Integrable (fun y : ℝ ↦ y ^ 2) μB := hmemB_real.integrable_sq
  have hvA_eq : ∫ z, ‖U_A z‖ ^ 2 ∂P = 1 * c.R_A := by
    have hfn : (fun z : ℝ × ℝ ↦ ‖U_A z‖ ^ 2) = fun z ↦ z.1 ^ 2 := by
      funext z; simp [U_A]
    rw [hfn, integral_prod _ (hA_int.comp_fst μB)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hintA_sq, c,
      KLJNLoop.lossless_R_A]
    rfl
  have hvB_eq : ∫ z, ‖U_B z‖ ^ 2 ∂P = 1 * c.R_B := by
    have hfn : (fun z : ℝ × ℝ ↦ ‖U_B z‖ ^ 2) = fun z ↦ z.2 ^ 2 := by
      funext z; simp [U_B]
    rw [hfn, integral_prod _ (hB_int.comp_snd μA)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hintB_sq, c,
      KLJNLoop.lossless_R_B]
    rfl
  have horth_eq : ∫ z, U_A z * star (U_B z) ∂P = 0 := by
    have hint_prod : Integrable (fun z : ℝ × ℝ ↦ (z.1 : ℂ) * (z.2 : ℂ)) P :=
      ((Complex.ofRealCLM.comp_memLp' hmemA_real).integrable one_le_two).mul_prod
        ((Complex.ofRealCLM.comp_memLp' hmemB_real).integrable one_le_two)
    have hfn : (fun z : ℝ × ℝ ↦ U_A z * star (U_B z)) = fun z ↦ (z.1 : ℂ) * (z.2 : ℂ) := by
      funext z; simp [U_A, U_B]
    have hzeroB : ∫ y : ℝ, (y : ℂ) ∂μB = 0 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm (hmemB_real.integrable one_le_two)
      simpa only [Complex.ofRealCLM_apply, μB, integral_id_gaussianReal, Complex.ofReal_zero] using
        hcomm
    rw [hfn, integral_prod _ hint_prod]
    simp only [integral_const_mul, hzeroB, mul_zero, integral_zero]
  refine ⟨c, P, U_A, U_B, inferInstance, ?_, ?_, ?_, hmemA, hmemB, hvA_eq, hvB_eq, horth_eq⟩
  · simp [c, KLJNLoop.lossless_R_A, KLJNLoop.lossless_R_B]
  · simp only [c, KLJNLoop.lossless_Z_c, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_self]
  · simp only [c, KLJNLoop.lossless_Z_c]
    apply mul_ne_zero Complex.I_ne_zero
    rw [Complex.ofReal_ne_zero]
    norm_num

end Papers.arxiv_1405_2034
