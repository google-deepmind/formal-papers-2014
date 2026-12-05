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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave and Retarded-Potential Analysis of GAA's Directional-Coupler Scheme

This module formalizes Section 1 and Section 2.1–2.2 (wave and retarded-potential equations
Eqs. (1)–(5) and (17)–(18)) of Chen, Kish, Granqvist, and Schmera (`arXiv:1405.2034`).

## Main definitions

* `Papers.arxiv_1405_2034.singleVelocityWave`: single-velocity d'Alembert superposition
  `U(t, x) = Upos (t - x / v) + Uneg (t + x / v)` (Eq. 1, `paper.md:22`).
* `Papers.arxiv_1405_2034.phaseVelocityRight`, `Papers.arxiv_1405_2034.phaseVelocityLeft`:
  direction-dependent steady-state phase velocities `v₊ = D * R_B / L_c` and
  `v₋ = D * R_A / L_c` (Eq. 5, `paper.md:57`).
* `Papers.arxiv_1405_2034.causalRetardedWave`: causal two-velocity retarded-potential
  superposition `U(t, x) = Upos (t - x / v₊) + Uneg (t - (D - x) / v₋)` (Eq. 4, `paper.md:51`).
* `Papers.arxiv_1405_2034.quasiStaticWave`: `causalRetardedWave` specialized to the
  voltage-divided generator waves `(R_B / (R_A + R_B)) * U_A` and `(R_A / (R_A + R_B)) * U_B`
  propagating at `phaseVelocityRight` and `phaseVelocityLeft`.

## Main results

* `Papers.arxiv_1405_2034.deriv_singleVelocityWave_add_mul_space` and
  `Papers.arxiv_1405_2034.deriv_singleVelocityWave_sub_mul_space`: exact directional-derivative
  identities for Eq. (1), together with concrete counterexamples
  `literal_eq2_counterexample` and `literal_eq3_counterexample` documenting the `U₊`/`U₋` sign
  swap in literal Eqs. (2)–(3) (`paper.md:28-34`).
* `Papers.arxiv_1405_2034.phaseVelocityRight_ne_phaseVelocityLeft`: mixed-bit states
  (`R_A ≠ R_B`) force distinct directional phase velocities (`v₊ ≠ v₋`).
* `Papers.arxiv_1405_2034.quasiStaticWave_separator_bob` and
  `Papers.arxiv_1405_2034.quasiStaticWave_separator_alice`: exact separator recovery of
  `U_B'` and `U_A'` from Eqs. (4)–(5) on quasi-static voltage-divided components (Eqs. 17–18).
* `Papers.arxiv_1405_2034.wrongGuessWave_bob_variance` and
  `Papers.arxiv_1405_2034.wrongGuessWave_alice_variance`: substituting the wrong resistance into
  the two-velocity separator produces a weighted superposition whose Johnson–Nyquist variance
  equals that of the guessed resistor.
-/

public section

namespace Papers.arxiv_1405_2034

/-! ### Section 1: Single-velocity d'Alembert superposition (Eqs. 1–3) -/

/-- Single-velocity d'Alembert voltage superposition `U(t, x) = Upos (t - x / v) + Uneg (t + x / v)`
from Eq. (1) (`paper.md:22`). -/
noncomputable def singleVelocityWave (Upos Uneg : ℝ → ℝ) (v t x : ℝ) : ℝ :=
  Upos (t - x / v) + Uneg (t + x / v)

/-- Time derivative of `singleVelocityWave` at `(t, x)`. -/
theorem hasDerivAt_singleVelocityWave_time {Upos Uneg : ℝ → ℝ} {v t x uPos' uNeg' : ℝ}
    (hPos : HasDerivAt Upos uPos' (t - x / v)) (hNeg : HasDerivAt Uneg uNeg' (t + x / v)) :
    HasDerivAt (fun τ ↦ singleVelocityWave Upos Uneg v τ x) (uPos' + uNeg') t := by
  have h1 : HasDerivAt (fun τ ↦ Upos (τ - x / v)) (uPos' * 1) t :=
    hPos.comp t ((hasDerivAt_id t).sub_const (x / v))
  have h2 : HasDerivAt (fun τ ↦ Uneg (τ + x / v)) (uNeg' * 1) t :=
    hNeg.comp t ((hasDerivAt_id t).add_const (x / v))
  simpa only [singleVelocityWave, mul_one] using h1.fun_add h2

/-- Spatial derivative of `singleVelocityWave` at `(t, x)`. -/
theorem hasDerivAt_singleVelocityWave_space {Upos Uneg : ℝ → ℝ} {v t x uPos' uNeg' : ℝ}
    (hPos : HasDerivAt Upos uPos' (t - x / v)) (hNeg : HasDerivAt Uneg uNeg' (t + x / v)) :
    HasDerivAt (fun ξ ↦ singleVelocityWave Upos Uneg v t ξ) (-uPos' / v + uNeg' / v) x := by
  have hsub : HasDerivAt (fun ξ ↦ t - ξ / v) (-(1 / v)) x := by
    simpa only [zero_sub] using (hasDerivAt_const x t).fun_sub ((hasDerivAt_id' x).div_const v)
  have hadd : HasDerivAt (fun ξ ↦ t + ξ / v) (1 / v) x := by
    simpa only [zero_add] using (hasDerivAt_const x t).fun_add ((hasDerivAt_id' x).div_const v)
  have h1 : HasDerivAt (fun ξ ↦ Upos (t - ξ / v)) (uPos' * -(1 / v)) x := hPos.comp x hsub
  have h2 : HasDerivAt (fun ξ ↦ Uneg (t + ξ / v)) (uNeg' * (1 / v)) x := hNeg.comp x hadd
  have hsum : HasDerivAt (fun ξ ↦ singleVelocityWave Upos Uneg v t ξ)
      (uPos' * -(1 / v) + uNeg' * (1 / v)) x := h1.fun_add h2
  convert hsum using 1
  ring

/-- Corrected Eq. (2) for Eq. (1): the `+` combination `∂_t U + v ∂_x U` cancels the
right-propagating wave `Upos (t - x / v)` and extracts twice the derivative of the left-propagating
wave `Uneg (t + x / v)`. -/
theorem deriv_singleVelocityWave_add_mul_space {Upos Uneg : ℝ → ℝ} {v t x uPos' uNeg' : ℝ}
    (hv : v ≠ 0) (hPos : HasDerivAt Upos uPos' (t - x / v))
    (hNeg : HasDerivAt Uneg uNeg' (t + x / v)) :
    deriv (fun τ ↦ singleVelocityWave Upos Uneg v τ x) t +
      v * deriv (fun ξ ↦ singleVelocityWave Upos Uneg v t ξ) x = 2 * uNeg' := by
  rw [(hasDerivAt_singleVelocityWave_time hPos hNeg).deriv,
    (hasDerivAt_singleVelocityWave_space hPos hNeg).deriv]
  field_simp [hv]
  ring

/-- Corrected Eq. (3) for Eq. (1): the `-` combination `∂_t U - v ∂_x U` cancels the
left-propagating wave `Uneg (t + x / v)` and extracts twice the derivative of the right-propagating
wave `Upos (t - x / v)`. -/
theorem deriv_singleVelocityWave_sub_mul_space {Upos Uneg : ℝ → ℝ} {v t x uPos' uNeg' : ℝ}
    (hv : v ≠ 0) (hPos : HasDerivAt Upos uPos' (t - x / v))
    (hNeg : HasDerivAt Uneg uNeg' (t + x / v)) :
    deriv (fun τ ↦ singleVelocityWave Upos Uneg v τ x) t -
      v * deriv (fun ξ ↦ singleVelocityWave Upos Uneg v t ξ) x = 2 * uPos' := by
  rw [(hasDerivAt_singleVelocityWave_time hPos hNeg).deriv,
    (hasDerivAt_singleVelocityWave_space hPos hNeg).deriv]
  field_simp [hv]
  ring

/-- Disproof of the literal sign assignment in Eq. (2) (`paper.md:28`): for a pure right-moving
linear wave `Upos(s) = s`, `Uneg(s) = 0` with `v = 1`, `∂_t U + v ∂_x U = 0 ≠ 2 = 2 Upos'`. -/
theorem literal_eq2_counterexample :
    deriv (fun τ ↦ singleVelocityWave id (fun _ ↦ 0) 1 τ 0) 0 +
      1 * deriv (fun ξ ↦ singleVelocityWave id (fun _ ↦ 0) 1 0 ξ) 0 ≠
        2 * deriv (id : ℝ → ℝ) (0 - 0 / 1) := by
  have hPos : HasDerivAt (id : ℝ → ℝ) 1 (0 - 0 / 1) := hasDerivAt_id _
  have hNeg : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (0 + 0 / 1) := hasDerivAt_const _ _
  rw [deriv_singleVelocityWave_add_mul_space one_ne_zero hPos hNeg, hPos.deriv]
  norm_num

/-- Disproof of the literal sign assignment in Eq. (3) (`paper.md:34`): for a pure left-moving
linear wave `Upos(s) = 0`, `Uneg(s) = s` with `v = 1`, `∂_t U - v ∂_x U = 0 ≠ 2 = 2 Uneg'`. -/
theorem literal_eq3_counterexample :
    deriv (fun τ ↦ singleVelocityWave (fun _ ↦ 0) id 1 τ 0) 0 -
      1 * deriv (fun ξ ↦ singleVelocityWave (fun _ ↦ 0) id 1 0 ξ) 0 ≠
        2 * deriv (id : ℝ → ℝ) (0 + 0 / 1) := by
  have hPos : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (0 - 0 / 1) := hasDerivAt_const _ _
  have hNeg : HasDerivAt (id : ℝ → ℝ) 1 (0 + 0 / 1) := hasDerivAt_id _
  rw [deriv_singleVelocityWave_sub_mul_space one_ne_zero hPos hNeg, hNeg.deriv]
  norm_num

/-! ### Section 2.1: Causal two-velocity retarded potentials (Eqs. 4–5) -/

/-- Right-propagating steady-state phase velocity `v₊ = D * R_B / L_c` (Eq. 5, `paper.md:57`). -/
noncomputable def phaseVelocityRight (D R_B L_c : ℝ) : ℝ := D * R_B / L_c

/-- Left-propagating steady-state phase velocity `v₋ = D * R_A / L_c` (Eq. 5, `paper.md:57`). -/
noncomputable def phaseVelocityLeft (D R_A L_c : ℝ) : ℝ := D * R_A / L_c

/-- Positivity of `phaseVelocityRight` for positive cable length, termination resistance, and
cable inductance. -/
theorem phaseVelocityRight_pos {D R_B L_c : ℝ} (hD : 0 < D) (hR : 0 < R_B) (hL : 0 < L_c) :
    0 < phaseVelocityRight D R_B L_c := by
  exact div_pos (mul_pos hD hR) hL

/-- Positivity of `phaseVelocityLeft` for positive cable length, termination resistance, and
cable inductance. -/
theorem phaseVelocityLeft_pos {D R_A L_c : ℝ} (hD : 0 < D) (hR : 0 < R_A) (hL : 0 < L_c) :
    0 < phaseVelocityLeft D R_A L_c := by
  exact div_pos (mul_pos hD hR) hL

/-- Multiplying `phaseVelocityRight` by `x / D` cancels the cable length `D`, leaving
`R_B * x / L_c`. -/
theorem phaseVelocityRight_mul_div_length {D R_B L_c x : ℝ} (hD : D ≠ 0) :
    phaseVelocityRight D R_B L_c * (x / D) = R_B * x / L_c := by
  simp only [phaseVelocityRight]
  field_simp [hD]

/-- Multiplying `phaseVelocityLeft` by `x / D` cancels the cable length `D`, leaving
`R_A * x / L_c`. -/
theorem phaseVelocityLeft_mul_div_length {D R_A L_c x : ℝ} (hD : D ≠ 0) :
    phaseVelocityLeft D R_A L_c * (x / D) = R_A * x / L_c := by
  simp only [phaseVelocityLeft]
  field_simp [hD]

/-- Complex-cast version of `phaseVelocityRight_mul_div_length`. -/
theorem ofReal_phaseVelocityRight_mul_div_length {D R_B L_c : ℝ} (hD : D ≠ 0) (z : ℂ) :
    (phaseVelocityRight D R_B L_c : ℂ) * (z / (D : ℂ)) =
      ((R_B : ℂ) * z) / (L_c : ℂ) := by
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  simp only [phaseVelocityRight, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [hD']

/-- Complex-cast version of `phaseVelocityLeft_mul_div_length`. -/
theorem ofReal_phaseVelocityLeft_mul_div_length {D R_A L_c : ℝ} (hD : D ≠ 0) (z : ℂ) :
    (phaseVelocityLeft D R_A L_c : ℂ) * (z / (D : ℂ)) =
      ((R_A : ℂ) * z) / (L_c : ℂ) := by
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  simp only [phaseVelocityLeft, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [hD']

/-- Ratio of the two directional phase velocities equals the resistance ratio `R_B / R_A`. -/
theorem phaseVelocityRight_div_left {D R_A R_B L_c : ℝ} (hD : D ≠ 0) (hL : L_c ≠ 0) :
    phaseVelocityRight D R_B L_c / phaseVelocityLeft D R_A L_c = R_B / R_A := by
  simp only [phaseVelocityRight, phaseVelocityLeft]
  field_simp [hD, hL]

/-- In a mixed bit-value arrangement (`R_A ≠ R_B`, representing a secure KLJN key-exchange state),
the two directional phase velocities `v₊` and `v₋` are strictly distinct (`paper.md:44,57`). -/
theorem phaseVelocityRight_ne_phaseVelocityLeft {D R_A R_B L_c : ℝ} (hD : D ≠ 0) (hL : L_c ≠ 0)
    (hneq : R_A ≠ R_B) :
    phaseVelocityRight D R_B L_c ≠ phaseVelocityLeft D R_A L_c := by
  intro heq
  apply hneq
  simp only [phaseVelocityRight, phaseVelocityLeft] at heq
  have hmul : D * R_B = D * R_A := (div_left_inj₀ hL).mp heq
  exact (mul_left_cancel₀ hD hmul).symm

/-- Causal two-velocity retarded-potential superposition
`U(t, x) = Upos (t - x / vPos) + Uneg (t - (D - x) / vNeg)` from Eq. (4) (`paper.md:51`). -/
noncomputable def causalRetardedWave (Upos Uneg : ℝ → ℝ) (D vPos vNeg t x : ℝ) : ℝ :=
  Upos (t - x / vPos) + Uneg (t - (D - x) / vNeg)

/-- Quasi-static voltage-divided causal wave along the KLJN cable of length `D` and inductance
`L_c` terminated by resistors `R_A` (at `x = 0`) and `R_B` (at `x = D`), driven by generator
voltages `U_A` and `U_B`. -/
noncomputable def quasiStaticWave (U_A U_B : ℝ → ℝ) (D R_A R_B L_c t x : ℝ) : ℝ :=
  causalRetardedWave
    (fun s ↦ (R_B / (R_A + R_B)) * U_A s)
    (fun s ↦ (R_A / (R_A + R_B)) * U_B s)
    D (phaseVelocityRight D R_B L_c) (phaseVelocityLeft D R_A L_c) t x

/-- Time derivative of `causalRetardedWave` at `(t, x)`. -/
theorem hasDerivAt_causalRetardedWave_time {Upos Uneg : ℝ → ℝ} {D vPos vNeg t x uPos' uNeg' : ℝ}
    (hPos : HasDerivAt Upos uPos' (t - x / vPos))
    (hNeg : HasDerivAt Uneg uNeg' (t - (D - x) / vNeg)) :
    HasDerivAt (fun τ ↦ causalRetardedWave Upos Uneg D vPos vNeg τ x) (uPos' + uNeg') t := by
  have h1 : HasDerivAt (fun τ ↦ Upos (τ - x / vPos)) (uPos' * 1) t :=
    hPos.comp t ((hasDerivAt_id t).sub_const (x / vPos))
  have h2 : HasDerivAt (fun τ ↦ Uneg (τ - (D - x) / vNeg)) (uNeg' * 1) t :=
    hNeg.comp t ((hasDerivAt_id t).sub_const ((D - x) / vNeg))
  simpa only [causalRetardedWave, mul_one] using h1.fun_add h2

/-- Spatial derivative of `causalRetardedWave` at `(t, x)`. -/
theorem hasDerivAt_causalRetardedWave_space {Upos Uneg : ℝ → ℝ} {D vPos vNeg t x uPos' uNeg' : ℝ}
    (hPos : HasDerivAt Upos uPos' (t - x / vPos))
    (hNeg : HasDerivAt Uneg uNeg' (t - (D - x) / vNeg)) :
    HasDerivAt (fun ξ ↦ causalRetardedWave Upos Uneg D vPos vNeg t ξ)
      (-uPos' / vPos + uNeg' / vNeg) x := by
  have harg1 : HasDerivAt (fun ξ ↦ t - ξ / vPos) (-(1 / vPos)) x := by
    simpa only [zero_sub] using (hasDerivAt_const x t).fun_sub ((hasDerivAt_id' x).div_const vPos)
  have harg2 : HasDerivAt (fun ξ ↦ t - (D - ξ) / vNeg) (1 / vNeg) x := by
    have hDξ : HasDerivAt (fun ξ ↦ D - ξ) (-1) x := by
      simpa only [zero_sub] using (hasDerivAt_const x D).fun_sub (hasDerivAt_id' x)
    simpa only [zero_sub, neg_div, neg_neg] using
      (hasDerivAt_const x t).fun_sub (hDξ.div_const vNeg)
  have h1 : HasDerivAt (fun ξ ↦ Upos (t - ξ / vPos)) (uPos' * -(1 / vPos)) x := hPos.comp x harg1
  have h2 : HasDerivAt (fun ξ ↦ Uneg (t - (D - ξ) / vNeg)) (uNeg' * (1 / vNeg)) x :=
    hNeg.comp x harg2
  have hsum : HasDerivAt (fun ξ ↦ causalRetardedWave Upos Uneg D vPos vNeg t ξ)
      (uPos' * -(1 / vPos) + uNeg' * (1 / vNeg)) x := h1.fun_add h2
  convert hsum using 1
  ring

/-- General directional combination `∂_t U + v * ∂_x U` for the causal two-velocity wave Eq. (4). -/
theorem deriv_causalRetardedWave_add_mul_space {Upos Uneg : ℝ → ℝ}
    {D vPos vNeg v t x uPos' uNeg' : ℝ} (hvPos : vPos ≠ 0) (hvNeg : vNeg ≠ 0)
    (hPos : HasDerivAt Upos uPos' (t - x / vPos))
    (hNeg : HasDerivAt Uneg uNeg' (t - (D - x) / vNeg)) :
    deriv (fun τ ↦ causalRetardedWave Upos Uneg D vPos vNeg τ x) t +
      v * deriv (fun ξ ↦ causalRetardedWave Upos Uneg D vPos vNeg t ξ) x =
      (1 - v / vPos) * uPos' + (1 + v / vNeg) * uNeg' := by
  rw [(hasDerivAt_causalRetardedWave_time hPos hNeg).deriv,
    (hasDerivAt_causalRetardedWave_space hPos hNeg).deriv]
  field_simp [hvPos, hvNeg]
  ring

/-- General directional combination `∂_t U - v * ∂_x U` for the causal two-velocity wave Eq. (4). -/
theorem deriv_causalRetardedWave_sub_mul_space {Upos Uneg : ℝ → ℝ}
    {D vPos vNeg v t x uPos' uNeg' : ℝ} (hvPos : vPos ≠ 0) (hvNeg : vNeg ≠ 0)
    (hPos : HasDerivAt Upos uPos' (t - x / vPos))
    (hNeg : HasDerivAt Uneg uNeg' (t - (D - x) / vNeg)) :
    deriv (fun τ ↦ causalRetardedWave Upos Uneg D vPos vNeg τ x) t -
      v * deriv (fun ξ ↦ causalRetardedWave Upos Uneg D vPos vNeg t ξ) x =
      (1 + v / vPos) * uPos' + (1 - v / vNeg) * uNeg' := by
  rw [(hasDerivAt_causalRetardedWave_time hPos hNeg).deriv,
    (hasDerivAt_causalRetardedWave_space hPos hNeg).deriv]
  field_simp [hvPos, hvNeg]
  ring

private lemma phaseVelocityRight_ne_zero {D R_B L_c : ℝ} (hD : D ≠ 0) (hR : R_B ≠ 0)
    (hL : L_c ≠ 0) : phaseVelocityRight D R_B L_c ≠ 0 := by
  simp only [phaseVelocityRight]
  exact div_ne_zero (mul_ne_zero hD hR) hL

private lemma phaseVelocityLeft_ne_zero {D R_A L_c : ℝ} (hD : D ≠ 0) (hR : R_A ≠ 0)
    (hL : L_c ≠ 0) : phaseVelocityLeft D R_A L_c ≠ 0 := by
  simp only [phaseVelocityLeft]
  exact div_ne_zero (mul_ne_zero hD hR) hL

private lemma phaseVelocityLeft_div_right {D R_A R_B L_c : ℝ} (hD : D ≠ 0) (hL : L_c ≠ 0) :
    phaseVelocityLeft D R_A L_c / phaseVelocityRight D R_B L_c = R_A / R_B := by
  simp only [phaseVelocityRight, phaseVelocityLeft]
  field_simp [hD, hL]

/-- Separator extraction of Bob's generator derivative `U_B'` (Eq. 17, `paper.md:160`) in the
causal two-velocity wave model when Eve substitutes the true phase velocity
`v₊ = D * R_B / L_c`. -/
theorem quasiStaticWave_separator_bob {U_A U_B : ℝ → ℝ} {D R_A R_B L_c t x u_A' u_B' : ℝ}
    (hD : D ≠ 0) (hL : L_c ≠ 0) (hR_A : R_A ≠ 0) (hR_B : R_B ≠ 0) (hsum : R_A + R_B ≠ 0)
    (hA : HasDerivAt U_A u_A' (t - x / phaseVelocityRight D R_B L_c))
    (hB : HasDerivAt U_B u_B' (t - (D - x) / phaseVelocityLeft D R_A L_c)) :
    deriv (fun τ ↦ quasiStaticWave U_A U_B D R_A R_B L_c τ x) t +
      phaseVelocityRight D R_B L_c *
        deriv (fun ξ ↦ quasiStaticWave U_A U_B D R_A R_B L_c t ξ) x = u_B' := by
  have hvPos := phaseVelocityRight_ne_zero hD hR_B hL
  have hvNeg := phaseVelocityLeft_ne_zero hD hR_A hL
  simp only [quasiStaticWave]
  rw [deriv_causalRetardedWave_add_mul_space hvPos hvNeg (hA.const_mul _) (hB.const_mul _),
    div_self hvPos, sub_self, zero_mul, zero_add, phaseVelocityRight_div_left hD hL]
  field_simp [hR_A, hsum]

/-- Separator extraction of Alice's generator derivative `U_A'` (Eq. 18, `paper.md:166`) in the
causal two-velocity wave model when Eve substitutes the true phase velocity
`v₋ = D * R_A / L_c`. -/
theorem quasiStaticWave_separator_alice {U_A U_B : ℝ → ℝ} {D R_A R_B L_c t x u_A' u_B' : ℝ}
    (hD : D ≠ 0) (hL : L_c ≠ 0) (hR_A : R_A ≠ 0) (hR_B : R_B ≠ 0) (hsum : R_A + R_B ≠ 0)
    (hA : HasDerivAt U_A u_A' (t - x / phaseVelocityRight D R_B L_c))
    (hB : HasDerivAt U_B u_B' (t - (D - x) / phaseVelocityLeft D R_A L_c)) :
    deriv (fun τ ↦ quasiStaticWave U_A U_B D R_A R_B L_c τ x) t -
      phaseVelocityLeft D R_A L_c *
        deriv (fun ξ ↦ quasiStaticWave U_A U_B D R_A R_B L_c t ξ) x = u_A' := by
  have hvPos := phaseVelocityRight_ne_zero hD hR_B hL
  have hvNeg := phaseVelocityLeft_ne_zero hD hR_A hL
  simp only [quasiStaticWave]
  rw [deriv_causalRetardedWave_sub_mul_space hvPos hvNeg (hA.const_mul _) (hB.const_mul _),
    div_self hvNeg, sub_self, zero_mul, add_zero, phaseVelocityLeft_div_right hD hL]
  field_simp [hR_B, hsum]
  ring

/-- Wrong-guess superposition in the causal two-velocity wave model: if Eve plugs `v₋` (Alice's
resistance `R_A`) into the Bob-side separator `∂_t U + v ∂_x U`, she obtains the weighted
superposition `((R_B - R_A) / (R_A + R_B)) * U_A' + (2 * R_A / (R_A + R_B)) * U_B'`
(`paper.md:173`). -/
theorem quasiStaticWave_wrong_guess_bob {U_A U_B : ℝ → ℝ} {D R_A R_B L_c t x u_A' u_B' : ℝ}
    (hD : D ≠ 0) (hL : L_c ≠ 0) (hR_A : R_A ≠ 0) (hR_B : R_B ≠ 0) (hsum : R_A + R_B ≠ 0)
    (hA : HasDerivAt U_A u_A' (t - x / phaseVelocityRight D R_B L_c))
    (hB : HasDerivAt U_B u_B' (t - (D - x) / phaseVelocityLeft D R_A L_c)) :
    deriv (fun τ ↦ quasiStaticWave U_A U_B D R_A R_B L_c τ x) t +
      phaseVelocityLeft D R_A L_c *
        deriv (fun ξ ↦ quasiStaticWave U_A U_B D R_A R_B L_c t ξ) x =
      ((R_B - R_A) / (R_A + R_B)) * u_A' + (2 * R_A / (R_A + R_B)) * u_B' := by
  have hvPos := phaseVelocityRight_ne_zero hD hR_B hL
  have hvNeg := phaseVelocityLeft_ne_zero hD hR_A hL
  simp only [quasiStaticWave]
  rw [deriv_causalRetardedWave_add_mul_space hvPos hvNeg (hA.const_mul _) (hB.const_mul _),
    div_self hvNeg, phaseVelocityLeft_div_right hD hL]
  field_simp [hR_B, hsum]
  ring

/-- Exact Johnson–Nyquist variance invariance of Eve's wrong-guess superposition on Bob's side:
if `U_A'` and `U_B'` are uncorrelated with variances `α * R_A` and `α * R_B`, the superposition
obtained by guessing `R_A` has variance exactly `α * R_A` (matching Alice's thermal noise, so Eve
gets what she assumes; `paper.md:186-200`). -/
theorem wrongGuessWave_bob_variance {R_A R_B α : ℝ} (hsum : R_A + R_B ≠ 0) :
    ((R_B - R_A) / (R_A + R_B)) ^ 2 * (α * R_A) +
      (2 * R_A / (R_A + R_B)) ^ 2 * (α * R_B) = α * R_A := by
  field_simp [hsum]
  ring

/-- Symmetric Johnson–Nyquist variance invariance of Eve's wrong-guess superposition on Alice's
side: guessing `R_B` produces variance exactly `α * R_B`. -/
theorem wrongGuessWave_alice_variance {R_A R_B α : ℝ} (hsum : R_A + R_B ≠ 0) :
    (2 * R_B / (R_A + R_B)) ^ 2 * (α * R_A) +
      ((R_A - R_B) / (R_A + R_B)) ^ 2 * (α * R_B) = α * R_B := by
  field_simp [hsum]
  ring

end Papers.arxiv_1405_2034
