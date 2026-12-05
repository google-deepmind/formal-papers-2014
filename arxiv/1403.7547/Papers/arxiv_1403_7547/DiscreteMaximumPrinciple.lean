module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Symmetry, Positivity, and Comparison Principle (`arXiv:1403.7547`, Section 4)

This module formalizes the finite-difference operators on uniform grids $[-L, L]$, the explicit
Euler discretization of the non-homogeneous Dirichlet problem (`\eqref{equ:sysV}`), and the three
structural discrete stability lemmas of Section 4 of Van Tien Nguyen, *"Numerical analysis of the
rescaling method for parabolic problems with blow-up in finite time"* (`arXiv:1403.7547`,
`Num14.tex`):

1. **Discrete symmetry** (`Lemma 3`, `\label{lemm:sym}`, and `Remark 9`, `\label{rem:sym}`,
   `\label{equ:deriAt0}`): even spatial symmetry $V(-i) = V(i)$ is preserved across all time steps
   under equal boundary traces $\psi^- = \psi^+$, reducing $\delta_x V(0) = 0$ and
   $\delta_x^2 V(0) = \frac{2 V(1) - 2 V(0)}{h^2}$ on the half-grid $[0, I]$.
2. **Discrete positivity** (`Lemma 4`, `\label{lem:posSo}`): non-negative initial and boundary
   data yield non-negative discrete solutions $V_n \ge 0$ for $0 \le n \le N$ under the parabolic
   CFL condition $\tau \le \frac{h^2}{2}$ and, when $\beta < 0$ and $M_0 > 0$, the mesh threshold
   $h \le (2^q / (|\beta| M_0^{q - 1}))^{1 / (2 - q)}$ (proved both in full generality on
   $[-I, I]$ without symmetry and in the symmetric half-grid setting).
3. **Discrete comparison / maximum principle** (`Lemma 5`, `\label{lemm:maxprin}`): any discrete
   parabolic supersolution satisfying $\delta_t V_{i,n} - \delta_x^2 V_{i,n} - b_{i,n} V_{i,n} -
   c_{i,n} \delta_x V_{i,n} \ge 0$ with $b_{i,n} \ge 0$, $\tau \le \frac{h^2}{2}$, and the Peclet
   condition $h \|\mathbf{c}_n\|_\infty \le 2$ (equivalently $h \le 2 / \|\mathbf{c}_n\|_\infty$
   when $\|\mathbf{c}_n\|_\infty > 0$) remains non-negative at every grid node and time step
   (proved both on the symmetric half-grid $\{0, \dots, I\}$ via reflected central differences and
   on the full two-sided grid $\{-I, \dots, I\}$).

## Main declarations

* `Papers.«arxiv-1403.7547».forwardTimeDiff`, `Papers.«arxiv-1403.7547».centralDiffX`,
  `Papers.«arxiv-1403.7547».centralDiffX2`, `Papers.«arxiv-1403.7547».halfCentralDiffX`,
  `Papers.«arxiv-1403.7547».halfCentralDiffX2`, `Papers.«arxiv-1403.7547».gridSupNorm`,
  `Papers.«arxiv-1403.7547».halfGridSupNorm`, `Papers.«arxiv-1403.7547».IsEvenGridVec`.
* `Papers.«arxiv-1403.7547».gradientHeatReaction`, `Papers.«arxiv-1403.7547».eulerStepV`,
  `Papers.«arxiv-1403.7547».eulerEvolutionV`, `Papers.«arxiv-1403.7547».eulerEvolutionSymV`.
* `Papers.«arxiv-1403.7547».IsEvenGridVec.centralDiffX_zero`,
  `Papers.«arxiv-1403.7547».IsEvenGridVec.centralDiffX2_zero` (`Remark 9`, `\label{equ:deriAt0}`).
* `Papers.«arxiv-1403.7547».isEvenGridVec_eulerEvolutionSymV` (`Lemma 3`, `\label{lemm:sym}`).
* `Papers.«arxiv-1403.7547».eulerEvolutionV_nonneg`,
  `Papers.«arxiv-1403.7547».eulerEvolutionSymV_nonneg_of_rpow_bound` (`Lemma 4`,
  `\label{lem:posSo}`).
* `Papers.«arxiv-1403.7547».halfGrid_nonneg_of_discrete_supersolution`,
  `Papers.«arxiv-1403.7547».halfGrid_nonneg_of_discrete_supersolution_div`,
  `Papers.«arxiv-1403.7547».fullGrid_nonneg_of_discrete_supersolution` (`Lemma 5`,
  `\label{lemm:maxprin}`).

## Source correspondence

* `Num14.tex`:
  * Section 3.1, `\label{equ:cendiff}` (lines 175–180): `forwardTimeDiff`, `centralDiffX`,
    `centralDiffX2`, `gridSupNorm`.
  * Section 4, `\label{equ:sysV}` (lines 456–463): `gradientHeatReaction`, `eulerStepV`,
    `eulerEvolutionV`, `eulerEvolutionSymV`.
  * Section 4, Lemma 3 `\label{lemm:sym}` & Remark 9 `\label{rem:sym}`, `\label{equ:deriAt0}`
    (lines 481–495): `IsEvenGridVec.centralDiffX_zero`, `IsEvenGridVec.centralDiffX2_zero`,
    `halfCentralDiffX`, `halfCentralDiffX2`, `isEvenGridVec_eulerEvolutionSymV`.
  * Section 4, Lemma 4 `\label{lem:posSo}` (lines 497–518): `eulerEvolutionV_nonneg`,
    `eulerEvolutionSymV_nonneg_of_rpow_bound`.
  * Section 4, Lemma 5 `\label{lemm:maxprin}` (lines 521–542):
    `halfGrid_nonneg_of_discrete_supersolution`, `halfGrid_nonneg_of_discrete_supersolution_div`,
    `fullGrid_nonneg_of_discrete_supersolution`.

## Formalization notes

None in Section 4 Lemmas 3–5 (routine formalization domain guards $M_0 > 0$ and
$\|\mathbf{c}_n\|_\infty > 0$ are included on division expressions to avoid division by zero when
$M_0 = 0$ or $\beta = 0$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Finset Real

/-! ### 1. Finite-Difference Stencils, Grid Supremum Norms, and Even Symmetry -/

section GridOperators

/-- Forward finite-difference time derivative
$\delta_t U_{i, n} = \frac{U_{i, n + 1} - U_{i, n}}{\tau}$. -/
def forwardTimeDiff (τ : ℝ) (U : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  (U (n + 1) i - U n i) / τ

theorem forwardTimeDiff_def (τ : ℝ) (U : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    forwardTimeDiff τ U n i = (U (n + 1) i - U n i) / τ := rfl

@[simp, grind =]
theorem forwardTimeDiff_apply (τ : ℝ) (U : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    forwardTimeDiff τ U n i = (U (n + 1) i - U n i) / τ := rfl

/-- Centered first-order spatial finite difference
$\delta_x V_i = \frac{V_{i + 1} - V_{i - 1}}{2 h}$ (`\eqref{equ:cendiff}`). -/
def centralDiffX (h : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  (V (i + 1) - V (i - 1)) / (2 * h)

theorem centralDiffX_def (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    centralDiffX h V i = (V (i + 1) - V (i - 1)) / (2 * h) := rfl

@[simp, grind =]
theorem centralDiffX_apply (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    centralDiffX h V i = (V (i + 1) - V (i - 1)) / (2 * h) := rfl

/-- Centered second-order spatial finite difference
$\delta_x^2 V_i = \frac{V_{i - 1} - 2 V_i + V_{i + 1}}{h^2}$ (`\eqref{equ:cendiff}`). -/
def centralDiffX2 (h : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  (V (i - 1) - 2 * V i + V (i + 1)) / h ^ 2

theorem centralDiffX2_def (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    centralDiffX2 h V i = (V (i - 1) - 2 * V i + V (i + 1)) / h ^ 2 := rfl

@[simp, grind =]
theorem centralDiffX2_apply (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    centralDiffX2 h V i = (V (i - 1) - 2 * V i + V (i + 1)) / h ^ 2 := rfl

/-- Half-grid reflected first difference on $\{0, \dots, I\}$ (`Remark 9`, `\eqref{equ:deriAt0}`):
$\delta_x V_0 = 0$ and $\delta_x V_i = \frac{V_{i + 1} - V_{i - 1}}{2 h}$ for $i \ge 1$. -/
def halfCentralDiffX (h : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 0 then 0 else centralDiffX h V i

theorem halfCentralDiffX_def (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    halfCentralDiffX h V i = if i = 0 then 0 else centralDiffX h V i := rfl

@[simp, grind =]
theorem halfCentralDiffX_apply (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    halfCentralDiffX h V i = if i = 0 then 0 else centralDiffX h V i := rfl

/-- Half-grid reflected second difference on $\{0, \dots, I\}$ (`Remark 9`,
`\eqref{equ:deriAt0}`): $\delta_x^2 V_0 = \frac{2 V_1 - 2 V_0}{h^2}$ and
$\delta_x^2 V_i = \frac{V_{i - 1} - 2 V_i + V_{i + 1}}{h^2}$ for $i \ge 1$. -/
def halfCentralDiffX2 (h : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = 0 then (2 * V 1 - 2 * V 0) / h ^ 2 else centralDiffX2 h V i

theorem halfCentralDiffX2_def (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    halfCentralDiffX2 h V i =
      if i = 0 then (2 * V 1 - 2 * V 0) / h ^ 2 else centralDiffX2 h V i := rfl

@[simp, grind =]
theorem halfCentralDiffX2_apply (h : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    halfCentralDiffX2 h V i =
      if i = 0 then (2 * V 1 - 2 * V 0) / h ^ 2 else centralDiffX2 h V i := rfl

theorem centralDiffX_sub (h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    centralDiffX h (fun j ↦ U j - V j) i = centralDiffX h U i - centralDiffX h V i := by
  simp only [centralDiffX_apply]; ring

theorem centralDiffX2_sub (h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    centralDiffX2 h (fun j ↦ U j - V j) i = centralDiffX2 h U i - centralDiffX2 h V i := by
  simp only [centralDiffX2_apply]; ring

theorem forwardTimeDiff_sub (τ : ℝ) (U V : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) :
    forwardTimeDiff τ (fun m j ↦ U m j - V m j) n i =
      forwardTimeDiff τ U n i - forwardTimeDiff τ V n i := by
  simp only [forwardTimeDiff_apply]; ring

/-- Discrete $\ell^\infty$ norm $\|\mathbf{a}\|_\infty = \max_{-I \le i \le I} |a_i|$ on the
two-sided spatial grid $\{-I, \dots, I\}$. -/
def gridSupNorm (I : ℕ) (a : ℤ → ℝ) : ℝ :=
  (Icc (-(I : ℤ)) (I : ℤ)).sup'
    ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    (fun i ↦ |a i|)

theorem gridSupNorm_def (I : ℕ) (a : ℤ → ℝ) :
    gridSupNorm I a =
      (Icc (-(I : ℤ)) (I : ℤ)).sup'
        ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
        (fun i ↦ |a i|) := rfl

/-- Discrete $\ell^\infty$ norm $\|\mathbf{a}\|_\infty = \max_{0 \le i \le I} |a_i|$ on the
symmetric half-grid $\{0, \dots, I\}$. -/
def halfGridSupNorm (I : ℕ) (a : ℤ → ℝ) : ℝ :=
  (Icc (0 : ℤ) (I : ℤ)).sup'
    ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg I⟩⟩
    (fun i ↦ |a i|)

theorem halfGridSupNorm_def (I : ℕ) (a : ℤ → ℝ) :
    halfGridSupNorm I a =
      (Icc (0 : ℤ) (I : ℤ)).sup'
        ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg I⟩⟩
        (fun i ↦ |a i|) := rfl

theorem abs_le_gridSupNorm {I : ℕ} (a : ℤ → ℝ) {i : ℤ}
    (hi : i ∈ Icc (-(I : ℤ)) (I : ℤ)) :
    |a i| ≤ gridSupNorm I a :=
  le_sup' (fun j ↦ |a j|) hi

theorem gridSupNorm_nonneg (I : ℕ) (a : ℤ → ℝ) :
    0 ≤ gridSupNorm I a :=
  (abs_nonneg (a 0)).trans (abs_le_gridSupNorm a (mem_Icc.mpr ⟨by omega, by omega⟩))

theorem gridSupNorm_le_iff {I : ℕ} {a : ℤ → ℝ} {M : ℝ} :
    gridSupNorm I a ≤ M ↔ ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), |a i| ≤ M :=
  sup'_le_iff _ _

theorem abs_le_halfGridSupNorm {I : ℕ} (a : ℤ → ℝ) {i : ℤ}
    (hi : i ∈ Icc (0 : ℤ) (I : ℤ)) :
    |a i| ≤ halfGridSupNorm I a :=
  le_sup' (fun j ↦ |a j|) hi

theorem halfGridSupNorm_nonneg (I : ℕ) (a : ℤ → ℝ) :
    0 ≤ halfGridSupNorm I a :=
  (abs_nonneg (a 0)).trans
    (abs_le_halfGridSupNorm a (mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg I⟩))

theorem halfGridSupNorm_le_iff {I : ℕ} {a : ℤ → ℝ} {M : ℝ} :
    halfGridSupNorm I a ≤ M ↔ ∀ i ∈ Icc (0 : ℤ) (I : ℤ), |a i| ≤ M :=
  sup'_le_iff _ _

/-- Even spatial symmetry of a discrete grid vector $\mathbf{V}$ on $\{-I, \dots, I\}$:
$V_{-i} = V_i$ for every $-I \le i \le I$. -/
def IsEvenGridVec (I : ℕ) (V : ℤ → ℝ) : Prop :=
  ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), V (-i) = V i

theorem isEvenGridVec_def (I : ℕ) (V : ℤ → ℝ) :
    IsEvenGridVec I V = (∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), V (-i) = V i) := rfl

@[simp, grind =]
theorem isEvenGridVec_iff {I : ℕ} {V : ℤ → ℝ} :
    IsEvenGridVec I V ↔ ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), V (-i) = V i := Iff.rfl

/-- For an even grid vector on $\{-I, \dots, I\}$, the full-grid and half-grid $\ell^\infty$ norms
coincide. -/
theorem IsEvenGridVec.gridSupNorm_eq_halfGridSupNorm {I : ℕ} {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) :
    gridSupNorm I V = halfGridSupNorm I V := by
  apply le_antisymm
  · rw [gridSupNorm_le_iff]
    intro i hi
    rcases le_total 0 i with hi0 | hi0
    · exact abs_le_halfGridSupNorm V (mem_Icc.mpr ⟨hi0, (mem_Icc.mp hi).2⟩)
    · rw [← hV i hi]
      exact abs_le_halfGridSupNorm V (mem_Icc.mpr ⟨by omega, by linarith [(mem_Icc.mp hi).1]⟩)
  · rw [halfGridSupNorm_le_iff]
    intro i hi
    exact abs_le_gridSupNorm V (mem_Icc.mpr ⟨by linarith [(mem_Icc.mp hi).1], (mem_Icc.mp hi).2⟩)

/-- **Remark 9 (`\label{equ:deriAt0}`)**: for a symmetric grid vector with $I \ge 1$, the centered
first difference at $i = 0$ vanishes ($\delta_x V_0 = 0$). -/
theorem IsEvenGridVec.centralDiffX_zero {I : ℕ} (hI : 1 ≤ I) {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) (h : ℝ) :
    centralDiffX h V 0 = 0 := by
  have h1 : (1 : ℤ) ∈ Icc (-(I : ℤ)) (I : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hsym := hV 1 h1
  simp only [centralDiffX_apply, zero_add, zero_sub]
  rw [hsym, sub_self, zero_div]

/-- **Remark 9 (`\label{rem:sym}`, `\label{equ:deriAt0}`)**: for a symmetric grid vector with
$I \ge 1$, the centered second difference at $i = 0$ simplifies to
$\delta_x^2 V_0 = \frac{2 V_1 - 2 V_0}{h^2}$. -/
theorem IsEvenGridVec.centralDiffX2_zero {I : ℕ} (hI : 1 ≤ I) {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) (h : ℝ) :
    centralDiffX2 h V 0 = (2 * V 1 - 2 * V 0) / h ^ 2 := by
  have h1 : (1 : ℤ) ∈ Icc (-(I : ℤ)) (I : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hsym := hV 1 h1
  simp only [centralDiffX2_apply, zero_sub, zero_add]
  rw [hsym]; ring

/-- On any even grid vector (`I ≥ 1`), `centralDiffX` agrees with `halfCentralDiffX` on
$\{0, \dots, I - 1\}$. -/
theorem IsEvenGridVec.centralDiffX_eq_halfCentralDiffX {I : ℕ} (hI : 1 ≤ I) {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) (h : ℝ) (i : ℤ) :
    centralDiffX h V i = halfCentralDiffX h V i := by
  by_cases hi0 : i = 0
  · subst hi0; simp only [halfCentralDiffX_apply, ite_true, hV.centralDiffX_zero hI h]
  · simp only [halfCentralDiffX_apply, hi0, ite_false]

/-- On any even grid vector (`I ≥ 1`), `centralDiffX2` agrees with `halfCentralDiffX2` on
$\{0, \dots, I - 1\}$. -/
theorem IsEvenGridVec.centralDiffX2_eq_halfCentralDiffX2 {I : ℕ} (hI : 1 ≤ I) {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) (h : ℝ) (i : ℤ) :
    centralDiffX2 h V i = halfCentralDiffX2 h V i := by
  by_cases hi0 : i = 0
  · subst hi0; simp only [halfCentralDiffX2_apply, ite_true, hV.centralDiffX2_zero hI h]
  · simp only [halfCentralDiffX2_apply, hi0, ite_false]

end GridOperators

/-! ### 2. Explicit Euler Scheme `\eqref{equ:sysV}` and Lemma 3 (Discrete Symmetry) -/

section EulerSchemeAndSymmetry

/-- Nonlinear reaction-gradient source $g(v, w) = |v|^{p - 1} v + \beta |w|^q$. -/
def gradientHeatReaction (p q β v w : ℝ) : ℝ :=
  |v| ^ (p - 1) * v + β * |w| ^ q

theorem gradientHeatReaction_def (p q β v w : ℝ) :
    gradientHeatReaction p q β v w = |v| ^ (p - 1) * v + β * |w| ^ q := rfl

@[simp, grind =]
theorem gradientHeatReaction_apply (p q β v w : ℝ) :
    gradientHeatReaction p q β v w = |v| ^ (p - 1) * v + β * |w| ^ q := rfl

theorem gradientHeatReaction_neg_right (p q β v w : ℝ) :
    gradientHeatReaction p q β v (-w) = gradientHeatReaction p q β v w := by
  simp [gradientHeatReaction_apply]

/-- Single explicit Euler step for `\eqref{equ:sysV}` on $\{-I, \dots, I\}$ with left/right
boundary values `ψ_left`, `ψ_right` at the next time level (`n + 1`). Outside $\{-I, \dots, I\}$
the vector is set to `0`. -/
def eulerStepV (I : ℕ) (h τ p q β : ℝ) (ψ_left ψ_right : ℝ) (V : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = -(I : ℤ) then ψ_left
  else if i = (I : ℤ) then ψ_right
  else if -(I : ℤ) < i ∧ i < (I : ℤ) then
    V i + τ * (centralDiffX2 h V i + gradientHeatReaction p q β (V i) (centralDiffX h V i))
  else 0

theorem eulerStepV_def (I : ℕ) (h τ p q β ψ_left ψ_right : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    eulerStepV I h τ p q β ψ_left ψ_right V i =
      if i = -(I : ℤ) then ψ_left
      else if i = (I : ℤ) then ψ_right
      else if -(I : ℤ) < i ∧ i < (I : ℤ) then
        V i + τ * (centralDiffX2 h V i + gradientHeatReaction p q β (V i) (centralDiffX h V i))
      else 0 := rfl

theorem eulerStepV_interior {I : ℕ} (h τ p q β ψ_left ψ_right : ℝ) (V : ℤ → ℝ) {i : ℤ}
    (hi : -(I : ℤ) < i ∧ i < (I : ℤ)) :
    eulerStepV I h τ p q β ψ_left ψ_right V i =
      V i + τ * (centralDiffX2 h V i + gradientHeatReaction p q β (V i) (centralDiffX h V i)) := by
  have hne1 : i ≠ -(I : ℤ) := by omega
  have hne2 : i ≠ (I : ℤ) := by omega
  simp [eulerStepV_def, hne1, hne2, hi]

@[simp]
theorem eulerStepV_left (I : ℕ) (h τ p q β ψ_left ψ_right : ℝ) (V : ℤ → ℝ) :
    eulerStepV I h τ p q β ψ_left ψ_right V (-(I : ℤ)) = ψ_left := by
  simp [eulerStepV_def]

@[simp]
theorem eulerStepV_right {I : ℕ} (hI : 1 ≤ I) (h τ p q β ψ_left ψ_right : ℝ) (V : ℤ → ℝ) :
    eulerStepV I h τ p q β ψ_left ψ_right V (I : ℤ) = ψ_right := by
  have hne : (I : ℤ) ≠ -(I : ℤ) := by omega
  simp [eulerStepV_def, hne]

/-- Multi-step explicit Euler evolution for `\eqref{equ:sysV}` with general initial data `φ` and
two-sided boundary traces `ψ_left`, `ψ_right`. -/
def eulerEvolutionV (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ) (ψ_left ψ_right : ℕ → ℝ) :
    ℕ → ℤ → ℝ
  | 0 => fun i ↦
      if i = -(I : ℤ) then ψ_left 0
      else if i = (I : ℤ) then ψ_right 0
      else if -(I : ℤ) < i ∧ i < (I : ℤ) then φ i
      else 0
  | n + 1 => eulerStepV I h τ p q β (ψ_left (n + 1)) (ψ_right (n + 1))
      (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n)

/-- Symmetric-boundary specialization of `\eqref{equ:sysV}` (`V_{-I, n} = V_{I, n} = \psi_n`). -/
def eulerEvolutionSymV (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ) (ψ : ℕ → ℝ) : ℕ → ℤ → ℝ :=
  eulerEvolutionV I h τ p q β φ ψ ψ

theorem eulerEvolutionSymV_def (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ) (ψ : ℕ → ℝ) :
    eulerEvolutionSymV I h τ p q β φ ψ = eulerEvolutionV I h τ p q β φ ψ ψ := rfl

theorem eulerEvolutionV_zero_interior {I : ℕ} (h τ p q β : ℝ) (φ : ℤ → ℝ)
    (ψ_left ψ_right : ℕ → ℝ) {i : ℤ} (hi : -(I : ℤ) < i ∧ i < (I : ℤ)) :
    eulerEvolutionV I h τ p q β φ ψ_left ψ_right 0 i = φ i := by
  have hne1 : i ≠ -(I : ℤ) := by omega
  have hne2 : i ≠ (I : ℤ) := by omega
  simp [eulerEvolutionV, hne1, hne2, hi]

@[simp]
theorem eulerEvolutionV_left (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ)
    (ψ_left ψ_right : ℕ → ℝ) (n : ℕ) :
    eulerEvolutionV I h τ p q β φ ψ_left ψ_right n (-(I : ℤ)) = ψ_left n := by
  cases n <;> simp [eulerEvolutionV, eulerStepV_left]

@[simp]
theorem eulerEvolutionV_right {I : ℕ} (hI : 1 ≤ I) (h τ p q β : ℝ) (φ : ℤ → ℝ)
    (ψ_left ψ_right : ℕ → ℝ) (n : ℕ) :
    eulerEvolutionV I h τ p q β φ ψ_left ψ_right n (I : ℤ) = ψ_right n := by
  have hne : (I : ℤ) ≠ -(I : ℤ) := by omega
  cases n <;> simp [eulerEvolutionV, hne, eulerStepV_right hI]

theorem eulerEvolutionV_zero (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ)
    (ψ_left ψ_right : ℕ → ℝ) (i : ℤ) :
    eulerEvolutionV I h τ p q β φ ψ_left ψ_right 0 i =
      if i = -(I : ℤ) then ψ_left 0
      else if i = (I : ℤ) then ψ_right 0
      else if -(I : ℤ) < i ∧ i < (I : ℤ) then φ i
      else 0 := rfl

theorem eulerEvolutionV_succ (I : ℕ) (h τ p q β : ℝ) (φ : ℤ → ℝ)
    (ψ_left ψ_right : ℕ → ℝ) (n : ℕ) :
    eulerEvolutionV I h τ p q β φ ψ_left ψ_right (n + 1) =
      eulerStepV I h τ p q β (ψ_left (n + 1)) (ψ_right (n + 1))
        (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n) := rfl

/-- At every interior node $-I < i < I$ and time step $n \ge 0$ (when $\tau \ne 0$),
`eulerEvolutionV` satisfies the exact discrete PDE `\eqref{equ:sysV}`:
$\delta_t V_{i, n} = \delta_x^2 V_{i, n} + g(V_{i, n}, \delta_x V_{i, n})$. -/
theorem forwardTimeDiff_eulerEvolutionV_interior {I : ℕ} {h τ p q β : ℝ} (hτ : τ ≠ 0)
    (φ : ℤ → ℝ) (ψ_left ψ_right : ℕ → ℝ) (n : ℕ) {i : ℤ}
    (hi : -(I : ℤ) < i ∧ i < (I : ℤ)) :
    forwardTimeDiff τ (eulerEvolutionV I h τ p q β φ ψ_left ψ_right) n i =
      centralDiffX2 h (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n) i +
        gradientHeatReaction p q β
          (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n i)
          (centralDiffX h (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n) i) := by
  simp only [forwardTimeDiff_apply, eulerEvolutionV]
  rw [eulerStepV_interior h τ p q β (ψ_left (n + 1)) (ψ_right (n + 1)) _ hi]
  field_simp [hτ]
  ring

/-- Single-step preservation of even grid symmetry under equal boundary traces. -/
theorem IsEvenGridVec.eulerStepV_sym {I : ℕ} (hI : 1 ≤ I) {V : ℤ → ℝ}
    (hV : IsEvenGridVec I V) (h τ p q β ψ : ℝ) :
    IsEvenGridVec I (eulerStepV I h τ p q β ψ ψ V) := by
  intro i hi
  rcases mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
  by_cases hleft : i = -(I : ℤ)
  · subst hleft
    simp [eulerStepV_left, eulerStepV_right hI]
  · by_cases hright : i = (I : ℤ)
    · subst hright
      simp [eulerStepV_left, eulerStepV_right hI]
    · have hint_i : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
      have hint_neg : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
      rw [eulerStepV_interior _ _ _ _ _ _ _ _ hint_neg,
        eulerStepV_interior _ _ _ _ _ _ _ _ hint_i]
      have hVi : V (-i) = V i := hV i hi
      have hVip1 : V (-(i + 1)) = V (i + 1) :=
        hV (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hVim1 : V (-(i - 1)) = V (i - 1) :=
        hV (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hdx : centralDiffX h V (-i) = -centralDiffX h V i := by
        simp only [centralDiffX_apply]
        rw [show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega, hVim1, hVip1]
        ring
      have hdx2 : centralDiffX2 h V (-i) = centralDiffX2 h V i := by
        simp only [centralDiffX2_apply]
        rw [show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, hVip1, hVi, hVim1]
        ring
      rw [hVi, hdx2, hdx, gradientHeatReaction_neg_right]

/-- **Lemma 3 (`\label{lemm:sym}`)**: If the initial vector $\phi$ is even-symmetric on
$\{-I, \dots, I\}$ ($I \ge 1$), then the discrete solution $\mathbf{V}_n$ of `\eqref{equ:sysV}` is
even-symmetric for every time step $n \ge 0$ (and in particular for $n = 0, 1, \dots, N$). -/
theorem isEvenGridVec_eulerEvolutionSymV {I : ℕ} (hI : 1 ≤ I) (h τ p q β : ℝ)
    {φ : ℤ → ℝ} (hφ : IsEvenGridVec I φ) (ψ : ℕ → ℝ) (n : ℕ) :
    IsEvenGridVec I (eulerEvolutionSymV I h τ p q β φ ψ n) := by
  induction n with
  | zero =>
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    by_cases hleft : i = -(I : ℤ)
    · subst hleft
      simp [eulerEvolutionSymV, eulerEvolutionV_left, eulerEvolutionV_right hI]
    · by_cases hright : i = (I : ℤ)
      · subst hright
        simp [eulerEvolutionSymV, eulerEvolutionV_left, eulerEvolutionV_right hI]
      · have hint_i : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
        have hint_neg : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
        rw [eulerEvolutionSymV, eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ hint_neg,
          eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ hint_i]
        exact hφ i hi
  | succ n ih =>
    simpa [eulerEvolutionSymV, eulerEvolutionV] using ih.eulerStepV_sym hI h τ p q β (ψ (n + 1))

end EulerSchemeAndSymmetry

/-! ### 3. Lemma 4: Positivity of the Discrete Solution (`\label{lem:posSo}`) -/

section DiscretePositivity

private lemma abs_sub_rpow_le_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    |a - b| ^ q ≤ a ^ q + b ^ q := by
  have hab : |a - b| ≤ max a b := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [le_max_left a b], by linarith [le_max_right a b]⟩
  calc
    |a - b| ^ q ≤ (max a b) ^ q := Real.rpow_le_rpow (abs_nonneg _) hab hq.le
    _ ≤ a ^ q + b ^ q := by
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.rpow_nonneg hb q]
      · rw [h]; linarith [Real.rpow_nonneg ha q]

/-- Single-step non-negativity of `eulerStepV` on $\{-I, \dots, I\}$ under $\tau \le h^2 / 2$ and
the mesh condition $|\beta| M_0^{q - 1} h^{2 - q} \le 2^q$ when $\beta < 0$ and $M_0 > 0$ (valid
without any spatial symmetry assumption). -/
theorem eulerStepV_nonneg {I : ℕ} {h τ p q β ψ_left ψ_right : ℝ}
    (hh : 0 < h) (hτ0 : 0 ≤ τ) (hcfl : τ ≤ h ^ 2 / 2) (hq1 : 1 ≤ q)
    (hψ_left : 0 ≤ ψ_left) (hψ_right : 0 ≤ ψ_right)
    {V : ℤ → ℝ} (hV : ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V i)
    {M₀ : ℝ} (hM₀ : gridSupNorm I V ≤ M₀)
    (hmesh : β < 0 → 0 < M₀ → |β| * M₀ ^ (q - 1) * h ^ (2 - q) ≤ (2 : ℝ) ^ q) :
    ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ eulerStepV I h τ p q β ψ_left ψ_right V i := by
  intro i hi
  rcases mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
  by_cases hleft : i = -(I : ℤ)
  · subst hleft; simp [eulerStepV_def, hψ_left]
  · by_cases hright : i = (I : ℤ)
    · subst hright; simp [eulerStepV_def, hleft, hψ_right]
    · have hint : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
      rw [eulerStepV_interior _ _ _ _ _ _ _ _ hint]
      have hVi : 0 ≤ V i := hV i hi
      have hVip1 : 0 ≤ V (i + 1) := hV (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hVim1 : 0 ≤ V (i - 1) := hV (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hreact_u : 0 ≤ |V i| ^ (p - 1) * V i :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hVi
      have hcfl_coeff : 0 ≤ 1 - 2 * τ / h ^ 2 := by
        rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hh)]
        linarith
      have hdecomp : V i + τ * (centralDiffX2 h V i +
            gradientHeatReaction p q β (V i) (centralDiffX h V i)) =
          (1 - 2 * τ / h ^ 2) * V i + τ * (|V i| ^ (p - 1) * V i) +
            (τ / h ^ 2 * (V (i + 1) + V (i - 1)) +
              τ * β * |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q) := by
        simp only [centralDiffX2_apply, centralDiffX_apply, gradientHeatReaction_apply]
        field_simp [hh.ne']
        ring
      rw [hdecomp]
      have hbase_nn : 0 ≤ (1 - 2 * τ / h ^ 2) * V i + τ * (|V i| ^ (p - 1) * V i) :=
        add_nonneg (mul_nonneg hcfl_coeff hVi) (mul_nonneg hτ0 hreact_u)
      rcases le_or_gt 0 β with hβ | hβ
      · have hgrad_nn : 0 ≤ τ / h ^ 2 * (V (i + 1) + V (i - 1)) +
            τ * β * |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q :=
          add_nonneg (mul_nonneg (div_nonneg hτ0 (sq_nonneg h)) (add_nonneg hVip1 hVim1))
            (mul_nonneg (mul_nonneg hτ0 hβ) (Real.rpow_nonneg (abs_nonneg _) _))
        linarith
      · have hq_pos : 0 < q := by linarith
        have hVip1_le : V (i + 1) ≤ M₀ := by
          rw [← abs_of_nonneg hVip1]
          exact (abs_le_gridSupNorm V (mem_Icc.mpr ⟨by omega, by omega⟩)).trans hM₀
        have hVim1_le : V (i - 1) ≤ M₀ := by
          rw [← abs_of_nonneg hVim1]
          exact (abs_le_gridSupNorm V (mem_Icc.mpr ⟨by omega, by omega⟩)).trans hM₀
        have h2h_pos : 0 < 2 * h := by positivity
        have habs_div : |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q ≤
            (V (i + 1) ^ q + V (i - 1) ^ q) / (2 * h) ^ q := by
          rw [abs_div, abs_of_pos h2h_pos, Real.div_rpow (abs_nonneg _) h2h_pos.le]
          exact div_le_div_of_nonneg_right
            (abs_sub_rpow_le_add_rpow hVip1 hVim1 hq_pos) (Real.rpow_nonneg h2h_pos.le q)
        have hterm_bound : ∀ a : ℝ, 0 ≤ a → a ≤ M₀ →
            |β| * a ^ q / (2 * h) ^ q ≤ a / h ^ 2 := by
          intro a ha haM
          by_cases ha0 : a = 0
          · subst ha0; simp [Real.zero_rpow hq_pos.ne']
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hM₀_pos : 0 < M₀ := ha_pos.trans_le haM
            have ha_q : a ^ q = a ^ (q - 1) * a := by
              conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one ha_pos.ne']
            have ha_qm1 : a ^ (q - 1) ≤ M₀ ^ (q - 1) :=
              Real.rpow_le_rpow ha_pos.le haM (sub_nonneg.mpr hq1)
            have h2h_rpow : (2 * h) ^ q = (2 : ℝ) ^ q * h ^ q :=
              Real.mul_rpow zero_le_two hh.le
            have hh_pow : h ^ q * h ^ (2 - q) = h ^ 2 := by
              rw [← Real.rpow_add hh, show q + (2 - q) = (2 : ℕ) by ring, Real.rpow_natCast]
            have hmesh' := hmesh hβ hM₀_pos
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h2h_pos q) (sq_pos_of_pos hh)]
            calc
              |β| * a ^ q * h ^ 2
                  = |β| * a ^ (q - 1) * a * (h ^ q * h ^ (2 - q)) := by rw [ha_q, hh_pow]; ring
              _ = (|β| * a ^ (q - 1) * h ^ (2 - q)) * (a * h ^ q) := by ring
              _ ≤ (|β| * M₀ ^ (q - 1) * h ^ (2 - q)) * (a * h ^ q) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg ha (Real.rpow_nonneg hh.le q))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ha_qm1 (abs_nonneg β))
                  (Real.rpow_nonneg hh.le _)
              _ ≤ (2 : ℝ) ^ q * (a * h ^ q) :=
                mul_le_mul_of_nonneg_right hmesh' (mul_nonneg ha (Real.rpow_nonneg hh.le q))
              _ = a * (2 * h) ^ q := by rw [h2h_rpow]; ring
        have hp1 := hterm_bound (V (i + 1)) hVip1 hVip1_le
        have hm1 := hterm_bound (V (i - 1)) hVim1 hVim1_le
        have hβ_abs : β = -|β| := by rw [abs_of_neg hβ, neg_neg]
        have hsum_le : |β| * |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q ≤
            (V (i + 1) + V (i - 1)) / h ^ 2 := by
          calc
            |β| * |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q
                ≤ |β| * ((V (i + 1) ^ q + V (i - 1) ^ q) / (2 * h) ^ q) :=
                  mul_le_mul_of_nonneg_left habs_div (abs_nonneg β)
            _ = |β| * V (i + 1) ^ q / (2 * h) ^ q + |β| * V (i - 1) ^ q / (2 * h) ^ q := by ring
            _ ≤ V (i + 1) / h ^ 2 + V (i - 1) / h ^ 2 := add_le_add hp1 hm1
            _ = (V (i + 1) + V (i - 1)) / h ^ 2 := by ring
        have htau_diff : 0 ≤ τ / h ^ 2 * (V (i + 1) + V (i - 1)) +
            τ * β * |(V (i + 1) - V (i - 1)) / (2 * h)| ^ q := by
          rw [hβ_abs]
          have := mul_le_mul_of_nonneg_left hsum_le hτ0
          linarith [show τ * ((V (i + 1) + V (i - 1)) / h ^ 2) =
            τ / h ^ 2 * (V (i + 1) + V (i - 1)) by ring]
        linarith

/-- **Lemma 4 (`\label{lem:posSo}`, general two-sided form)**: If $\mathbf{V}_0 \ge 0$, the
boundary values $V_{-I, n}, V_{I, n} \ge 0$ for $0 \le n \le N$, $\tau \le h^2 / 2$, $q \ge 1$,
and $|\beta| M_0^{q - 1} h^{2 - q} \le 2^q$ whenever $\beta < 0$ and $M_0 > 0$ (where
$M_0 = \max_{0 \le n \le N} \|\mathbf{V}_n\|_\infty$), then $\mathbf{V}_n \ge 0$ on
$\{-I, \dots, I\}$ for all $0 \le n \le N$. -/
theorem eulerEvolutionV_nonneg {I N : ℕ} {h τ p q β : ℝ}
    (hh : 0 < h) (hτ0 : 0 ≤ τ) (hcfl : τ ≤ h ^ 2 / 2) (hq1 : 1 ≤ q)
    {φ : ℤ → ℝ} {ψ_left ψ_right : ℕ → ℝ}
    (hφ : ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i)
    (hψ_left : ∀ n ≤ N, 0 ≤ ψ_left n) (hψ_right : ∀ n ≤ N, 0 ≤ ψ_right n)
    (hmesh : β < 0 →
      let M₀ := (Finset.range (N + 1)).sup' nonempty_range_add_one
        (fun n ↦ gridSupNorm I (eulerEvolutionV I h τ p q β φ ψ_left ψ_right n))
      0 < M₀ → |β| * M₀ ^ (q - 1) * h ^ (2 - q) ≤ (2 : ℝ) ^ q) :
    ∀ n ≤ N, ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ),
      0 ≤ eulerEvolutionV I h τ p q β φ ψ_left ψ_right n i := by
  set V := eulerEvolutionV I h τ p q β φ ψ_left ψ_right
  set M₀ := (Finset.range (N + 1)).sup' nonempty_range_add_one (fun n ↦ gridSupNorm I (V n))
  intro n hn
  induction n with
  | zero =>
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    by_cases hleft : i = -(I : ℤ)
    · subst hleft; simp [V, hψ_left 0 (Nat.zero_le N)]
    · by_cases hright : i = (I : ℤ)
      · subst hright; simp [V, eulerEvolutionV, hleft, hψ_right 0 (Nat.zero_le N)]
      · have hint : -(I : ℤ) < i ∧ i < (I : ℤ) := ⟨by omega, by omega⟩
        dsimp only [V]
        rw [eulerEvolutionV_zero_interior _ _ _ _ _ _ _ _ hint]
        exact hφ i hi
  | succ n ih =>
    have hn_le : n ≤ N := Nat.le_of_succ_le hn
    have hMn : gridSupNorm I (V n) ≤ M₀ :=
      le_sup' (fun m ↦ gridSupNorm I (V m)) (mem_range.mpr (by omega))
    exact eulerStepV_nonneg hh hτ0 hcfl hq1 (hψ_left (n + 1) hn) (hψ_right (n + 1) hn)
      (ih hn_le) hMn hmesh

/-- **Lemma 4 (`\label{lem:posSo}`, exact power-threshold form)**: For $q \in [1, 2)$, if
$\mathbf{V}_0 \ge 0$, $V_{I, n} \ge 0$ for $0 \le n \le N$, $\tau \le h^2 / 2$, and
$h \le \left(\frac{2^q}{|\beta| M_0^{q - 1}}\right)^{\frac{1}{2 - q}}$ whenever $\beta < 0$ and
$M_0 = \max_{0 \le n \le N} \|\mathbf{V}_n\|_\infty > 0$, then $\mathbf{V}_n \ge 0$ on
$\{-I, \dots, I\}$ for all $0 \le n \le N$. -/
theorem eulerEvolutionSymV_nonneg_of_rpow_bound {I N : ℕ} {h τ p q β : ℝ}
    (hh : 0 < h) (hτ0 : 0 ≤ τ) (hcfl : τ ≤ h ^ 2 / 2) (hq1 : 1 ≤ q) (hq2 : q < 2)
    {φ : ℤ → ℝ} {ψ : ℕ → ℝ}
    (hφ : ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ φ i)
    (hψ : ∀ n ≤ N, 0 ≤ ψ n)
    (hmesh : β < 0 →
      let M₀ := (Finset.range (N + 1)).sup' nonempty_range_add_one
        (fun n ↦ gridSupNorm I (eulerEvolutionSymV I h τ p q β φ ψ n))
      0 < M₀ → h ≤ ((2 : ℝ) ^ q / (|β| * M₀ ^ (q - 1))) ^ (1 / (2 - q))) :
    ∀ n ≤ N, ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ),
      0 ≤ eulerEvolutionSymV I h τ p q β φ ψ n i := by
  refine eulerEvolutionV_nonneg hh hτ0 hcfl hq1 hφ hψ hψ fun hβ hM₀_pos ↦ ?_
  set M₀ := (Finset.range (N + 1)).sup' nonempty_range_add_one
    (fun n ↦ gridSupNorm I (eulerEvolutionSymV I h τ p q β φ ψ n))
  have h2q_pos : 0 < 2 - q := sub_pos.mpr hq2
  have hden_pos : 0 < |β| * M₀ ^ (q - 1) :=
    mul_pos (abs_pos.mpr hβ.ne) (Real.rpow_pos_of_pos hM₀_pos _)
  have hquot_pos : 0 < (2 : ℝ) ^ q / (|β| * M₀ ^ (q - 1)) :=
    div_pos (Real.rpow_pos_of_pos two_pos q) hden_pos
  have hh_le := hmesh hβ hM₀_pos
  have hrpow_le : h ^ (2 - q) ≤ (2 : ℝ) ^ q / (|β| * M₀ ^ (q - 1)) := by
    calc
      h ^ (2 - q) ≤ (((2 : ℝ) ^ q / (|β| * M₀ ^ (q - 1))) ^ (1 / (2 - q))) ^ (2 - q) :=
        Real.rpow_le_rpow hh.le hh_le h2q_pos.le
      _ = (2 : ℝ) ^ q / (|β| * M₀ ^ (q - 1)) := by
        rw [← Real.rpow_mul hquot_pos.le, one_div_mul_cancel h2q_pos.ne', Real.rpow_one]
  exact (le_div_iff₀' hden_pos).mp hrpow_le

end DiscretePositivity

/-! ### 4. Lemma 5: Discrete Maximum / Comparison Principle (`\label{lemm:maxprin}`) -/

section DiscreteMaximumPrinciple

/-- **Lemma 5 (`\label{lemm:maxprin}`, symmetric half-grid form up to horizon $K$)**: Let
$\mathbf{b}_n, \mathbf{c}_n, \mathbf{V}_n$ be grid vectors on $\{0, 1, \dots, I\}$ ($I \ge 1$).
Suppose that for all $n < K$ and $0 \le i \le I - 1$, $b_{i, n} \ge 0$,
$\delta_t V_{i, n} - \delta_x^2 V_{i, n} - b_{i, n} V_{i, n} - c_{i, n} \delta_x V_{i, n} \ge 0$
(with the reflected half-grid operators of Remark 9), $h \|\mathbf{c}_n\|_\infty \le 2$,
$0 < \tau \le \frac{h^2}{2}$, $V_{i, 0} \ge 0$ ($0 \le i \le I$), and $V_{I, n} \ge 0$ ($n \le K$).
Then $V_{i, n} \ge 0$ for all $0 \le n \le K$ and $0 \le i \le I$. -/
theorem halfGrid_nonneg_of_discrete_supersolution {I K : ℕ} (hI : 1 ≤ I) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    {b c V : ℕ → ℤ → ℝ}
    (hb : ∀ n < K, ∀ i ∈ Icc (0 : ℤ) ((I : ℤ) - 1), 0 ≤ b n i)
    (hc : ∀ n < K, h * halfGridSupNorm I (c n) ≤ 2)
    (hsuper : ∀ n < K, ∀ i ∈ Icc (0 : ℤ) ((I : ℤ) - 1),
      0 ≤ forwardTimeDiff τ V n i - halfCentralDiffX2 h (V n) i -
        b n i * V n i - c n i * halfCentralDiffX h (V n) i)
    (hinit : ∀ i ∈ Icc (0 : ℤ) (I : ℤ), 0 ≤ V 0 i)
    (hbdry : ∀ n ≤ K, 0 ≤ V n (I : ℤ)) :
    ∀ n ≤ K, ∀ i ∈ Icc (0 : ℤ) (I : ℤ), 0 ≤ V n i := by
  intro n hn
  induction n with
  | zero => exact hinit
  | succ n ih =>
    have hn_lt : n < K := Nat.lt_of_succ_le hn
    have hVn := ih hn_lt.le
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi0, hiI⟩
    by_cases htop : i = (I : ℤ)
    · subst htop; exact hbdry (n + 1) hn
    · have hi_int : i ∈ Icc (0 : ℤ) ((I : ℤ) - 1) := mem_Icc.mpr ⟨hi0, by omega⟩
      have hsup_i := hsuper n hn_lt i hi_int
      have hb_nn : 0 ≤ b n i := hb n hn_lt i hi_int
      have hcfl_coeff : 0 ≤ 1 - 2 * τ / h ^ 2 := by
        rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hh)]
        linarith
      by_cases hi_zero : i = 0
      · subst hi_zero
        simp only [forwardTimeDiff_apply, halfCentralDiffX2_apply, halfCentralDiffX_apply,
          ite_true, mul_zero, sub_zero] at hsup_i
        have hmul := mul_nonneg hτ.le hsup_i
        have hstep : V (n + 1) 0 -
            (2 * τ / h ^ 2 * V n 1 + (1 - 2 * τ / h ^ 2) * V n 0 + τ * b n 0 * V n 0) =
            τ * ((V (n + 1) 0 - V n 0) / τ - (2 * V n 1 - 2 * V n 0) / h ^ 2 -
              b n 0 * V n 0) := by
          field_simp [hτ.ne', hh.ne']
          ring
        have hV0 : 0 ≤ V n 0 := hVn 0 (mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg I⟩)
        have hV1 : 0 ≤ V n 1 := hVn 1 (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hrhs : 0 ≤ 2 * τ / h ^ 2 * V n 1 + (1 - 2 * τ / h ^ 2) * V n 0 +
            τ * b n 0 * V n 0 := by positivity
        linarith
      · simp only [forwardTimeDiff_apply, halfCentralDiffX2_apply, halfCentralDiffX_apply,
          hi_zero, ite_false, centralDiffX2_apply, centralDiffX_apply] at hsup_i
        have hmul := mul_nonneg hτ.le hsup_i
        have hstep : V (n + 1) i -
            ((τ / h ^ 2 - τ / (2 * h) * c n i) * V n (i - 1) +
              (1 - 2 * τ / h ^ 2) * V n i + τ * b n i * V n i +
              (τ / h ^ 2 + τ / (2 * h) * c n i) * V n (i + 1)) =
            τ * ((V (n + 1) i - V n i) / τ -
              (V n (i - 1) - 2 * V n i + V n (i + 1)) / h ^ 2 -
              b n i * V n i - c n i * ((V n (i + 1) - V n (i - 1)) / (2 * h))) := by
          field_simp [hτ.ne', hh.ne']
          ring
        have hci_abs : |c n i| ≤ halfGridSupNorm I (c n) :=
          abs_le_halfGridSupNorm (c n) hi
        have hci_mul : h * |c n i| ≤ 2 :=
          (mul_le_mul_of_nonneg_left hci_abs hh.le).trans (hc n hn_lt)
        have hci_abs' : |h * c n i| ≤ 2 := by rwa [abs_mul, abs_of_pos hh]
        have hcoeff_m : 0 ≤ τ / h ^ 2 - τ / (2 * h) * c n i := by
          have : τ / h ^ 2 - τ / (2 * h) * c n i = τ / (2 * h ^ 2) * (2 - h * c n i) := by
            field_simp [hh.ne']
          rw [this]
          exact mul_nonneg (div_nonneg hτ.le (by positivity))
            (by linarith [(abs_le.mp hci_abs').2])
        have hcoeff_p : 0 ≤ τ / h ^ 2 + τ / (2 * h) * c n i := by
          have : τ / h ^ 2 + τ / (2 * h) * c n i = τ / (2 * h ^ 2) * (2 + h * c n i) := by
            field_simp [hh.ne']
          rw [this]
          exact mul_nonneg (div_nonneg hτ.le (by positivity))
            (by linarith [(abs_le.mp hci_abs').1])
        have hVi : 0 ≤ V n i := hVn i hi
        have hVim1 : 0 ≤ V n (i - 1) := hVn (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hVip1 : 0 ≤ V n (i + 1) := hVn (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hrhs : 0 ≤ (τ / h ^ 2 - τ / (2 * h) * c n i) * V n (i - 1) +
            (1 - 2 * τ / h ^ 2) * V n i + τ * b n i * V n i +
            (τ / h ^ 2 + τ / (2 * h) * c n i) * V n (i + 1) :=
          add_nonneg (add_nonneg (add_nonneg (mul_nonneg hcoeff_m hVim1)
            (mul_nonneg hcfl_coeff hVi)) (mul_nonneg (mul_nonneg hτ.le hb_nn) hVi))
            (mul_nonneg hcoeff_p hVip1)
        linarith

/-- **Lemma 5 (`\label{lemm:maxprin}`, all-time division-form signature matching line 528)**:
If $\tau \le \frac{h^2}{2}$ and $h \le \frac{2}{\|\mathbf{c}_n\|_\infty}$ whenever
$\|\mathbf{c}_n\|_\infty > 0$, then $\mathbf{V}_n \ge 0$ for all $n \ge 0$ on $\{0, \dots, I\}$. -/
theorem halfGrid_nonneg_of_discrete_supersolution_div {I : ℕ} (hI : 1 ≤ I) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    {b c V : ℕ → ℤ → ℝ}
    (hb : ∀ n, ∀ i ∈ Icc (0 : ℤ) ((I : ℤ) - 1), 0 ≤ b n i)
    (hc : ∀ n, 0 < halfGridSupNorm I (c n) → h ≤ 2 / halfGridSupNorm I (c n))
    (hsuper : ∀ n, ∀ i ∈ Icc (0 : ℤ) ((I : ℤ) - 1),
      0 ≤ forwardTimeDiff τ V n i - halfCentralDiffX2 h (V n) i -
        b n i * V n i - c n i * halfCentralDiffX h (V n) i)
    (hinit : ∀ i ∈ Icc (0 : ℤ) (I : ℤ), 0 ≤ V 0 i)
    (hbdry : ∀ n, 0 ≤ V n (I : ℤ)) :
    ∀ n, ∀ i ∈ Icc (0 : ℤ) (I : ℤ), 0 ≤ V n i := by
  intro n
  refine halfGrid_nonneg_of_discrete_supersolution (K := n) hI hh hτ hcfl
    (fun m _ ↦ hb m) (fun m _ ↦ ?_) (fun m _ ↦ hsuper m) hinit (fun m _ ↦ hbdry m) n le_rfl
  rcases eq_or_lt_of_le (halfGridSupNorm_nonneg I (c m)) with h0 | hpos
  · rw [← h0, mul_zero]; norm_num
  · exact (le_div_iff₀ hpos).mp (hc m hpos)

/-- **Two-sided discrete maximum principle (`Lemma 5` without spatial symmetry)**: Let
$\mathbf{b}_n, \mathbf{c}_n, \mathbf{V}_n$ be grid vectors on $\{-I, \dots, I\}$ ($I \ge 1$).
If $b_{i, n} \ge 0$ and $\delta_t V_{i, n} - \delta_x^2 V_{i, n} - b_{i, n} V_{i, n} -
c_{i, n} \delta_x V_{i, n} \ge 0$ at all interior nodes $-I < i < I$ for $n < K$, with
$h \|\mathbf{c}_n\|_\infty \le 2$, $0 < \tau \le \frac{h^2}{2}$, $V_{i, 0} \ge 0$, and
$V_{-I, n}, V_{I, n} \ge 0$, then $V_{i, n} \ge 0$ for all $0 \le n \le K$ and $-I \le i \le I$. -/
theorem fullGrid_nonneg_of_discrete_supersolution {I K : ℕ} (hI : 1 ≤ I) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hcfl : τ ≤ h ^ 2 / 2)
    {b c V : ℕ → ℤ → ℝ}
    (hb : ∀ n < K, ∀ i ∈ Icc (-(I : ℤ) + 1) ((I : ℤ) - 1), 0 ≤ b n i)
    (hc : ∀ n < K, h * gridSupNorm I (c n) ≤ 2)
    (hsuper : ∀ n < K, ∀ i ∈ Icc (-(I : ℤ) + 1) ((I : ℤ) - 1),
      0 ≤ forwardTimeDiff τ V n i - centralDiffX2 h (V n) i -
        b n i * V n i - c n i * centralDiffX h (V n) i)
    (hinit : ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V 0 i)
    (hbdry_left : ∀ n ≤ K, 0 ≤ V n (-(I : ℤ)))
    (hbdry_right : ∀ n ≤ K, 0 ≤ V n (I : ℤ)) :
    ∀ n ≤ K, ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ V n i := by
  intro n hn
  induction n with
  | zero => exact hinit
  | succ n ih =>
    have hn_lt : n < K := Nat.lt_of_succ_le hn
    have hVn := ih hn_lt.le
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    by_cases hleft : i = -(I : ℤ)
    · subst hleft; exact hbdry_left (n + 1) hn
    · by_cases hright : i = (I : ℤ)
      · subst hright; exact hbdry_right (n + 1) hn
      · have hi_int : i ∈ Icc (-(I : ℤ) + 1) ((I : ℤ) - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup_i := hsuper n hn_lt i hi_int
        have hb_nn : 0 ≤ b n i := hb n hn_lt i hi_int
        have hcfl_coeff : 0 ≤ 1 - 2 * τ / h ^ 2 := by
          rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hh)]
          linarith
        simp only [forwardTimeDiff_apply, centralDiffX2_apply, centralDiffX_apply] at hsup_i
        have hmul := mul_nonneg hτ.le hsup_i
        have hstep : V (n + 1) i -
            ((τ / h ^ 2 - τ / (2 * h) * c n i) * V n (i - 1) +
              (1 - 2 * τ / h ^ 2) * V n i + τ * b n i * V n i +
              (τ / h ^ 2 + τ / (2 * h) * c n i) * V n (i + 1)) =
            τ * ((V (n + 1) i - V n i) / τ -
              (V n (i - 1) - 2 * V n i + V n (i + 1)) / h ^ 2 -
              b n i * V n i - c n i * ((V n (i + 1) - V n (i - 1)) / (2 * h))) := by
          field_simp [hτ.ne', hh.ne']
          ring
        have hci_abs : |c n i| ≤ gridSupNorm I (c n) := abs_le_gridSupNorm (c n) hi
        have hci_mul : h * |c n i| ≤ 2 :=
          (mul_le_mul_of_nonneg_left hci_abs hh.le).trans (hc n hn_lt)
        have hci_abs' : |h * c n i| ≤ 2 := by rwa [abs_mul, abs_of_pos hh]
        have hcoeff_m : 0 ≤ τ / h ^ 2 - τ / (2 * h) * c n i := by
          have : τ / h ^ 2 - τ / (2 * h) * c n i = τ / (2 * h ^ 2) * (2 - h * c n i) := by
            field_simp [hh.ne']
          rw [this]
          exact mul_nonneg (div_nonneg hτ.le (by positivity))
            (by linarith [(abs_le.mp hci_abs').2])
        have hcoeff_p : 0 ≤ τ / h ^ 2 + τ / (2 * h) * c n i := by
          have : τ / h ^ 2 + τ / (2 * h) * c n i = τ / (2 * h ^ 2) * (2 + h * c n i) := by
            field_simp [hh.ne']
          rw [this]
          exact mul_nonneg (div_nonneg hτ.le (by positivity))
            (by linarith [(abs_le.mp hci_abs').1])
        have hVi : 0 ≤ V n i := hVn i hi
        have hVim1 : 0 ≤ V n (i - 1) := hVn (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hVip1 : 0 ≤ V n (i + 1) := hVn (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hrhs : 0 ≤ (τ / h ^ 2 - τ / (2 * h) * c n i) * V n (i - 1) +
            (1 - 2 * τ / h ^ 2) * V n i + τ * b n i * V n i +
            (τ / h ^ 2 + τ / (2 * h) * c n i) * V n (i + 1) :=
          add_nonneg (add_nonneg (add_nonneg (mul_nonneg hcoeff_m hVim1)
            (mul_nonneg hcfl_coeff hVi)) (mul_nonneg (mul_nonneg hτ.le hb_nn) hVi))
            (mul_nonneg hcoeff_p hVip1)
        linarith

end DiscreteMaximumPrinciple

end Papers.arxiv_1403_7547
