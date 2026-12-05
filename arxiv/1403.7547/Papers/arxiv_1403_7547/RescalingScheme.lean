module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.DiscreteMaximumPrinciple
public import Papers.arxiv_1403_7547.ScaleInvariance
public import Papers.arxiv_1403_7547.SpaceTimeInterpolation

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Euler Schemes, Truncation Bounds, and Rescaling Algorithm (`arXiv:1403.7547`, Section 3)

This module formalizes Section 3 of Van Tien Nguyen, *"Numerical analysis of the rescaling method
for parabolic problems with blow-up in finite time"* (`arXiv:1403.7547`,
`Num14.tex`):

1. **Explicit Euler schemes (`\eqref{equ:sys}`, `\eqref{equ:sysGL}`)**: homogeneous Dirichlet heat
   discretization, coupled real-imaginary Ginzburg–Landau discretization, discrete phase-rotation
   equivariance, and even symmetry preservation.
2. **Finite-difference truncation estimates (`Remark 3`, lines 216–217)**: Taylor remainder bounds
   for `forwardTimeDiff` ($O(\tau)$), `centralDiffX` ($O(h^2)$), and `centralDiffX2` ($O(h^2)$).
3. **Rescaling algorithm (`Section 3.2`, `\eqref{equ:u_kp1}`, `Remark 4`, `\eqref{equ:defU}`,
   `\eqref{equ:defiT}`, `Remark 5`)**: continuous/discrete rescaled iterates, composite numerical
   solution $\mathbf{U}_{h,\tau}$, numerical blow-up time $T_{h,\tau}$, and finiteness criterion
   $T_{h,\tau} \le \bar{\tau} / (1 - \lambda^2)$.

## Main declarations

* `Papers.«arxiv-1403.7547».eulerEvolutionHeat`, `Papers.«arxiv-1403.7547».glStep`,
  `Papers.«arxiv-1403.7547».glEvolution`, `Papers.«arxiv-1403.7547».glEvolution_phaseRotate`,
  `Papers.«arxiv-1403.7547».isEvenGridVec_glEvolution`.
* `Papers.«arxiv-1403.7547».forwardTimeDiff_sub_deriv_le`,
  `Papers.«arxiv-1403.7547».centralDiffX_sub_deriv_le`,
  `Papers.«arxiv-1403.7547».centralDiffX2_sub_deriv_le` (`Remark 3`).
* `Papers.«arxiv-1403.7547».rescalingThreshold`,
  `Papers.«arxiv-1403.7547».rescaledContinuousIter`, `Papers.«arxiv-1403.7547».RescalingLevel`,
  `Papers.«arxiv-1403.7547».compositeNumericalSol`,
  `Papers.«arxiv-1403.7547».numericalBlowupTime`,
  `Papers.«arxiv-1403.7547».numericalBlowupTime_le_of_bounded`.

## Source correspondence

* `Num14.tex`:
  * Section 3.1, `\label{equ:sys}`, `\label{equ:sysGL}`, `Remark 3` (lines 183–217).
  * Section 3.2, `\label{equ:u_kp1}`, `\label{equ:sysk}`, `\label{equ:psik1}`,
    `\label{equ:phik1}`, `Remark 4` (`\label{rema:56}`), `\label{equ:defU}`, `\label{equ:defiT}`,
    `Remark 5` (`\label{rema:blu}`) (lines 240–419).

## Formalization notes

None in Section 3 (note the typo `U^{(k+1)}_{I_k, n}` for `U^{(k+1)}_{I_{k+1}, n}` in
`\eqref{equ:sysk}` line 339 is resolved cleanly in `RescalingLevel`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter Finset Real Set

/-! ### 1. Homogeneous Heat Scheme `\eqref{equ:sys}` and Ginzburg–Landau Scheme `\eqref{equ:sysGL}`
-/

section Schemes

/-- Homogeneous Dirichlet explicit Euler scheme `\eqref{equ:sys}` (Section 3.1, lines 183–190). -/
def eulerEvolutionHeat (I : ℕ) (h τ p β : ℝ) (φ : ℤ → ℝ) : ℕ → ℤ → ℝ :=
  eulerEvolutionSymV I h τ p (SemilinearHeat.criticalGradientExponent p) β φ (fun _ ↦ 0)

theorem eulerEvolutionHeat_def (I : ℕ) (h τ p β : ℝ) (φ : ℤ → ℝ) :
    eulerEvolutionHeat I h τ p β φ =
      eulerEvolutionSymV I h τ p (SemilinearHeat.criticalGradientExponent p) β φ (fun _ ↦ 0) := rfl

@[simp]
theorem eulerEvolutionHeat_boundary_left (I : ℕ) (h τ p β : ℝ) (φ : ℤ → ℝ) (n : ℕ) :
    eulerEvolutionHeat I h τ p β φ n (-(I : ℤ)) = 0 := by
  rw [eulerEvolutionHeat_def, eulerEvolutionSymV_def, eulerEvolutionV_left]

@[simp]
theorem eulerEvolutionHeat_boundary_right {I : ℕ} (hI : 1 ≤ I) (h τ p β : ℝ) (φ : ℤ → ℝ)
    (n : ℕ) :
    eulerEvolutionHeat I h τ p β φ n (I : ℤ) = 0 := by
  rw [eulerEvolutionHeat_def, eulerEvolutionSymV_def, eulerEvolutionV_right hI]

theorem isEvenGridVec_eulerEvolutionHeat {I : ℕ} (hI : 1 ≤ I) (h τ p β : ℝ)
    {φ : ℤ → ℝ} (hφ : IsEvenGridVec I φ) (n : ℕ) :
    IsEvenGridVec I (eulerEvolutionHeat I h τ p β φ n) := by
  rw [eulerEvolutionHeat_def]
  exact isEvenGridVec_eulerEvolutionSymV hI h τ p _ β hφ (fun _ ↦ 0) n

/-- Single explicit Euler step for the coupled Ginzburg–Landau scheme `\eqref{equ:sysGL}`
(Section 3.1, lines 207–215), returning the pair `(V_{n+1}, W_{n+1})`. -/
def glStep (I : ℕ) (h τ p γ δ : ℝ) (V W : ℤ → ℝ) : (ℤ → ℝ) × (ℤ → ℝ) :=
  (fun i ↦
      if -(I : ℤ) < i ∧ i < (I : ℤ) then
        let r := (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2)
        V i + τ * (centralDiffX2 h V i - γ * centralDiffX2 h W i + r * (V i - δ * W i))
      else 0,
   fun i ↦
      if -(I : ℤ) < i ∧ i < (I : ℤ) then
        let r := (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2)
        W i + τ * (γ * centralDiffX2 h V i + centralDiffX2 h W i + r * (δ * V i + W i))
      else 0)

theorem glStep_def (I : ℕ) (h τ p γ δ : ℝ) (V W : ℤ → ℝ) :
    glStep I h τ p γ δ V W =
      (fun i ↦
          if -(I : ℤ) < i ∧ i < (I : ℤ) then
            let r := (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2)
            V i + τ * (centralDiffX2 h V i - γ * centralDiffX2 h W i + r * (V i - δ * W i))
          else 0,
       fun i ↦
          if -(I : ℤ) < i ∧ i < (I : ℤ) then
            let r := (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2)
            W i + τ * (γ * centralDiffX2 h V i + centralDiffX2 h W i + r * (δ * V i + W i))
          else 0) := rfl

/-- Multi-step coupled Ginzburg–Landau explicit Euler evolution `\eqref{equ:sysGL}`. -/
def glEvolution (I : ℕ) (h τ p γ δ : ℝ) (φV φW : ℤ → ℝ) : ℕ → (ℤ → ℝ) × (ℤ → ℝ)
  | 0 =>
      (fun i ↦ if -(I : ℤ) < i ∧ i < (I : ℤ) then φV i else 0,
       fun i ↦ if -(I : ℤ) < i ∧ i < (I : ℤ) then φW i else 0)
  | n + 1 =>
      let prev := glEvolution I h τ p γ δ φV φW n
      glStep I h τ p γ δ prev.1 prev.2

theorem glEvolution_boundary (I : ℕ) (h τ p γ δ : ℝ) (φV φW : ℤ → ℝ) (n : ℕ) {i : ℤ}
    (hi : ¬(-(I : ℤ) < i ∧ i < (I : ℤ))) :
    (glEvolution I h τ p γ δ φV φW n).1 i = 0 ∧
      (glEvolution I h τ p γ δ φV φW n).2 i = 0 := by
  cases n with
  | zero => simp [glEvolution, hi]
  | succ n => simp [glEvolution, glStep_def, hi]

theorem forwardTimeDiff_glEvolution_interior {I : ℕ} {h τ p γ δ : ℝ} (hτ : τ ≠ 0)
    (φV φW : ℤ → ℝ) (n : ℕ) {i : ℤ} (hi : -(I : ℤ) < i ∧ i < (I : ℤ)) :
    let V := fun m j ↦ (glEvolution I h τ p γ δ φV φW m).1 j
    let W := fun m j ↦ (glEvolution I h τ p γ δ φV φW m).2 j
    let r := (V n i ^ 2 + W n i ^ 2) ^ ((p - 1) / 2)
    forwardTimeDiff τ V n i =
        centralDiffX2 h (V n) i - γ * centralDiffX2 h (W n) i + r * (V n i - δ * W n i) ∧
      forwardTimeDiff τ W n i =
        γ * centralDiffX2 h (V n) i + centralDiffX2 h (W n) i + r * (δ * V n i + W n i) := by
  intro V W r
  have hV : V (n + 1) i = V n i + τ * (centralDiffX2 h (V n) i - γ * centralDiffX2 h (W n) i +
      r * (V n i - δ * W n i)) := by
    simp [V, W, r, glEvolution, glStep_def, hi]
  have hW : W (n + 1) i = W n i + τ * (γ * centralDiffX2 h (V n) i + centralDiffX2 h (W n) i +
      r * (δ * V n i + W n i)) := by
    simp [V, W, r, glEvolution, glStep_def, hi]
  constructor
  · simp only [forwardTimeDiff_apply, hV]; field_simp [hτ]; ring
  · simp only [forwardTimeDiff_apply, hW]; field_simp [hτ]; ring

/-- **Discrete phase-rotation equivariance** (discrete counterpart of Remark 1): rotating the
initial data `(φV, φW)` by angle `θ` rotates `(V_n, W_n)` by `θ` at every time step `n`. -/
theorem glEvolution_phaseRotate (I : ℕ) (h τ p γ δ θ : ℝ) (φV φW : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    let rotV : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ :=
      fun u v j ↦ Real.cos θ * u j - Real.sin θ * v j
    let rotW : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → ℝ :=
      fun u v j ↦ Real.sin θ * u j + Real.cos θ * v j
    (glEvolution I h τ p γ δ (rotV φV φW) (rotW φV φW) n).1 i =
        rotV (glEvolution I h τ p γ δ φV φW n).1 (glEvolution I h τ p γ δ φV φW n).2 i ∧
      (glEvolution I h τ p γ δ (rotV φV φW) (rotW φV φW) n).2 i =
        rotW (glEvolution I h τ p γ δ φV φW n).1 (glEvolution I h τ p γ δ φV φW n).2 i := by
  intro rotV rotW
  induction n generalizing i with
  | zero =>
    by_cases hi : -(I : ℤ) < i ∧ i < (I : ℤ) <;> simp [glEvolution, hi, rotV, rotW]
  | succ n ih =>
    by_cases hi : -(I : ℤ) < i ∧ i < (I : ℤ)
    · set V := (glEvolution I h τ p γ δ φV φW n).1
      set W := (glEvolution I h τ p γ δ φV φW n).2
      set Vr := (glEvolution I h τ p γ δ (rotV φV φW) (rotW φV φW) n).1
      set Wr := (glEvolution I h τ p γ δ (rotV φV φW) (rotW φV φW) n).2
      have hVr_eq : Vr = rotV V W := funext fun j ↦ (ih j).1
      have hWr_eq : Wr = rotW V W := funext fun j ↦ (ih j).2
      have hnorm : Vr i ^ 2 + Wr i ^ 2 = V i ^ 2 + W i ^ 2 := by
        rw [hVr_eq, hWr_eq]
        dsimp [rotV, rotW]
        have htrig := Real.cos_sq_add_sin_sq θ
        nlinarith [sq (V i), sq (W i), sq (Real.cos θ), sq (Real.sin θ)]
      have hdx2_V : centralDiffX2 h Vr i =
          Real.cos θ * centralDiffX2 h V i - Real.sin θ * centralDiffX2 h W i := by
        rw [hVr_eq]
        simp only [centralDiffX2_apply, rotV]
        ring
      have hdx2_W : centralDiffX2 h Wr i =
          Real.sin θ * centralDiffX2 h V i + Real.cos θ * centralDiffX2 h W i := by
        rw [hWr_eq]
        simp only [centralDiffX2_apply, rotW]
        ring
      have hVi : Vr i = Real.cos θ * V i - Real.sin θ * W i := by rw [hVr_eq]
      have hWi : Wr i = Real.sin θ * V i + Real.cos θ * W i := by rw [hWr_eq]
      simp only [glEvolution, glStep_def, hi]
      change Vr i + τ * (centralDiffX2 h Vr i - γ * centralDiffX2 h Wr i +
          (Vr i ^ 2 + Wr i ^ 2) ^ ((p - 1) / 2) * (Vr i - δ * Wr i)) =
          rotV (fun j ↦ if -(I : ℤ) < j ∧ j < (I : ℤ) then
            V j + τ * (centralDiffX2 h V j - γ * centralDiffX2 h W j +
              (V j ^ 2 + W j ^ 2) ^ ((p - 1) / 2) * (V j - δ * W j)) else 0)
            (fun j ↦ if -(I : ℤ) < j ∧ j < (I : ℤ) then
            W j + τ * (γ * centralDiffX2 h V j + centralDiffX2 h W j +
              (V j ^ 2 + W j ^ 2) ^ ((p - 1) / 2) * (δ * V j + W j)) else 0) i ∧
        Wr i + τ * (γ * centralDiffX2 h Vr i + centralDiffX2 h Wr i +
          (Vr i ^ 2 + Wr i ^ 2) ^ ((p - 1) / 2) * (δ * Vr i + Wr i)) =
          rotW (fun j ↦ if -(I : ℤ) < j ∧ j < (I : ℤ) then
            V j + τ * (centralDiffX2 h V j - γ * centralDiffX2 h W j +
              (V j ^ 2 + W j ^ 2) ^ ((p - 1) / 2) * (V j - δ * W j)) else 0)
            (fun j ↦ if -(I : ℤ) < j ∧ j < (I : ℤ) then
            W j + τ * (γ * centralDiffX2 h V j + centralDiffX2 h W j +
              (V j ^ 2 + W j ^ 2) ^ ((p - 1) / 2) * (δ * V j + W j)) else 0) i
      rw [hnorm, hdx2_V, hdx2_W, hVi, hWi]
      simp only [hi, and_self, ↓reduceIte, rotV, rotW]
      constructor <;> ring
    · simp [glEvolution, glStep_def, hi, rotV, rotW]

/-- Preservation of even spatial symmetry for the coupled Ginzburg–Landau scheme
`\eqref{equ:sysGL}`. -/
theorem isEvenGridVec_glEvolution {I : ℕ} (h τ p γ δ : ℝ) {φV φW : ℤ → ℝ}
    (hV : IsEvenGridVec I φV) (hW : IsEvenGridVec I φW) (n : ℕ) :
    IsEvenGridVec I (glEvolution I h τ p γ δ φV φW n).1 ∧
      IsEvenGridVec I (glEvolution I h τ p γ δ φV φW n).2 := by
  induction n with
  | zero =>
    constructor <;> intro i hi
    · by_cases hint : -(I : ℤ) < i ∧ i < (I : ℤ)
      · have hint' : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
        simp only [glEvolution, hint, hint', and_self, ↓reduceIte, hV i hi]
      · have hint' : ¬(-(I : ℤ) < -i ∧ -i < (I : ℤ)) := by omega
        simp only [glEvolution, hint, hint', ↓reduceIte]
    · by_cases hint : -(I : ℤ) < i ∧ i < (I : ℤ)
      · have hint' : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
        simp only [glEvolution, hint, hint', and_self, ↓reduceIte, hW i hi]
      · have hint' : ¬(-(I : ℤ) < -i ∧ -i < (I : ℤ)) := by omega
        simp only [glEvolution, hint, hint', ↓reduceIte]
  | succ n ih =>
    obtain ⟨ihV, ihW⟩ := ih
    set V := (glEvolution I h τ p γ δ φV φW n).1
    set W := (glEvolution I h τ p γ δ φV φW n).2
    constructor <;> intro i hi
    · by_cases hint : -(I : ℤ) < i ∧ i < (I : ℤ)
      · have hint' : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
        have hVi := ihV i hi
        have hWi := ihW i hi
        have hVp := ihV (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hVm := ihV (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hWp := ihW (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hWm := ihW (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hdx2V : centralDiffX2 h V (-i) = centralDiffX2 h V i := by
          simp only [centralDiffX2_apply]
          rw [show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, hVp, hVi, hVm]
          ring
        have hdx2W : centralDiffX2 h W (-i) = centralDiffX2 h W i := by
          simp only [centralDiffX2_apply]
          rw [show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, hWp, hWi, hWm]
          ring
        simp only [glEvolution, glStep_def, hint, hint', and_self, ↓reduceIte]
        change V (-i) + τ * (centralDiffX2 h V (-i) - γ * centralDiffX2 h W (-i) +
            (V (-i) ^ 2 + W (-i) ^ 2) ^ ((p - 1) / 2) * (V (-i) - δ * W (-i))) =
          V i + τ * (centralDiffX2 h V i - γ * centralDiffX2 h W i +
            (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2) * (V i - δ * W i))
        rw [hVi, hWi, hdx2V, hdx2W]
      · have hint' : ¬(-(I : ℤ) < -i ∧ -i < (I : ℤ)) := by omega
        simp only [glEvolution, glStep_def, hint, hint', ↓reduceIte]
    · by_cases hint : -(I : ℤ) < i ∧ i < (I : ℤ)
      · have hint' : -(I : ℤ) < -i ∧ -i < (I : ℤ) := ⟨by omega, by omega⟩
        have hVi := ihV i hi
        have hWi := ihW i hi
        have hVp := ihV (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hVm := ihV (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hWp := ihW (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hWm := ihW (i - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        have hdx2V : centralDiffX2 h V (-i) = centralDiffX2 h V i := by
          simp only [centralDiffX2_apply]
          rw [show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, hVp, hVi, hVm]
          ring
        have hdx2W : centralDiffX2 h W (-i) = centralDiffX2 h W i := by
          simp only [centralDiffX2_apply]
          rw [show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, hWp, hWi, hWm]
          ring
        simp only [glEvolution, glStep_def, hint, hint', and_self, ↓reduceIte]
        change W (-i) + τ * (γ * centralDiffX2 h V (-i) + centralDiffX2 h W (-i) +
            (V (-i) ^ 2 + W (-i) ^ 2) ^ ((p - 1) / 2) * (δ * V (-i) + W (-i))) =
          W i + τ * (γ * centralDiffX2 h V i + centralDiffX2 h W i +
            (V i ^ 2 + W i ^ 2) ^ ((p - 1) / 2) * (δ * V i + W i))
        rw [hVi, hWi, hdx2V, hdx2W]
      · have hint' : ¬(-(I : ℤ) < -i ∧ -i < (I : ℤ)) := by omega
        simp only [glEvolution, glStep_def, hint, hint', ↓reduceIte]

end Schemes

/-! ### 2. Remark 3: Finite-Difference Truncation Errors via Taylor's Theorem -/

section TruncationErrors

/-- **Remark 3 (first-order accuracy in time)**: if $f \in C^2([t, t + \tau])$ is differentiable
at $t$ with $|f''(s)| \le M$ on $(t, t + \tau)$, then
$|(f(t + \tau) - f(t)) / \tau - f'(t)| \le M \tau / 2$. -/
theorem forwardTimeDiff_sub_deriv_le {f : ℝ → ℝ} {t τ M : ℝ} (hτ : 0 < τ)
    (hf : ContDiffOn ℝ 2 f (Set.Icc t (t + τ)))
    (hft : DifferentiableAt ℝ f t)
    (hM : ∀ s ∈ Set.Ioo t (t + τ), |iteratedDeriv 2 f s| ≤ M) :
    |(f (t + τ) - f t) / τ - deriv f t| ≤ M * τ / 2 := by
  have hsub : Set.uIcc t (t + τ) ⊆ Set.Icc t (t + τ) := by rw [Set.uIcc_of_le (by linarith)]
  obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := t + τ) (x₀ := t) (n := 1) (by linarith) (hf.mono hsub)
  have hu : UniqueDiffOn ℝ (Set.uIcc t (t + τ)) := by
    rw [Set.uIcc_of_le (by linarith)]; exact uniqueDiffOn_Icc (by linarith)
  have ht_in : t ∈ Set.uIcc t (t + τ) := left_mem_uIcc
  have hts : taylorWithinEval f 1 (Set.uIcc t (t + τ)) t (t + τ) = f t + deriv f t * τ := by
    rw [taylor_within_apply]
    have hk0 : iteratedDerivWithin 0 f (Set.uIcc t (t + τ)) t = f t := by
      simp [iteratedDerivWithin_zero]
    have hk1 : iteratedDerivWithin 1 f (Set.uIcc t (t + τ)) t = deriv f t := by
      rw [iteratedDerivWithin_one]
      exact hft.hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht_in)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul, hk0, hk1,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one,
      add_sub_cancel_left]
    ring
  rw [hts] at heq
  have hdiff_eq : (f (t + τ) - f t) / τ - deriv f t = iteratedDeriv 2 f ξ * τ / 2 := by
    have h1 : f (t + τ) - (f t + deriv f t * τ) = iteratedDeriv 2 f ξ * τ ^ 2 / 2 := by
      simpa [show t + τ - t = τ by ring, Nat.factorial] using heq
    field_simp [hτ.ne']
    linarith
  rw [hdiff_eq]
  have hξ_in : ξ ∈ Set.Ioo t (t + τ) := by rwa [Set.uIoo_of_le (by linarith)] at hξ
  have hbd : |iteratedDeriv 2 f ξ| ≤ M := hM ξ hξ_in
  rw [abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hτ]
  nlinarith

/-- **Remark 3 (second-order accuracy of central first difference, `\eqref{equ:cendiff}`)**: if
$f \in C^3([x - h, x + h])$ with $|f'''(y)| \le M$ on $(x - h, x + h)$, then
$|\delta_x f(x) - f'(x)| \le M h^2 / 6$. -/
theorem centralDiffX_sub_deriv_le {f : ℝ → ℝ} {x h M : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x - h) (x + h)))
    (hM : ∀ y ∈ Set.Ioo (x - h) (x + h), |iteratedDeriv 3 f y| ≤ M) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ M * h ^ 2 / 6 := by
  have hx_mem_plus : Set.uIcc x (x + h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hx_mem_minus : Set.uIcc x (x - h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hcx : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by decide)
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := x + h) (x₀ := x) (n := 2) (by linarith) (hf.mono hx_mem_plus)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := x - h) (x₀ := x) (n := 2) (by linarith) (hf.mono hx_mem_minus)
  have hts : ∀ (b : ℝ) (hb : x ≠ b),
      taylorWithinEval f 2 (Set.uIcc x b) x b =
        f x + iteratedDeriv 1 f x * (b - x) + iteratedDeriv 2 f x * (b - x) ^ 2 / 2 := by
    intro b hb
    rw [taylor_within_apply]
    have hu := uniqueDiffOn_uIcc hb
    have hx_in : x ∈ Set.uIcc x b := left_mem_uIcc
    have hk : ∀ k ≤ 2, iteratedDerivWithin k f (Set.uIcc x b) x = iteratedDeriv k f x := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv hu (hcx.of_le (by exact_mod_cast hk)) hx_in
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), iteratedDeriv_zero]
    norm_num [Nat.factorial]
    ring
  rw [hts (x + h) (by linarith)] at heq₁
  rw [hts (x - h) (by linarith)] at heq₂
  have hdiff_eq : (f (x + h) - f (x - h)) / (2 * h) - deriv f x =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    have h1 : f (x + h) - (f x + iteratedDeriv 1 f x * h + iteratedDeriv 2 f x * h ^ 2 / 2) =
        iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by
      simpa [show x + h - x = h by ring, Nat.factorial] using heq₁
    have h2 : f (x - h) -
        (f x + iteratedDeriv 1 f x * (-h) + iteratedDeriv 2 f x * (-h) ^ 2 / 2) =
        iteratedDeriv 3 f ξ₂ * (-h) ^ 3 / 6 := by
      simpa [show x - h - x = -h by ring, Nat.factorial] using heq₂
    have hsub : f (x + h) - f (x - h) - 2 * deriv f x * h =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 3 / 6 := by
      rw [← iteratedDeriv_one]
      linear_combination h1 - h2
    field_simp [hh.ne']
    linarith
  rw [hdiff_eq]
  have hξ₁_in : ξ₁ ∈ Set.Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁
    exact ⟨by linarith [hξ₁.1], hξ₁.2⟩
  have hξ₂_in : ξ₂ ∈ Set.Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂
    exact ⟨hξ₂.1, by linarith [hξ₂.2]⟩
  have hsum_bd : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [hM ξ₁ hξ₁_in, hM ξ₂ hξ₂_in])
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12),
    abs_of_pos (sq_pos_of_pos hh)]
  nlinarith [sq_nonneg h]

/-- **Remark 3 (second-order accuracy of central second difference)**:
if $f \in C^4([x - h, x + h])$ with $|f^{(4)}(y)| \le M$ on $(x - h, x + h)$, then
$|\delta_x^2 f(x) - f''(x)| \le M h^2 / 12$. -/
theorem centralDiffX2_sub_deriv_le {f : ℝ → ℝ} {x h M : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 4 f (Set.Icc (x - h) (x + h)))
    (hM : ∀ y ∈ Set.Ioo (x - h) (x + h), |iteratedDeriv 4 f y| ≤ M) :
    |(f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ M * h ^ 2 / 12 := by
  have hx_mem_plus : Set.uIcc x (x + h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hx_mem_minus : Set.uIcc x (x - h) ⊆ Set.Icc (x - h) (x + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hcx : ContDiffAt ℝ 3 f x :=
    (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by decide)
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := x + h) (x₀ := x) (n := 3) (by linarith) (hf.mono hx_mem_plus)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
    (x := x - h) (x₀ := x) (n := 3) (by linarith) (hf.mono hx_mem_minus)
  have hts : ∀ (b : ℝ) (hb : x ≠ b),
      taylorWithinEval f 3 (Set.uIcc x b) x b =
        f x + iteratedDeriv 1 f x * (b - x) +
          iteratedDeriv 2 f x * (b - x) ^ 2 / 2 +
          iteratedDeriv 3 f x * (b - x) ^ 3 / 6 := by
    intro b hb
    rw [taylor_within_apply]
    have hu := uniqueDiffOn_uIcc hb
    have hx_in : x ∈ Set.uIcc x b := left_mem_uIcc
    have hk : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc x b) x = iteratedDeriv k f x := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv hu (hcx.of_le (by exact_mod_cast hk)) hx_in
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega),
      iteratedDeriv_zero]
    norm_num [Nat.factorial]
    ring
  rw [hts (x + h) (by linarith)] at heq₁
  rw [hts (x - h) (by linarith)] at heq₂
  have hdiff_eq : (f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    have h1 : f (x + h) - (f x + iteratedDeriv 1 f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 +
        iteratedDeriv 3 f x * h ^ 3 / 6) = iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by
      simpa [show x + h - x = h by ring, Nat.factorial] using heq₁
    have h2 : f (x - h) - (f x + iteratedDeriv 1 f x * (-h) + iteratedDeriv 2 f x * (-h) ^ 2 / 2 +
        iteratedDeriv 3 f x * (-h) ^ 3 / 6) = iteratedDeriv 4 f ξ₂ * (-h) ^ 4 / 24 := by
      simpa [show x - h - x = -h by ring, Nat.factorial] using heq₂
    have hsum : f (x - h) - 2 * f x + f (x + h) - iteratedDeriv 2 f x * h ^ 2 =
        (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 4 / 24 := by
      linear_combination h1 + h2
    field_simp [hh.ne']
    linarith
  rw [hdiff_eq]
  have hξ₁_in : ξ₁ ∈ Set.Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁
    exact ⟨by linarith [hξ₁.1], hξ₁.2⟩
  have hξ₂_in : ξ₂ ∈ Set.Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂
    exact ⟨hξ₂.1, by linarith [hξ₂.2]⟩
  have hsum_bd : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [hM ξ₁ hξ₁_in, hM ξ₂ hξ₂_in])
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24),
    abs_of_pos (sq_pos_of_pos hh)]
  nlinarith [sq_nonneg h]

end TruncationErrors

/-! ### 4. Rescaling Algorithm (`Section 3.2`, `Remarks 4 & 5`, `\eqref{equ:defU}`,
`\eqref{equ:defiT}`) -/

section RescalingAlgorithm

/-- Threshold choice `M = \|u_0\|_\infty \lambda^{-2 / (p - 1)}` (`Remark 4`, `\label{rema:56}`,
line 389). -/
def rescalingThreshold (p lam u0Sup : ℝ) : ℝ :=
  u0Sup * lam ^ (-(2 / (p - 1)))

theorem rescalingThreshold_def (p lam u0Sup : ℝ) :
    rescalingThreshold p lam u0Sup = u0Sup * lam ^ (-(2 / (p - 1))) := rfl

/-- **Remark 4 (`\label{rema:56}`, lines 385–390)**: when `M = rescalingThreshold p lam u0Sup`
with `\lambda > 0`, the rescaled peak `\lambda^{2/(p-1)} M` equals `u0Sup`. -/
theorem rescalingThreshold_invariant {p lam : ℝ} (hlam : 0 < lam) (u0Sup : ℝ) :
    lam ^ (2 / (p - 1)) * rescalingThreshold p lam u0Sup = u0Sup := by
  rw [rescalingThreshold_def, ← mul_assoc, mul_comm (lam ^ (2 / (p - 1))) u0Sup, mul_assoc]
  rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Exact recursive continuous rescaled solutions `u^{(k)}` (`\eqref{equ:u_kp1}`, line 330):
`u^{(k+1)}(\xi, \eta) = \lambda^{2/(p-1)} u^{(k)}(\lambda \xi, \tau_k^* + \lambda^2 \eta)`. -/
def rescaledContinuousIter (p lam : ℝ) (tauStar : ℕ → ℝ) (u : ℝ → ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => u
  | k + 1 => fun ξ η ↦
      lam ^ (2 / (p - 1)) * rescaledContinuousIter p lam tauStar u k (lam * ξ)
        (tauStar k + lam ^ 2 * η)

@[simp]
theorem rescaledContinuousIter_zero (p lam : ℝ) (tauStar : ℕ → ℝ) (u : ℝ → ℝ → ℝ) :
    rescaledContinuousIter p lam tauStar u 0 = u := rfl

@[simp]
theorem rescaledContinuousIter_succ (p lam : ℝ) (tauStar : ℕ → ℝ) (u : ℝ → ℝ → ℝ)
    (k : ℕ) (ξ η : ℝ) :
    rescaledContinuousIter p lam tauStar u (k + 1) ξ η =
      lam ^ (2 / (p - 1)) * rescaledContinuousIter p lam tauStar u k (lam * ξ)
        (tauStar k + lam ^ 2 * η) := rfl

/-- Cumulative continuous rescaling time `\mu_q = \sum_{i = 0}^q \lambda^{2i} \tau_i^*`
(line 395). -/
def cumulativeRescaleTime (lam : ℝ) (tauStar : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (q + 1), lam ^ (2 * i) * tauStar i

/-- Closed-form unrolling of `\eqref{equ:u_kp1}` matching `\eqref{equ:relau_uk}` (line 623):
$u^{(k)}(\xi, \eta) = \lambda^{\frac{2k}{p - 1}} u(\lambda^k \xi, t_{k-1} + \lambda^{2k} \eta)$,
where $t_{-1} = 0$ and $t_{k-1} = \mu_{k-1} = \sum_{j = 0}^{k - 1} \lambda^{2j} \tau_j^*$. -/
theorem rescaledContinuousIter_eq {p lam : ℝ} (hlam : 0 < lam) (tauStar : ℕ → ℝ)
    (u : ℝ → ℝ → ℝ) (k : ℕ) (ξ η : ℝ) :
    rescaledContinuousIter p lam tauStar u k ξ η =
      lam ^ (2 * (k : ℝ) / (p - 1)) *
        u (lam ^ k * ξ)
          ((∑ i ∈ Finset.range k, lam ^ (2 * i) * tauStar i) + lam ^ (2 * k) * η) := by
  induction k generalizing ξ η with
  | zero => simp [rescaledContinuousIter]
  | succ k ih =>
    simp only [rescaledContinuousIter]
    rw [ih (lam * ξ) (tauStar k + lam ^ 2 * η)]
    have hpow : lam ^ (2 / (p - 1)) * lam ^ (2 * (k : ℝ) / (p - 1)) =
        lam ^ (2 * ((k + 1 : ℕ) : ℝ) / (p - 1)) := by
      rw [← Real.rpow_add hlam]
      congr 1; push_cast; ring
    have hspatial : lam ^ k * (lam * ξ) = lam ^ (k + 1) * ξ := by rw [pow_succ]; ring
    have htime : (∑ i ∈ Finset.range k, lam ^ (2 * i) * tauStar i) +
          lam ^ (2 * k) * (tauStar k + lam ^ 2 * η) =
        (∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * tauStar i) +
          lam ^ (2 * (k + 1)) * η := by
      rw [Finset.sum_range_succ, pow_mul, pow_mul, mul_add]
      have : (lam ^ 2) ^ k * (lam ^ 2 * η) = (lam ^ 2) ^ (k + 1) * η := by
        rw [pow_succ]; ring
      linarith
    rw [← mul_assoc, hpow, hspatial, htime]

/-- Data at rescaling level `k` (`Section 3.2`, lines 267–347): grid half-size `I_k`,
threshold-crossing step `n_k`, total integration horizon `N_k ≥ n_k`, stopping time `\tau_k^*`,
half-width index `i_k^+`, and discrete grid vector trajectory `U^{(k)}_{n, i}` satisfying
`\eqref{equ:sysk}`–`\eqref{equ:phik1}`. -/
structure RescalingLevel (p q β lam h τ : ℝ) where
  /-- Half-grid spatial index `I_k ≥ 1`. -/
  gridHalf : ℕ
  gridHalf_pos : 1 ≤ gridHalf
  /-- First threshold-crossing time step `n_k ≥ 1` (`\eqref{equ:inittauk}`). -/
  stopStep : ℕ
  stopStep_pos : 1 ≤ stopStep
  /-- Total simulation time steps `N_k ≥ n_k` computed on level `k` (`lines 303–314, 349`). -/
  horizonStep : ℕ
  stopStep_le_horizon : stopStep ≤ horizonStep
  /-- Stopping time `\tau_k^*` at level `k`. -/
  tauStar : ℝ
  tauStar_lower : ((stopStep - 1 : ℕ) : ℝ) * τ ≤ tauStar
  tauStar_upper : tauStar ≤ (stopStep : ℝ) * τ
  /-- Spatial cut index `i_k^+ ≤ I_k` defining the rescaled subdomain. -/
  cutIndex : ℕ
  cutIndex_le : cutIndex ≤ gridHalf
  /-- Discrete numerical grid trajectory `U^{(k)}_{n, i}` on level `k`. -/
  sol : ℕ → ℤ → ℝ
  /-- Left discrete Dirichlet boundary trace at level `k`. -/
  boundaryTraceLeft : ℕ → ℝ
  /-- Right discrete Dirichlet boundary trace at level `k`. -/
  boundaryTraceRight : ℕ → ℝ
  /-- Discrete initial data `\phi_i^{(k)}` at level `k`. -/
  initData : ℤ → ℝ
  sol_eq : sol = eulerEvolutionV gridHalf h τ p q β initData
    boundaryTraceLeft boundaryTraceRight

/-- Piecewise space-time continuous interpolation `\mathbf{U}_{h, \tau}^{(k)}(x, t)` at level `k`
over its full simulation horizon `[0, N_k \tau]`. -/
def rescalingLevelInterp {p q β lam h τ : ℝ} (L : RescalingLevel p q β lam h τ) (x t : ℝ) : ℝ :=
  spaceTimeInterp L.gridHalf L.horizonStep h τ L.sol x t

theorem rescalingLevelInterp_def {p q β lam h τ : ℝ} (L : RescalingLevel p q β lam h τ)
    (x t : ℝ) :
    rescalingLevelInterp L x t = spaceTimeInterp L.gridHalf L.horizonStep h τ L.sol x t := rfl

/-- Threshold-crossing (`\eqref{equ:inittauk}`, lines 244, 318) and `\alpha M` spatial-cut
(`lines 249–250, 323–325`) conditions for triggering rescaling from level `L` at threshold `M > 0`
and cutoff ratio `\alpha ∈ (0, 1)`. -/
def RescalingLevel.HasRescalingTrigger {p q β lam h τ : ℝ}
    (L : RescalingLevel p q β lam h τ) (α M : ℝ) : Prop :=
  1 ≤ L.cutIndex ∧
    (∀ n < L.stopStep, gridSupNorm L.gridHalf (L.sol n) < M) ∧
    (∃ x ∈ Set.Icc (-((L.gridHalf : ℝ) * h)) ((L.gridHalf : ℝ) * h),
      |rescalingLevelInterp L x L.tauStar| = M) ∧
    (∀ x ∈ Set.Icc (-((L.gridHalf : ℝ) * h)) ((L.gridHalf : ℝ) * h),
      |rescalingLevelInterp L x L.tauStar| ≤ M) ∧
    α * M ≤ rescalingLevelInterp L ((L.cutIndex : ℝ) * h) L.tauStar ∧
    (L.cutIndex + 1 ≤ L.gridHalf →
      rescalingLevelInterp L (((L.cutIndex + 1 : ℕ) : ℝ) * h) L.tauStar < α * M)

/-- Recursive coupling between level `k` and level `k + 1` matching
`\eqref{equ:sysk}`–`\eqref{equ:phik1}` (`lines 332–347`): `I_{k+1} = \lambda^{-1} i_k^+`,
boundary traces, and initial data `\phi_i^{(k+1)}`. -/
def RescalingLevel.CoupledWith {p q β lam h τ : ℝ}
    (curr next : RescalingLevel p q β lam h τ) : Prop :=
  (next.gridHalf : ℝ) = lam⁻¹ * (curr.cutIndex : ℝ) ∧
    (∀ n : ℕ, next.boundaryTraceLeft n =
      lam ^ (2 / (p - 1)) *
        rescalingLevelInterp curr (-((curr.cutIndex : ℝ) * h))
          (curr.tauStar + lam ^ 2 * (n : ℝ) * τ)) ∧
    (∀ n : ℕ, next.boundaryTraceRight n =
      lam ^ (2 / (p - 1)) *
        rescalingLevelInterp curr ((curr.cutIndex : ℝ) * h)
          (curr.tauStar + lam ^ 2 * (n : ℝ) * τ)) ∧
    (∀ i ∈ Finset.Icc (-(next.gridHalf : ℤ)) (next.gridHalf : ℤ), next.initData i =
      lam ^ (2 / (p - 1)) *
        rescalingLevelInterp curr (lam * ((i : ℝ) * h)) curr.tauStar)

/-- Nested rescaled spatial domain `\Omega_k = (\lambda^k \xi_{k-1}^-, \lambda^k \xi_{k-1}^+)`
(`line 410`), symmetrically `(-R_k, R_k)` where `R_k = \lambda^k \cdot i_{k-1}^+ h`. -/
def rescalingLevelRadius (lam h : ℝ) (cutIdx : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => lam ^ (k + 1) * ((cutIdx k : ℝ) * h)

@[simp]
theorem rescalingLevelRadius_zero (lam h : ℝ) (cutIdx : ℕ → ℕ) :
    rescalingLevelRadius lam h cutIdx 0 = 1 := rfl

@[simp]
theorem rescalingLevelRadius_succ (lam h : ℝ) (cutIdx : ℕ → ℕ) (k : ℕ) :
    rescalingLevelRadius lam h cutIdx (k + 1) = lam ^ (k + 1) * ((cutIdx k : ℝ) * h) := rfl

/-- Select the finest spatial rescaling index `j ≤ K` whose domain contains `x`
(`\eqref{equ:defU}`, `lines 396–409`). -/
def activeRescalingIndex (K : ℕ) (R : ℕ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact Nat.find (⟨K, le_rfl, fun j hj1 hj2 ↦ by omega⟩ :
    ∃ m ≤ K, ∀ j, m < j → j ≤ K → |x| ≥ R j)

theorem activeRescalingIndex_spec (K : ℕ) (R : ℕ → ℝ) (x : ℝ) :
    activeRescalingIndex K R x ≤ K ∧
      ∀ r, activeRescalingIndex K R x < r → r ≤ K → |x| ≥ R r := by
  classical
  unfold activeRescalingIndex
  exact Nat.find_spec (⟨K, le_rfl, fun j hj1 hj2 ↦ by omega⟩ :
    ∃ m ≤ K, ∀ j, m < j → j ≤ K → |x| ≥ R j)

theorem exists_lt_of_lt_activeRescalingIndex (K : ℕ) (R : ℕ → ℝ) (x : ℝ) {m : ℕ}
    (hm : m < activeRescalingIndex K R x) (hmK : m ≤ K) :
    ∃ r, m < r ∧ r ≤ K ∧ |x| < R r := by
  classical
  unfold activeRescalingIndex at hm
  have hnot : ¬ (m ≤ K ∧ ∀ r, m < r → r ≤ K → |x| ≥ R r) := Nat.find_min _ hm
  have hfail : ¬ (∀ r, m < r → r ≤ K → |x| ≥ R r) := fun hgood ↦ hnot ⟨hmK, hgood⟩
  push Not at hfail
  exact hfail

/-- Select the active time-slice rescaling index `K(t) ≤ K_stop` such that
`\mu_{K(t) - 1} ≤ t < \mu_{K(t)}` (or `K(t) = K_stop` on the final slice), matching
`lines 391–395`. -/
def activeTimeIndex (K_stop : ℕ) (lam : ℝ) {p q β h τ : ℝ}
    (levels : ℕ → RescalingLevel p q β lam h τ) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (⟨K_stop, Or.inl rfl⟩ :
    ∃ k : ℕ, k = K_stop ∨ t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar)

theorem activeTimeIndex_le (K_stop : ℕ) (lam : ℝ) {p q β h τ : ℝ}
    (levels : ℕ → RescalingLevel p q β lam h τ) (t : ℝ) :
    activeTimeIndex K_stop lam levels t ≤ K_stop := by
  classical
  unfold activeTimeIndex
  exact Nat.find_min' (⟨K_stop, Or.inl rfl⟩ :
    ∃ k : ℕ, k = K_stop ∨ t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar)
    (Or.inl rfl)

theorem activeTimeIndex_spec (K_stop : ℕ) (lam : ℝ) {p q β h τ : ℝ}
    (levels : ℕ → RescalingLevel p q β lam h τ) (t : ℝ) (ht : 0 ≤ t) :
    let k := activeTimeIndex K_stop lam levels t
    k ≤ K_stop ∧
      ∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar ≤ t ∧
      (k < K_stop → t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar) := by
  classical
  intro k
  have hk_le : k ≤ K_stop := activeTimeIndex_le K_stop lam levels t
  have hspec : k = K_stop ∨
      t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar := by
    change activeTimeIndex K_stop lam levels t = K_stop ∨
      t < ∑ i ∈ Finset.range (activeTimeIndex K_stop lam levels t + 1),
        lam ^ (2 * i) * (levels i).tauStar
    unfold activeTimeIndex
    exact Nat.find_spec (⟨K_stop, Or.inl rfl⟩ :
      ∃ k : ℕ, k = K_stop ∨ t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar)
  have hlo : ∑ i ∈ Finset.range k, lam ^ (2 * i) * (levels i).tauStar ≤ t := by
    cases hk_eq : k with
    | zero => simpa using ht
    | succ m =>
      have hm_lt : m < activeTimeIndex K_stop lam levels t := by change m < k; omega
      have hnot := Nat.find_min (⟨K_stop, Or.inl rfl⟩ :
        ∃ k : ℕ, k = K_stop ∨
          t < ∑ i ∈ Finset.range (k + 1), lam ^ (2 * i) * (levels i).tauStar) hm_lt
      push Not at hnot
      exact hnot.2
  refine ⟨hk_le, hlo, fun hk_lt ↦ ?_⟩
  rcases hspec with hk_eq | hlt
  · omega
  · exact hlt

/-- Total physical time covered by a rescaling hierarchy ending at level `K_stop`. -/
def levelCoverageTime (K_stop : ℕ) (lam : ℝ) {p q β h τ : ℝ}
    (levels : ℕ → RescalingLevel p q β lam h τ) : ℝ :=
  (∑ i ∈ Finset.range K_stop, lam ^ (2 * i) * (levels i).tauStar) +
    lam ^ (2 * K_stop) * (((levels K_stop).horizonStep : ℝ) * τ)

/-- Composite numerical solution `\mathbf{U}_{h, \tau}(x, t)` (`\eqref{equ:defU}`,
`lines 396–409`) given the active time-slice level `K`: at spatial active level `j ≤ K`,
evaluates `\lambda^{-2j/(p-1)} \mathbf{U}_{h,\tau}^{(j)}(\lambda^{-j} x,
\lambda^{-2j}(t - \mu_{j-1}))`. -/
def compositeNumericalSol {p q β lam h τ : ℝ} (K : ℕ)
    (levels : ℕ → RescalingLevel p q β lam h τ) (x t : ℝ) : ℝ :=
  let R : ℕ → ℝ := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
  let j := activeRescalingIndex K R x
  let μPrev : ℝ := ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar
  lam ^ (-(2 * (j : ℝ) / (p - 1))) *
    rescalingLevelInterp (levels j) (lam ^ (-(j : ℤ)) * x) (lam ^ (-(2 * (j : ℤ))) * (t - μPrev))

theorem compositeNumericalSol_def {p q β lam h τ : ℝ} (K : ℕ)
    (levels : ℕ → RescalingLevel p q β lam h τ) (x t : ℝ) :
    compositeNumericalSol K levels x t =
      let R : ℕ → ℝ := rescalingLevelRadius lam h (fun q' ↦ (levels q').cutIndex)
      let j := activeRescalingIndex K R x
      let μPrev : ℝ := ∑ i ∈ Finset.range j, lam ^ (2 * i) * (levels i).tauStar
      lam ^ (-(2 * (j : ℝ) / (p - 1))) *
        rescalingLevelInterp (levels j) (lam ^ (-(j : ℤ)) * x)
          (lam ^ (-(2 * (j : ℤ))) * (t - μPrev)) := rfl

/-- Full space-time composite numerical solution `\mathbf{U}_{h, \tau}(x, t)` (`\eqref{equ:defU}`,
`lines 391–409`) over `[-1, 1] \times [0, \mathrm{levelCoverageTime}]`, selecting both the
time-slice level `K(t) = activeTimeIndex K_stop lam levels t` and the spatial level `j(x, t) ≤
K(t)`. -/
def compositeNumericalSolAtTime {p q β lam h τ : ℝ} (K_stop : ℕ)
    (levels : ℕ → RescalingLevel p q β lam h τ) (x t : ℝ) : ℝ :=
  compositeNumericalSol (activeTimeIndex K_stop lam levels t) levels x t

theorem compositeNumericalSolAtTime_def {p q β lam h τ : ℝ} (K_stop : ℕ)
    (levels : ℕ → RescalingLevel p q β lam h τ) (x t : ℝ) :
    compositeNumericalSolAtTime K_stop levels x t =
      compositeNumericalSol (activeTimeIndex K_stop lam levels t) levels x t := rfl

/-- Numerical blow-up time $T_{h, \tau} = \sum_{k = 0}^{\infty} \lambda^{2k} \tau_k^*$
(`\eqref{equ:defiT}`, `line 413`). -/
def numericalBlowupTime (lam : ℝ) (tauStar : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, lam ^ (2 * k) * tauStar k

/-- **Remark 5 (`\label{rema:blu}`, `lines 416–419`)**: if `0 < \lambda < 1` and
`0 \le \tau_k^* \le \bar{\tau}` for all `k`, then the series for $T_{h, \tau}$ is summable and
satisfies $T_{h, \tau} \le \frac{\bar{\tau}}{1 - \lambda^2}$. -/
theorem numericalBlowupTime_le_of_bounded {lam tauBar : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {tauStar : ℕ → ℝ} (htau0 : ∀ k, 0 ≤ tauStar k) (htau_le : ∀ k, tauStar k ≤ tauBar) :
    Summable (fun k : ℕ ↦ lam ^ (2 * k) * tauStar k) ∧
      numericalBlowupTime lam tauStar ≤ tauBar / (1 - lam ^ 2) := by
  have hlam2_nn : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlam2_lt : lam ^ 2 < 1 := by nlinarith
  have htauBar_nn : 0 ≤ tauBar := (htau0 0).trans (htau_le 0)
  have hgeom : Summable (fun k : ℕ ↦ (lam ^ 2) ^ k * tauBar) :=
    (summable_geometric_of_lt_one hlam2_nn hlam2_lt).mul_right tauBar
  have hsum : Summable (fun k : ℕ ↦ lam ^ (2 * k) * tauStar k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hlam0.le _) (htau0 k))
      (fun k ↦ ?_) hgeom
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (htau_le k) (pow_nonneg hlam2_nn k)
  refine ⟨hsum, ?_⟩
  rw [numericalBlowupTime]
  have hle : (∑' k : ℕ, lam ^ (2 * k) * tauStar k) ≤ ∑' k : ℕ, (lam ^ 2) ^ k * tauBar := by
    refine hsum.tsum_le_tsum (fun k ↦ ?_) hgeom
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (htau_le k) (pow_nonneg hlam2_nn k)
  have hval : (∑' k : ℕ, (lam ^ 2) ^ k * tauBar) = tauBar / (1 - lam ^ 2) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hlam2_nn hlam2_lt]
    ring
  linarith

end RescalingAlgorithm

end Papers.arxiv_1403_7547
