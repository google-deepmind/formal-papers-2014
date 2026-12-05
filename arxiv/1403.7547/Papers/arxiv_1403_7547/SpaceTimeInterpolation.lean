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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear Space-Time Interpolation (`arXiv:1403.7547`, Section 3.2)

This module formalizes the piecewise linear spatial, temporal, and bilinear space-time
interpolation operators (`\eqref{equ:intST}`, lines 233–238) of Van Tien Nguyen, *"Numerical
analysis of the rescaling method for parabolic problems with blow-up in finite time"*
(`arXiv:1403.7547`, `Num14.tex`), together with exact nodal
reproduction, non-negativity, $\ell^\infty$ contraction, and $O(h^2 + \tau)$ interpolation error
bounds on $C^{2, 1}$ functions.

## Main declarations

* `Papers.«arxiv-1403.7547».cellIndexX`, `Papers.«arxiv-1403.7547».cellIndexT`: clamped grid-cell
  indices.
* `Papers.«arxiv-1403.7547».spatialInterp`, `Papers.«arxiv-1403.7547».temporalInterp`,
  `Papers.«arxiv-1403.7547».spaceTimeInterp`: piecewise linear and bilinear interpolants
  `\eqref{equ:intST}`.
* `Papers.«arxiv-1403.7547».spaceTimeInterp_node`,
  `Papers.«arxiv-1403.7547».spatialInterp_eq_spaceTimeInterp`,
  `Papers.«arxiv-1403.7547».spaceTimeInterp_nonneg`,
  `Papers.«arxiv-1403.7547».abs_spaceTimeInterp_le`: nodal exactness, slice compatibility,
  non-negativity, and $\ell^\infty$ contraction.
* `Papers.«arxiv-1403.7547».spatialInterp_sub_le`, `Papers.«arxiv-1403.7547».temporalInterp_sub_le`,
  `Papers.«arxiv-1403.7547».spaceTimeInterp_sub_le`: $O(h^2)$, $O(\tau^2)$, and $O(h^2 + \tau)$
  interpolation error estimates.

## Source correspondence

* `Num14.tex`:
  * Section 3.2, `\label{equ:intST}` (lines 233–238).

## Formalization notes

None in the bilinear interpolation definitions.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Real Set

/-! ### 1. Grid-Cell Indices and Bilinear Space-Time Interpolation (`\eqref{equ:intST}`) -/

section Interpolation

/-- Cell left spatial grid index `⌊x / h⌋` clamped to `[-I, I - 1]` for `I ≥ 1`. -/
def cellIndexX (I : ℕ) (h x : ℝ) : ℤ :=
  max (-(I : ℤ)) (min ((I : ℤ) - 1) ⌊x / h⌋)

theorem cellIndexX_def (I : ℕ) (h x : ℝ) :
    cellIndexX I h x = max (-(I : ℤ)) (min ((I : ℤ) - 1) ⌊x / h⌋) := rfl

/-- Cell lower time index `⌊t / τ⌋` clamped to `[0, N - 1]` for `N ≥ 1`. -/
def cellIndexT (N : ℕ) (τ t : ℝ) : ℕ :=
  min (N - 1) (Int.toNat ⌊t / τ⌋)

theorem cellIndexT_def (N : ℕ) (τ t : ℝ) :
    cellIndexT N τ t = min (N - 1) (Int.toNat ⌊t / τ⌋) := rfl

/-- Piecewise linear spatial interpolation `F_{h, n}(x)` on `[-L, L]` (`\eqref{equ:intST}`, line
238). -/
def spatialInterp (I : ℕ) (h : ℝ) (F : ℤ → ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ I then
    let i := cellIndexX I h x
    let xi := (i : ℝ) * h
    ((xi + h - x) / h) * F i + ((x - xi) / h) * F (i + 1)
  else F 0

theorem spatialInterp_def (I : ℕ) (h : ℝ) (F : ℤ → ℝ) (x : ℝ) :
    spatialInterp I h F x =
      if 1 ≤ I then
        let i := cellIndexX I h x
        let xi := (i : ℝ) * h
        ((xi + h - x) / h) * F i + ((x - xi) / h) * F (i + 1)
      else F 0 := rfl

/-- Piecewise linear temporal interpolation `\psi_\tau(t)` on `[0, N \tau]` (`\eqref{equ:intST}`,
line 238). -/
def temporalInterp (N : ℕ) (τ : ℝ) (ψ : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ N then
    let n := cellIndexT N τ t
    let tn := (n : ℝ) * τ
    ((tn + τ - t) / τ) * ψ n + ((t - tn) / τ) * ψ (n + 1)
  else ψ 0

theorem temporalInterp_def (N : ℕ) (τ : ℝ) (ψ : ℕ → ℝ) (t : ℝ) :
    temporalInterp N τ ψ t =
      if 1 ≤ N then
        let n := cellIndexT N τ t
        let tn := (n : ℝ) * τ
        ((tn + τ - t) / τ) * ψ n + ((t - tn) / τ) * ψ (n + 1)
      else ψ 0 := rfl

/-- Bilinear space-time interpolation `F_{h, \tau}(x, t)` (`\eqref{equ:intST}`, lines 234–237). -/
def spaceTimeInterp (I N : ℕ) (h τ : ℝ) (F : ℕ → ℤ → ℝ) (x t : ℝ) : ℝ :=
  if 1 ≤ I then
    if 1 ≤ N then
      let i := cellIndexX I h x
      let n := cellIndexT N τ t
      let xi := (i : ℝ) * h
      let xi1 := ((i + 1 : ℤ) : ℝ) * h
      let tn := (n : ℝ) * τ
      let tn1 := ((n + 1 : ℕ) : ℝ) * τ
      (F n i * (xi1 - x) * (tn1 - t) + F n (i + 1) * (x - xi) * (tn1 - t) +
        F (n + 1) i * (xi1 - x) * (t - tn) + F (n + 1) (i + 1) * (x - xi) * (t - tn)) /
          (h * τ)
    else spatialInterp I h (F 0) x
  else temporalInterp N τ (fun n ↦ F n 0) t

theorem spaceTimeInterp_def (I N : ℕ) (h τ : ℝ) (F : ℕ → ℤ → ℝ) (x t : ℝ) :
    spaceTimeInterp I N h τ F x t =
      if 1 ≤ I then
        if 1 ≤ N then
          let i := cellIndexX I h x
          let n := cellIndexT N τ t
          let xi := (i : ℝ) * h
          let xi1 := ((i + 1 : ℤ) : ℝ) * h
          let tn := (n : ℝ) * τ
          let tn1 := ((n + 1 : ℕ) : ℝ) * τ
          (F n i * (xi1 - x) * (tn1 - t) + F n (i + 1) * (x - xi) * (tn1 - t) +
            F (n + 1) i * (xi1 - x) * (t - tn) + F (n + 1) (i + 1) * (x - xi) * (t - tn)) /
              (h * τ)
        else spatialInterp I h (F 0) x
      else temporalInterp N τ (fun n ↦ F n 0) t := rfl

theorem spaceTimeInterp_eq_convex (I N : ℕ) (h τ : ℝ) (hh : h ≠ 0) (hτ : τ ≠ 0)
    (hI : 1 ≤ I) (hN : 1 ≤ N) (F : ℕ → ℤ → ℝ) (x t : ℝ) :
    let i := cellIndexX I h x
    let n := cellIndexT N τ t
    let θx := (x - (i : ℝ) * h) / h
    let θt := (t - (n : ℝ) * τ) / τ
    spaceTimeInterp I N h τ F x t =
      (1 - θt) * ((1 - θx) * F n i + θx * F n (i + 1)) +
        θt * ((1 - θx) * F (n + 1) i + θx * F (n + 1) (i + 1)) := by
  simp only [spaceTimeInterp, hI, hN, ↓reduceIte]
  push_cast
  field_simp [hh, hτ]
  ring

private lemma cellIndexX_mem {I : ℕ} (hI : 1 ≤ I) {h x : ℝ} (hh : 0 < h)
    (hx_lo : -((I : ℝ) * h) ≤ x) (hx_hi : x ≤ (I : ℝ) * h) :
    let i := cellIndexX I h x;
    -(I : ℤ) ≤ i ∧ i ≤ (I : ℤ) - 1 ∧ (i : ℝ) * h ≤ x ∧ x ≤ ((i : ℝ) + 1) * h := by
  dsimp only
  set i := cellIndexX I h x
  have hdiv_lo : -(I : ℝ) ≤ x / h := by rw [le_div_iff₀ hh]; linarith
  have hdiv_hi : x / h ≤ (I : ℝ) := by rw [div_le_iff₀ hh]; linarith
  have hfl_lo : -(I : ℤ) ≤ ⌊x / h⌋ := Int.le_floor.mpr (by exact_mod_cast hdiv_lo)
  have hfl_hi : ⌊x / h⌋ ≤ (I : ℤ) := Int.floor_le_iff.mpr (by
    rw [div_lt_iff₀ hh]; push_cast; linarith)
  have hi_lo : -(I : ℤ) ≤ i := le_max_left _ _
  have hi_hi : i ≤ (I : ℤ) - 1 := max_le (by omega) (min_le_left _ _)
  have hi_le : (i : ℝ) * h ≤ x := by
    have hii : i ≤ ⌊x / h⌋ := max_le hfl_lo (min_le_right _ _)
    have h1 : (i : ℝ) ≤ x / h := (Int.cast_le.mpr hii).trans (Int.floor_le (x / h))
    exact (le_div_iff₀ hh).mp h1
  have hle_i1 : x ≤ ((i : ℝ) + 1) * h := by
    by_cases htop : (I : ℤ) - 1 ≤ ⌊x / h⌋
    · have hi_eq : i = (I : ℤ) - 1 := by
        dsimp [i, cellIndexX]
        rw [min_eq_left htop, max_eq_right (by omega)]
      rw [hi_eq]; push_cast; linarith
    · push Not at htop
      have hi_eq : i = ⌊x / h⌋ := by
        dsimp [i, cellIndexX]
        rw [min_eq_right htop.le, max_eq_right hfl_lo]
      rw [hi_eq]
      have h1 : x / h < (⌊x / h⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / h)
      exact ((div_lt_iff₀ hh).mp h1).le
  exact ⟨hi_lo, hi_hi, hi_le, hle_i1⟩

private lemma cellIndexT_mem {N : ℕ} (hN : 1 ≤ N) {τ t : ℝ} (hτ : 0 < τ)
    (ht_lo : 0 ≤ t) (ht_hi : t ≤ (N : ℝ) * τ) :
    let n := cellIndexT N τ t
    n ≤ N - 1 ∧ (n : ℝ) * τ ≤ t ∧ t ≤ ((n : ℝ) + 1) * τ := by
  dsimp only
  set n := cellIndexT N τ t
  have hfl_nn : 0 ≤ ⌊t / τ⌋ := Int.floor_nonneg.mpr (div_nonneg ht_lo hτ.le)
  have hfl_hi : ⌊t / τ⌋ ≤ (N : ℤ) := Int.floor_le_iff.mpr (by
    rw [div_lt_iff₀ hτ]; push_cast; linarith)
  have hn_hi : n ≤ N - 1 := min_le_left _ _
  have hn_le : (n : ℝ) * τ ≤ t := by
    have h1 : (n : ℤ) ≤ ⌊t / τ⌋ := by
      have hn' : n ≤ Int.toNat ⌊t / τ⌋ := min_le_right _ _
      have := Int.ofNat_le.mpr hn'
      rwa [Int.toNat_of_nonneg hfl_nn] at this
    have h2 : (n : ℝ) ≤ t / τ := (by exact_mod_cast h1 : (n : ℝ) ≤ (⌊t / τ⌋ : ℝ)).trans
      (Int.floor_le (t / τ))
    exact (le_div_iff₀ hτ).mp h2
  have hle_n1 : t ≤ ((n : ℝ) + 1) * τ := by
    by_cases htop : N - 1 ≤ Int.toNat ⌊t / τ⌋
    · have hn_eq : n = N - 1 := min_eq_left htop
      rw [hn_eq, Nat.cast_sub hN, Nat.cast_one]
      linarith
    · push Not at htop
      have hn_eq : n = Int.toNat ⌊t / τ⌋ := min_eq_right htop.le
      have hnc : (n : ℝ) = (⌊t / τ⌋ : ℝ) := by
        have hz : (n : ℤ) = ⌊t / τ⌋ := by rw [hn_eq, Int.toNat_of_nonneg hfl_nn]
        exact_mod_cast hz
      rw [hnc]
      exact ((div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (t / τ))).le
  exact ⟨hn_hi, hn_le, hle_n1⟩

/-- Exact node interpolation: `spaceTimeInterp` reproduces `F n i` at every grid point
`(i h, n τ)`. -/
theorem spaceTimeInterp_node {I N : ℕ} (hI : 1 ≤ I) (hN : 1 ≤ N) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (F : ℕ → ℤ → ℝ)
    {i : ℤ} (hi : i ∈ Icc (-(I : ℤ)) (I : ℤ)) {n : ℕ} (hn : n ≤ N) :
    spaceTimeInterp I N h τ F ((i : ℝ) * h) ((n : ℝ) * τ) = F n i := by
  have hx_lo : -((I : ℝ) * h) ≤ (i : ℝ) * h := by
    have : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    nlinarith
  have hx_hi : (i : ℝ) * h ≤ (I : ℝ) * h := by
    have : (i : ℝ) ≤ (I : ℝ) := by exact_mod_cast (mem_Icc.mp hi).2
    nlinarith
  have ht_lo : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have ht_hi : (n : ℝ) * τ ≤ (N : ℝ) * τ := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hcx := cellIndexX_mem hI hh hx_lo hx_hi
  have hct := cellIndexT_mem hN hτ ht_lo ht_hi
  have hi_cases : i = cellIndexX I h ((i : ℝ) * h) ∨ i = cellIndexX I h ((i : ℝ) * h) + 1 := by
    have h1 : (cellIndexX I h ((i : ℝ) * h) : ℝ) ≤ (i : ℝ) := by nlinarith [hcx.2.2.1]
    have h2 : (i : ℝ) ≤ (cellIndexX I h ((i : ℝ) * h) : ℝ) + 1 := by nlinarith [hcx.2.2.2]
    have h1z : cellIndexX I h ((i : ℝ) * h) ≤ i := by exact_mod_cast h1
    have h2z : i ≤ cellIndexX I h ((i : ℝ) * h) + 1 := by exact_mod_cast h2
    omega
  have hn_cases : n = cellIndexT N τ ((n : ℝ) * τ) ∨ n = cellIndexT N τ ((n : ℝ) * τ) + 1 := by
    have h1 : (cellIndexT N τ ((n : ℝ) * τ) : ℝ) ≤ (n : ℝ) := by nlinarith [hct.2.1]
    have h2 : (n : ℝ) ≤ (cellIndexT N τ ((n : ℝ) * τ) : ℝ) + 1 := by nlinarith [hct.2.2]
    have h1n : cellIndexT N τ ((n : ℝ) * τ) ≤ n := by exact_mod_cast h1
    have h2n : n ≤ cellIndexT N τ ((n : ℝ) * τ) + 1 := by exact_mod_cast h2
    omega
  rw [spaceTimeInterp_eq_convex I N h τ hh.ne' hτ.ne' hI hN]
  rcases hi_cases with h_i | h_i <;> rcases hn_cases with h_n | h_n
  · rw [← h_i, ← h_n]; simp
  · have hn' : cellIndexT N τ ((n : ℝ) * τ) = n - 1 := by omega
    have hn_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [← h_i, hn', hn_eq]
    have ht1 : ((n : ℝ) * τ - ((n : ℝ) - 1) * τ) / τ = 1 := by field_simp [hτ.ne']; ring
    simp [ht1, show n - 1 + 1 = n by omega]
  · have hi' : cellIndexX I h ((i : ℝ) * h) = i - 1 := by omega
    rw [hi', ← h_n]; push_cast
    have hx1 : ((i : ℝ) * h - ((i : ℝ) - 1) * h) / h = 1 := by field_simp [hh.ne']; ring
    simp [hx1]
  · have hi' : cellIndexX I h ((i : ℝ) * h) = i - 1 := by omega
    have hn' : cellIndexT N τ ((n : ℝ) * τ) = n - 1 := by omega
    have hn_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hi', hn', hn_eq]; push_cast
    have hx1 : ((i : ℝ) * h - ((i : ℝ) - 1) * h) / h = 1 := by field_simp [hh.ne']; ring
    have ht1 : ((n : ℝ) * τ - ((n : ℝ) - 1) * τ) / τ = 1 := by field_simp [hτ.ne']; ring
    simp [hx1, ht1, show n - 1 + 1 = n by omega]

/-- Spatial interpolation agrees with `spaceTimeInterp` at every discrete time level `t = n τ`. -/
theorem spatialInterp_eq_spaceTimeInterp {I N : ℕ} (hI : 1 ≤ I) (hN : 1 ≤ N) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (F : ℕ → ℤ → ℝ) (x : ℝ) {n : ℕ} (hn : n ≤ N) :
    spatialInterp I h (F n) x = spaceTimeInterp I N h τ F x ((n : ℝ) * τ) := by
  have ht_lo : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have ht_hi : (n : ℝ) * τ ≤ (N : ℝ) * τ := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hct := cellIndexT_mem hN hτ ht_lo ht_hi
  have hn_cases : n = cellIndexT N τ ((n : ℝ) * τ) ∨ n = cellIndexT N τ ((n : ℝ) * τ) + 1 := by
    have h1 : (cellIndexT N τ ((n : ℝ) * τ) : ℝ) ≤ (n : ℝ) := by nlinarith [hct.2.1]
    have h2 : (n : ℝ) ≤ (cellIndexT N τ ((n : ℝ) * τ) : ℝ) + 1 := by nlinarith [hct.2.2]
    have h1n : cellIndexT N τ ((n : ℝ) * τ) ≤ n := by exact_mod_cast h1
    have h2n : n ≤ cellIndexT N τ ((n : ℝ) * τ) + 1 := by exact_mod_cast h2
    omega
  rw [spaceTimeInterp_eq_convex I N h τ hh.ne' hτ.ne' hI hN]
  simp only [spatialInterp, hI, ↓reduceIte]
  set θx := (x - (cellIndexX I h x : ℝ) * h) / h
  have h1mx : (((cellIndexX I h x : ℝ) * h) + h - x) / h = 1 - θx := by
    dsimp [θx]; field_simp [hh.ne']; ring
  rcases hn_cases with h_n | h_n
  · rw [← h_n]; simp [h1mx]
  · have hn' : cellIndexT N τ ((n : ℝ) * τ) = n - 1 := by omega
    have hn_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hn', hn_eq]
    have ht1 : ((n : ℝ) * τ - ((n : ℝ) - 1) * τ) / τ = 1 := by field_simp [hτ.ne']; ring
    simp [ht1, h1mx, show n - 1 + 1 = n by omega]

/-- Non-negativity of `spaceTimeInterp` on `[-I h, I h] × [0, N τ]` when `F ≥ 0`. -/
theorem spaceTimeInterp_nonneg {I N : ℕ} (hI : 1 ≤ I) (hN : 1 ≤ N) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) {F : ℕ → ℤ → ℝ}
    (hF : ∀ n ≤ N, ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), 0 ≤ F n i)
    {x t : ℝ} (hx : x ∈ Icc (-((I : ℝ) * h)) ((I : ℝ) * h)) (ht : t ∈ Icc 0 ((N : ℝ) * τ)) :
    0 ≤ spaceTimeInterp I N h τ F x t := by
  have hcx := cellIndexX_mem hI hh hx.1 hx.2
  have hct := cellIndexT_mem hN hτ ht.1 ht.2
  set i := cellIndexX I h x
  set n := cellIndexT N τ t
  set θx := (x - (i : ℝ) * h) / h
  set θt := (t - (n : ℝ) * τ) / τ
  have hθx0 : 0 ≤ θx := div_nonneg (by linarith [hcx.2.2.1]) hh.le
  have hθx1 : θx ≤ 1 := (div_le_one hh).mpr (by linarith [hcx.2.2.2])
  have hθt0 : 0 ≤ θt := div_nonneg (by linarith [hct.2.1]) hτ.le
  have hθt1 : θt ≤ 1 := (div_le_one hτ).mpr (by linarith [hct.2.2])
  rw [spaceTimeInterp_eq_convex I N h τ hh.ne' hτ.ne' hI hN]
  have hF00 : 0 ≤ F n i := hF n (by omega) i (mem_Icc.mpr ⟨hcx.1, by omega⟩)
  have hF01 : 0 ≤ F n (i + 1) := hF n (by omega) (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hF10 : 0 ≤ F (n + 1) i := hF (n + 1) (by omega) i (mem_Icc.mpr ⟨hcx.1, by omega⟩)
  have hF11 : 0 ≤ F (n + 1) (i + 1) :=
    hF (n + 1) (by omega) (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have h1 : 0 ≤ (1 - θx) * F n i + θx * F n (i + 1) := by nlinarith
  have h2 : 0 ≤ (1 - θx) * F (n + 1) i + θx * F (n + 1) (i + 1) := by nlinarith
  nlinarith

/-- Sup-norm contraction of `spaceTimeInterp`:
`|F_{h, \tau}(x, t)| \le \max_{n \le N} \|\mathbf{F}_n\|_\infty`. -/
theorem abs_spaceTimeInterp_le {I N : ℕ} (hI : 1 ≤ I) (hN : 1 ≤ N) {h τ : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) {F : ℕ → ℤ → ℝ} {M : ℝ}
    (hF : ∀ n ≤ N, gridSupNorm I (F n) ≤ M)
    {x t : ℝ} (hx : x ∈ Icc (-((I : ℝ) * h)) ((I : ℝ) * h)) (ht : t ∈ Icc 0 ((N : ℝ) * τ)) :
    |spaceTimeInterp I N h τ F x t| ≤ M := by
  have hcx := cellIndexX_mem hI hh hx.1 hx.2
  have hct := cellIndexT_mem hN hτ ht.1 ht.2
  set i := cellIndexX I h x
  set n := cellIndexT N τ t
  set θx := (x - (i : ℝ) * h) / h
  set θt := (t - (n : ℝ) * τ) / τ
  have hθx0 : 0 ≤ θx := div_nonneg (by linarith [hcx.2.2.1]) hh.le
  have hθx1 : θx ≤ 1 := (div_le_one hh).mpr (by linarith [hcx.2.2.2])
  have hθt0 : 0 ≤ θt := div_nonneg (by linarith [hct.2.1]) hτ.le
  have hθt1 : θt ≤ 1 := (div_le_one hτ).mpr (by linarith [hct.2.2])
  have hi_mem : i ∈ Finset.Icc (-(I : ℤ)) (I : ℤ) := Finset.mem_Icc.mpr ⟨hcx.1, by omega⟩
  have hi1_mem : i + 1 ∈ Finset.Icc (-(I : ℤ)) (I : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF00 : |F n i| ≤ M :=
    (abs_le_gridSupNorm (I := I) (F n) hi_mem).trans (hF n (by omega))
  have hF01 : |F n (i + 1)| ≤ M :=
    (abs_le_gridSupNorm (I := I) (F n) hi1_mem).trans (hF n (by omega))
  have hF10 : |F (n + 1) i| ≤ M :=
    (abs_le_gridSupNorm (I := I) (F (n + 1)) hi_mem).trans (hF (n + 1) (by omega))
  have hF11 : |F (n + 1) (i + 1)| ≤ M :=
    (abs_le_gridSupNorm (I := I) (F (n + 1)) hi1_mem).trans (hF (n + 1) (by omega))
  rw [spaceTimeInterp_eq_convex I N h τ hh.ne' hτ.ne' hI hN]
  have ha0 : |(1 - θx) * F n i + θx * F n (i + 1)| ≤ M :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθx1), abs_of_nonneg hθx0]
      nlinarith)
  have ha1 : |(1 - θx) * F (n + 1) i + θx * F (n + 1) (i + 1)| ≤ M :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθx1), abs_of_nonneg hθx0]
      nlinarith)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθt1), abs_of_nonneg hθt0]
  nlinarith

/-- One-dimensional piecewise linear interpolation error: if $f \in C^2([x_i, x_{i+1}])$ with
$|f''| \le M$, then the linear interpolant of $(f(x_i), f(x_{i+1}))$ differs from $f(x)$ by at
most $M h^2 / 2$. -/
lemma linear_interp_error_le {f : ℝ → ℝ} {a b M x : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hM : ∀ y ∈ Ioo a b, |iteratedDeriv 2 f y| ≤ M)
    (hx : x ∈ Icc a b) :
    |((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b - f x| ≤ M * (b - a) ^ 2 / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : ((b - x) / (b - a)) + ((x - a) / (b - a)) = 1 := by field_simp [hba.ne']; ring
  by_cases hxa : x = a
  · rw [hxa]
    have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
    simp only [sub_self, zero_div, zero_mul, add_zero, div_self hba.ne', one_mul, abs_zero]
    positivity
  · by_cases hxb : x = b
    · rw [hxb]
      have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
      simp only [sub_self, zero_div, zero_mul, div_self hba.ne', one_mul, zero_add, abs_zero]
      positivity
    · have hx_int : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
      have hsub_a : uIcc x a ⊆ Icc a b := by
        rw [uIcc_of_ge hx.1]; exact Icc_subset_Icc le_rfl hx.2
      have hsub_b : uIcc x b ⊆ Icc a b := by
        rw [uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl
      have hcx : ContDiffAt ℝ 1 f x :=
        (hf.contDiffAt (Icc_mem_nhds hx_int.1 hx_int.2)).of_le (by decide)
      obtain ⟨ξa, hξa, heqa⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
        (x := a) (x₀ := x) (n := 1) hxa (hf.mono hsub_a)
      obtain ⟨ξb, hξb, heqb⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f)
        (x := b) (x₀ := x) (n := 1) hxb (hf.mono hsub_b)
      have hts : ∀ (y : ℝ) (hy : x ≠ y),
          taylorWithinEval f 1 (uIcc x y) x y = f x + iteratedDeriv 1 f x * (y - x) := by
        intro y hy
        rw [taylor_within_apply]
        have hu' := uniqueDiffOn_uIcc hy
        have hx_in : x ∈ uIcc x y := left_mem_uIcc
        have hk0 : iteratedDerivWithin 0 f (uIcc x y) x = f x := by
          simp [iteratedDerivWithin_zero]
        have hk1 : iteratedDerivWithin 1 f (uIcc x y) x = iteratedDeriv 1 f x :=
          iteratedDerivWithin_eq_iteratedDeriv hu' hcx hx_in
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul, hk0, hk1,
          Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, mul_one]
        ring
      rw [hts a hxa] at heqa
      rw [hts b hxb] at heqb
      have ha_eq : f a - f x - iteratedDeriv 1 f x * (a - x) =
          iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2 := by
        rw [Nat.factorial_two, Nat.cast_ofNat] at heqa; linarith
      have hb_eq : f b - f x - iteratedDeriv 1 f x * (b - x) =
          iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2 := by
        rw [Nat.factorial_two, Nat.cast_ofNat] at heqb; linarith
      have herr_eq : ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b - f x =
          ((b - x) / (b - a)) * (iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2) +
            ((x - a) / (b - a)) * (iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2) := by
        have h1 : ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b - f x =
            ((b - x) / (b - a)) * (f a - f x - iteratedDeriv 1 f x * (a - x)) +
              ((x - a) / (b - a)) * (f b - f x - iteratedDeriv 1 f x * (b - x)) := by
          field_simp [hba.ne']; ring
        rw [h1, ha_eq, hb_eq]
      rw [herr_eq]
      have hξa_in : ξa ∈ Ioo a b := by
        rw [uIoo_of_ge hx.1] at hξa; exact ⟨hξa.1, hξa.2.trans hx_int.2⟩
      have hξb_in : ξb ∈ Ioo a b := by
        rw [uIoo_of_le hx.2] at hξb; exact ⟨hx_int.1.trans hξb.1, hξb.2⟩
      have hwa : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
      have hwb : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
      have hsq_a : (a - x) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq_b : (b - x) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [hx.1, hx.2]
      have hta : |(iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2)| ≤ M * (b - a) ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg (a - x))]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hM ξa hξa_in) hsq_a (sq_nonneg _) ((abs_nonneg _).trans (hM ξa hξa_in)))
          (by norm_num)
      have htb : |(iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2)| ≤ M * (b - a) ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg (b - x))]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hM ξb hξb_in) hsq_b (sq_nonneg _) ((abs_nonneg _).trans (hM ξb hξb_in)))
          (by norm_num)
      calc
        |((b - x) / (b - a)) * (iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2) +
            ((x - a) / (b - a)) * (iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2)|
            ≤ |((b - x) / (b - a)) * (iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2)| +
                |((x - a) / (b - a)) * (iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2)| := abs_add_le _ _
        _ = ((b - x) / (b - a)) * |(iteratedDeriv 2 f ξa * (a - x) ^ 2 / 2)| +
              ((x - a) / (b - a)) * |(iteratedDeriv 2 f ξb * (b - x) ^ 2 / 2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hwa, abs_of_nonneg hwb]
        _ ≤ ((b - x) / (b - a)) * (M * (b - a) ^ 2 / 2) +
              ((x - a) / (b - a)) * (M * (b - a) ^ 2 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hta hwa) (mul_le_mul_of_nonneg_left htb hwb)
        _ = M * (b - a) ^ 2 / 2 := by
            rw [← add_mul, hu, one_mul]

/-- Spatial interpolation error bound on `[-L, L]` (`h = L / I`): combining nodal error `ε` and
$C^2$ truncation error `M_xx h^2 / 2`. -/
theorem spatialInterp_sub_le {I : ℕ} (hI : 1 ≤ I) {h L M_xx ε : ℝ} (hh : 0 < h)
    (hL : L = (I : ℝ) * h) {F : ℤ → ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc (-L) L))
    (hM : ∀ y ∈ Ioo (-L) L, |iteratedDeriv 2 v y| ≤ M_xx)
    (hnode : ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), |F i - v ((i : ℝ) * h)| ≤ ε)
    {x : ℝ} (hx : x ∈ Icc (-L) L) :
    |spatialInterp I h F x - v x| ≤ ε + M_xx * h ^ 2 / 2 := by
  have hx' : x ∈ Icc (-((I : ℝ) * h)) ((I : ℝ) * h) := by rwa [← hL]
  have hcx := cellIndexX_mem hI hh hx'.1 hx'.2
  set i := cellIndexX I h x
  set a := (i : ℝ) * h
  set b := ((i : ℝ) + 1) * h
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : b - a = h := by dsimp [a, b]; ring
  have ha_mem : -L ≤ a := by
    have : -(I : ℝ) ≤ (i : ℝ) := by exact_mod_cast hcx.1
    rw [hL]; nlinarith
  have hb_mem : b ≤ L := by
    have : (i : ℝ) + 1 ≤ (I : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ (I : ℤ))
    rw [hL]; nlinarith
  have hv_cell : ContDiffOn ℝ 2 v (Icc a b) := hv.mono (Icc_subset_Icc ha_mem hb_mem)
  have hM_cell : ∀ y ∈ Ioo a b, |iteratedDeriv 2 v y| ≤ M_xx := fun y hy ↦
    hM y ⟨ha_mem.trans_lt hy.1, hy.2.trans_le hb_mem⟩
  have hlin := linear_interp_error_le hab hv_cell hM_cell ⟨hcx.2.2.1, hcx.2.2.2⟩
  rw [hba] at hlin
  have hsp : spatialInterp I h F x =
      ((b - x) / h) * F i + ((x - a) / h) * F (i + 1) := by
    simp only [spatialInterp, hI, ↓reduceIte, a, b, i]
    ring_nf
  have hnod_i : |F i - v a| ≤ ε := hnode i (mem_Icc.mpr ⟨hcx.1, by omega⟩)
  have hnod_i1 : |F (i + 1) - v b| ≤ ε := by
    have hb_eq : b = ((i + 1 : ℤ) : ℝ) * h := by push_cast; ring
    rw [hb_eq]
    exact hnode (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  set w0 := (b - x) / h
  set w1 := (x - a) / h
  have hw0 : 0 ≤ w0 := div_nonneg (by linarith [hcx.2.2.2]) hh.le
  have hw1 : 0 ≤ w1 := div_nonneg (by linarith [hcx.2.2.1]) hh.le
  have hw_sum : w0 + w1 = 1 := by
    dsimp [w0, w1, a, b]; field_simp [hh.ne']; ring
  have hnode_diff :
      |(w0 * F i + w1 * F (i + 1)) - (w0 * v a + w1 * v b)| ≤ ε := by
    have heq : (w0 * F i + w1 * F (i + 1)) - (w0 * v a + w1 * v b) =
        w0 * (F i - v a) + w1 * (F (i + 1) - v b) := by ring
    rw [heq]
    calc
      |w0 * (F i - v a) + w1 * (F (i + 1) - v b)|
          ≤ |w0 * (F i - v a)| + |w1 * (F (i + 1) - v b)| := abs_add_le _ _
      _ = w0 * |F i - v a| + w1 * |F (i + 1) - v b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
      _ ≤ w0 * ε + w1 * ε :=
            add_le_add (mul_le_mul_of_nonneg_left hnod_i hw0)
              (mul_le_mul_of_nonneg_left hnod_i1 hw1)
      _ = ε := by rw [← add_mul, hw_sum, one_mul]
  have hinterp_diff : |w0 * v a + w1 * v b - v x| ≤ M_xx * h ^ 2 / 2 := by
    simpa only [hba] using hlin
  rw [hsp]
  exact (abs_sub_le _ (w0 * v a + w1 * v b) _).trans
    (add_le_add hnode_diff hinterp_diff)

/-- Temporal interpolation error bound on `[0, T_N]` (`T_N = N \tau`): combining nodal error `ε`
and $C^2$ truncation error `M_tt \tau^2 / 2`. -/
theorem temporalInterp_sub_le {N : ℕ} (hN : 1 ≤ N) {τ M_tt ε : ℝ} (hτ : 0 < τ)
    {ψ : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 ((N : ℝ) * τ)))
    (hM : ∀ s ∈ Ioo 0 ((N : ℝ) * τ), |iteratedDeriv 2 g s| ≤ M_tt)
    (hnode : ∀ n ≤ N, |ψ n - g ((n : ℝ) * τ)| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 ((N : ℝ) * τ)) :
    |temporalInterp N τ ψ t - g t| ≤ ε + M_tt * τ ^ 2 / 2 := by
  have hct := cellIndexT_mem hN hτ ht.1 ht.2
  set n := cellIndexT N τ t
  set a := (n : ℝ) * τ
  set b := ((n : ℝ) + 1) * τ
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : b - a = τ := by dsimp [a, b]; ring
  have ha_mem : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hτ.le
  have hb_mem : b ≤ (N : ℝ) * τ := by
    have : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N)
    nlinarith
  have hg_cell : ContDiffOn ℝ 2 g (Icc a b) := hg.mono (Icc_subset_Icc ha_mem hb_mem)
  have hM_cell : ∀ s ∈ Ioo a b, |iteratedDeriv 2 g s| ≤ M_tt := fun s hs ↦
    hM s ⟨ha_mem.trans_lt hs.1, hs.2.trans_le hb_mem⟩
  have hlin := linear_interp_error_le hab hg_cell hM_cell ⟨hct.2.1, hct.2.2⟩
  rw [hba] at hlin
  have hsp : temporalInterp N τ ψ t =
      ((b - t) / τ) * ψ n + ((t - a) / τ) * ψ (n + 1) := by
    simp only [temporalInterp, hN, ↓reduceIte, a, b, n]
    ring_nf
  have hnod_n : |ψ n - g a| ≤ ε := hnode n (by omega)
  have hnod_n1 : |ψ (n + 1) - g b| ≤ ε := by
    have hb_eq : b = ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
    rw [hb_eq]
    exact hnode (n + 1) (by omega)
  set w0 := (b - t) / τ
  set w1 := (t - a) / τ
  have hw0 : 0 ≤ w0 := div_nonneg (by linarith [hct.2.2]) hτ.le
  have hw1 : 0 ≤ w1 := div_nonneg (by linarith [hct.2.1]) hτ.le
  have hw_sum : w0 + w1 = 1 := by
    dsimp [w0, w1, a, b]; field_simp [hτ.ne']; ring
  have hnode_diff :
      |(w0 * ψ n + w1 * ψ (n + 1)) - (w0 * g a + w1 * g b)| ≤ ε := by
    have heq : (w0 * ψ n + w1 * ψ (n + 1)) - (w0 * g a + w1 * g b) =
        w0 * (ψ n - g a) + w1 * (ψ (n + 1) - g b) := by ring
    rw [heq]
    calc
      |w0 * (ψ n - g a) + w1 * (ψ (n + 1) - g b)|
          ≤ |w0 * (ψ n - g a)| + |w1 * (ψ (n + 1) - g b)| := abs_add_le _ _
      _ = w0 * |ψ n - g a| + w1 * |ψ (n + 1) - g b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
      _ ≤ w0 * ε + w1 * ε :=
            add_le_add (mul_le_mul_of_nonneg_left hnod_n hw0)
              (mul_le_mul_of_nonneg_left hnod_n1 hw1)
      _ = ε := by rw [← add_mul, hw_sum, one_mul]
  have hinterp_diff : |w0 * g a + w1 * g b - g t| ≤ M_tt * τ ^ 2 / 2 := by
    simpa only [hba] using hlin
  rw [hsp]
  exact (abs_sub_le _ (w0 * g a + w1 * g b) _).trans
    (add_le_add hnode_diff hinterp_diff)

/-- Full bilinear space-time interpolation error bound on `[-L, L] × [0, N \tau]` for a function
$u$ that is $C^2$ in space (`|u_{xx}| \le M_xx`) and $C^1$ in time (`|u_t| \le M_t`):
`|U_{h, \tau}(x, t) - u(x, t)| \le \varepsilon + M_xx h^2 / 2 + M_t \tau`. -/
theorem spaceTimeInterp_sub_le {I N : ℕ} (hI : 1 ≤ I) (hN : 1 ≤ N)
    {h τ L M_xx M_t ε : ℝ} (hh : 0 < h) (hτ : 0 < τ) (hL : L = (I : ℝ) * h)
    {F : ℕ → ℤ → ℝ} {u : ℝ → ℝ → ℝ}
    (hux : ∀ n ≤ N, ContDiffOn ℝ 2 (fun y ↦ u y ((n : ℝ) * τ)) (Icc (-L) L))
    (hMxx : ∀ n ≤ N, ∀ y ∈ Ioo (-L) L,
      |iteratedDeriv 2 (fun z ↦ u z ((n : ℝ) * τ)) y| ≤ M_xx)
    (hut : ∀ x ∈ Icc (-L) L, ContinuousOn (fun s ↦ u x s) (Icc 0 ((N : ℝ) * τ)) ∧
      ∀ s ∈ Ioo 0 ((N : ℝ) * τ), DifferentiableAt ℝ (fun r ↦ u x r) s ∧
        |deriv (fun r ↦ u x r) s| ≤ M_t)
    (hnode : ∀ n ≤ N, ∀ i ∈ Icc (-(I : ℤ)) (I : ℤ), |F n i - u ((i : ℝ) * h) ((n : ℝ) * τ)| ≤ ε)
    {x t : ℝ} (hx : x ∈ Icc (-L) L) (ht : t ∈ Icc 0 ((N : ℝ) * τ)) :
    |spaceTimeInterp I N h τ F x t - u x t| ≤ ε + M_xx * h ^ 2 / 2 + M_t * τ := by
  have hct := cellIndexT_mem hN hτ ht.1 ht.2
  set n := cellIndexT N τ t
  set tn := (n : ℝ) * τ
  set tn1 := ((n : ℝ) + 1) * τ
  set θt := (t - tn) / τ
  have hθt0 : 0 ≤ θt := div_nonneg (by linarith [hct.2.1]) hτ.le
  have hθt1 : θt ≤ 1 := (div_le_one hτ).mpr (by linarith [hct.2.2])
  have hbil : spaceTimeInterp I N h τ F x t =
      (1 - θt) * spatialInterp I h (F n) x + θt * spatialInterp I h (F (n + 1)) x := by
    rw [spaceTimeInterp_eq_convex I N h τ hh.ne' hτ.ne' hI hN]
    simp only [spatialInterp, hI, ↓reduceIte]
    set xi := (cellIndexX I h x : ℝ) * h
    have h1 : (xi + h - x) / h = 1 - (x - xi) / h := by field_simp [hh.ne']; ring
    rw [h1]
  have hn0 := spatialInterp_sub_le hI hh hL (hux n (by omega)) (hMxx n (by omega))
    (hnode n (by omega)) hx
  have hn1 := spatialInterp_sub_le hI hh hL (hux (n + 1) (by omega)) (hMxx (n + 1) (by omega))
    (hnode (n + 1) (by omega)) hx
  have htn_mem : tn ∈ Icc 0 ((N : ℝ) * τ) :=
    ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le, by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); nlinarith⟩
  have htn1_mem : tn1 ∈ Icc 0 ((N : ℝ) * τ) := by
    have : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N)
    exact ⟨by positivity, by nlinarith⟩
  have htn_lt : tn < tn1 := by dsimp [tn, tn1]; linarith
  have hcont := (hut x hx).1.mono (Icc_subset_Icc htn_mem.1 htn1_mem.2)
  have hmv : ∀ s ∈ Icc tn tn1, |u x s - u x t| ≤ M_t * τ := by
    intro s hs
    by_cases hst : s = t
    · subst hst; simp only [sub_self, abs_zero]
      have hMt0 : 0 ≤ M_t := (abs_nonneg _).trans
        ((hut x hx).2 ((tn + tn1) / 2) ⟨by linarith [htn_mem.1], by linarith [htn1_mem.2]⟩).2
      exact mul_nonneg hMt0 hτ.le
    · have ht_cell : t ∈ Icc tn tn1 := ⟨hct.2.1, hct.2.2⟩
      rcases lt_or_gt_of_ne hst with hlt | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun q ↦ u x q)
          (deriv (fun q ↦ u x q)) hlt
          (hcont.mono (Icc_subset_Icc hs.1 ht_cell.2))
          (fun q hq ↦ ((hut x hx).2 q
            ⟨htn_mem.1.trans_lt (hs.1.trans_lt hq.1),
              (hq.2.trans_le ht_cell.2).trans_le htn1_mem.2⟩).1.hasDerivAt)
        have hc' : c ∈ Ioo 0 ((N : ℝ) * τ) :=
          ⟨htn_mem.1.trans_lt (hs.1.trans_lt hc.1), (hc.2.trans_le ht_cell.2).trans_le htn1_mem.2⟩
        have hderiv_bd := ((hut x hx).2 c hc').2
        have heq : u x s - u x t = -(deriv (fun q ↦ u x q) c * (t - s)) := by
          have htms : t - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
          rw [eq_div_iff htms] at hslope
          linarith
        rw [heq, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact (mul_le_mul_of_nonneg_right hderiv_bd (sub_pos.mpr hlt).le).trans
          (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht_cell.2])
            ((abs_nonneg _).trans hderiv_bd))
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun q ↦ u x q)
          (deriv (fun q ↦ u x q)) hgt
          (hcont.mono (Icc_subset_Icc ht_cell.1 hs.2))
          (fun q hq ↦ ((hut x hx).2 q
            ⟨htn_mem.1.trans_lt (ht_cell.1.trans_lt hq.1),
              (hq.2.trans_le hs.2).trans_le htn1_mem.2⟩).1.hasDerivAt)
        have hc' : c ∈ Ioo 0 ((N : ℝ) * τ) :=
          ⟨htn_mem.1.trans_lt (ht_cell.1.trans_lt hc.1), (hc.2.trans_le hs.2).trans_le htn1_mem.2⟩
        have hderiv_bd := ((hut x hx).2 c hc').2
        have heq : u x s - u x t = deriv (fun q ↦ u x q) c * (s - t) := by
          have hsmt : s - t ≠ 0 := sub_ne_zero.mpr hgt.ne'
          rw [eq_div_iff hsmt] at hslope
          linarith
        rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
        exact (mul_le_mul_of_nonneg_right hderiv_bd (sub_pos.mpr hgt).le).trans
          (mul_le_mul_of_nonneg_left (by linarith [ht_cell.1, hs.2])
            ((abs_nonneg _).trans hderiv_bd))
  have htn_bd : |u x tn - u x t| ≤ M_t * τ := hmv tn (left_mem_Icc.mpr htn_lt.le)
  have htn1_bd : |u x tn1 - u x t| ≤ M_t * τ := hmv tn1 (right_mem_Icc.mpr htn_lt.le)
  have hcomb : |(1 - θt) * u x tn + θt * u x tn1 - u x t| ≤ M_t * τ := by
    have heq : (1 - θt) * u x tn + θt * u x tn1 - u x t =
        (1 - θt) * (u x tn - u x t) + θt * (u x tn1 - u x t) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθt1), abs_of_nonneg hθt0]
    nlinarith
  have hsp_comb : |spaceTimeInterp I N h τ F x t - ((1 - θt) * u x tn + θt * u x tn1)| ≤
      ε + M_xx * h ^ 2 / 2 := by
    rw [hbil]
    have heq : ((1 - θt) * spatialInterp I h (F n) x + θt * spatialInterp I h (F (n + 1)) x) -
        ((1 - θt) * u x tn + θt * u x tn1) =
        (1 - θt) * (spatialInterp I h (F n) x - u x tn) +
          θt * (spatialInterp I h (F (n + 1)) x - u x tn1) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθt1), abs_of_nonneg hθt0]
    have hn1' : |spatialInterp I h (F (n + 1)) x - u x tn1| ≤ ε + M_xx * h ^ 2 / 2 := by
      have : ((n + 1 : ℕ) : ℝ) * τ = tn1 := by dsimp [tn1]; push_cast; ring
      rwa [this] at hn1
    nlinarith
  calc
    |spaceTimeInterp I N h τ F x t - u x t|
        ≤ |spaceTimeInterp I N h τ F x t - ((1 - θt) * u x tn + θt * u x tn1)| +
            |(1 - θt) * u x tn + θt * u x tn1 - u x t| :=
          abs_sub_le _ ((1 - θt) * u x tn + θt * u x tn1) _
    _ ≤ (ε + M_xx * h ^ 2 / 2) + M_t * τ := add_le_add hsp_comb hcomb
    _ = ε + M_xx * h ^ 2 / 2 + M_t * τ := by ring

end Interpolation

end Papers.arxiv_1403_7547
