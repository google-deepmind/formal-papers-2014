module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Richard I. Avery,
   "Fractional-order boundary value problem with Sturm-Liouville boundary conditions",
   arXiv:1411.5622v1, https://arxiv.org/abs/1411.5622v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Green's Function Bounds for Conformable Sturm-Liouville Boundary Value Problems

This module formalizes the Sturm-Liouville conformable fractional Green's kernel, its conjugate
and right-focal specializations, and its pointwise and extremal bounds in terms of the diagonal
kernel `G(s, s)` under standard Lean axioms.

## Main declarations

- `slDenom`, `greensKernel`: the Sturm-Liouville denominator `d = η * δ + γ * ζ + γ * η / α` and
  symmetric Green's kernel `G(t, s)`.
- `conjugateGreensKernel`, `rightFocalGreensKernel`: specializations to conjugate (`γ = η = 1`,
  `δ = ζ = 0`) and right-focal (`γ = ζ = 1`, `δ = η = 0`) boundary conditions.
- `greenLowerProfile1`, `greensKernel_bounds_Icc`, `greensKernel_strict_lower_Ioo`: global lower
  and upper bounds `g₁(t) * G(s, s) ≤ G(t, s) ≤ G(s, s)` on `[0, 1]`, with strict lower inequality
  on `(0, 1)`.
- `greenSplitPoint`, `greenGeneralBound`, `greenConstBound`,
  `greenGeneralBound_mul_diag_le_greensKernel`, `greenConstBound_mul_diag_le_greensKernel`:
  interior bounds on `[1 / n, 1 - 1 / n]` for integers `n ≥ 3`.
- `greenConstBound_conjugate_one_four`, `greenConstBound_rightFocal`,
  `conjugateGreensKernel_le_inv_mul`, `sSup_conjugateGreensKernel_le_inv_mul_sInf`: specialized
  constants and the conjugate `1 / (1 - (3 / 4) ^ α)` comparison on `[1 / 4, 3 / 4]`.

## Source correspondence

Formalized from `arXiv:1411.5622v1` (`main.tex`), Section 2:
- Eqs. (2.3)--(2.5) (`\label{gf2}`, `\label{gfconj}`, `\label{gfrtfoc}`).
- Theorem 2.2, Eqs. (2.6)--(2.12) (`\label{Gbds2}`, `\label{g2}`, `\label{Gboundsgen}`,
  `\label{ggen}`, `\label{rgendef}`, `\label{Gbdconst}`, `\label{g3def}`).
- Remark 2.2 and Corollary 2.2.
-/

public section

namespace Papers.arxiv_1411_5622

open Set

/-! ### Sturm-Liouville Green's Kernel and Specializations -/

/-- The Sturm-Liouville boundary-condition denominator `η * δ + γ * ζ + γ * η / α`. -/
@[expose] noncomputable def slDenom (α γ δ η ζ : ℝ) : ℝ :=
  η * δ + γ * ζ + γ * η / α

theorem slDenom_def : slDenom = fun α γ δ η ζ ↦ η * δ + γ * ζ + γ * η / α :=
  rfl

@[simp, grind =]
theorem slDenom_apply (α γ δ η ζ : ℝ) :
    slDenom α γ δ η ζ = η * δ + γ * ζ + γ * η / α :=
  rfl

private lemma slDenom_pos_cases {α γ δ η ζ : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) :
    (0 < α * δ + γ) ∧ (0 < α * ζ + η) := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hδ0 : δ = 0 := by nlinarith
    have hγ0 : γ = 0 := by nlinarith
    simp [slDenom, hδ0, hγ0] at hd
  · by_contra! hle
    have hζ0 : ζ = 0 := by nlinarith
    have hη0 : η = 0 := by nlinarith
    simp [slDenom, hζ0, hη0] at hd

private lemma rpow_mem_Icc_unit {α x : ℝ} (hα : 0 < α) (hx : x ∈ Icc (0 : ℝ) 1) :
    x ^ α ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.rpow_nonneg hx.1 α, ?_⟩
  calc x ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow hx.1 hx.2 hα.le
    _ = 1 := Real.one_rpow α

private lemma rpow_mem_Ioo_unit {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ α ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.rpow_pos_of_pos hx.1 α, ?_⟩
  calc x ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow hx.1.le hx.2 hα
    _ = 1 := Real.one_rpow α

/-- The Green's kernel `G(t, s)` for `-D^β D^α x = 0` with Sturm-Liouville boundary conditions
`γ x(0) - δ D^α x(0) = 0 = η x(1) + ζ D^α x(1)`. -/
@[expose] noncomputable def greensKernel (α γ δ η ζ t s : ℝ) : ℝ :=
  if s ≤ t then
    (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α))
  else
    (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α))

theorem greensKernel_def :
    greensKernel = fun α γ δ η ζ t s ↦
      if s ≤ t then
        (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α))
      else
        (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α)) :=
  rfl

/-- Evaluation of `greensKernel` on the lower triangle `s ≤ t`. -/
theorem greensKernel_of_le {α γ δ η ζ t s : ℝ} (h : s ≤ t) :
    greensKernel α γ δ η ζ t s =
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α)) := by
  simp only [greensKernel, ite_eq_left_iff]
  intro hn
  exact absurd h hn

/-- Evaluation of `greensKernel` on the upper triangle `t ≤ s`. -/
theorem greensKernel_of_ge {α γ δ η ζ t s : ℝ} (h : t ≤ s) :
    greensKernel α γ δ η ζ t s =
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact greensKernel_of_le le_rfl
  · simp only [greensKernel, ite_eq_right_iff]
    intro hp
    exact absurd hlt (not_lt_of_ge hp)

/-- Symmetry `G(t, s) = G(s, t)` of the Sturm-Liouville Green's kernel. -/
theorem greensKernel_symm (α γ δ η ζ t s : ℝ) :
    greensKernel α γ δ η ζ t s = greensKernel α γ δ η ζ s t := by
  rcases le_total s t with h | h
  · rw [greensKernel_of_le h, greensKernel_of_ge h]
  · rw [greensKernel_of_ge h, greensKernel_of_le h]

@[simp]
theorem greensKernel_diag (α γ δ η ζ s : ℝ) :
    greensKernel α γ δ η ζ s s =
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)) :=
  greensKernel_of_le le_rfl

/-- Nonnegativity of `greensKernel` on `[0, 1] × [0, 1]` under nonnegative parameters. -/
theorem greensKernel_nonneg {α γ δ η ζ t s : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 ≤ slDenom α γ δ η ζ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ greensKernel α γ δ η ζ t s := by
  have htα := rpow_mem_Icc_unit hα ht
  have hsα := rpow_mem_Icc_unit hα hs
  have ht0 : 0 ≤ t ^ α := htα.1
  have hs0 : 0 ≤ s ^ α := hsα.1
  have ht1 : 0 ≤ 1 - t ^ α := sub_nonneg.mpr htα.2
  have hs1 : 0 ≤ 1 - s ^ α := sub_nonneg.mpr hsα.2
  have h1 : 0 ≤ 1 / slDenom α γ δ η ζ := one_div_nonneg.mpr hd
  rcases le_total s t with hst | hts
  · rw [greensKernel_of_le hst]
    positivity
  · rw [greensKernel_of_ge hts]
    positivity

/-- Joint continuity of `(t, s) ↦ greensKernel α γ δ η ζ t s` for `0 < α`. -/
theorem continuous_greensKernel {α : ℝ} (hα : 0 < α) (γ δ η ζ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greensKernel α γ δ η ζ p.1 p.2) := by
  have hrpow1 : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ α) :=
    continuous_fst.rpow_const (fun _ ↦ Or.inr hα.le)
  have hrpow2 : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ α) :=
    continuous_snd.rpow_const (fun _ ↦ Or.inr hα.le)
  have hf : Continuous (fun p : ℝ × ℝ ↦
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * p.2 ^ α) * (ζ + (η / α) * (1 - p.1 ^ α))) := by
    fun_prop
  have hg : Continuous (fun p : ℝ × ℝ ↦
      (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * p.1 ^ α) * (ζ + (η / α) * (1 - p.2 ^ α))) := by
    fun_prop
  refine Continuous.if_le hf hg continuous_snd continuous_fst ?_
  intro p hp
  simp [hp]

/-- The Green's kernel for conjugate boundary conditions `x(0) = x(1) = 0`. -/
@[expose] noncomputable def conjugateGreensKernel (α t s : ℝ) : ℝ :=
  if s ≤ t then (1 / α) * s ^ α * (1 - t ^ α) else (1 / α) * t ^ α * (1 - s ^ α)

theorem conjugateGreensKernel_def :
    conjugateGreensKernel = fun α t s ↦
      if s ≤ t then (1 / α) * s ^ α * (1 - t ^ α) else (1 / α) * t ^ α * (1 - s ^ α) :=
  rfl

/-- Evaluation of `conjugateGreensKernel` for `s ≤ t`. -/
theorem conjugateGreensKernel_of_le {α t s : ℝ} (h : s ≤ t) :
    conjugateGreensKernel α t s = (1 / α) * s ^ α * (1 - t ^ α) := by
  simp only [conjugateGreensKernel, ite_eq_left_iff]
  intro hn
  exact absurd h hn

/-- Evaluation of `conjugateGreensKernel` for `t ≤ s`. -/
theorem conjugateGreensKernel_of_ge {α t s : ℝ} (h : t ≤ s) :
    conjugateGreensKernel α t s = (1 / α) * t ^ α * (1 - s ^ α) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact conjugateGreensKernel_of_le le_rfl
  · simp only [conjugateGreensKernel, ite_eq_right_iff]
    intro hp
    exact absurd hlt (not_lt_of_ge hp)

/-- Symmetry of `conjugateGreensKernel`. -/
theorem conjugateGreensKernel_symm (α t s : ℝ) :
    conjugateGreensKernel α t s = conjugateGreensKernel α s t := by
  rcases le_total s t with h | h
  · rw [conjugateGreensKernel_of_le h, conjugateGreensKernel_of_ge h]
  · rw [conjugateGreensKernel_of_ge h, conjugateGreensKernel_of_le h]

@[simp]
theorem conjugateGreensKernel_diag (α s : ℝ) :
    conjugateGreensKernel α s s = (1 / α) * s ^ α * (1 - s ^ α) :=
  conjugateGreensKernel_of_le le_rfl

/-- Specialization of `greensKernel` with `γ = η = 1` and `δ = ζ = 0` to conjugate boundary
conditions. -/
theorem greensKernel_conjugate (α t s : ℝ) :
    greensKernel α 1 0 1 0 t s = conjugateGreensKernel α t s := by
  have hden : 1 / slDenom α 1 0 1 0 = α := by simp [slDenom]
  rcases le_total s t with h | h
  · rw [greensKernel_of_le h, conjugateGreensKernel_of_le h, hden]
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hα]
      ring
  · rw [greensKernel_of_ge h, conjugateGreensKernel_of_ge h, hden]
    by_cases hα : α = 0
    · simp [hα]
    · field_simp [hα]
      ring

/-- The Green's kernel for right-focal boundary conditions `x(0) = D^α x(1) = 0`. -/
@[expose] noncomputable def rightFocalGreensKernel (α t s : ℝ) : ℝ :=
  if s ≤ t then (1 / α) * s ^ α else (1 / α) * t ^ α

theorem rightFocalGreensKernel_def :
    rightFocalGreensKernel = fun α t s ↦
      if s ≤ t then (1 / α) * s ^ α else (1 / α) * t ^ α :=
  rfl

/-- Evaluation of `rightFocalGreensKernel` for `s ≤ t`. -/
theorem rightFocalGreensKernel_of_le {α t s : ℝ} (h : s ≤ t) :
    rightFocalGreensKernel α t s = (1 / α) * s ^ α := by
  simp only [rightFocalGreensKernel, ite_eq_left_iff]
  intro hn
  exact absurd h hn

/-- Evaluation of `rightFocalGreensKernel` for `t ≤ s`. -/
theorem rightFocalGreensKernel_of_ge {α t s : ℝ} (h : t ≤ s) :
    rightFocalGreensKernel α t s = (1 / α) * t ^ α := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact rightFocalGreensKernel_of_le le_rfl
  · simp only [rightFocalGreensKernel, ite_eq_right_iff]
    intro hp
    exact absurd hlt (not_lt_of_ge hp)

/-- Symmetry of `rightFocalGreensKernel`. -/
theorem rightFocalGreensKernel_symm (α t s : ℝ) :
    rightFocalGreensKernel α t s = rightFocalGreensKernel α s t := by
  rcases le_total s t with h | h
  · rw [rightFocalGreensKernel_of_le h, rightFocalGreensKernel_of_ge h]
  · rw [rightFocalGreensKernel_of_ge h, rightFocalGreensKernel_of_le h]

@[simp]
theorem rightFocalGreensKernel_diag (α s : ℝ) :
    rightFocalGreensKernel α s s = (1 / α) * s ^ α :=
  rightFocalGreensKernel_of_le le_rfl

/-- Specialization of `greensKernel` with `γ = ζ = 1` and `δ = η = 0` to right-focal boundary
conditions. -/
theorem greensKernel_rightFocal (α t s : ℝ) :
    greensKernel α 1 0 0 1 t s = rightFocalGreensKernel α t s := by
  rcases le_total s t with h | h
  · rw [greensKernel_of_le h, rightFocalGreensKernel_of_le h]
    simp [slDenom]
  · rw [greensKernel_of_ge h, rightFocalGreensKernel_of_ge h]
    simp [slDenom]

/-! ### Global Bounds on `[0, 1]` -/

/-- The global lower comparison factor `g₁(t)` on `[0, 1]`. -/
@[expose] noncomputable def greenLowerProfile1 (α γ δ η ζ t : ℝ) : ℝ :=
  min ((α * δ + γ * t ^ α) / (α * δ + γ))
    ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η))

theorem greenLowerProfile1_def :
    greenLowerProfile1 = fun α γ δ η ζ t ↦
      min ((α * δ + γ * t ^ α) / (α * δ + γ))
        ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) :=
  rfl

@[simp, grind =]
theorem greenLowerProfile1_apply (α γ δ η ζ t : ℝ) :
    greenLowerProfile1 α γ δ η ζ t =
      min ((α * δ + γ * t ^ α) / (α * δ + γ))
        ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) :=
  rfl

/-- Non-strict global lower and upper bounds `g₁(t) G(s, s) ≤ G(t, s) ≤ G(s, s)` for
`t, s ∈ [0, 1]`. -/
theorem greensKernel_bounds_Icc {α γ δ η ζ t s : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenLowerProfile1 α γ δ η ζ t * greensKernel α γ δ η ζ s s ≤
      greensKernel α γ δ η ζ t s ∧
    greensKernel α γ δ η ζ t s ≤ greensKernel α γ δ η ζ s s := by
  obtain ⟨hδγ, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
  have htα := rpow_mem_Icc_unit hα ht
  have hsα := rpow_mem_Icc_unit hα hs
  have ht0 : 0 ≤ t ^ α := htα.1
  have hs0 : 0 ≤ s ^ α := hsα.1
  have ht1 : 0 ≤ 1 - t ^ α := sub_nonneg.mpr htα.2
  have hs1 : 0 ≤ 1 - s ^ α := sub_nonneg.mpr hsα.2
  have hdinv : 0 < 1 / slDenom α γ δ η ζ := one_div_pos.mpr hd
  rcases le_total s t with hst | hts
  · have hstα : s ^ α ≤ t ^ α := Real.rpow_le_rpow hs.1 hst hα.le
    rw [greensKernel_of_le hst, greensKernel_diag]
    have hA : 0 ≤ δ + (γ / α) * s ^ α := by positivity
    have hnum_t : 0 ≤ α * ζ + η * (1 - t ^ α) := by positivity
    have hnum_s : 0 ≤ α * ζ + η * (1 - s ^ α) := by positivity
    have hnum_le : α * ζ + η * (1 - s ^ α) ≤ α * ζ + η := by nlinarith [hsα.1]
    refine ⟨?_, ?_⟩
    · have hg1 : greenLowerProfile1 α γ δ η ζ t ≤
          (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) := min_le_right _ _
      have hGdiag : 0 ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
          (ζ + (η / α) * (1 - s ^ α)) := by positivity
      calc greenLowerProfile1 α γ δ η ζ t *
            ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)))
          ≤ ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) *
              ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
                (ζ + (η / α) * (1 - s ^ α))) :=
            mul_le_mul_of_nonneg_right hg1 hGdiag
        _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) *
                ((α * ζ + η * (1 - s ^ α)) / α)) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) * ((α * ζ + η) / α)) := by
            have hfac : 0 ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) := by positivity
            have hquot : 0 ≤ (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) := by positivity
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hα.le) hquot) hfac
        _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (ζ + (η / α) * (1 - t ^ α)) := by
            field_simp [hα.ne', hζη.ne']
    · have : ζ + (η / α) * (1 - t ^ α) ≤ ζ + (η / α) * (1 - s ^ α) := by
        have : 0 ≤ η / α := div_nonneg hη hα.le
        nlinarith
      exact mul_le_mul_of_nonneg_left this (mul_nonneg hdinv.le hA)
  · have htsα : t ^ α ≤ s ^ α := Real.rpow_le_rpow ht.1 hts hα.le
    rw [greensKernel_of_ge hts, greensKernel_diag]
    have hB : 0 ≤ ζ + (η / α) * (1 - s ^ α) := by positivity
    have hnum_t : 0 ≤ α * δ + γ * t ^ α := by positivity
    have hnum_s : 0 ≤ α * δ + γ * s ^ α := by positivity
    have hnum_le : α * δ + γ * s ^ α ≤ α * δ + γ := by nlinarith [hsα.2]
    refine ⟨?_, ?_⟩
    · have hg1 : greenLowerProfile1 α γ δ η ζ t ≤
          (α * δ + γ * t ^ α) / (α * δ + γ) := min_le_left _ _
      have hGdiag : 0 ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
          (ζ + (η / α) * (1 - s ^ α)) := by positivity
      calc greenLowerProfile1 α γ δ η ζ t *
            ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)))
          ≤ ((α * δ + γ * t ^ α) / (α * δ + γ)) *
              ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
                (ζ + (η / α) * (1 - s ^ α))) :=
            mul_le_mul_of_nonneg_right hg1 hGdiag
        _ = (1 / slDenom α γ δ η ζ) *
              (((α * δ + γ * t ^ α) / (α * δ + γ)) * ((α * δ + γ * s ^ α) / α)) *
              (ζ + (η / α) * (1 - s ^ α)) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) *
              (((α * δ + γ * t ^ α) / (α * δ + γ)) * ((α * δ + γ) / α)) *
              (ζ + (η / α) * (1 - s ^ α)) := by
            have hquot : 0 ≤ (α * δ + γ * t ^ α) / (α * δ + γ) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hα.le) hquot)
                hdinv.le) hB
        _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
              (ζ + (η / α) * (1 - s ^ α)) := by
            field_simp [hα.ne', hδγ.ne']
    · have : δ + (γ / α) * t ^ α ≤ δ + (γ / α) * s ^ α := by
        have : 0 ≤ γ / α := div_nonneg hγ hα.le
        nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hdinv.le) hB

/-- Strict interior lower bound `g₁(t) G(s, s) < G(t, s)` for `t, s ∈ (0, 1)`. -/
theorem greensKernel_strict_lower_Ioo {α γ δ η ζ t s : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    greenLowerProfile1 α γ δ η ζ t * greensKernel α γ δ η ζ s s <
      greensKernel α γ δ η ζ t s := by
  obtain ⟨hδγ, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
  have htα := rpow_mem_Ioo_unit hα ht
  have hsα := rpow_mem_Ioo_unit hα hs
  have ht0 : 0 ≤ t ^ α := htα.1.le
  have hs0 : 0 ≤ s ^ α := hsα.1.le
  have ht1 : 0 < 1 - t ^ α := sub_pos.mpr htα.2
  have hs1 : 0 < 1 - s ^ α := sub_pos.mpr hsα.2
  have ht1' : 0 ≤ 1 - t ^ α := ht1.le
  have hs1' : 0 ≤ 1 - s ^ α := hs1.le
  have hdinv : 0 < 1 / slDenom α γ δ η ζ := one_div_pos.mpr hd
  have hg1_nonneg : 0 ≤ greenLowerProfile1 α γ δ η ζ t :=
    le_min (by positivity) (by positivity)
  have hGdiag_nonneg : 0 ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
      (ζ + (η / α) * (1 - s ^ α)) := by positivity
  rcases le_total s t with hst | hts
  · rw [greensKernel_of_le hst, greensKernel_diag]
    have hA : 0 < δ + (γ / α) * s ^ α := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hδ_pos : 0 < δ := by nlinarith
        simp [hδ_pos]
      · have : 0 < (γ / α) * s ^ α := mul_pos (div_pos hγ_pos hα) hsα.1
        linarith
    have hnum_t : 0 < α * ζ + η * (1 - t ^ α) := by
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hζ_pos : 0 < ζ := by nlinarith
        positivity
      · have : 0 < η * (1 - t ^ α) := mul_pos hη_pos ht1
        positivity
    have hcore : greenLowerProfile1 α γ δ η ζ t *
        ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α))) <
        ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) *
          ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * ((α * ζ + η) / α)) := by
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hγ_pos : 0 < γ := by
          have : 0 < γ * ζ := by simpa [slDenom] using hd
          exact pos_of_mul_pos_left this hζ
        have hζ_pos : 0 < ζ := by nlinarith
        have hlt1 : (α * δ + γ * t ^ α) / (α * δ + γ) < 1 := by
          rw [div_lt_one hδγ]
          nlinarith [htα.2]
        have hg1_lt : greenLowerProfile1 α γ δ 0 ζ t <
            (α * ζ + 0 * (1 - t ^ α)) / (α * ζ + 0) := by
          have hr : (α * ζ + 0 * (1 - t ^ α)) / (α * ζ + 0) = 1 := by
            simp [(mul_pos hα hζ_pos).ne']
          rw [hr]
          exact lt_of_le_of_lt (min_le_left _ _) hlt1
        have hsub_eq : ζ + (0 / α) * (1 - s ^ α) = ζ := by simp
        have hright_eq : (α * ζ + 0) / α = ζ := by simp [mul_div_cancel_left₀ _ hα.ne']
        have hle2 : (1 / slDenom α γ δ 0 ζ) * (δ + (γ / α) * s ^ α) *
            (ζ + (0 / α) * (1 - s ^ α)) ≤
            (1 / slDenom α γ δ 0 ζ) * (δ + (γ / α) * s ^ α) * ((α * ζ + 0) / α) := by
          rw [hsub_eq, hright_eq]
        have hGdiag' : 0 < (1 / slDenom α γ δ 0 ζ) * (δ + (γ / α) * s ^ α) *
            ((α * ζ + 0) / α) := by
          rw [hright_eq]
          exact mul_pos (mul_pos hdinv hA) hζ_pos
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hg1_lt hle2 hg1_nonneg hGdiag'
      · have hg1_le : greenLowerProfile1 α γ δ η ζ t ≤
            (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) := min_le_right _ _
        have hlt2 : (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
            (ζ + (η / α) * (1 - s ^ α)) <
            (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * ((α * ζ + η) / α) := by
          have hsub : ζ + (η / α) * (1 - s ^ α) < (α * ζ + η) / α := by
            have : (α * ζ + η) / α = ζ + η / α := by field_simp [hα.ne']
            rw [this]
            have : 0 < η / α := div_pos hη_pos hα
            nlinarith [hsα.1]
          exact mul_lt_mul_of_pos_left hsub (mul_pos hdinv hA)
        have hf1_pos : 0 < (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) := div_pos hnum_t hζη
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hg1_le hlt2 hGdiag_nonneg hf1_pos
    calc greenLowerProfile1 α γ δ η ζ t *
          ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)))
        < ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) *
            ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * ((α * ζ + η) / α)) := hcore
      _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
            (ζ + (η / α) * (1 - t ^ α)) := by
          field_simp [hα.ne', hζη.ne']
  · rw [greensKernel_of_ge hts, greensKernel_diag]
    have hB : 0 < ζ + (η / α) * (1 - s ^ α) := by
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hζ_pos : 0 < ζ := by nlinarith
        simp [hζ_pos]
      · have : 0 < (η / α) * (1 - s ^ α) := mul_pos (div_pos hη_pos hα) hs1
        linarith
    have hnum_t : 0 < α * δ + γ * t ^ α := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hδ_pos : 0 < δ := by nlinarith
        positivity
      · have : 0 < γ * t ^ α := mul_pos hγ_pos htα.1
        positivity
    have hcore : greenLowerProfile1 α γ δ η ζ t *
        ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α))) <
        ((α * δ + γ * t ^ α) / (α * δ + γ)) *
          ((1 / slDenom α γ δ η ζ) * ((α * δ + γ) / α) * (ζ + (η / α) * (1 - s ^ α))) := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hη_pos : 0 < η := by
          have : 0 < η * δ := by simpa [slDenom] using hd
          exact pos_of_mul_pos_left this hδ
        have hδ_pos : 0 < δ := by nlinarith
        have hlt2 : (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) < 1 := by
          rw [div_lt_one hζη]
          nlinarith [htα.1]
        have hg1_lt : greenLowerProfile1 α 0 δ η ζ t < (α * δ + 0 * t ^ α) / (α * δ + 0) := by
          have hl : (α * δ + 0 * t ^ α) / (α * δ + 0) = 1 := by
            simp [(mul_pos hα hδ_pos).ne']
          rw [hl]
          exact lt_of_le_of_lt (min_le_right _ _) hlt2
        have hsub_eq : δ + (0 / α) * s ^ α = δ := by simp
        have hright_eq : (α * δ + 0) / α = δ := by simp [mul_div_cancel_left₀ _ hα.ne']
        have hle2 : (1 / slDenom α 0 δ η ζ) * (δ + (0 / α) * s ^ α) *
            (ζ + (η / α) * (1 - s ^ α)) ≤
            (1 / slDenom α 0 δ η ζ) * ((α * δ + 0) / α) * (ζ + (η / α) * (1 - s ^ α)) := by
          rw [hsub_eq, hright_eq]
        have hGdiag' : 0 < (1 / slDenom α 0 δ η ζ) * ((α * δ + 0) / α) *
            (ζ + (η / α) * (1 - s ^ α)) := by
          rw [hright_eq]
          exact mul_pos (mul_pos hdinv hδ_pos) hB
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hg1_lt hle2 hg1_nonneg hGdiag'
      · have hg1_le : greenLowerProfile1 α γ δ η ζ t ≤
            (α * δ + γ * t ^ α) / (α * δ + γ) := min_le_left _ _
        have hlt2 : (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
            (ζ + (η / α) * (1 - s ^ α)) <
            (1 / slDenom α γ δ η ζ) * ((α * δ + γ) / α) * (ζ + (η / α) * (1 - s ^ α)) := by
          have hsub : δ + (γ / α) * s ^ α < (α * δ + γ) / α := by
            have : (α * δ + γ) / α = δ + γ / α := by field_simp [hα.ne']
            rw [this]
            have : 0 < γ / α := div_pos hγ_pos hα
            nlinarith [hsα.2]
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsub hdinv) hB
        have hf1_pos : 0 < (α * δ + γ * t ^ α) / (α * δ + γ) := div_pos hnum_t hδγ
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hg1_le hlt2 hGdiag_nonneg hf1_pos
    calc greenLowerProfile1 α γ δ η ζ t *
          ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)))
        < ((α * δ + γ * t ^ α) / (α * δ + γ)) *
            ((1 / slDenom α γ δ η ζ) * ((α * δ + γ) / α) * (ζ + (η / α) * (1 - s ^ α))) := hcore
      _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
            (ζ + (η / α) * (1 - s ^ α)) := by
          field_simp [hα.ne', hδγ.ne']

/-! ### Split Point and Interior Bounds on `[1 / n, 1 - 1 / n]` -/

/-- The split point `r ∈ (1 / n, 1 - 1 / n]` balancing the two boundary-endpoint branches of
`G(t, s)` over `t ∈ [1 / n, 1 - 1 / n]`. -/
@[expose] noncomputable def greenSplitPoint (α γ δ η ζ : ℝ) (n : ℕ) : ℝ :=
  (((α * γ * ζ + γ * η + α * δ * η * ((n : ℝ) - 1) ^ α) /
    ((α * δ * η + α * γ * ζ + γ * η) * (n : ℝ) ^ α -
      γ * η * ((n : ℝ) - 1) ^ α + γ * η))) ^ (1 / α)

theorem greenSplitPoint_def :
    greenSplitPoint = fun α γ δ η ζ (n : ℕ) ↦
      (((α * γ * ζ + γ * η + α * δ * η * ((n : ℝ) - 1) ^ α) /
        ((α * δ * η + α * γ * ζ + γ * η) * (n : ℝ) ^ α -
          γ * η * ((n : ℝ) - 1) ^ α + γ * η))) ^ (1 / α) :=
  rfl

@[simp, grind =]
theorem greenSplitPoint_apply (α γ δ η ζ : ℝ) (n : ℕ) :
    greenSplitPoint α γ δ η ζ n =
      (((α * γ * ζ + γ * η + α * δ * η * ((n : ℝ) - 1) ^ α) /
        ((α * δ * η + α * γ * ζ + γ * η) * (n : ℝ) ^ α -
          γ * η * ((n : ℝ) - 1) ^ α + γ * η))) ^ (1 / α) :=
  rfl

private lemma greenSplitPoint_algebra {α γ δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) :
    ∃ rα : ℝ,
      0 ≤ rα ∧
      greenSplitPoint α γ δ η ζ n = rα ^ (1 / α) ∧
      (greenSplitPoint α γ δ η ζ n) ^ α = rα ∧
      (1 / (n : ℝ)) ^ α ≤ rα ∧
      (0 < η → (1 / (n : ℝ)) ^ α < rα) ∧
      rα ≤ (1 - 1 / (n : ℝ)) ^ α ∧
      ∀ x : ℝ,
        (α * δ + γ * x) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) ≤
          (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - x)) ↔
        x ≤ rα := by
  let num := α * γ * ζ + γ * η + α * δ * η * ((n : ℝ) - 1) ^ α
  let den := (α * δ * η + α * γ * ζ + γ * η) * (n : ℝ) ^ α -
    γ * η * ((n : ℝ) - 1) ^ α + γ * η
  refine ⟨num / den, ?_⟩
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnα_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hnm1α_pos : 0 < ((n : ℝ) - 1) ^ α := Real.rpow_pos_of_pos hnm1_pos α
  have hnm1_lt_n : ((n : ℝ) - 1) ^ α < (n : ℝ) ^ α :=
    Real.rpow_lt_rpow hnm1_pos.le (by linarith) hα
  have hden_pos : 0 < den := by
    have h1 : 0 ≤ (α * δ * η + α * γ * ζ) * (n : ℝ) ^ α := by positivity
    have h2 : 0 ≤ γ * η * ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) := by
      have : 0 ≤ (n : ℝ) ^ α - ((n : ℝ) - 1) ^ α := sub_nonneg.mpr hnm1_lt_n.le
      positivity
    have h3 : 0 ≤ γ * η := by positivity
    have hsum : 0 < (α * δ * η + α * γ * ζ) * (n : ℝ) ^ α +
        γ * η * ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) + γ * η := by
      by_contra! hle
      have h10 : (α * δ * η + α * γ * ζ) * (n : ℝ) ^ α = 0 := by linarith
      have h30 : γ * η = 0 := by linarith
      have h10' : α * δ * η + α * γ * ζ = 0 :=
        (mul_eq_zero.mp h10).resolve_right hnα_pos.ne'
      have hαd : α * slDenom α γ δ η ζ = α * δ * η + α * γ * ζ + γ * η := by
        simp only [slDenom_apply]
        field_simp [hα.ne']
      have hαd_pos : 0 < α * slDenom α γ δ η ζ := mul_pos hα hd
      linarith
    have heq : den = (α * δ * η + α * γ * ζ) * (n : ℝ) ^ α +
        γ * η * ((n : ℝ) ^ α - ((n : ℝ) - 1) ^ α) + γ * η := by
      dsimp only [den]
      ring
    linarith
  have hnum_nonneg : 0 ≤ num := by
    dsimp only [num]
    positivity
  have hrα_nonneg : 0 ≤ num / den := div_nonneg hnum_nonneg hden_pos.le
  have hrpow_eq : (greenSplitPoint α γ δ η ζ n) ^ α = num / den := by
    rw [greenSplitPoint_apply, ← Real.rpow_mul hrα_nonneg,
      one_div_mul_cancel hα.ne', Real.rpow_one]
  have hlo_eq : (1 / (n : ℝ)) ^ α = 1 / (n : ℝ) ^ α := by
    rw [Real.div_rpow zero_le_one hn_pos.le, Real.one_rpow]
  have hhi_eq : (1 - 1 / (n : ℝ)) ^ α = ((n : ℝ) - 1) ^ α / (n : ℝ) ^ α := by
    have : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [this, Real.div_rpow hnm1_pos.le hn_pos.le]
  have hdiff : ∀ x : ℝ,
      (α * δ + γ * x) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) -
        (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - x)) =
      (den / (n : ℝ) ^ α) * (x - num / den) := by
    intro x
    rw [hlo_eq, hhi_eq]
    have hstep1 : (α * δ + γ * x) * (α * ζ + η * (1 - ((n : ℝ) - 1) ^ α / (n : ℝ) ^ α)) -
        (α * δ + γ * (1 / (n : ℝ) ^ α)) * (α * ζ + η * (1 - x)) =
        (den * x - num) / (n : ℝ) ^ α := by
      dsimp only [num, den]
      field_simp [hnα_pos.ne']
      ring_nf
    rw [hstep1]
    field_simp [hnα_pos.ne', hden_pos.ne']
  have hiff : ∀ x : ℝ,
      (α * δ + γ * x) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) ≤
        (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - x)) ↔
      x ≤ num / den := by
    intro x
    rw [← sub_nonpos, hdiff x]
    have hcoeff : 0 < den / (n : ℝ) ^ α := div_pos hden_pos hnα_pos
    constructor
    · intro h
      have : x - num / den ≤ 0 := nonpos_of_mul_nonpos_right h hcoeff
      linarith
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff.le (sub_nonpos.mpr h)
  obtain ⟨hδγ, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
  have h1_lt_nm1 : (1 : ℝ) < ((n : ℝ) - 1) ^ α := by
    calc (1 : ℝ) = (1 : ℝ) ^ α := (Real.one_rpow α).symm
      _ < ((n : ℝ) - 1) ^ α := Real.rpow_lt_rpow zero_le_one (by linarith) hα
  have hlo_lt_hi : (1 / (n : ℝ)) ^ α < (1 - 1 / (n : ℝ)) ^ α := by
    rw [hlo_eq, hhi_eq]
    exact div_lt_div_of_pos_right h1_lt_nm1 hnα_pos
  have hhi_lt_one : (1 - 1 / (n : ℝ)) ^ α < 1 := by
    rw [hhi_eq, div_lt_one hnα_pos]
    exact hnm1_lt_n
  have hlo_le : (1 / (n : ℝ)) ^ α ≤ num / den := by
    rw [← hiff]
    have hA : 0 ≤ α * δ + γ * (1 / (n : ℝ)) ^ α := by
      have : 0 ≤ (1 / (n : ℝ)) ^ α := Real.rpow_nonneg (by positivity) α
      positivity
    have hB_le : α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α) ≤
        α * ζ + η * (1 - (1 / (n : ℝ)) ^ α) := by nlinarith [hlo_lt_hi]
    exact mul_le_mul_of_nonneg_left hB_le hA
  have hlo_lt : 0 < η → (1 / (n : ℝ)) ^ α < num / den := by
    intro hη_pos
    have hdiff_lo := hdiff ((1 / (n : ℝ)) ^ α)
    have hA_pos : 0 < α * δ + γ * (1 / (n : ℝ)) ^ α := by
      have h1nα : 0 < (1 / (n : ℝ)) ^ α := Real.rpow_pos_of_pos (by positivity) α
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hδ_pos : 0 < δ := by nlinarith
        positivity
      · have : 0 < γ * (1 / (n : ℝ)) ^ α := mul_pos hγ_pos h1nα
        positivity
    have hB_lt : α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α) <
        α * ζ + η * (1 - (1 / (n : ℝ)) ^ α) := by nlinarith [hlo_lt_hi]
    have hstrict : (α * δ + γ * (1 / (n : ℝ)) ^ α) *
        (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) -
        (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - (1 / (n : ℝ)) ^ α)) < 0 :=
      sub_neg.mpr (mul_lt_mul_of_pos_left hB_lt hA_pos)
    rw [hdiff_lo] at hstrict
    have hcoeff : 0 < den / (n : ℝ) ^ α := div_pos hden_pos hnα_pos
    have : (1 / (n : ℝ)) ^ α - num / den < 0 := neg_of_mul_neg_right hstrict hcoeff.le
    linarith
  have hhi_le : num / den ≤ (1 - 1 / (n : ℝ)) ^ α := by
    have hdiff_hi := hdiff ((1 - 1 / (n : ℝ)) ^ α)
    have hB : 0 ≤ α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α) := by
      have : 0 ≤ 1 - (1 - 1 / (n : ℝ)) ^ α := sub_nonneg.mpr hhi_lt_one.le
      positivity
    have hA_le : α * δ + γ * (1 / (n : ℝ)) ^ α ≤ α * δ + γ * (1 - 1 / (n : ℝ)) ^ α := by
      nlinarith [hlo_lt_hi]
    have hle : 0 ≤ (α * δ + γ * (1 - 1 / (n : ℝ)) ^ α) *
        (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) -
        (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right hA_le hB)
    rw [hdiff_hi] at hle
    have hcoeff : 0 < den / (n : ℝ) ^ α := div_pos hden_pos hnα_pos
    have : 0 ≤ (1 - 1 / (n : ℝ)) ^ α - num / den := nonneg_of_mul_nonneg_right hle hcoeff
    linarith
  exact ⟨hrα_nonneg, rfl, hrpow_eq, hlo_le, hlo_lt, hhi_le, hiff⟩

/-- For `n ≥ 3`, `greenSplitPoint α γ δ η ζ n` lies in `[1 / n, 1 - 1 / n]`. -/
theorem greenSplitPoint_mem_Icc {α γ δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) :
    greenSplitPoint α γ δ η ζ n ∈ Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) := by
  obtain ⟨rα, hrα_nonneg, hr_eq, _, hlo, _, hhi, _⟩ :=
    greenSplitPoint_algebra hα hγ hδ hη hζ hd hn
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have h1n_sub_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hinvα : 0 < 1 / α := one_div_pos.mpr hα
  have h1nα_nonneg : 0 ≤ (1 / (n : ℝ)) ^ α := Real.rpow_nonneg h1n_nonneg α
  rw [hr_eq]
  refine ⟨?_, ?_⟩
  · calc 1 / (n : ℝ) = ((1 / (n : ℝ)) ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul h1n_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one]
      _ ≤ rα ^ (1 / α) := Real.rpow_le_rpow h1nα_nonneg hlo hinvα.le
  · calc rα ^ (1 / α) ≤ ((1 - 1 / (n : ℝ)) ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow hrα_nonneg hhi hinvα.le
      _ = 1 - 1 / (n : ℝ) := by
          rw [← Real.rpow_mul h1n_sub_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- When additionally `0 < η`, `greenSplitPoint α γ δ η ζ n` lies in `(1 / n, 1 - 1 / n]`. -/
theorem greenSplitPoint_mem_Ioc_of_eta_pos {α γ δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 < η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) :
    greenSplitPoint α γ δ η ζ n ∈ Ioc (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) := by
  have hmem := greenSplitPoint_mem_Icc hα hγ hδ hη.le hζ hd hn
  obtain ⟨rα, _, hr_eq, _, _, hlo_lt, _, _⟩ :=
    greenSplitPoint_algebra hα hγ hδ hη.le hζ hd hn
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have hinvα : 0 < 1 / α := one_div_pos.mpr hα
  refine ⟨?_, hmem.2⟩
  rw [hr_eq]
  calc 1 / (n : ℝ) = ((1 / (n : ℝ)) ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul h1n_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one]
    _ < rα ^ (1 / α) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg h1n_nonneg α) (hlo_lt hη) hinvα

/-- When `γ = 0`, `greenSplitPoint α 0 δ η ζ n` equals `1 - 1 / n`. -/
theorem greenSplitPoint_eq_of_gamma_zero {α δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hd : 0 < slDenom α 0 δ η ζ) (hn : 3 ≤ n) :
    greenSplitPoint α 0 δ η ζ n = 1 - 1 / (n : ℝ) := by
  have hηδ : 0 < η * δ := by simpa [slDenom] using hd
  have hη : η ≠ 0 := left_ne_zero_of_mul hηδ.ne'
  have hδ : δ ≠ 0 := right_ne_zero_of_mul hηδ.ne'
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1n_sub_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    linarith
  have hprod_ne : α * δ * η ≠ 0 := mul_ne_zero (mul_ne_zero hα.ne' hδ) hη
  have hquot : (α * 0 * ζ + 0 * η + α * δ * η * ((n : ℝ) - 1) ^ α) /
      ((α * δ * η + α * 0 * ζ + 0 * η) * (n : ℝ) ^ α -
        0 * η * ((n : ℝ) - 1) ^ α + 0 * η) =
      (1 - 1 / (n : ℝ)) ^ α := by
    have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [h1, Real.div_rpow hnm1_pos.le hn_pos.le]
    ring_nf
    field_simp [hprod_ne]
  rw [greenSplitPoint_apply, hquot, ← Real.rpow_mul h1n_sub_nonneg,
    mul_one_div_cancel hα.ne', Real.rpow_one]

/-- The piecewise `s`-dependent lower multiplier `g₂(s)` on `[1 / n, 1 - 1 / n]`. -/
@[expose] noncomputable def greenGeneralBound (α γ δ η ζ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if s ≤ greenSplitPoint α γ δ η ζ n then
    (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η * (1 - s ^ α))
  else
    (α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ * s ^ α)

theorem greenGeneralBound_def :
    greenGeneralBound = fun α γ δ η ζ n s ↦
      if s ≤ greenSplitPoint α γ δ η ζ n then
        (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η * (1 - s ^ α))
      else
        (α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ * s ^ α) :=
  rfl

@[simp, grind =]
theorem greenGeneralBound_apply (α γ δ η ζ : ℝ) (n : ℕ) (s : ℝ) :
    greenGeneralBound α γ δ η ζ n s =
      if s ≤ greenSplitPoint α γ δ η ζ n then
        (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η * (1 - s ^ α))
      else
        (α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ * s ^ α) :=
  rfl

/-- Evaluation of `greenGeneralBound` on `[0, r]`. -/
theorem greenGeneralBound_of_le {α γ δ η ζ : ℝ} {n : ℕ} {s : ℝ}
    (hs : s ≤ greenSplitPoint α γ δ η ζ n) :
    greenGeneralBound α γ δ η ζ n s =
      (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η * (1 - s ^ α)) := by
  simp only [greenGeneralBound, ite_eq_left_iff]
  intro hn
  exact absurd hs hn

/-- Evaluation of `greenGeneralBound` on `(r, 1]`. -/
theorem greenGeneralBound_of_gt {α γ δ η ζ : ℝ} {n : ℕ} {s : ℝ}
    (hs : greenSplitPoint α γ δ η ζ n < s) :
    greenGeneralBound α γ δ η ζ n s =
      (α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ * s ^ α) := by
  simp only [greenGeneralBound, ite_eq_right_iff]
  intro hp
  exact absurd hs (not_lt_of_ge hp)

/-- The uniform constant lower multiplier `g₃` for `G(t, s)` on `[1 / n, 1 - 1 / n]`. -/
@[expose] noncomputable def greenConstBound (α γ δ η ζ : ℝ) (n : ℕ) : ℝ :=
  min ((α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η))
    ((α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ))

theorem greenConstBound_def :
    greenConstBound = fun α γ δ η ζ (n : ℕ) ↦
      min ((α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η))
        ((α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ)) :=
  rfl

@[simp, grind =]
theorem greenConstBound_apply (α γ δ η ζ : ℝ) (n : ℕ) :
    greenConstBound α γ δ η ζ n =
      min ((α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η))
        ((α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ)) :=
  rfl

private lemma unit_grid_bounds {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : 3 ≤ n) :
    (0 : ℝ) < (n : ℝ) ∧ 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 ∧
      0 < 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) < 1 ∧
      0 < (1 / (n : ℝ)) ^ α ∧ (1 - 1 / (n : ℝ)) ^ α < 1 := by
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1n_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have h1n_lt_one : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; linarith
  have h1n_sub_pos : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr h1n_lt_one
  have h1n_sub_lt_one : 1 - 1 / (n : ℝ) < 1 := by linarith
  have h1nα_pos : 0 < (1 / (n : ℝ)) ^ α := Real.rpow_pos_of_pos h1n_pos α
  have hhiα_lt_one : (1 - 1 / (n : ℝ)) ^ α < 1 := by
    calc (1 - 1 / (n : ℝ)) ^ α < (1 : ℝ) ^ α :=
          Real.rpow_lt_rpow h1n_sub_pos.le h1n_sub_lt_one hα
      _ = 1 := Real.one_rpow α
  exact ⟨hn_pos, h1n_pos, h1n_lt_one, h1n_sub_pos, h1n_sub_lt_one, h1nα_pos, hhiα_lt_one⟩

/-- Strict positivity of `greenConstBound α γ δ η ζ n` for `n ≥ 3`. -/
theorem greenConstBound_pos {α γ δ η ζ : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) :
    0 < greenConstBound α γ δ η ζ n := by
  obtain ⟨hδγ, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
  obtain ⟨_, _, _, _, _, h1nα_pos, hhiα_lt_one⟩ := unit_grid_bounds hα hn
  rw [greenConstBound_apply, lt_min_iff]
  refine ⟨div_pos ?_ hζη, div_pos ?_ hδγ⟩
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · have hζ_pos : 0 < ζ := by nlinarith
      positivity
    · have : 0 < η * (1 - (1 - 1 / (n : ℝ)) ^ α) :=
        mul_pos hη_pos (sub_pos.mpr hhiα_lt_one)
      positivity
  · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hδ_pos : 0 < δ := by nlinarith
      positivity
    · have : 0 < γ * (1 / (n : ℝ)) ^ α := mul_pos hγ_pos h1nα_pos
      positivity

/-- Pointwise comparison `greenConstBound α γ δ η ζ n ≤ greenGeneralBound α γ δ η ζ n s`
for `s ∈ [0, 1]`. -/
theorem greenConstBound_le_greenGeneralBound {α γ δ η ζ s : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenConstBound α γ δ η ζ n ≤ greenGeneralBound α γ δ η ζ n s := by
  obtain ⟨hδγ, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
  have hr_mem := greenSplitPoint_mem_Icc hα hγ hδ hη hζ hd hn
  have hsα := rpow_mem_Icc_unit hα hs
  obtain ⟨_, h1n_pos, _, _, h1n_sub_lt_one, h1nα_pos, hhiα_lt_one⟩ := unit_grid_bounds hα hn
  rcases le_or_gt s (greenSplitPoint α γ δ η ζ n) with hsr | hrs
  · rw [greenGeneralBound_of_le hsr]
    have hs_lt_one : s < 1 := lt_of_le_of_lt (hsr.trans hr_mem.2) h1n_sub_lt_one
    have hsα_lt_one : s ^ α < 1 := by
      calc s ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow hs.1 hs_lt_one hα
        _ = 1 := Real.one_rpow α
    have hden_pos : 0 < α * ζ + η * (1 - s ^ α) := by
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hζ_pos : 0 < ζ := by nlinarith
        positivity
      · have : 0 < η * (1 - s ^ α) := mul_pos hη_pos (sub_pos.mpr hsα_lt_one)
        positivity
    have hnum_nonneg : 0 ≤ α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α) := by
      have : 0 ≤ 1 - (1 - 1 / (n : ℝ)) ^ α := sub_nonneg.mpr hhiα_lt_one.le
      positivity
    have hden_le : α * ζ + η * (1 - s ^ α) ≤ α * ζ + η := by nlinarith [hsα.1]
    exact le_trans (min_le_left _ _) (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le)
  · rw [greenGeneralBound_of_gt hrs]
    have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le h1n_pos hr_mem.1) hrs.le
    have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
    have hden_pos : 0 < α * δ + γ * s ^ α := by
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hδ_pos : 0 < δ := by nlinarith
        positivity
      · have : 0 < γ * s ^ α := mul_pos hγ_pos hsα_pos
        positivity
    have hnum_nonneg : 0 ≤ α * δ + γ * (1 / (n : ℝ)) ^ α := by positivity
    have hden_le : α * δ + γ * s ^ α ≤ α * δ + γ := by nlinarith [hsα.2]
    exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le)

/-- Interior lower bound `g₂(s) G(s, s) ≤ G(t, s)` for `s ∈ [0, 1]` and
`t ∈ [1 / n, 1 - 1 / n]`. -/
theorem greenGeneralBound_mul_diag_le_greensKernel {α γ δ η ζ t s : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n)
    (ht : t ∈ Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenGeneralBound α γ δ η ζ n s * greensKernel α γ δ η ζ s s ≤
      greensKernel α γ δ η ζ t s := by
  obtain ⟨rα, _, _, hrpow, _, _, _, hiff⟩ :=
    greenSplitPoint_algebra hα hγ hδ hη hζ hd hn
  have hr_mem := greenSplitPoint_mem_Icc hα hγ hδ hη hζ hd hn
  have hsα := rpow_mem_Icc_unit hα hs
  have hs0 : 0 ≤ s ^ α := hsα.1
  have hs1 : 0 ≤ 1 - s ^ α := sub_nonneg.mpr hsα.2
  obtain ⟨_, h1n_pos, _, _, h1n_sub_lt_one, h1nα_pos, hhiα_lt_one⟩ := unit_grid_bounds hα hn
  have ht_ge0 : 0 ≤ t := le_trans h1n_pos.le ht.1
  have ht_le1 : t ≤ 1 := le_trans ht.2 h1n_sub_lt_one.le
  have htα := rpow_mem_Icc_unit hα ⟨ht_ge0, ht_le1⟩
  have h1nα_nonneg : 0 ≤ (1 / (n : ℝ)) ^ α := h1nα_pos.le
  have hhi1 : 0 ≤ 1 - (1 - 1 / (n : ℝ)) ^ α := sub_nonneg.mpr hhiα_lt_one.le
  have hdinv : 0 < 1 / slDenom α γ δ η ζ := one_div_pos.mpr hd
  rcases le_or_gt s (greenSplitPoint α γ δ η ζ n) with hsr | hrs
  · rw [greenGeneralBound_of_le hsr, greensKernel_diag]
    have hs_lt_one : s < 1 := lt_of_le_of_lt (hsr.trans hr_mem.2) h1n_sub_lt_one
    have hsα_lt_one : s ^ α < 1 := by
      calc s ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow hs.1 hs_lt_one hα
        _ = 1 := Real.one_rpow α
    have hden_ne : α * ζ + η * (1 - s ^ α) ≠ 0 := by
      obtain ⟨_, hζη⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
      rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hζ_pos : 0 < ζ := by nlinarith
        positivity
      · have : 0 < η * (1 - s ^ α) := mul_pos hη_pos (sub_pos.mpr hsα_lt_one)
        positivity
    have hsimp : ((α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) / (α * ζ + η * (1 - s ^ α))) *
        ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α))) =
        (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
          (ζ + (η / α) * (1 - (1 - 1 / (n : ℝ)) ^ α)) := by
      field_simp [hα.ne', hden_ne]
    rw [hsimp]
    rcases le_total s t with hst | hts
    · rw [greensKernel_of_le hst]
      have ht_le_hi : t ^ α ≤ (1 - 1 / (n : ℝ)) ^ α := Real.rpow_le_rpow ht_ge0 ht.2 hα.le
      have hA : 0 ≤ δ + (γ / α) * s ^ α := by positivity
      have hB : ζ + (η / α) * (1 - (1 - 1 / (n : ℝ)) ^ α) ≤
          ζ + (η / α) * (1 - t ^ α) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left ht_le_hi 1) (div_nonneg hη hα.le)) ζ
      exact mul_le_mul_of_nonneg_left hB (mul_nonneg hdinv.le hA)
    · rw [greensKernel_of_ge hts]
      have hsα_le_r : s ^ α ≤ greenSplitPoint α γ δ η ζ n ^ α :=
        Real.rpow_le_rpow hs.1 hsr hα.le
      rw [hrpow] at hsα_le_r
      have hcross := (hiff (s ^ α)).mpr hsα_le_r
      have h1n_le_t : (1 / (n : ℝ)) ^ α ≤ t ^ α := Real.rpow_le_rpow h1n_pos.le ht.1 hα.le
      have hB_s : 0 ≤ α * ζ + η * (1 - s ^ α) := by positivity
      calc (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
            (ζ + (η / α) * (1 - (1 - 1 / (n : ℝ)) ^ α))
          = (1 / slDenom α γ δ η ζ) * (1 / (α * α)) *
              ((α * δ + γ * s ^ α) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α))) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) * (1 / (α * α)) *
              ((α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - s ^ α))) := by
            exact mul_le_mul_of_nonneg_left hcross (by positivity)
        _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * (1 / (n : ℝ)) ^ α) *
              (ζ + (η / α) * (1 - s ^ α)) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
              (ζ + (η / α) * (1 - s ^ α)) := by
            have hA_le : δ + (γ / α) * (1 / (n : ℝ)) ^ α ≤ δ + (γ / α) * t ^ α :=
              add_le_add_right (mul_le_mul_of_nonneg_left h1n_le_t (div_nonneg hγ hα.le)) δ
            have hBs' : 0 ≤ ζ + (η / α) * (1 - s ^ α) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le hdinv.le) hBs'
  · rw [greenGeneralBound_of_gt hrs, greensKernel_diag]
    have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le h1n_pos hr_mem.1) hrs.le
    have hsα_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
    have hden_ne : α * δ + γ * s ^ α ≠ 0 := by
      obtain ⟨hδγ, _⟩ := slDenom_pos_cases hα hγ hδ hη hζ hd
      rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hδ_pos : 0 < δ := by nlinarith
        positivity
      · have : 0 < γ * s ^ α := mul_pos hγ_pos hsα_pos
        positivity
    have hsimp : ((α * δ + γ * (1 / (n : ℝ)) ^ α) / (α * δ + γ * s ^ α)) *
        ((1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α))) =
        (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * (1 / (n : ℝ)) ^ α) *
          (ζ + (η / α) * (1 - s ^ α)) := by
      field_simp [hα.ne', hden_ne]
    rw [hsimp]
    rcases le_total t s with hts | hst
    · rw [greensKernel_of_ge hts]
      have h1n_le_t : (1 / (n : ℝ)) ^ α ≤ t ^ α := Real.rpow_le_rpow h1n_pos.le ht.1 hα.le
      have hA_le : δ + (γ / α) * (1 / (n : ℝ)) ^ α ≤ δ + (γ / α) * t ^ α :=
        add_le_add_right (mul_le_mul_of_nonneg_left h1n_le_t (div_nonneg hγ hα.le)) δ
      have hBs' : 0 ≤ ζ + (η / α) * (1 - s ^ α) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le hdinv.le) hBs'
    · rw [greensKernel_of_le hst]
      have hr_lt_sα : greenSplitPoint α γ δ η ζ n ^ α < s ^ α :=
        Real.rpow_lt_rpow (le_trans h1n_pos.le hr_mem.1) hrs hα
      rw [hrpow] at hr_lt_sα
      have hnot : ¬ s ^ α ≤ rα := not_le.mpr hr_lt_sα
      have hcross : (α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - s ^ α)) ≤
          (α * δ + γ * s ^ α) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α)) :=
        le_of_lt (not_le.mp ((hiff (s ^ α)).not.mpr hnot))
      have ht_le_hi : t ^ α ≤ (1 - 1 / (n : ℝ)) ^ α := Real.rpow_le_rpow ht_ge0 ht.2 hα.le
      calc (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * (1 / (n : ℝ)) ^ α) *
            (ζ + (η / α) * (1 - s ^ α))
          = (1 / slDenom α γ δ η ζ) * (1 / (α * α)) *
              ((α * δ + γ * (1 / (n : ℝ)) ^ α) * (α * ζ + η * (1 - s ^ α))) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) * (1 / (α * α)) *
              ((α * δ + γ * s ^ α) * (α * ζ + η * (1 - (1 - 1 / (n : ℝ)) ^ α))) := by
            exact mul_le_mul_of_nonneg_left hcross (by positivity)
        _ = (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (ζ + (η / α) * (1 - (1 - 1 / (n : ℝ)) ^ α)) := by
            field_simp [hα.ne']
        _ ≤ (1 / slDenom α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (ζ + (η / α) * (1 - t ^ α)) := by
            have hA : 0 ≤ δ + (γ / α) * s ^ α := by positivity
            have hB : ζ + (η / α) * (1 - (1 - 1 / (n : ℝ)) ^ α) ≤
                ζ + (η / α) * (1 - t ^ α) :=
              add_le_add_right
                (mul_le_mul_of_nonneg_left (sub_le_sub_left ht_le_hi 1) (div_nonneg hη hα.le)) ζ
            exact mul_le_mul_of_nonneg_left hB (mul_nonneg hdinv.le hA)

/-- Constant interior lower bound `g₃ G(s, s) ≤ G(t, s)` for `s ∈ [0, 1]` and
`t ∈ [1 / n, 1 - 1 / n]`. -/
theorem greenConstBound_mul_diag_le_greensKernel {α γ δ η ζ t s : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n)
    (ht : t ∈ Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenConstBound α γ δ η ζ n * greensKernel α γ δ η ζ s s ≤
      greensKernel α γ δ η ζ t s := by
  have hdiag : 0 ≤ greensKernel α γ δ η ζ s s :=
    greensKernel_nonneg hα hγ hδ hη hζ hd.le hs hs
  calc greenConstBound α γ δ η ζ n * greensKernel α γ δ η ζ s s
      ≤ greenGeneralBound α γ δ η ζ n s * greensKernel α γ δ η ζ s s :=
        mul_le_mul_of_nonneg_right
          (greenConstBound_le_greenGeneralBound hα hγ hδ hη hζ hd hn hs) hdiag
    _ ≤ greensKernel α γ δ η ζ t s :=
        greenGeneralBound_mul_diag_le_greensKernel hα hγ hδ hη hζ hd hn ht hs

/-- Infimum formulation `g₂(s) G(s, s) ≤ inf_{t ∈ [1 / n, 1 - 1 / n]} G(t, s)`. -/
theorem greenGeneralBound_mul_diag_le_sInf_greensKernel {α γ δ η ζ s : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenGeneralBound α γ δ η ζ n s * greensKernel α γ δ η ζ s s ≤
      sInf ((fun t ↦ greensKernel α γ δ η ζ t s) '' Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) := by
  have hne : ((fun t ↦ greensKernel α γ δ η ζ t s) ''
      Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))).Nonempty := by
    have hr := greenSplitPoint_mem_Icc hα hγ hδ hη hζ hd hn
    exact ⟨greensKernel α γ δ η ζ (greenSplitPoint α γ δ η ζ n) s,
      ⟨greenSplitPoint α γ δ η ζ n, hr, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨t, ht, rfl⟩
  exact greenGeneralBound_mul_diag_le_greensKernel hα hγ hδ hη hζ hd hn ht hs

/-- Infimum formulation `g₃ G(s, s) ≤ inf_{t ∈ [1 / n, 1 - 1 / n]} G(t, s)`. -/
theorem greenConstBound_mul_diag_le_sInf_greensKernel {α γ δ η ζ s : ℝ} {n : ℕ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < slDenom α γ δ η ζ) (hn : 3 ≤ n) (hs : s ∈ Icc (0 : ℝ) 1) :
    greenConstBound α γ δ η ζ n * greensKernel α γ δ η ζ s s ≤
      sInf ((fun t ↦ greensKernel α γ δ η ζ t s) '' Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) := by
  have hdiag : 0 ≤ greensKernel α γ δ η ζ s s :=
    greensKernel_nonneg hα hγ hδ hη hζ hd.le hs hs
  calc greenConstBound α γ δ η ζ n * greensKernel α γ δ η ζ s s
      ≤ greenGeneralBound α γ δ η ζ n s * greensKernel α γ δ η ζ s s :=
        mul_le_mul_of_nonneg_right
          (greenConstBound_le_greenGeneralBound hα hγ hδ hη hζ hd hn hs) hdiag
    _ ≤ sInf ((fun t ↦ greensKernel α γ δ η ζ t s) '' Icc (1 / (n : ℝ)) (1 - 1 / (n : ℝ))) :=
        greenGeneralBound_mul_diag_le_sInf_greensKernel hα hγ hδ hη hζ hd hn hs

/-! ### Specializations and Conjugate Corollary -/

/-- For conjugate boundary conditions with `α = 1` and `n = 4`, `greenConstBound` equals `1 / 4`. -/
theorem greenConstBound_conjugate_one_four :
    greenConstBound 1 1 0 1 0 4 = 1 / 4 := by
  simp only [greenConstBound_apply]
  norm_num

/-- For right-focal boundary conditions (`γ = ζ = 1`, `δ = η = 0`), `greenConstBound` equals
`(1 / n) ^ α` for all `α ∈ (0, 1]` and `n ≥ 1`. -/
theorem greenConstBound_rightFocal {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : 1 ≤ n) :
    greenConstBound α 1 0 0 1 n = (1 / (n : ℝ)) ^ α := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1n_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have h1n_le_one : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact hn_ge
  have h1nα_le_one : (1 / (n : ℝ)) ^ α ≤ 1 := by
    calc (1 / (n : ℝ)) ^ α ≤ (1 : ℝ) ^ α := Real.rpow_le_rpow h1n_nonneg h1n_le_one hα.le
      _ = 1 := Real.one_rpow α
  simp only [greenConstBound_apply, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one, div_one]
  rw [div_self hα.ne', min_eq_right h1nα_le_one]

/-- For conjugate boundary conditions (`γ = η = 1`, `δ = ζ = 0`) and `n = 4`,
`greenConstBound α 1 0 1 0 4 = 1 - (3 / 4) ^ α` for all `α ∈ (0, 1]`. -/
theorem greenConstBound_conjugate_four {α : ℝ} (hα1 : α ≤ 1) :
    greenConstBound α 1 0 1 0 4 = 1 - (3 / 4 : ℝ) ^ α := by
  have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ α := by
    conv_lhs => rw [← Real.rpow_one (1 / 4 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
  have h34 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ α := by
    conv_lhs => rw [← Real.rpow_one (3 / 4 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
  simp only [greenConstBound_apply, mul_zero, zero_add, one_mul, div_one]
  have hnum : (1 : ℝ) - 1 / (4 : ℕ) = 3 / 4 := by norm_num
  have hnum' : (1 : ℝ) / (4 : ℕ) = 1 / 4 := by norm_num
  rw [hnum, hnum']
  exact min_eq_left (by linarith)

/-- Diagonal upper bound `conjugateGreensKernel α t s ≤ conjugateGreensKernel α s s` for
`t, s ∈ [0, 1]`. -/
theorem conjugateGreensKernel_le_diag {α t s : ℝ} (hα : 0 < α)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    conjugateGreensKernel α t s ≤ conjugateGreensKernel α s s := by
  have hd : 0 < slDenom α 1 0 1 0 := by
    simp only [slDenom_apply, mul_zero, add_zero, zero_add, one_mul]
    exact one_div_pos.mpr hα
  have h := (greensKernel_bounds_Icc hα zero_le_one le_rfl zero_le_one le_rfl hd ht hs).2
  simpa only [greensKernel_conjugate] using h

/-- Pointwise conjugate Green's kernel comparison `(1 - (3 / 4) ^ α) * G(t, s) ≤ G(t', s)` for
`α ∈ (0, 1]`, `t, s ∈ [0, 1]`, and `t' ∈ [1 / 4, 3 / 4]`. -/
theorem conjugateGreensKernel_le_inv_mul {α t s t' : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) :
    (1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α t s ≤
      conjugateGreensKernel α t' s := by
  have hd : 0 < slDenom α 1 0 1 0 := by
    simp only [slDenom_apply, mul_zero, add_zero, zero_add, one_mul]
    exact one_div_pos.mpr hα
  have ht'_n : t' ∈ Icc (1 / ((4 : ℕ) : ℝ)) (1 - 1 / ((4 : ℕ) : ℝ)) := by
    norm_num
    exact ht'
  have hconst := greenConstBound_mul_diag_le_greensKernel hα zero_le_one le_rfl
    zero_le_one le_rfl hd (by decide : 3 ≤ 4) ht'_n hs
  rw [greenConstBound_conjugate_four hα1, greensKernel_conjugate,
    greensKernel_conjugate] at hconst
  have h34_lt : (3 / 4 : ℝ) ^ α < 1 := by
    calc (3 / 4 : ℝ) ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      _ = 1 := Real.one_rpow α
  calc (1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α t s
      ≤ (1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α s s :=
        mul_le_mul_of_nonneg_left
          (conjugateGreensKernel_le_diag hα ht hs) (sub_nonneg.mpr h34_lt.le)
    _ ≤ conjugateGreensKernel α t' s := hconst

/-- Supremum of `t ↦ conjugateGreensKernel α t s` over `[0, 1]` equals its diagonal value
`conjugateGreensKernel α s s`. -/
theorem sSup_conjugateGreensKernel_eq {α s : ℝ} (hα : 0 < α) (hs : s ∈ Icc (0 : ℝ) 1) :
    sSup ((fun t ↦ conjugateGreensKernel α t s) '' Icc (0 : ℝ) 1) =
      conjugateGreensKernel α s s := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨conjugateGreensKernel α s s, ⟨s, hs, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact conjugateGreensKernel_le_diag hα ht hs
  · intro w hw
    exact ⟨conjugateGreensKernel α s s, ⟨s, hs, rfl⟩, hw⟩

/-- Extremal conjugate Green's kernel comparison on `[1 / 4, 3 / 4]`:
`sup_{t ∈ [0, 1]} G(t, s) ≤ (1 / (1 - (3 / 4) ^ α)) * inf_{t ∈ [1 / 4, 3 / 4]} G(t, s)`. -/
theorem sSup_conjugateGreensKernel_le_inv_mul_sInf {α s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    sSup ((fun t ↦ conjugateGreensKernel α t s) '' Icc (0 : ℝ) 1) ≤
      (1 / (1 - (3 / 4 : ℝ) ^ α)) *
        sInf ((fun t ↦ conjugateGreensKernel α t s) '' Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) := by
  rw [sSup_conjugateGreensKernel_eq hα hs]
  have h34_lt : (3 / 4 : ℝ) ^ α < 1 := by
    calc (3 / 4 : ℝ) ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      _ = 1 := Real.one_rpow α
  have hfac_pos : 0 < 1 - (3 / 4 : ℝ) ^ α := sub_pos.mpr h34_lt
  have hne : ((fun t ↦ conjugateGreensKernel α t s) '' Icc (1 / 4 : ℝ) (3 / 4 : ℝ)).Nonempty :=
    ⟨conjugateGreensKernel α (1 / 2) s, ⟨1 / 2, by norm_num, rfl⟩⟩
  have hle_inf : (1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α s s ≤
      sInf ((fun t ↦ conjugateGreensKernel α t s) '' Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) := by
    refine le_csInf hne ?_
    rintro _ ⟨t', ht', rfl⟩
    exact conjugateGreensKernel_le_inv_mul hα hα1 hs hs ht'
  calc conjugateGreensKernel α s s
      = (1 / (1 - (3 / 4 : ℝ) ^ α)) *
          ((1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α s s) := by
        field_simp [hfac_pos.ne']
    _ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) *
          sInf ((fun t ↦ conjugateGreensKernel α t s) '' Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_inf (one_div_nonneg.mpr hfac_pos.le)

end Papers.arxiv_1411_5622
