module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Subarc Quadrature Nodes, Weights, and Error Envelope (Lemma 3.6)

This module defines the reflected subarc partition `θExt` (`θExt_def`), mesh `meshSubarc`,
quadrature weights `subarcWeight` (`subarcWeight_def`), and error envelope `subarcSieveError`
(`subarcSieveError_def`) from Lemma 3.6 and equation (315) of Tamás Erdélyi, *The Mahler measure of
the Rudin-Shapiro polynomials* (`main.tex`, `arXiv:1406.2233v1`,
lines 298–316).
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex Real

/-- Endpoint-reflected extension of `ω₁ ≤ θ₁ < ... < θ_μ ≤ ω₂` with
`θ₀ := ω₁ - (θ₁ - ω₁)` and `θ_{μ+1} := ω₂ + (ω₂ - θ_μ)`. -/
noncomputable def θExt (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then ω₁ - (θ 1 - ω₁) else if j = μ + 1 then ω₂ + (ω₂ - θ μ) else θ j

/-- Unfolding equation for `θExt`. -/
theorem θExt_def (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) (j : ℕ) :
    θExt ω₁ ω₂ θ μ j =
      if j = 0 then ω₁ - (θ 1 - ω₁) else if j = μ + 1 then ω₂ + (ω₂ - θ μ) else θ j := by
  rfl

/-- At index `0`, `θExt ω₁ ω₂ θ μ 0 = ω₁ - (θ 1 - ω₁)`. -/
@[simp, grind =]
theorem θExt_zero (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) :
    θExt ω₁ ω₂ θ μ 0 = ω₁ - (θ 1 - ω₁) := by simp [θExt_def]

/-- At index `μ + 1`, `θExt ω₁ ω₂ θ μ (μ + 1) = ω₂ + (ω₂ - θ μ)`. -/
@[simp, grind =]
theorem θExt_succ_self (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) :
    θExt ω₁ ω₂ θ μ (μ + 1) = ω₂ + (ω₂ - θ μ) := by simp [θExt_def]

/-- On interior indices `1 ≤ j ≤ μ`, `θExt ω₁ ω₂ θ μ j` agrees with `θ j`. -/
theorem θExt_of_mem_Icc {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ j : ℕ} (hj : j ∈ Finset.Icc 1 μ) :
    θExt ω₁ ω₂ θ μ j = θ j := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
  simp [θExt_def, show j ≠ 0 by omega, show j ≠ μ + 1 by omega]

/-- Maximum gap `δ = max_{1 ≤ j ≤ μ + 1} (θ_j - θ_{j-1})` of a subarc sample partition. -/
noncomputable def meshSubarc (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ : ℕ) : ℝ :=
  if hμ : 1 ≤ μ then
    Finset.sup' (Finset.Icc 1 (μ + 1)) (Finset.nonempty_Icc.mpr (by omega))
      (fun j ↦ θExt ω₁ ω₂ θ μ j - θExt ω₁ ω₂ θ μ (j - 1))
  else 0

/-- Unfolding equation for `meshSubarc` when `1 ≤ μ`. -/
theorem meshSubarc_eq_sup' {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ) :
    meshSubarc ω₁ ω₂ θ μ =
      Finset.sup' (Finset.Icc 1 (μ + 1)) (Finset.nonempty_Icc.mpr (by omega))
        (fun j ↦ θExt ω₁ ω₂ θ μ j - θExt ω₁ ω₂ θ μ (j - 1)) := by
  simp [meshSubarc, hμ]

/-- Each step `θExt ... j - θExt ... (j - 1)` for `1 ≤ j ≤ μ + 1` is bounded by `meshSubarc`. -/
theorem sub_le_meshSubarc {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ j : ℕ} (hμ : 1 ≤ μ)
    (hj : j ∈ Finset.Icc 1 (μ + 1)) :
    θExt ω₁ ω₂ θ μ j - θExt ω₁ ω₂ θ μ (j - 1) ≤ meshSubarc ω₁ ω₂ θ μ := by
  rw [meshSubarc_eq_sup' hμ]
  exact Finset.le_sup' (fun k ↦ θExt ω₁ ω₂ θ μ k - θExt ω₁ ω₂ θ μ (k - 1)) hj

/-- The extended subarc nodes `θExt` are monotone on `Set.Icc 0 (μ + 1)`. -/
theorem monotoneOn_θExt {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hθ : StrictMonoOn θ (Set.Icc 1 μ)) (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) :
    MonotoneOn (θExt ω₁ ω₂ θ μ) (Set.Icc 0 (μ + 1)) := by
  intro a ha b hb hab; simp only [Set.mem_Icc] at ha hb
  rcases eq_or_lt_of_le hab with rfl | _; · exact le_rfl
  have h1μ : θ 1 ≤ θ μ := hθ.monotoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ
  rcases eq_or_ne a 0 with rfl | ha0 <;> rcases eq_or_ne b (μ + 1) with rfl | hbμ
  · rw [θExt_zero, θExt_succ_self]; linarith
  · have hm : b ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [θExt_zero, θExt_of_mem_Icc hm]
    linarith [hθ.monotoneOn ⟨le_rfl, hμ⟩ (Finset.mem_Icc.mp hm) (Finset.mem_Icc.mp hm).1]
  · have hm : a ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [θExt_of_mem_Icc hm, θExt_succ_self]
    linarith [hθ.monotoneOn (Finset.mem_Icc.mp hm) ⟨hμ, le_rfl⟩ (Finset.mem_Icc.mp hm).2]
  · have ha' : a ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb' : b ∈ Finset.Icc 1 μ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [θExt_of_mem_Icc ha', θExt_of_mem_Icc hb']
    exact hθ.monotoneOn (Finset.mem_Icc.mp ha') (Finset.mem_Icc.mp hb') hab

/-- Positivity and length bounds on `meshSubarc` under the hypothesis of Lemma 3.6. -/
theorem meshSubarc_pos_and_le {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₁ : ω₁ < ω₂) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ (1 / 2) * Real.sin ((ω₂ - ω₁) / 2)) :
    0 < meshSubarc ω₁ ω₂ θ μ ∧ meshSubarc ω₁ ω₂ θ μ ≤ (ω₂ - ω₁) / 4 ∧
      meshSubarc ω₁ ω₂ θ μ ≤ 1 / 2 := by
  set δ := meshSubarc ω₁ ω₂ θ μ
  have h0 : 2 * (θ 1 - ω₁) ≤ δ := by
    have h := sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ)
    rw [θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at h; dsimp [δ]; linarith
  have hlast : 2 * (ω₂ - θ μ) ≤ δ := by
    have h := sub_le_meshSubarc hμ (j := μ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ)
    rw [Nat.add_sub_cancel, θExt_succ_self,
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at h
    dsimp [δ]; linarith
  have hδ_pos : 0 < δ := by
    by_contra hnp; push Not at hnp
    have h1 : θ 1 = ω₁ := by linarith
    have h2 : θ μ = ω₂ := by linarith
    rcases eq_or_lt_of_le hμ with rfl | hμ2; · linarith
    · have h12 : θ 1 < θ 2 := hθ ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      have hstep1 := sub_le_meshSubarc hμ (j := 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ)
      rw [show (2 : ℕ) - 1 = 1 by rfl,
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)] at hstep1
      dsimp [δ] at hnp; linarith
  have hsin_le1 : Real.sin ((ω₂ - ω₁) / 2) ≤ (ω₂ - ω₁) / 2 :=
    (Real.sin_le (by linarith)).trans_eq (by ring)
  exact ⟨hδ_pos, by dsimp [δ]; linarith, by dsimp [δ]; linarith [Real.sin_le_one ((ω₂ - ω₁) / 2)]⟩

/-- Error envelope `E(N, δ, ω₁, ω₂)` appearing in Lemma 3.6 (`main.tex`, line 309). -/
noncomputable def subarcSieveError (N : ℕ) (δ ω₁ ω₂ R : ℝ) : ℝ :=
  (ω₂ - ω₁) * N * δ + N * δ ^ 2 * Real.log (1 / δ) +
    Real.sqrt (N * Real.log R) * (δ * Real.log (1 / δ) + δ ^ 2 / (ω₂ - ω₁))

/-- Unfolding equation for `subarcSieveError`. -/
theorem subarcSieveError_def (N : ℕ) (δ ω₁ ω₂ R : ℝ) :
    subarcSieveError N δ ω₁ ω₂ R =
      (ω₂ - ω₁) * N * δ + N * δ ^ 2 * Real.log (1 / δ) +
        Real.sqrt (N * Real.log R) * (δ * Real.log (1 / δ) + δ ^ 2 / (ω₂ - ω₁)) := by
  rfl

/-- Coefficient $\ell^1$ upper bound for $R = |b_0 b_N|^{-1/2} \|P\|_{\partial D}$
(`main.tex`, equation (315)). -/
theorem supNorm_ratio_le_sum_norm_coeff {N : ℕ} (P : ℂ[X]) (hdeg : P.natDegree ≤ N) :
    ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * P.circleSupNorm ≤
      ‖P.coeff 0 * P.coeff N‖ ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range (N + 1), ‖P.coeff j‖ := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  refine P.circleSupNorm_le_l1Norm.trans ?_
  rw [Polynomial.l1Norm_eq_sum_support]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg)))
    (fun _ _ _ ↦ norm_nonneg _)

/-- Subarc quadrature weight `(θ_{j+1} - θ_{j-1}) / 2` with `θ_{-1} := θ_0`. -/
noncomputable def subarcWeight (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ j : ℕ) : ℝ :=
  (θExt ω₁ ω₂ θ μ (j + 1) -
    (if j = 0 then θExt ω₁ ω₂ θ μ 0 else θExt ω₁ ω₂ θ μ (j - 1))) / 2

/-- Unfolding equation for `subarcWeight`. -/
theorem subarcWeight_def (ω₁ ω₂ : ℝ) (θ : ℕ → ℝ) (μ j : ℕ) :
    subarcWeight ω₁ ω₂ θ μ j =
      (θExt ω₁ ω₂ θ μ (j + 1) -
        (if j = 0 then θExt ω₁ ω₂ θ μ 0 else θExt ω₁ ω₂ θ μ (j - 1))) / 2 := by
  rfl

private lemma sum_Icc_sub_zero_eq (f : ℕ → ℝ) (B : ℕ) :
    ∑ j ∈ Finset.Icc 0 B, (f (j + 1) - f j) = f (B + 1) - f 0 := by
  induction B with
  | zero => simp
  | succ d ih => rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih]; ring

private lemma sum_Icc_zero_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 0 n, f j = f 0 + ∑ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, add_assoc]

/-- Rewriting the `0..μ` subarc quadrature sum as a composite trapezoidal sum on `[θ_0, θ_μ]`
plus the right-rectangle tail `(ω₂ - θ_μ) f μ`. -/
theorem sum_subarcWeight_mul {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j * f j =
      (∑ j ∈ Finset.Icc 0 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) * (f j + f (j + 1))) +
      (ω₂ - θ μ) * f μ := by
  let w : ℕ → ℝ := fun j ↦ (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2
  have hw_last : w μ = ω₂ - θ μ := by
    dsimp [w]; rw [θExt_succ_self, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]; ring
  have hlhs_w : ∀ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j =
      (if j = 0 then 0 else w (j - 1)) + w j := fun j _ ↦ by
    dsimp [subarcWeight, w]; split_ifs with hj0
    · subst hj0; ring
    · have hj1 : j - 1 + 1 = j := by omega
      rw [hj1]; ring
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hlhs_w j hj, add_mul], Finset.sum_add_distrib]
  have hshift : ∑ j ∈ Finset.Icc 0 μ, (if j = 0 then (0 : ℝ) else w (j - 1)) * f j =
      ∑ j ∈ Finset.Icc 0 (μ - 1), w j * f (j + 1) := by
    rw [sum_Icc_zero_eq]; simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ h; rcases Finset.mem_Icc.mp hj₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hj₂ with ⟨h2, _⟩; omega
    · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨_, hkμ⟩
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      simp [show j ≠ 0 by omega, show j - 1 + 1 = j by omega]
  have hsplit_top : ∑ j ∈ Finset.Icc 0 μ, w j * f j =
      (∑ j ∈ Finset.Icc 0 (μ - 1), w j * f j) + w μ * f μ := by
    conv_lhs => rw [← Nat.sub_add_cancel hμ, Finset.sum_Icc_succ_top (by omega : 0 ≤ (μ - 1) + 1)]
    rw [Nat.sub_add_cancel hμ]
  rw [hshift, hsplit_top, hw_last]
  have hpair : ∑ j ∈ Finset.Icc 0 (μ - 1), w j * (f j + f (j + 1)) =
      (∑ j ∈ Finset.Icc 0 (μ - 1), w j * f j) + ∑ j ∈ Finset.Icc 0 (μ - 1), w j * f (j + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
  dsimp [w] at hpair ⊢; linarith

/-- Rewriting the `1..μ` interior subarc quadrature sum as left-tail `(θ_1 - ω₁) f (θ 1)`,
composite trapezoidal sum on `[θ_1, θ_μ]`, and right-tail `(ω₂ - θ_μ) f (θ μ)`. -/
theorem sum_subarcWeight_Icc_one_mul {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (f : ℝ → ℝ) :
    ∑ j ∈ Finset.Icc 1 μ,
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) * f (θ j) =
      (θ 1 - ω₁) * f (θ 1) +
      (∑ j ∈ Finset.Icc 1 (μ - 1),
        ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
          (f (θExt ω₁ ω₂ θ μ j) + f (θExt ω₁ ω₂ θ μ (j + 1)))) +
      (ω₂ - θ μ) * f (θ μ) := by
  let g : ℕ → ℝ := fun j ↦ f (θExt ω₁ ω₂ θ μ j)
  have h0 := sum_subarcWeight_mul (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) hμ g
  have h_eq : ∑ j ∈ Finset.Icc 1 μ,
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) * f (θ j) =
      ∑ j ∈ Finset.Icc 1 μ, subarcWeight ω₁ ω₂ θ μ j * g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    dsimp [subarcWeight, g]; simp only [hj0, ↓reduceIte, θExt_of_mem_Icc hj]
  rw [sum_Icc_zero_eq (fun j ↦ subarcWeight ω₁ ω₂ θ μ j * g j) μ,
    sum_Icc_zero_eq (fun j ↦ ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
      (g j + g (j + 1))) (μ - 1)] at h0
  have hw0 : subarcWeight ω₁ ω₂ θ μ 0 = (θExt ω₁ ω₂ θ μ 1 - θExt ω₁ ω₂ θ μ 0) / 2 := by
    simp only [subarcWeight_def, zero_add, ↓reduceIte]
  have hdiff0 : (θExt ω₁ ω₂ θ μ 1 - θExt ω₁ ω₂ θ μ 0) / 2 = θ 1 - ω₁ := by
    rw [θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]; ring
  have h1_eq : θExt ω₁ ω₂ θ μ 1 = θ 1 := θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)
  have hμ_eq : θExt ω₁ ω₂ θ μ μ = θ μ := θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)
  rw [h_eq]; rw [hw0, hdiff0] at h0; dsimp [g] at h0 ⊢; rw [h1_eq, hμ_eq] at h0; linarith

/-- The `0..μ` subarc quadrature weights sum to `(ω₂ - ω₁) + (θ₁ - ω₁)`. -/
theorem sum_subarcWeight_eq {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ) :
    ∑ j ∈ Finset.Icc 0 μ, subarcWeight ω₁ ω₂ θ μ j = (ω₂ - ω₁) + (θ 1 - ω₁) := by
  have h1 := sum_subarcWeight_mul (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) hμ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_add_one_eq_two, div_mul_cancel₀ _ (two_ne_zero (α := ℝ))] at h1
  have htel := sum_Icc_sub_zero_eq (θExt ω₁ ω₂ θ μ) (μ - 1)
  rw [Nat.sub_add_cancel hμ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at htel
  rw [h1, htel, θExt_zero]; ring

/-- The `1..μ` interior subarc quadrature weights sum exactly to `ω₂ - ω₁`. -/
theorem sum_subarcWeight_Icc_one_eq {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ) :
    ∑ j ∈ Finset.Icc 1 μ, ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ (j - 1)) / 2) =
      ω₂ - ω₁ := by
  have h := sum_subarcWeight_Icc_one_mul (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) hμ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_add_one_eq_two, div_mul_cancel₀ _ (two_ne_zero (α := ℝ))] at h
  have htel : ∑ j ∈ Finset.Icc 1 (μ - 1),
      (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) = θ μ - θ 1 := by
    rcases eq_or_lt_of_le hμ with rfl | hμ2
    · simp
    · have htel0 : ∀ k ≥ 1, ∑ j ∈ Finset.Icc 1 k,
          (θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) =
          θExt ω₁ ω₂ θ μ (k + 1) - θExt ω₁ ω₂ θ μ 1 := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ d hd ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
      rw [htel0 (μ - 1) (by omega), Nat.sub_add_cancel hμ,
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩),
        θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
  rw [htel] at h; linarith

end Papers.arxiv_1406_2233
