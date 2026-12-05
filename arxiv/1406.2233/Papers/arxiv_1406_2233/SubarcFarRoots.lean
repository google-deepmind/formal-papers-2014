module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The Mahler measure of the
Rudin-Shapiro polynomials", arXiv:1406.2233 (v1), https://arxiv.org/abs/1406.2233. Original paper
copyright (c) 2014 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_1406_2233.RootDiscrepancy
public import Papers.arxiv_1406_2233.SubarcNearRoots
public import Papers.arxiv_1406_2233.SubarcNodes

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1406_2233.SinLogKernel

/-!
# Far-Root Subarc Quadrature Excess Decay Estimates (Lemma 3.6)

This module proves the inverse-distance decay bound `O(δ^2 / distSubarc r.arg ω₁ ω₂ δ)` for both
`subarcRootExcess` (`subarcRootExcess_le_const_mul_sq_div`) and `subarcRootExcessIcc1`
(`subarcRootExcessIcc1_le_const_mul_sq_div`) when a zero `r` lies at angular distance `> 2δ`
from the padded subarc `[ω₁ - δ/2, ω₂ + δ/2]`, used in the dyadic shell sum of Lemma 3.6 in
Tamás Erdélyi, *The Mahler measure of the Rudin-Shapiro polynomials*
(`main.tex`, `arXiv:1406.2233v1`, lines 298–312).
-/

public section

namespace Papers.arxiv_1406_2233

open Polynomial Complex MeasureTheory Real

private lemma sum_Icc_sub_general (f : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ j ∈ Finset.Icc A B, (f (j + 1) - f j) = f (B + 1) - f A := by
  have h1 : ∀ k ≥ A, ∑ j ∈ Finset.Icc A k, (f (j + 1) - f j) = f (k + 1) - f A := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ d hd ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  exact h1 B hAB

private lemma sinLogKernelSecondDeriv_le_inv_32_sin_sq {a u : ℝ} (ha0 : 0 ≤ a)
    (hsin : 0 < Real.sin (u / 2) ^ 2) :
    sinLogKernelSecondDeriv a u ≤ 1 / (32 * Real.sin (u / 2) ^ 2) := by
  set s : ℝ := Real.sin (u / 2) ^ 2
  have hden : 0 < 4 * (a + s) ^ 2 := by positivity
  rw [sinLogKernelSecondDeriv_def, div_le_div_iff₀ hden (by positivity)]
  have hcos : a * Real.cos u ≤ a := mul_le_of_le_one_right ha0 (Real.cos_le_one u)
  have hsq : 0 ≤ (a - 3 * s) ^ 2 := sq_nonneg _
  nlinarith

private lemma sum_div_angDist_sq_le {μ : ℕ} {u : ℕ → ℝ} {δ d : ℝ} (hd_pos : 0 < d)
    (hu1_ge : -Real.pi ≤ u 1) (hu1_lt : u 1 < Real.pi) (hlen_sub : u μ ≤ u 1 + 2 * Real.pi)
    (hu_mono : MonotoneOn u (Set.Icc 0 μ))
    (hmesh_all : ∀ j ∈ Finset.Icc 1 (μ - 1), u (j + 1) - u j ≤ δ)
    (hung_u : ∀ j ∈ Finset.Icc 1 (μ - 1), ∀ v ∈ Set.Icc (u j) (u (j + 1)), d ≤ angDist v 0)
    (hfar : 2 * δ < d) :
    ∑ j ∈ Finset.Icc 1 (μ - 1), (u (j + 1) - u j) / angDist (u j) 0 ^ 2 ≤ 16 / d := by
  have htel_mono : ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Finset.Icc 1 (μ - 1) →
      MonotoneOn f (Set.Icc 0 μ) →
      (∀ j ∈ S, d ≤ f j ∧ f (j + 1) ≤ 2 * f j ∧ u (j + 1) - u j ≤ f (j + 1) - f j) →
      ∑ j ∈ S, (u (j + 1) - u j) / f j ^ 2 ≤ 2 / d := by
    intro S f hS hf_mono hf; by_cases hneS : S.Nonempty
    · obtain ⟨jmin, hjmin, hjmin_le⟩ := S.exists_min_image id hneS
      obtain ⟨jmax, hjmax, hjmax_le⟩ := S.exists_max_image id hneS
      have hle_max : jmin ≤ jmax := hjmin_le jmax hjmax
      have hjmax_icc := Finset.mem_Icc.mp (hS hjmax)
      have hjmax_m : jmax + 1 ≤ μ := by omega
      have hterm_le : ∀ j ∈ S, (u (j + 1) - u j) / f j ^ 2 ≤ 2 * (1 / f j - 1 / f (j + 1)) :=
        fun j hj ↦ by
          rcases hf j hj with ⟨hfd, hf2, huf⟩; have hfj_pos : 0 < f j := lt_of_lt_of_le hd_pos hfd
          have hj_icc := Finset.mem_Icc.mp (hS hj)
          have hj_le : j + 1 ≤ μ := by omega
          have hfj1_ge : f j ≤ f (j + 1) := hf_mono (a := j) (b := j + 1)
            ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
          have hfj1_pos : 0 < f (j + 1) := lt_of_lt_of_le hfj_pos hfj1_ge
          have hsub1 : 1 / f j - 1 / f (j + 1) = (f (j + 1) - f j) / (f j * f (j + 1)) := by
            rw [div_sub_div _ _ hfj_pos.ne' hfj1_pos.ne']; ring
          refine (div_le_div_of_nonneg_right huf (by positivity)).trans ?_
          rw [hsub1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hprod : f j * f (j + 1) ≤ 2 * f j ^ 2 := by nlinarith
          nlinarith [sub_nonneg.mpr hfj1_ge]
      have hsub_icc : S ⊆ Finset.Icc jmin jmax :=
        fun j hj ↦ Finset.mem_Icc.mpr ⟨hjmin_le j hj, hjmax_le j hj⟩
      have hjmin_m : jmin ≤ μ := by have := (Finset.mem_Icc.mp (hS hjmin)).2; omega
      have hsum1 : ∑ j ∈ S, 2 * (1 / f j - 1 / f (j + 1)) ≤
          ∑ j ∈ Finset.Icc jmin jmax, 2 * (1 / f j - 1 / f (j + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun j hj _ ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hjm1, hjm2⟩
          have hj_le : j + 1 ≤ μ := by omega
          have hfj_ge : f jmin ≤ f j :=
            hf_mono (a := jmin) (b := j) ⟨Nat.zero_le _, hjmin_m⟩ ⟨Nat.zero_le _, by omega⟩ hjm1
          have hfj_pos : 0 < f j := lt_of_lt_of_le hd_pos ((hf jmin hjmin).1.trans hfj_ge)
          have hfj1_ge : f j ≤ f (j + 1) := hf_mono (a := j) (b := j + 1)
            ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
          linarith [one_div_le_one_div_of_le hfj_pos hfj1_ge]
      have hsum2 : ∑ j ∈ Finset.Icc jmin jmax, 2 * (1 / f j - 1 / f (j + 1)) =
          2 * (1 / f jmin) - 2 * (1 / f (jmax + 1)) := by
        have h := sum_Icc_sub_general (fun j ↦ 2 * (1 / f j)) jmin jmax hle_max
        rw [Finset.sum_congr rfl fun j _ ↦ show 2 * (1 / f j - 1 / f (j + 1)) =
            -(2 * (1 / f (j + 1)) - 2 * (1 / f j)) by ring, Finset.sum_neg_distrib, h]; ring
      have hsum0 := (Finset.sum_le_sum hterm_le).trans hsum1
      rw [hsum2] at hsum0
      have hfjmin_pos : 0 < f jmin := lt_of_lt_of_le hd_pos (hf jmin hjmin).1
      have hfjmax1_ge : f jmin ≤ f (jmax + 1) :=
        hf_mono (a := jmin) (b := jmax + 1) ⟨Nat.zero_le _, hjmin_m⟩ ⟨Nat.zero_le _, hjmax_m⟩
          (by omega)
      have hfjmax1_pos : 0 < f (jmax + 1) := lt_of_lt_of_le hfjmin_pos hfjmax1_ge
      have hinv_le : 1 / f jmin ≤ 1 / d := one_div_le_one_div_of_le hd_pos (hf jmin hjmin).1
      have h2d : 2 * (1 / d) = 2 / d := by ring
      linarith [show 0 ≤ 2 * (1 / f (jmax + 1)) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.sum_empty]; positivity
  have htel_anti : ∀ (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Finset.Icc 1 (μ - 1) →
      AntitoneOn f (Set.Icc 0 μ) →
      (∀ j ∈ S, d ≤ f (j + 1) ∧ f j ≤ 2 * f (j + 1) ∧ u (j + 1) - u j ≤ f j - f (j + 1)) →
      ∑ j ∈ S, (u (j + 1) - u j) / f j ^ 2 ≤ 2 / d := by
    intro S f hS hf_anti hf; by_cases hneS : S.Nonempty
    · obtain ⟨jmin, hjmin, hjmin_le⟩ := S.exists_min_image id hneS
      obtain ⟨jmax, hjmax, hjmax_le⟩ := S.exists_max_image id hneS
      have hle_max : jmin ≤ jmax := hjmin_le jmax hjmax
      have hjmax_icc := Finset.mem_Icc.mp (hS hjmax)
      have hjmax_m : jmax + 1 ≤ μ := by omega
      have hterm_le : ∀ j ∈ S, (u (j + 1) - u j) / f j ^ 2 ≤ 2 * (1 / f (j + 1) - 1 / f j) :=
        fun j hj ↦ by
          rcases hf j hj with ⟨hfd1, _, huf⟩
          have hfj1_pos : 0 < f (j + 1) := lt_of_lt_of_le hd_pos hfd1
          have hj_icc := Finset.mem_Icc.mp (hS hj)
          have hj_le : j + 1 ≤ μ := by omega
          have hfj_ge : f (j + 1) ≤ f j := hf_anti (a := j) (b := j + 1)
            ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
          have hfj_pos : 0 < f j := lt_of_lt_of_le hfj1_pos hfj_ge
          have hsub1 : 1 / f (j + 1) - 1 / f j = (f j - f (j + 1)) / (f (j + 1) * f j) := by
            rw [div_sub_div _ _ hfj1_pos.ne' hfj_pos.ne']; ring
          refine (div_le_div_of_nonneg_right huf (by positivity)).trans ?_
          rw [hsub1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hprod : f (j + 1) * f j ≤ 2 * f j ^ 2 := by nlinarith
          nlinarith [sub_nonneg.mpr hfj_ge]
      have hsub_icc : S ⊆ Finset.Icc jmin jmax :=
        fun j hj ↦ Finset.mem_Icc.mpr ⟨hjmin_le j hj, hjmax_le j hj⟩
      have hjmin_m : jmin ≤ μ := by have := (Finset.mem_Icc.mp (hS hjmin)).2; omega
      have hsum1 : ∑ j ∈ S, 2 * (1 / f (j + 1) - 1 / f j) ≤
          ∑ j ∈ Finset.Icc jmin jmax, 2 * (1 / f (j + 1) - 1 / f j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun j hj _ ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨_, hjm2⟩
          have hj_le : j + 1 ≤ μ := by omega
          have hfj1_ge : f (jmax + 1) ≤ f (j + 1) :=
            hf_anti (a := j + 1) (b := jmax + 1) ⟨Nat.zero_le _, hj_le⟩ ⟨Nat.zero_le _, hjmax_m⟩
              (by omega)
          have hfj1_pos : 0 < f (j + 1) := lt_of_lt_of_le hd_pos ((hf jmax hjmax).1.trans hfj1_ge)
          have hfj_ge : f (j + 1) ≤ f j := hf_anti (a := j) (b := j + 1)
            ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
          linarith [one_div_le_one_div_of_le hfj1_pos hfj_ge]
      have hsum2 : ∑ j ∈ Finset.Icc jmin jmax, 2 * (1 / f (j + 1) - 1 / f j) =
          2 * (1 / f (jmax + 1)) - 2 * (1 / f jmin) := by
        have h := sum_Icc_sub_general (fun j ↦ 2 * (1 / f j)) jmin jmax hle_max
        rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum0 := (Finset.sum_le_sum hterm_le).trans hsum1
      rw [hsum2] at hsum0
      have hfjmax1_pos : 0 < f (jmax + 1) := lt_of_lt_of_le hd_pos (hf jmax hjmax).1
      have hfjmin_ge : f (jmax + 1) ≤ f jmin :=
        hf_anti (a := jmin) (b := jmax + 1) ⟨Nat.zero_le _, hjmin_m⟩ ⟨Nat.zero_le _, hjmax_m⟩
          (by omega)
      have hfjmin_pos : 0 < f jmin := lt_of_lt_of_le hfjmax1_pos hfjmin_ge
      have hinv_le : 1 / f (jmax + 1) ≤ 1 / d := one_div_le_one_div_of_le hd_pos (hf jmax hjmax).1
      have h2d : 2 * (1 / d) = 2 / d := by ring
      linarith [show 0 ≤ 2 * (1 / f jmin) by positivity]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.sum_empty]; positivity
  classical
  let I0 := Finset.Icc 1 (μ - 1)
  rw [← Finset.sum_filter_add_sum_filter_not I0 (fun j ↦ u j ≤ Real.pi),
    ← Finset.sum_filter_add_sum_filter_not (I0.filter fun j ↦ u j ≤ Real.pi)
      (fun j ↦ u j ≤ 0),
    ← Finset.sum_filter_add_sum_filter_not (I0.filter fun j ↦ ¬ u j ≤ Real.pi)
      (fun j ↦ u j ≤ 2 * Real.pi)]
  have hu_bounds : ∀ j ∈ Finset.Icc 1 μ, -Real.pi ≤ u j ∧ u j ≤ 3 * Real.pi := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjμ⟩
    have h1j : u 1 ≤ u j := hu_mono (a := 1) (b := j)
      ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hjμ⟩ hj1
    have hjμ_le : u j ≤ u μ := hu_mono (a := j) (b := μ)
      ⟨Nat.zero_le _, hjμ⟩ ⟨Nat.zero_le _, le_rfl⟩ hjμ
    exact ⟨hu1_ge.trans h1j, hjμ_le.trans (by linarith [hlen_sub, hu1_lt])⟩
  have hang_abs : ∀ x : ℝ, |x| ≤ Real.pi → angDist x 0 = |x| := fun x hx ↦ by
    have hhalf : |x / (2 * Real.pi)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]; linarith
    rw [angDist_def, sub_zero, Real.distInt_eq_abs_of_abs_le_half hhalf,
      abs_div, abs_of_pos Real.two_pi_pos, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hang1 : ∀ x : ℝ, -Real.pi ≤ x → x ≤ 0 → angDist x 0 = -x := fun x hx1 hx2 ↦ by
    rw [hang_abs x (abs_le.mpr ⟨hx1, by linarith [Real.pi_pos]⟩), abs_of_nonpos hx2]
  have hang2 : ∀ x : ℝ, 0 < x → x ≤ Real.pi → angDist x 0 = x := fun x hx1 hx2 ↦ by
    rw [hang_abs x (abs_le.mpr ⟨by linarith [Real.pi_pos], hx2⟩), abs_of_pos hx1]
  have hang3 : ∀ x : ℝ, Real.pi < x → x ≤ 2 * Real.pi → angDist x 0 = 2 * Real.pi - x :=
    fun x hx1 hx2 ↦ by
      rw [← angDist_sub_two_pi_left, hang1 (x - 2 * Real.pi) (by linarith) (by linarith)]; ring
  have hang4 : ∀ x : ℝ, 2 * Real.pi < x → x ≤ 3 * Real.pi → angDist x 0 = x - 2 * Real.pi :=
    fun x hx1 hx2 ↦ by
      rw [← angDist_sub_two_pi_left, hang2 (x - 2 * Real.pi) (by linarith) (by linarith)]
  have hS1 : ∑ j ∈ (I0.filter fun j ↦ u j ≤ Real.pi).filter (fun j ↦ u j ≤ 0),
      (u (j + 1) - u j) / angDist (u j) 0 ^ 2 ≤ 2 / d := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le
      (htel_anti _ (fun j ↦ -u j) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun a ha b hb hab ↦ neg_le_neg (hu_mono ha hb hab)) fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_np⟩
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, _⟩
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, _⟩
      rw [hang1 (u j) (hu_bounds j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩)).1 hu_np]
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_np⟩
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, _⟩
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, hj_hi⟩
      have hj_le : j + 1 ≤ μ := by omega
      have hab : u j ≤ u (j + 1) := hu_mono (a := j) (b := j + 1)
        ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
      have hdu : d ≤ -u j := (hang1 (u j)
        (hu_bounds j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩)).1 hu_np) ▸
        hung_u j hj0 (u j) ⟨le_rfl, hab⟩
      have hm := hmesh_all j hj0
      have huj1_np : u (j + 1) ≤ 0 := by linarith
      have hdu1 : d ≤ -u (j + 1) := (hang1 (u (j + 1))
        ((hu_bounds j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩)).1.trans hab) huj1_np) ▸
        hung_u j hj0 (u (j + 1)) ⟨hab, le_rfl⟩
      exact ⟨hdu1, by linarith, by ring_nf; linarith⟩
  have hS2 : ∑ j ∈ (I0.filter fun j ↦ u j ≤ Real.pi).filter (fun j ↦ ¬ u j ≤ 0),
      (u (j + 1) - u j) / angDist (u j) 0 ^ 2 ≤ 2 / d := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le
      (htel_mono _ u ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hu_mono
        fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_p⟩; push Not at hu_p
      rcases Finset.mem_filter.mp hj1 with ⟨_, hu_pi⟩; rw [hang2 (u j) hu_p hu_pi]
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_p⟩; push Not at hu_p
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, hu_pi⟩
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, hj_hi⟩
      have hj_le : j + 1 ≤ μ := by omega
      have hab : u j ≤ u (j + 1) :=
        hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
      have hdu : d ≤ u j := (hang2 (u j) hu_p hu_pi) ▸ hung_u j hj0 (u j) ⟨le_rfl, hab⟩
      have hm := hmesh_all j hj0; exact ⟨hdu, by linarith, le_rfl⟩
  have hS3 : ∑ j ∈ (I0.filter fun j ↦ ¬ u j ≤ Real.pi).filter (fun j ↦ u j ≤ 2 * Real.pi),
      (u (j + 1) - u j) / angDist (u j) 0 ^ 2 ≤ 2 / d := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le
      (htel_anti _ (fun j ↦ 2 * Real.pi - u j)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun a ha b hb hab ↦ sub_le_sub_left (hu_mono ha hb hab) _) fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_2pi⟩
      rcases Finset.mem_filter.mp hj1 with ⟨_, hu_gt_pi⟩; push Not at hu_gt_pi
      rw [hang3 (u j) hu_gt_pi hu_2pi]
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_2pi⟩
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, hu_gt_pi⟩; push Not at hu_gt_pi
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, hj_hi⟩
      have hj_le : j + 1 ≤ μ := by omega
      have hab : u j ≤ u (j + 1) :=
        hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
      have hdu : d ≤ 2 * Real.pi - u j := (hang3 (u j) hu_gt_pi hu_2pi) ▸
        hung_u j hj0 (u j) ⟨le_rfl, hab⟩
      have hm := hmesh_all j hj0
      have huj1_le : u (j + 1) ≤ 2 * Real.pi := by linarith
      have hdu1 : d ≤ 2 * Real.pi - u (j + 1) := (hang3 (u (j + 1)) (hu_gt_pi.trans_le hab)
        huj1_le) ▸ hung_u j hj0 (u (j + 1)) ⟨hab, le_rfl⟩
      exact ⟨hdu1, by linarith, by ring_nf; linarith⟩
  have hS4 : ∑ j ∈ (I0.filter fun j ↦ ¬ u j ≤ Real.pi).filter (fun j ↦ ¬ u j ≤ 2 * Real.pi),
      (u (j + 1) - u j) / angDist (u j) 0 ^ 2 ≤ 2 / d := by
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans_le
      (htel_mono _ (fun j ↦ u j - 2 * Real.pi)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (fun a ha b hb hab ↦ sub_le_sub_right (hu_mono ha hb hab) _) fun j hj ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_gt2⟩; push Not at hu_gt2
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, _⟩
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, hj_hi⟩
      rw [hang4 (u j) hu_gt2 (hu_bounds j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩)).2]
    · rcases Finset.mem_filter.mp hj with ⟨hj1, hu_gt2⟩; push Not at hu_gt2
      rcases Finset.mem_filter.mp hj1 with ⟨hj0, _⟩
      rcases Finset.mem_Icc.mp hj0 with ⟨hj_lo, hj_hi⟩
      have hj_le : j + 1 ≤ μ := by omega
      have hab : u j ≤ u (j + 1) :=
        hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
      have hdu : d ≤ u j - 2 * Real.pi :=
        (hang4 (u j) hu_gt2 (hu_bounds j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩)).2) ▸
          hung_u j hj0 (u j) ⟨le_rfl, hab⟩
      have hm := hmesh_all j hj0; exact ⟨hdu, by linarith, by ring_nf; exact le_rfl⟩
  have h8 : 2 / d + 2 / d + (2 / d + 2 / d) ≤ 16 / d := by
    rw [show 2 / d + 2 / d + (2 / d + 2 / d) = 8 / d by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hd_pos.le
  exact (add_le_add (add_le_add hS1 hS2) (add_le_add hS3 hS4)).trans h8

private lemma tail_sinLogKernel_deriv_bound {a φ d : ℝ} (ha0 : 0 ≤ a) (hd_pos : 0 < d) (c0 c1 : ℝ)
    (hsin_sq : ∀ s ∈ Set.Icc c0 c1, (d / Real.pi) ^ 2 ≤ Real.sin ((s - φ) / 2) ^ 2) :
    ∀ s ∈ Set.Icc c0 c1, |sinLogKernelDeriv a (s - φ)| ≤ Real.pi / (2 * d) := by
  intro s hs; have hsq := hsin_sq s hs
  have hsq_pos : 0 < Real.sin ((s - φ) / 2) ^ 2 := lt_of_lt_of_le (by positivity) hsq
  have hsin_ne : Real.sin ((s - φ) / 2) ≠ 0 := fun h ↦ by simp [h] at hsq_pos
  have hsin_pos : 0 < |Real.sin ((s - φ) / 2)| := abs_pos.mpr hsin_ne
  have hpos_den : 0 < a + Real.sin ((s - φ) / 2) ^ 2 := by linarith
  rw [sinLogKernelDeriv_def]
  have hsin2 : Real.sin (s - φ) = 2 * Real.sin ((s - φ) / 2) * Real.cos ((s - φ) / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul ((s - φ) / 2)
  rw [hsin2, show (2 * Real.sin ((s - φ) / 2) * Real.cos ((s - φ) / 2)) /
      (4 * (a + Real.sin ((s - φ) / 2) ^ 2)) =
    (Real.sin ((s - φ) / 2) * Real.cos ((s - φ) / 2)) /
      (2 * (a + Real.sin ((s - φ) / 2) ^ 2)) by
        have hne : a + Real.sin ((s - φ) / 2) ^ 2 ≠ 0 := hpos_den.ne'; field_simp [hne]; ring]
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (a + Real.sin ((s - φ) / 2) ^ 2))]
  have hden_ge : |Real.sin ((s - φ) / 2)| ^ 2 ≤ a + Real.sin ((s - φ) / 2) ^ 2 := by
    rw [sq_abs]; linarith
  calc |Real.sin ((s - φ) / 2)| * |Real.cos ((s - φ) / 2)| /
        (2 * (a + Real.sin ((s - φ) / 2) ^ 2))
    _ ≤ |Real.sin ((s - φ) / 2)| * 1 / (2 * |Real.sin ((s - φ) / 2)| ^ 2) := by
      gcongr; exact Real.abs_cos_le_one _
    _ = 1 / (2 * |Real.sin ((s - φ) / 2)|) := by field_simp [hsin_pos.ne']
    _ ≤ 1 / (2 * (d / Real.pi)) := by
      gcongr; have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at h1
    _ = Real.pi / (2 * d) := by field_simp [Real.pi_ne_zero, hd_pos.ne']

private lemma left_tail_excess_le {a φ δ d c0 c1 : ℝ} (ha0 : 0 ≤ a) (hd_pos : 0 < d)
    (hc : c0 ≤ c1) (hlen : c1 - c0 ≤ δ / 2)
    (hsin_sq : ∀ s ∈ Set.Icc c0 c1, (d / Real.pi) ^ 2 ≤ Real.sin ((s - φ) / 2) ^ 2) :
    (c1 - c0) * sinLogKernel a (c0 - φ) - ∫ u in (c0 - φ)..(c1 - φ), sinLogKernel a u ≤
      δ ^ 2 / d := by
  have hderiv_bound := tail_sinLogKernel_deriv_bound (a := a) ha0 hd_pos c0 c1 hsin_sq
  have hpt_diff : ∀ t ∈ Set.Icc c0 c1,
      sinLogKernel a (c0 - φ) - sinLogKernel a (t - φ) ≤ (Real.pi / (2 * d)) * (t - c0) := by
    intro t ht
    have hcont_d : ContinuousOn (fun s : ℝ ↦ sinLogKernelDeriv a (s - φ)) (Set.Icc c0 t) := by
      have hs : Continuous fun s : ℝ ↦ Real.sin ((s - φ) / 2) :=
        Real.continuous_sin.comp ((continuous_id.sub continuous_const).div_const 2)
      exact ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn.div
        (continuous_const.mul (continuous_const.add (hs.pow 2))).continuousOn fun s hs' ↦ by
          have hsq := hsin_sq s ⟨hs'.1, hs'.2.trans ht.2⟩
          have hd2 : 0 < (d / Real.pi) ^ 2 := by positivity
          have hsum_pos : 0 < a + Real.sin ((s - φ) / 2) ^ 2 := by linarith
          exact (mul_pos (by norm_num : (0 : ℝ) < 4) hsum_pos).ne').congr
        fun s _ ↦ sinLogKernelDeriv_def a (s - φ)
    have hftc : sinLogKernel a (t - φ) - sinLogKernel a (c0 - φ) =
        ∫ s in c0..t, sinLogKernelDeriv a (s - φ) := by
      have hd : ∀ s ∈ Set.uIcc c0 t,
          HasDerivAt (fun x : ℝ ↦ sinLogKernel a (x - φ)) (sinLogKernelDeriv a (s - φ)) s :=
        fun s hs ↦ by
          rw [Set.uIcc_of_le ht.1] at hs
          have hsq := hsin_sq s ⟨hs.1, hs.2.trans ht.2⟩
          have hd2 : 0 < (d / Real.pi) ^ 2 := by positivity
          have hpos : 0 < a + Real.sin ((s - φ) / 2) ^ 2 := by linarith
          change HasDerivAt (sinLogKernel a ∘ fun x : ℝ ↦ x - φ) (sinLogKernelDeriv a (s - φ)) s
          simpa using (hasDerivAt_sinLogKernel hpos).comp s ((hasDerivAt_id s).sub_const φ)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_d.intervalIntegrable_of_Icc (μ := volume) ht.1)).symm
    have hint_b :
        -((Real.pi / (2 * d)) * (t - c0)) ≤ ∫ s in c0..t, sinLogKernelDeriv a (s - φ) := by
      have h1 := intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_const (c := -(Real.pi / (2 * d))))
        (hcont_d.intervalIntegrable_of_Icc (μ := volume) ht.1) fun s hs ↦
          neg_le_of_abs_le (hderiv_bound s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg, mul_comm (t - c0)] at h1
      exact h1
    linarith
  have hint_sin : IntervalIntegrable (fun t ↦ sinLogKernel a (t - φ)) volume c0 c1 := by
    simpa [sub_eq_add_neg] using
      (intervalIntegrable_sinLogKernel ha0 (c0 - φ) (c1 - φ)).comp_sub_right φ
  have hint_t := intervalIntegral.integral_mono_on hc
    ((intervalIntegrable_const (c := sinLogKernel a (c0 - φ))).sub hint_sin)
    (Continuous.intervalIntegrable (by continuity) _ _) hpt_diff
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := sinLogKernel a (c0 - φ)))
      hint_sin,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (sinLogKernel a) φ] at hint_t
  have hrhs_t : ∫ t in c0..c1, (Real.pi / (2 * d)) * (t - c0) =
      (Real.pi / (2 * d)) * ((c1 - c0) ^ 2 / 2) := by
    let F : ℝ → ℝ := fun t ↦ (Real.pi / (2 * d)) * ((t - c0) ^ 2 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        ((((hasDerivAt_pow 2 (t - c0)).comp t ((hasDerivAt_id t).sub_const c0)).div_const 2
          ).const_mul (Real.pi / (2 * d))).congr_deriv (by simp))
      (Continuous.intervalIntegrable (by continuity) _ _)]; dsimp [F]; simp
  rw [hrhs_t] at hint_t
  have hsq_ω : (c1 - c0) ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hc) hlen 2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hconst_le : (Real.pi / (2 * d)) * ((δ / 2) ^ 2 / 2) ≤ δ ^ 2 / d := by
    rw [show (Real.pi / (2 * d)) * ((δ / 2) ^ 2 / 2) = (Real.pi / 16) * (δ ^ 2 / d) by ring]
    nlinarith [show 0 ≤ δ ^ 2 / d by positivity]
  exact hint_t.trans
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_ω (by norm_num))
      (by positivity)).trans
      hconst_le)

private lemma right_tail_excess_le {a φ δ d c0 c1 : ℝ} (ha0 : 0 ≤ a) (hd_pos : 0 < d)
    (hc : c0 ≤ c1) (hlen : c1 - c0 ≤ δ / 2)
    (hsin_sq : ∀ s ∈ Set.Icc c0 c1, (d / Real.pi) ^ 2 ≤ Real.sin ((s - φ) / 2) ^ 2) :
    (c1 - c0) * sinLogKernel a (c1 - φ) - ∫ u in (c0 - φ)..(c1 - φ), sinLogKernel a u ≤
      δ ^ 2 / d := by
  have hint : ∫ u in (-c1 - (-φ))..(-c0 - (-φ)), sinLogKernel a u =
      ∫ u in (c0 - φ)..(c1 - φ), sinLogKernel a u := by
    have h := intervalIntegral.integral_comp_neg (sinLogKernel a)
      (a := -c1 - (-φ)) (b := -c0 - (-φ))
    simp_rw [sinLogKernel_neg] at h
    convert h using 2 <;> ring
  have hsin_neg : ∀ s ∈ Set.Icc (-c1) (-c0), (d / Real.pi) ^ 2 ≤ Real.sin ((s - (-φ)) / 2) ^ 2 :=
    fun s hs ↦ by
      have h1 := hsin_sq (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rwa [show (-s - φ) / 2 = -((s - -φ) / 2) by ring, Real.sin_neg, neg_sq] at h1
  have hleft := left_tail_excess_le (a := a) (φ := -φ) (δ := δ) ha0 hd_pos (neg_le_neg hc)
    (by linarith) hsin_neg
  have hval : sinLogKernel a (-c1 - -φ) = sinLogKernel a (c1 - φ) := by
    rw [show -c1 - -φ = -(c1 - φ) by ring, sinLogKernel_neg]
  rw [hval, hint] at hleft
  linarith [show -c0 - -c1 = c1 - c0 by ring]

private lemma far_trap_u_le_ten_mul {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hθ_hi : θ μ ≤ ω₂) {δ d : ℝ} (hδ0 : 0 < δ)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ) (r : ℂ) (hfar : 2 * δ < d)
    (hd_eq : d = distSubarc r.arg ω₁ ω₂ δ)
    {k₀ : ℤ} {u : ℕ → ℝ} (hu_def : ∀ j, u j = θExt ω₁ ω₂ θ μ j - r.arg - (k₀ : ℝ) * (2 * Real.pi))
    (hu1_ge : -Real.pi ≤ u 1) (hu1_lt : u 1 < Real.pi) (hlen_sub : u μ ≤ u 1 + 2 * Real.pi)
    (hu_step : ∀ j, u (j + 1) - u j = θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j)
    (hu_mono : MonotoneOn u (Set.Icc 0 μ)) :
    ∑ j ∈ Finset.Icc 1 (μ - 1),
        (((u (j + 1) - u j) / 2) *
          (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) +
            sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u (j + 1))) -
          ∫ v in (u j)..(u (j + 1)), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) v) ≤
      10 * (δ ^ 2 / d) := by
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖)
  have ha_nonneg : 0 ≤ a := by positivity
  have hd_pos : 0 < d := lt_trans (by positivity) hfar
  have hθ0_ge : ω₁ - δ / 2 ≤ θExt ω₁ ω₂ θ μ 0 := by
    have hstep0 :=
      (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
    rw [Nat.sub_self, θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    rw [θExt_zero]; linarith
  have hung_u : ∀ j ∈ Finset.Icc 1 (μ - 1), ∀ v ∈ Set.Icc (u j) (u (j + 1)), d ≤ angDist v 0 := by
    intro j hj v hv; have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
    let t : ℝ := v + r.arg + (k₀ : ℝ) * (2 * Real.pi)
    have ht_lo : θExt ω₁ ω₂ θ μ 0 ≤ t := by
      have h0j : u 0 ≤ u j :=
        hu_mono (a := 0) (b := j) ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.zero_le j)
      have hv1 := hv.1
      rw [hu_def 0, hu_def j] at h0j
      rw [hu_def j] at hv1
      dsimp [t]; linarith
    have ht_hi : t ≤ ω₂ := by
      have hj1μ : u (j + 1) ≤ u μ :=
        hu_mono (a := j + 1) (b := μ) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ hj_le
      have hv2 := hv.2
      rw [hu_def (j + 1)] at hv2
      rw [hu_def (j + 1), hu_def μ, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hj1μ
      dsimp [t]; linarith [hθ_hi]
    have h1 := distSubarc_le_angDist (α := r.arg) (ω₁ := ω₁) (ω₂ := ω₂) hδ0.le
      (hθ0_ge.trans ht_lo) ht_hi
    have hper : ∀ k : ℤ, angDist (v + (k : ℝ) * (2 * Real.pi)) 0 = angDist v 0 := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show v + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (v + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
          angDist_add_two_pi_left, ih]
      | pred n ih =>
        rw [show v + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (v + ((-n : ℤ) : ℝ) * (2 * Real.pi)) - 2 * Real.pi by push_cast; ring,
          angDist_sub_two_pi_left, ih]
    have h2 : angDist (t - r.arg) 0 = angDist v 0 := by
      rw [show t - r.arg = v + (k₀ : ℝ) * (2 * Real.pi) by dsimp [t]; ring]
      exact hper k₀
    rw [angDist_symm] at h1
    rw [hd_eq, ← h2]
    simpa [angDist_def, sub_zero] using h1
  have hmesh_all : ∀ j ∈ Finset.Icc 1 (μ - 1), u (j + 1) - u j ≤ δ := fun j hj ↦ by
    rw [hu_step]; exact (sub_le_meshSubarc hμ (Finset.mem_Icc.mpr ⟨by omega, by
      have := (Finset.mem_Icc.mp hj).2; omega⟩)).trans hmesh
  have hterm_ang : ∀ j ∈ Finset.Icc 1 (μ - 1),
      ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) -
        ∫ v in (u j)..(u (j + 1)), sinLogKernel a v ≤
      (Real.pi ^ 2 * δ ^ 2 / 96) * ((u (j + 1) - u j) / angDist (u j) 0 ^ 2) := by
    intro j hj; have hj_le : j + 1 ≤ μ := by have := (Finset.mem_Icc.mp hj).2; omega
    have hab : u j ≤ u (j + 1) :=
      hu_mono (a := j) (b := j + 1) ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hj_le⟩ (by omega)
    have hduj_pos : 0 < angDist (u j) 0 := lt_of_lt_of_le hd_pos (hung_u j hj (u j) ⟨le_rfl, hab⟩)
    have hpos_v : ∀ v ∈ Set.Icc (u j) (u (j + 1)), 0 < a + Real.sin (v / 2) ^ 2 := fun v hv ↦ by
      have h2 : (d / Real.pi) ^ 2 ≤ Real.sin (v / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
          ((div_le_div_of_nonneg_right (hung_u j hj v hv) Real.pi_pos.le).trans
            sin_half_ge_angDist) 2
      have hd2 : 0 < (d / Real.pi) ^ 2 := by positivity
      linarith
    have hM_sec : ∀ v ∈ Set.Icc (u j) (u (j + 1)),
        sinLogKernelSecondDeriv a v ≤ Real.pi ^ 2 / (8 * angDist (u j) 0 ^ 2) := fun v hv ↦ by
      have htri : angDist (u j) 0 ≤ angDist v 0 + angDist (u j) v := by
        rw [angDist_def, angDist_def, angDist_def]
        have h1 := Real.distInt_add_le ((v - 0) / (2 * Real.pi)) ((u j - v) / (2 * Real.pi))
        rw [← add_div, show (v - 0) + (u j - v) = u j - 0 by ring] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
        rwa [mul_add] at h2
      have huv : angDist (u j) v ≤ δ :=
        (angDist_le_abs_sub (u j) v).trans
          (abs_le.mpr ⟨by linarith [hv.2, hmesh_all j hj], by linarith [hv.1]⟩)
      have hduj : d ≤ angDist (u j) 0 := hung_u j hj (u j) ⟨le_rfl, hab⟩
      have hv_ge : angDist (u j) 0 / 2 ≤ angDist v 0 := by linarith
      have hsin_v : (angDist (u j) 0 / (2 * Real.pi)) ^ 2 ≤ Real.sin (v / 2) ^ 2 := by
        have hdiv : angDist (u j) 0 / (2 * Real.pi) ≤ |Real.sin (v / 2)| := by
          calc angDist (u j) 0 / (2 * Real.pi)
            _ = (angDist (u j) 0 / 2) / Real.pi := by ring
            _ ≤ angDist v 0 / Real.pi := div_le_div_of_nonneg_right hv_ge Real.pi_pos.le
            _ ≤ |Real.sin (v / 2)| := sin_half_ge_angDist
        simpa [sq_abs] using pow_le_pow_left₀ (div_nonneg hduj_pos.le Real.two_pi_pos.le) hdiv 2
      have hsin_pos : 0 < Real.sin (v / 2) ^ 2 := lt_of_lt_of_le (by positivity) hsin_v
      have h1 := sinLogKernelSecondDeriv_le_inv_32_sin_sq ha_nonneg hsin_pos
      have hden_ge : 32 * (angDist (u j) 0 / (2 * Real.pi)) ^ 2 ≤ 32 * Real.sin (v / 2) ^ 2 := by
        linarith
      refine h1.trans ((one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq ?_)
      field_simp [Real.pi_ne_zero, hduj_pos.ne']; ring
    have htrap := trapezoidal_sub_integral_le_of_second_deriv_le
      (M := Real.pi ^ 2 / (8 * angDist (u j) 0 ^ 2)) hab
      (fun v hv ↦ hasDerivAt_sinLogKernel (hpos_v v hv))
      (fun v hv ↦ hasDerivAt_sinLogKernelDeriv (hpos_v v hv))
      (sinLogKernelSecondDeriv_continuousOn hpos_v) hM_sec
    have hsq_j : (u (j + 1) - u j) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hab) (hmesh_all j hj) 2
    have hcube : (u (j + 1) - u j) ^ 3 ≤ δ ^ 2 * (u (j + 1) - u j) := by
      have h1 : (u (j + 1) - u j) ^ 3 = (u (j + 1) - u j) ^ 2 * (u (j + 1) - u j) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hsq_j (sub_nonneg.mpr hab)
    refine htrap.trans ?_
    rw [show (Real.pi ^ 2 / (8 * angDist (u j) 0 ^ 2)) * (u (j + 1) - u j) ^ 3 / 12 =
        (Real.pi ^ 2 * (u (j + 1) - u j) ^ 3) / (96 * angDist (u j) 0 ^ 2) by ring,
      show (Real.pi ^ 2 * δ ^ 2 / 96) * ((u (j + 1) - u j) / angDist (u j) 0 ^ 2) =
        (Real.pi ^ 2 * (δ ^ 2 * (u (j + 1) - u j))) / (96 * angDist (u j) 0 ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (sq_nonneg Real.pi))
      (by positivity)
  have hsum1 := (Finset.sum_le_sum hterm_ang).trans ((Finset.mul_sum _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left
      (sum_div_angDist_sq_le hd_pos hu1_ge hu1_lt hlen_sub hu_mono hmesh_all hung_u hfar)
      (by positivity)))
  have hpi_sq : Real.pi ^ 2 / 6 ≤ 10 := by
    have h1 : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith
  have hconst_le : (Real.pi ^ 2 * δ ^ 2 / 96) * (16 / d) ≤ 10 * (δ ^ 2 / d) := by
    rw [show (Real.pi ^ 2 * δ ^ 2 / 96) * (16 / d) = (Real.pi ^ 2 / 6) * (δ ^ 2 / d) by ring]
    exact mul_le_mul_of_nonneg_right hpi_sq (by positivity)
  exact hsum1.trans hconst_le

/-- Far-root `O(δ^2 / d)` decay bound for `subarcRootExcess`. -/
theorem subarcRootExcess_le_const_mul_sq_div {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) {δ : ℝ} (hδ0 : 0 < δ)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ) (r : ℂ) (hr0 : r ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 0 μ, unitExp (θExt ω₁ ω₂ θ μ j) ≠ r)
    (hfar : 2 * δ < distSubarc r.arg ω₁ ω₂ δ) :
    subarcRootExcess ω₁ ω₂ θ μ r ≤ 12 * (δ ^ 2 / distSubarc r.arg ω₁ ω₂ δ) := by
  set d : ℝ := distSubarc r.arg ω₁ ω₂ δ; have hd_pos : 0 < d := lt_trans (by positivity) hfar
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); have ha_nonneg : 0 ≤ a := by positivity
  have hθ0_ge : ω₁ - δ / 2 ≤ θExt ω₁ ω₂ θ μ 0 := by
    have hstep0 :=
      (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
    rw [Nat.sub_self, θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    rw [θExt_zero]; linarith
  have h1_sub_0 : 0 ≤ θ 1 - θExt ω₁ ω₂ θ μ 0 ∧ θ 1 - θExt ω₁ ω₂ θ μ 0 ≤ δ := by
    have hstep0 :=
      (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
    rw [Nat.sub_self, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    rw [θExt_zero] at hstep0 ⊢; exact ⟨by linarith, hstep0⟩
  have hω2_sub_μ : 0 ≤ ω₂ - θ μ ∧ ω₂ - θ μ ≤ δ / 2 := by
    have hstep_last :=
      (sub_le_meshSubarc hμ (j := μ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hmesh
    rw [Nat.add_sub_cancel, θExt_succ_self,
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hstep_last
    exact ⟨by linarith, by linarith⟩
  have h1μ : θ 1 ≤ θ μ := hθ.monotoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ
  have hsin_sq_lower : ∀ t ∈ Set.Icc (θExt ω₁ ω₂ θ μ 0) ω₂,
      (d / Real.pi) ^ 2 ≤ Real.sin ((t - r.arg) / 2) ^ 2 := fun t ht ↦ by
    have hd_ang : d ≤ angDist (t - r.arg) 0 := by
      have h1 := distSubarc_le_angDist (ω₁ := ω₁) (ω₂ := ω₂) (α := r.arg) hδ0.le
        (hθ0_ge.trans ht.1) ht.2
      rw [angDist_symm] at h1
      simpa [angDist_def, sub_zero] using h1
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right hd_ang Real.pi_pos.le).trans sin_half_ge_angDist) 2
  have h0_trap : ((θ 1 - θExt ω₁ ω₂ θ μ 0) / 2) *
        (sinLogKernel a (θExt ω₁ ω₂ θ μ 0 - r.arg) + sinLogKernel a (θ 1 - r.arg)) -
      ∫ v in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ 1 - r.arg), sinLogKernel a v ≤ δ ^ 2 / d := by
    have hpos_v : ∀ v ∈ Set.Icc (θExt ω₁ ω₂ θ μ 0 - r.arg) (θ 1 - r.arg),
        0 < a + Real.sin (v / 2) ^ 2 := fun v hv ↦ by
      have h2 := hsin_sq_lower (v + r.arg) ⟨by linarith [hv.1], by linarith [hv.2, h1μ, hθ_hi]⟩
      have h2' : (d / Real.pi) ^ 2 ≤ Real.sin (v / 2) ^ 2 := by simpa using h2
      have hd2 : 0 < (d / Real.pi) ^ 2 := by positivity
      linarith
    have hM : ∀ v ∈ Set.Icc (θExt ω₁ ω₂ θ μ 0 - r.arg) (θ 1 - r.arg),
        sinLogKernelSecondDeriv a v ≤ Real.pi ^ 2 / (32 * d ^ 2) := fun v hv ↦ by
      have h2 : (d / Real.pi) ^ 2 ≤ Real.sin (v / 2) ^ 2 := by
        simpa using hsin_sq_lower (v + r.arg) ⟨by linarith [hv.1], by linarith [hv.2, h1μ, hθ_hi]⟩
      have h1 := sinLogKernelSecondDeriv_le_inv_32_sin_sq ha_nonneg
        (lt_of_lt_of_le (by positivity) h2)
      have hden_ge : 32 * (d / Real.pi) ^ 2 ≤ 32 * Real.sin (v / 2) ^ 2 := by linarith
      refine h1.trans ((one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq ?_)
      field_simp [Real.pi_ne_zero, hd_pos.ne']
    have htrap := trapezoidal_sub_integral_le_of_second_deriv_le (M := Real.pi ^ 2 / (32 * d ^ 2))
      (a := θExt ω₁ ω₂ θ μ 0 - r.arg) (b := θ 1 - r.arg) (by linarith [h1_sub_0.1])
      (fun v hv ↦ hasDerivAt_sinLogKernel (hpos_v v hv))
      (fun v hv ↦ hasDerivAt_sinLogKernelDeriv (hpos_v v hv))
      (sinLogKernelSecondDeriv_continuousOn hpos_v) hM
    rw [show θ 1 - r.arg - (θExt ω₁ ω₂ θ μ 0 - r.arg) = θ 1 - θExt ω₁ ω₂ θ μ 0 by ring] at htrap
    have hcube : (θ 1 - θExt ω₁ ω₂ θ μ 0) ^ 3 ≤ δ ^ 3 :=
      pow_le_pow_left₀ h1_sub_0.1 h1_sub_0.2 3
    have hpi_sq : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    have hle1 : (Real.pi ^ 2 / (32 * d ^ 2)) * (θ 1 - θExt ω₁ ω₂ θ μ 0) ^ 3 / 12 ≤
        (Real.pi ^ 2 / 384) * (δ / d) * (δ ^ 2 / d) := by
      rw [show (Real.pi ^ 2 / 384) * (δ / d) * (δ ^ 2 / d) =
          (Real.pi ^ 2 / (32 * d ^ 2)) * δ ^ 3 / 12 by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube (by positivity)) (by norm_num)
    have hle2 : (Real.pi ^ 2 / 384) * (δ / d) ≤ 1 := by
      have hδd : δ / d ≤ 1 / 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
      have h1 : (Real.pi ^ 2 / 384) * (δ / d) ≤ (3.15 ^ 2 / 384) * (1 / 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hpi_sq (by norm_num)) hδd
          (by positivity) (by positivity)
      linarith
    exact htrap.trans (hle1.trans (by nlinarith [show 0 < δ ^ 2 / d by positivity]))
  have h0μ : θExt ω₁ ω₂ θ μ 0 ≤ θ μ := by
    rw [← θExt_of_mem_Icc (ω₁ := ω₁) (ω₂ := ω₂) (θ := θ) (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)]
    exact monotoneOn_θExt hμ hθ hθ_lo hθ_hi ⟨le_rfl, by omega⟩ ⟨Nat.zero_le _, by omega⟩
      (Nat.zero_le _)
  have hθ_mem : Set.Icc (θ μ) ω₂ ⊆ Set.Icc (θExt ω₁ ω₂ θ μ 0) ω₂ :=
    fun _ ht ↦ ⟨h0μ.trans ht.1, ht.2⟩
  have htail := left_tail_excess_le (a := a) (φ := r.arg) (c0 := θ μ) (c1 := ω₂) ha_nonneg hd_pos
    (by linarith [hω2_sub_μ.1]) hω2_sub_μ.2 fun s hs ↦ hsin_sq_lower s (hθ_mem hs)
  obtain ⟨k₀, u, hu_def, hu1_ge, hu1_lt, hlen_sub, hu_step, hu_mono, hint_u⟩ :=
    shifted_nodes_aux hμ hω₂ hθ hθ_lo hθ_hi a r.arg ha_nonneg
  have htrap_u := far_trap_u_le_ten_mul hμ hθ_hi hδ0 hmesh r hfar rfl hu_def hu1_ge hu1_lt
    hlen_sub hu_step hu_mono
  have hsum_split : ∑ j ∈ Finset.Icc 0 (μ - 1),
      ((θExt ω₁ ω₂ θ μ (j + 1) - θExt ω₁ ω₂ θ μ j) / 2) *
        (sinLogKernel a (θExt ω₁ ω₂ θ μ j - r.arg) +
          sinLogKernel a (θExt ω₁ ω₂ θ μ (j + 1) - r.arg)) =
      ((θ 1 - θExt ω₁ ω₂ θ μ 0) / 2) *
        (sinLogKernel a (θExt ω₁ ω₂ θ μ 0 - r.arg) + sinLogKernel a (θ 1 - r.arg)) +
      ∑ j ∈ Finset.Icc 1 (μ - 1),
        ((u (j + 1) - u j) / 2) * (sinLogKernel a (u j) + sinLogKernel a (u (j + 1))) := by
    have hsplit0 : ∀ (f : ℕ → ℝ) (k : ℕ),
        ∑ j ∈ Finset.Icc 0 k, f j = f 0 + ∑ j ∈ Finset.Icc 1 k, f j :=
      fun f k ↦ by
        induction k with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_Icc_succ_top (Nat.zero_le _),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ih, add_assoc]
    rw [hsplit0]
    congr 1
    · rw [zero_add, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hu_step j, hu_def j, hu_def (j + 1),
        sinLogKernel_sub_int_mul_two_pi, sinLogKernel_sub_int_mul_two_pi]
  have hint_split : ∫ v in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ μ - r.arg), sinLogKernel a v =
      (∫ v in (θExt ω₁ ω₂ θ μ 0 - r.arg)..(θ 1 - r.arg), sinLogKernel a v) +
      ∑ j ∈ Finset.Icc 1 (μ - 1), ∫ v in (u j)..(u (j + 1)), sinLogKernel a v := by
    rw [← hint_u, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sinLogKernel ha_nonneg _ _)
      (intervalIntegrable_sinLogKernel ha_nonneg _ _)]
  rw [subarcRootExcess_eq_sinLogKernel hμ hr0 hne]
  dsimp [a] at h0_trap htail htrap_u hsum_split hint_split ⊢
  rw [hsum_split, hint_split]
  have hsub_u := Finset.sum_sub_distrib (s := Finset.Icc 1 (μ - 1))
    (f := fun j ↦ ((u (j + 1) - u j) / 2) *
      (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u (j + 1))))
    (g := fun j ↦ ∫ v in (u j)..(u (j + 1)), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) v)
  linarith

/-- Far-root `O(δ^2 / d)` decay bound for `subarcRootExcessIcc1` (`1..μ`). -/
theorem subarcRootExcessIcc1_le_const_mul_sq_div {ω₁ ω₂ : ℝ} {θ : ℕ → ℝ} {μ : ℕ} (hμ : 1 ≤ μ)
    (hω₂ : ω₂ ≤ ω₁ + 2 * Real.pi) (hθ : StrictMonoOn θ (Set.Icc 1 μ))
    (hθ_lo : ω₁ ≤ θ 1) (hθ_hi : θ μ ≤ ω₂) {δ : ℝ} (hδ0 : 0 < δ)
    (hmesh : meshSubarc ω₁ ω₂ θ μ ≤ δ) (r : ℂ) (hr0 : r ≠ 0)
    (hne : ∀ j ∈ Finset.Icc 1 μ, unitExp (θ j) ≠ r)
    (hfar : 2 * δ < distSubarc r.arg ω₁ ω₂ δ) :
    subarcRootExcessIcc1 ω₁ ω₂ θ μ r ≤ 12 * (δ ^ 2 / distSubarc r.arg ω₁ ω₂ δ) := by
  set d : ℝ := distSubarc r.arg ω₁ ω₂ δ; have hd_pos : 0 < d := lt_trans (by positivity) hfar
  set a : ℝ := (1 - ‖r‖) ^ 2 / (4 * ‖r‖); have ha_nonneg : 0 ≤ a := by positivity
  have h1_sub_ω1 : 0 ≤ θ 1 - ω₁ ∧ θ 1 - ω₁ ≤ δ / 2 := by
    have hstep0 :=
      (sub_le_meshSubarc hμ (j := 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans hmesh
    rw [Nat.sub_self, θExt_zero, θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, hμ⟩)] at hstep0
    exact ⟨by linarith, by linarith⟩
  have hω2_sub_μ : 0 ≤ ω₂ - θ μ ∧ ω₂ - θ μ ≤ δ / 2 := by
    have hstep_last :=
      (sub_le_meshSubarc hμ (j := μ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hmesh
    rw [Nat.add_sub_cancel, θExt_succ_self,
      θExt_of_mem_Icc (Finset.mem_Icc.mpr ⟨hμ, le_rfl⟩)] at hstep_last
    exact ⟨by linarith, by linarith⟩
  have hsin_sq_lower : ∀ t ∈ Set.Icc ω₁ ω₂,
      (d / Real.pi) ^ 2 ≤ Real.sin ((t - r.arg) / 2) ^ 2 := fun t ht ↦ by
    have hd_ang : d ≤ angDist (t - r.arg) 0 := by
      have h1 := distSubarc_le_angDist (ω₁ := ω₁) (ω₂ := ω₂) (α := r.arg) hδ0.le
        (by linarith [ht.1]) ht.2
      rw [angDist_symm] at h1
      simpa [angDist_def, sub_zero] using h1
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right hd_ang Real.pi_pos.le).trans sin_half_ge_angDist) 2
  have h1μ : θ 1 ≤ θ μ := hθ.monotoneOn ⟨le_rfl, hμ⟩ ⟨hμ, le_rfl⟩ hμ
  have hleft_tail := right_tail_excess_le (a := a) (φ := r.arg) (c0 := ω₁) (c1 := θ 1)
    ha_nonneg hd_pos hθ_lo h1_sub_ω1.2 fun s hs ↦
      hsin_sq_lower s ⟨hs.1, hs.2.trans (h1μ.trans hθ_hi)⟩
  have hright_tail := left_tail_excess_le (a := a) (φ := r.arg) (c0 := θ μ) (c1 := ω₂)
    ha_nonneg hd_pos hθ_hi hω2_sub_μ.2 fun s hs ↦
      hsin_sq_lower s ⟨(hθ_lo.trans h1μ).trans hs.1, hs.2⟩
  obtain ⟨k₀, u, hu_def, hu1_ge, hu1_lt, hlen_sub, hu_step, hu_mono, hint_u⟩ :=
    shifted_nodes_aux hμ hω₂ hθ hθ_lo hθ_hi a r.arg ha_nonneg
  have htrap_u := far_trap_u_le_ten_mul hμ hθ_hi hδ0 hmesh r hfar rfl hu_def hu1_ge hu1_lt
    hlen_sub hu_step hu_mono
  rw [subarcRootExcessIcc1_eq_sinLogKernel hμ hr0 hne]
  dsimp [a] at hleft_tail hright_tail hint_u htrap_u ⊢
  rw [hint_u]; simp_rw [← hu_step]
  have hper_u : ∀ j, sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) =
      sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (θExt ω₁ ω₂ θ μ j - r.arg) := fun j ↦ by
    rw [hu_def j]; exact sinLogKernel_sub_int_mul_two_pi _ _ _
  simp_rw [← hper_u]
  have hsub_u := Finset.sum_sub_distrib (s := Finset.Icc 1 (μ - 1))
    (f := fun j ↦ ((u (j + 1) - u j) / 2) *
      (sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u j) +
        sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) (u (j + 1))))
    (g := fun j ↦ ∫ v in (u j)..(u (j + 1)), sinLogKernel ((1 - ‖r‖) ^ 2 / (4 * ‖r‖)) v)
  linarith

end Papers.arxiv_1406_2233
