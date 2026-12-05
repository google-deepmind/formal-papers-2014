module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kirac, "On the Riesz Basisness
   of Systems Composed of Root Functions of Periodic Boundary Value Problems", arXiv:1407.0216,
   https://arxiv.org/abs/1407.0216. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_0216.SpectralCore

import Mathlib.Analysis.PSeries
import Papers.arxiv_1407_0216.Oscillatory

/-!
# Nonself-Adjoint Periodic and Antiperiodic Sturm–Liouville Operators: Perturbed Riesz Projections

Spectral clustering dichotomy, perturbed pair and cumulative spectral cycles, idempotence, disjoint
orthogonality, inductive additivity of cumulative Riesz projections, and the wide-circle $O(1/m)$
pair-projection perturbation estimate for Alp Arslan Kıraç, *On the Riesz Basisness of Systems
Composed of Root Functions of Periodic Boundary Value Problems* (`arXiv:1407.0216v1`,
https://arxiv.org/abs/1407.0216).

## Main declarations

* `SturmLiouville.disjoint_ball_unperturbedEigenvalue_of_ne`,
  `SturmLiouville.mem_resolventSet_hillOperator_exterior`,
  `SturmLiouville.mem_spectrum_hillOperator_dichotomy`,
  `SturmLiouville.isSpectralCycle_pairCycle`,
  `SturmLiouville.isSpectralCycle_cumulativeCycle`: ball disjointness, exterior resolvent
  localization, spectral clustering dichotomy, and perturbed spectral cycles.
* `SturmLiouville.pairProjection_mul_self`, `SturmLiouville.cumulativeProjection_mul_self`,
  `SturmLiouville.pairProjection_mul_eq_zero_of_ne`,
  `SturmLiouville.cumulativeProjection_succ`,
  `SturmLiouville.cumulativeProjection_eq_add_sum_Ioc`: idempotence, mutual orthogonality, and
  additivity of the perturbed spectral projections.
* `SturmLiouville.exists_norm_pairProjection_sub_zero_le`: wide-circle $O(1/m)$ perturbation
  estimate $\|P_{m,q,\nu} - P_{m,0,\nu}\| \le C / m$.

## Source correspondence

* Spectral clustering into pairs near $(2m\pi)^2$ (and $((2m+1)\pi)^2$) and $O(1/m)$ Riesz
  projection proximity to unperturbed pair projections (lines 159–220, 535–544):
  `SturmLiouville.mem_spectrum_hillOperator_dichotomy`,
  `SturmLiouville.cumulativeProjection_eq_add_sum_Ioc`,
  `SturmLiouville.exists_norm_pairProjection_sub_zero_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1407_0216.SturmLiouville

open Complex Filter MeasureTheory Metric Set TauCeti.Contour
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Spectral dichotomy, projection algebra, and wide-circle perturbation -/

private theorem dist_unperturbedEigenvalue_gt_two_mul_localizationRadius {ν : ℕ}
    (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    {m₁ m₂ : ℕ} (hm₁ : spectralThreshold ν q ≤ m₁) (hm₂ : spectralThreshold ν q ≤ m₂)
    (hne : m₁ ≠ m₂) :
    2 * localizationRadius q <
      dist (unperturbedEigenvalue ν (m₁ : ℤ)) (unperturbedEigenvalue ν (m₂ : ℤ)) := by
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · rw [dist_comm]
    exact this hm₂ hm₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hgap := (spectralThreshold_spec hν hq).2.2.1 m₁ hm₁
  have hm₂_ge : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
  have hle : (2 * (m₁ : ℝ) + (ν : ℝ) + 2) ^ 2 - (2 * (m₁ : ℝ) + (ν : ℝ)) ^ 2 ≤
      (2 * (m₂ : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m₁ : ℝ) + (ν : ℝ)) ^ 2 := by
    have : 0 ≤ 2 * (m₁ : ℝ) + (ν : ℝ) := by positivity
    nlinarith
  have hpos : 0 ≤ (2 * (m₂ : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m₁ : ℝ) + (ν : ℝ)) ^ 2 := by
    have : 0 ≤ 2 * (m₁ : ℝ) + (ν : ℝ) := by positivity
    nlinarith
  rw [dist_eq_norm, norm_unperturbedEigenvalue_sub_eq]
  have heq : |(2 * ((m₁ : ℤ) : ℝ) + (ν : ℝ)) ^ 2 - (2 * ((m₂ : ℤ) : ℝ) + (ν : ℝ)) ^ 2| =
      (2 * (m₂ : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m₁ : ℝ) + (ν : ℝ)) ^ 2 := by
    push_cast
    rw [← abs_neg, neg_sub, abs_of_nonneg]; exact hpos
  rw [heq]
  nlinarith [sq_nonneg Real.pi]

/-- Pair localization balls `Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)`
are pairwise disjoint for distinct indices `m₁ ≠ m₂` at or above `spectralThreshold ν q`. -/
theorem disjoint_ball_unperturbedEigenvalue_of_ne {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m₁ m₂ : ℕ}
    (hm₁ : spectralThreshold ν q ≤ m₁) (hm₂ : spectralThreshold ν q ≤ m₂) (hne : m₁ ≠ m₂) :
    Disjoint (Metric.ball (unperturbedEigenvalue ν (m₁ : ℤ)) (localizationRadius q))
      (Metric.ball (unperturbedEigenvalue ν (m₂ : ℤ)) (localizationRadius q)) :=
  Metric.ball_disjoint_ball
    ((dist_unperturbedEigenvalue_gt_two_mul_localizationRadius hν hq hm₁ hm₂ hne).le.trans_eq'
      (by ring))

/-- For `M ≥ spectralThreshold ν q`, `unperturbedEigenvalue ν (m : ℤ)` lies in
`Metric.ball 0 (spectralCutoffRadius ν M)` if and only if `m ≤ M`. -/
theorem mem_ball_zero_spectralCutoffRadius_iff (ν : ℕ) (M m : ℕ) :
    unperturbedEigenvalue ν (m : ℤ) ∈ Metric.ball 0 (spectralCutoffRadius ν M) ↔ m ≤ M := by
  rw [mem_ball, dist_zero_right, norm_unperturbedEigenvalue, spectralCutoffRadius_def]
  have h1 : 0 ≤ (2 * (m : ℝ) + (ν : ℝ)) * Real.pi := by positivity
  have h2 : 0 < (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi := by positivity
  rw [sq_lt_sq]
  push_cast
  rw [abs_of_nonneg h1, abs_of_pos h2, mul_lt_mul_iff_left₀ Real.pi_pos]
  constructor
  · intro hlt
    have : (m : ℝ) < (M : ℝ) + 1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · intro hmM
    have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
    linarith

/-- For `M ≥ spectralThreshold ν q` and `M + 1 ≤ m`, the pair ball around
`unperturbedEigenvalue ν (m : ℤ)` is disjoint from
`Metric.closedBall 0 (spectralCutoffRadius ν M)`. -/
theorem disjoint_ball_unperturbedEigenvalue_closedBall_cutoff {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M m : ℕ}
    (hM : spectralThreshold ν q ≤ M) (hm : M + 1 ≤ m) :
    Disjoint (Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q))
      (Metric.closedBall 0 (spectralCutoffRadius ν M)) := by
  refine Metric.ball_disjoint_closedBall ?_
  have hsep := (spectralThreshold_spec hν hq).2.2.2.1 M hM
  have hmono : ‖unperturbedEigenvalue ν (M + 1 : ℤ)‖ ≤ ‖unperturbedEigenvalue ν (m : ℤ)‖ := by
    rw [norm_unperturbedEigenvalue, norm_unperturbedEigenvalue]
    have hm' : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 0 ≤ (2 * ((M : ℝ) + 1) + (ν : ℝ)) * Real.pi := by positivity
    have h2 : (2 * ((M : ℝ) + 1) + (ν : ℝ)) * Real.pi ≤
        (2 * (m : ℝ) + (ν : ℝ)) * Real.pi := by nlinarith [Real.pi_pos]
    push_cast
    exact sq_le_sq' (by linarith) h2
  rw [dist_zero_right]
  linarith

/-- For `M ≥ spectralThreshold ν q` and `m ≤ M`, the closed pair ball around
`unperturbedEigenvalue ν (m : ℤ)` is contained in
`Metric.ball 0 (spectralCutoffRadius ν M)`. -/
theorem closedBall_unperturbedEigenvalue_subset_ball_cutoff {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M m : ℕ}
    (hM : spectralThreshold ν q ≤ M) (hmM : m ≤ M) :
    Metric.closedBall (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) ⊆
      Metric.ball 0 (spectralCutoffRadius ν M) := by
  intro z hz
  rw [mem_closedBall] at hz
  rw [mem_ball, dist_zero_right]
  have htri : ‖z‖ ≤ ‖unperturbedEigenvalue ν (m : ℤ)‖ + localizationRadius q := by
    calc
      ‖z‖ ≤ ‖unperturbedEigenvalue ν (m : ℤ)‖ + ‖z - unperturbedEigenvalue ν (m : ℤ)‖ :=
        norm_le_norm_add_norm_sub' z _
      _ ≤ ‖unperturbedEigenvalue ν (m : ℤ)‖ + localizationRadius q := by
        gcongr; rwa [← dist_eq_norm]
  have hmono : ‖unperturbedEigenvalue ν (m : ℤ)‖ ≤ ‖unperturbedEigenvalue ν (M : ℤ)‖ := by
    rw [norm_unperturbedEigenvalue, norm_unperturbedEigenvalue]
    have hm' : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
    have h1 : 0 ≤ (2 * (m : ℝ) + (ν : ℝ)) * Real.pi := by positivity
    have h2 : (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ≤ (2 * (M : ℝ) + (ν : ℝ)) * Real.pi := by
      nlinarith [Real.pi_pos]
    push_cast
    exact sq_le_sq' (by linarith) h2
  have hgap : localizationRadius q <
      spectralCutoffRadius ν M - ‖unperturbedEigenvalue ν (M : ℤ)‖ := by
    rw [spectralCutoffRadius_def, norm_unperturbedEigenvalue]
    have hdiff : ((2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2 -
        ((2 * (M : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 =
        Real.pi ^ 2 * (4 * (M : ℝ) + 2 * (ν : ℝ) + 1) := by ring
    push_cast
    rw [hdiff]
    have hrad := (spectralThreshold_spec hν hq).2.1
    have hM' : (spectralThreshold ν q : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    have hpi2 : 0 < Real.pi ^ 2 := by positivity
    nlinarith
  linarith

/-- Birman–Schwinger operator bound $\|K_z\| \le 1/2$ on the pair circle around $\mu_{m,\nu}$. -/
theorem exterior_bound_of_sphere_pair {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m)
    {z : ℂ} (hz : z ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)) :
    (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧ ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 := by
  rw [mem_sphere] at hz
  refine (spectralThreshold_spec hν hq).2.2.2.2 z (fun m' hm' ↦ ?_) ?_
  · by_cases heq : m' = m
    · subst heq; exact hz.ge
    · have hdisj := dist_unperturbedEigenvalue_gt_two_mul_localizationRadius hν hq hm hm'
        (Ne.symm heq)
      have htri : dist (unperturbedEigenvalue ν (m : ℤ)) (unperturbedEigenvalue ν (m' : ℤ)) ≤
          dist z (unperturbedEigenvalue ν (m : ℤ)) + dist z (unperturbedEigenvalue ν (m' : ℤ)) :=
        dist_triangle_left _ _ _
      linarith
  · have hmono : ‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ ≤
        ‖unperturbedEigenvalue ν (m : ℤ)‖ := by
      rw [norm_unperturbedEigenvalue, norm_unperturbedEigenvalue]
      have hm' : (spectralThreshold ν q : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have h1 : 0 ≤ (2 * (spectralThreshold ν q : ℝ) + (ν : ℝ)) * Real.pi := by positivity
      have h2 : (2 * (spectralThreshold ν q : ℝ) + (ν : ℝ)) * Real.pi ≤
          (2 * (m : ℝ) + (ν : ℝ)) * Real.pi := by
        nlinarith [Real.pi_pos]
      push_cast
      exact sq_le_sq' (by linarith) h2
    have htri : ‖unperturbedEigenvalue ν (m : ℤ)‖ - ‖z - unperturbedEigenvalue ν (m : ℤ)‖ ≤
        ‖z‖ := by
      have h1 : ‖unperturbedEigenvalue ν (m : ℤ)‖ - ‖z‖ ≤
          ‖unperturbedEigenvalue ν (m : ℤ) - z‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at h1
      linarith
    have hdist : ‖z - unperturbedEigenvalue ν (m : ℤ)‖ = localizationRadius q := by
      rwa [← dist_eq_norm]
    rw [dist_zero_right]
    linarith

/-- Birman–Schwinger operator bound $\|K_z\| \le 1/2$ on the cutoff circle of radius
`spectralCutoffRadius ν M`. -/
theorem exterior_bound_of_sphere_cutoff {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M)
    {z : ℂ} (hz : z ∈ Metric.sphere 0 (spectralCutoffRadius ν M)) :
    (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧ ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 := by
  rw [mem_sphere, dist_zero_right] at hz
  refine (spectralThreshold_spec hν hq).2.2.2.2 z (fun m hm ↦ ?_) ?_
  · rcases le_or_gt m M with hmM | hMm
    · have hsub := closedBall_unperturbedEigenvalue_subset_ball_cutoff hν hq hM hmM
      by_contra hlt
      push Not at hlt
      have hmem : z ∈ Metric.ball 0 (spectralCutoffRadius ν M) :=
        hsub (mem_closedBall.mpr hlt.le)
      rw [mem_ball, dist_zero_right] at hmem
      linarith
    · have hdisj := disjoint_ball_unperturbedEigenvalue_closedBall_cutoff hν hq hM hMm
      have hz_cb : z ∈ Metric.closedBall 0 (spectralCutoffRadius ν M) :=
        mem_closedBall.mpr (by rw [dist_zero_right, hz])
      by_contra hlt
      push Not at hlt
      exact hdisj.notMem_of_mem_left (mem_ball.mpr hlt) hz_cb
  · have hcut_le : spectralCutoffRadius ν (spectralThreshold ν q) ≤ spectralCutoffRadius ν M := by
      rw [spectralCutoffRadius_def, spectralCutoffRadius_def]
      have hM' : (spectralThreshold ν q : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      have h1 : 0 ≤ (2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) * Real.pi := by positivity
      have h2 : (2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) * Real.pi ≤
          (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi := by nlinarith [Real.pi_pos]
      exact sq_le_sq' (by linarith) h2
    have hlt_cut : ‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ <
        spectralCutoffRadius ν (spectralThreshold ν q) := by
      simpa [mem_ball, dist_zero_right] using
        (mem_ball_zero_spectralCutoffRadius_iff ν (spectralThreshold ν q)
          (spectralThreshold ν q)).mpr le_rfl
    have hnn : 0 ≤ localizationRadius q := (localizationRadius_pos q).le
    rw [dist_zero_right, hz]
    linarith

/-- **Naimark exterior resolvent localization.** Every point $z \in \mathbb{C}$ satisfying
`‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ - localizationRadius q ≤ dist z 0`
and lying outside all pair balls
`Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)`
for `m ≥ spectralThreshold ν q` belongs to the resolvent set of `hillOperator q ((-1) ^ ν)`. -/
theorem mem_resolventSet_hillOperator_exterior {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {z : ℂ}
    (hball : ∀ m : ℕ, spectralThreshold ν q ≤ m →
      localizationRadius q ≤ dist z (unperturbedEigenvalue ν (m : ℤ)))
    (hcut : ‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ - localizationRadius q ≤
      dist z 0) :
    z ∈ (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet := by
  obtain ⟨hz, hK⟩ := (spectralThreshold_spec hν hq).2.2.2.2 z hball hcut
  exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hz
    (hK.trans_lt (by norm_num))

/-- **Spectral dichotomy for `hillOperator q ((-1) ^ ν)`.** Every spectral value of
`hillOperator q ((-1) ^ ν)` lies either inside
`Metric.ball 0 (spectralCutoffRadius ν (spectralThreshold ν q))`
or inside a pair ball `Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)` for a
unique `m ≥ spectralThreshold ν q`. -/
theorem mem_spectrum_hillOperator_dichotomy {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {z : ℂ}
    (hz : z ∈ (hillOperator q ((-1 : ℂ) ^ ν)).spectrum) :
    z ∈ Metric.ball 0 (spectralCutoffRadius ν (spectralThreshold ν q)) ∨
      ∃ m : ℕ, spectralThreshold ν q ≤ m ∧
        z ∈ Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hcut_not, hball_not⟩ := hnot
  rw [mem_ball, not_lt] at hcut_not
  have hlt_cut : ‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ <
      spectralCutoffRadius ν (spectralThreshold ν q) := by
    simpa [mem_ball, dist_zero_right] using
      (mem_ball_zero_spectralCutoffRadius_iff ν (spectralThreshold ν q)
        (spectralThreshold ν q)).mpr le_rfl
  have hcut_ge : ‖unperturbedEigenvalue ν (spectralThreshold ν q : ℤ)‖ - localizationRadius q ≤
      dist z 0 := by
    have := (localizationRadius_pos q).le
    linarith
  have hres := mem_resolventSet_hillOperator_exterior hν hq
    (fun m hm ↦ not_lt.mp (by simpa [mem_ball] using hball_not m hm)) hcut_ge
  exact (LinearPMap.mem_spectrum_iff _ z).mp hz hres

/-- For `m ≥ spectralThreshold ν q`, `pairCycle ν q m` is a spectral cycle for
`(hillOperator q ((-1) ^ ν)).spectrum ∩`
`Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q)`. -/
theorem isSpectralCycle_pairCycle {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    IsSpectralCycle (hillOperator q ((-1 : ℂ) ^ ν))
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q))
      (pairCycle ν q m) := by
  rw [pairCycle_def]
  refine isSpectralCycle_inter_ball_circleCycle (localizationRadius_pos q) fun z hz ↦ ?_
  obtain ⟨hze, hK⟩ := exterior_bound_of_sphere_pair hν hq hm hz
  exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hze
    (hK.trans_lt (by norm_num))

/-- For `M ≥ spectralThreshold ν q`, `cumulativeCycle ν M` is a spectral cycle for
`(hillOperator q ((-1) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν M)`. -/
theorem isSpectralCycle_cumulativeCycle {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    IsSpectralCycle (hillOperator q ((-1 : ℂ) ^ ν))
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν M))
      (cumulativeCycle ν M) := by
  rw [cumulativeCycle_def]
  refine isSpectralCycle_inter_ball_circleCycle (spectralCutoffRadius_pos ν M) fun z hz ↦ ?_
  obtain ⟨hze, hK⟩ := exterior_bound_of_sphere_cutoff hν hq hM hz
  exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hze
    (hK.trans_lt (by norm_num))

/-! ### Perturbed pair and cumulative Riesz projections, idempotence, orthogonality, additivity -/

/-- Idempotence of `pairProjection ν q m` for `m ≥ spectralThreshold ν q`. -/
theorem pairProjection_mul_self {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ} (hm : spectralThreshold ν q ≤ m) :
    pairProjection ν q m * pairProjection ν q m = pairProjection ν q m := by
  rw [pairProjection_def]
  exact rieszProjection_mul_self (isSpectralCycle_pairCycle hν hq hm)

/-- Idempotence of `cumulativeProjection ν q M` for `M ≥ spectralThreshold ν q`. -/
theorem cumulativeProjection_mul_self {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    cumulativeProjection ν q M * cumulativeProjection ν q M = cumulativeProjection ν q M := by
  rw [cumulativeProjection_def]
  exact rieszProjection_mul_self (isSpectralCycle_cumulativeCycle hν hq hM)

/-- Orthogonality of distinct pair projections `pairProjection ν q m₁` and `pairProjection ν q m₂`
for `m₁, m₂ ≥ spectralThreshold ν q` and `m₁ ≠ m₂`. -/
theorem pairProjection_mul_eq_zero_of_ne {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m₁ m₂ : ℕ}
    (hm₁ : spectralThreshold ν q ≤ m₁) (hm₂ : spectralThreshold ν q ≤ m₂) (hne : m₁ ≠ m₂) :
    pairProjection ν q m₁ * pairProjection ν q m₂ = 0 := by
  rw [pairProjection_def, pairProjection_def]
  refine rieszProjection_mul_eq_zero (isSpectralCycle_pairCycle hν hq hm₁)
    (isSpectralCycle_pairCycle hν hq hm₂) ?_
  exact (disjoint_ball_unperturbedEigenvalue_of_ne hν hq hm₁ hm₂ hne).mono
    inter_subset_right inter_subset_right

/-- Orthogonality between `cumulativeProjection ν q M` and `pairProjection ν q m` for
`spectralThreshold ν q ≤ M` and `M + 1 ≤ m`. -/
theorem cumulativeProjection_mul_pairProjection_eq_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M m : ℕ}
    (hM : spectralThreshold ν q ≤ M) (hm : M + 1 ≤ m) :
    cumulativeProjection ν q M * pairProjection ν q m = 0 := by
  rw [cumulativeProjection_def, pairProjection_def]
  refine rieszProjection_mul_eq_zero (isSpectralCycle_cumulativeCycle hν hq hM)
    (isSpectralCycle_pairCycle hν hq (hM.trans (Nat.le_trans (Nat.le_succ M) hm))) ?_
  exact (disjoint_ball_unperturbedEigenvalue_closedBall_cutoff hν hq hM hm).symm.mono
    (inter_subset_right.trans ball_subset_closedBall) inter_subset_right

/-- Orthogonality between `pairProjection ν q m` and `cumulativeProjection ν q M` for
`spectralThreshold ν q ≤ M` and `M + 1 ≤ m`. -/
theorem pairProjection_mul_cumulativeProjection_eq_zero {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M m : ℕ}
    (hM : spectralThreshold ν q ≤ M) (hm : M + 1 ≤ m) :
    pairProjection ν q m * cumulativeProjection ν q M = 0 := by
  rw [cumulativeProjection_def, pairProjection_def]
  refine rieszProjection_mul_eq_zero
    (isSpectralCycle_pairCycle hν hq (hM.trans (Nat.le_trans (Nat.le_succ M) hm)))
    (isSpectralCycle_cumulativeCycle hν hq hM) ?_
  exact (disjoint_ball_unperturbedEigenvalue_closedBall_cutoff hν hq hM hm).mono
    inter_subset_right (inter_subset_right.trans ball_subset_closedBall)

private lemma spectrum_inter_cutoff_succ_eq_union {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν (M + 1))) =
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν M)) ∪
        ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
          Metric.ball (unperturbedEigenvalue ν (M + 1 : ℤ)) (localizationRadius q)) := by
  ext z
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hz_spec, hz_M1⟩
    rcases mem_spectrum_hillOperator_dichotomy hν hq hz_spec with hz_M0 | ⟨m, hm_ge, hm_ball⟩
    · left
      refine ⟨hz_spec, mem_ball.mpr ?_⟩
      have hle : spectralCutoffRadius ν (spectralThreshold ν q) ≤ spectralCutoffRadius ν M := by
        rw [spectralCutoffRadius_def, spectralCutoffRadius_def]
        have hM' : (spectralThreshold ν q : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
        have h1 : 0 ≤ (2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) * Real.pi := by positivity
        have h2 : (2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) * Real.pi ≤
            (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi := by nlinarith [Real.pi_pos]
        exact sq_le_sq' (by linarith) h2
      exact (mem_ball.mp hz_M0).trans_le hle
    · rcases Nat.lt_trichotomy m (M + 1) with hlt | rfl | hgt
      · left
        have hmM : m ≤ M := Nat.lt_succ_iff.mp hlt
        exact ⟨hz_spec, closedBall_unperturbedEigenvalue_subset_ball_cutoff hν hq hM hmM
          (ball_subset_closedBall hm_ball)⟩
      · right; exact ⟨hz_spec, hm_ball⟩
      · exfalso
        have hdisj := disjoint_ball_unperturbedEigenvalue_closedBall_cutoff hν hq (M := M + 1)
          (by omega) (by omega : M + 1 + 1 ≤ m)
        exact Set.disjoint_left.mp hdisj hm_ball (ball_subset_closedBall hz_M1)
  · rintro (⟨hz_spec, hz_M⟩ | ⟨hz_spec, hz_ball⟩)
    · refine ⟨hz_spec, mem_ball.mpr ?_⟩
      have hlt : spectralCutoffRadius ν M < spectralCutoffRadius ν (M + 1) := by
        rw [spectralCutoffRadius_def, spectralCutoffRadius_def]
        have h1 : 0 ≤ (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi := by positivity
        have h2 : (2 * (M : ℝ) + 1 + (ν : ℝ)) * Real.pi <
            (2 * ((M + 1 : ℕ) : ℝ) + 1 + (ν : ℝ)) * Real.pi := by
          push_cast; nlinarith [Real.pi_pos]
        exact sq_lt_sq' (by linarith) h2
      exact (mem_ball.mp hz_M).trans hlt
    · exact ⟨hz_spec,
        closedBall_unperturbedEigenvalue_subset_ball_cutoff hν hq
          (by omega : spectralThreshold ν q ≤ M + 1)
          le_rfl (ball_subset_closedBall hz_ball)⟩

/-- **Inductive additivity of cumulative projections.** For `M ≥ spectralThreshold ν q`,
`cumulativeProjection ν q (M + 1) = cumulativeProjection ν q M + pairProjection ν q (M + 1)`. -/
theorem cumulativeProjection_succ {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    cumulativeProjection ν q (M + 1) =
      cumulativeProjection ν q M + pairProjection ν q (M + 1) := by
  rw [cumulativeProjection_def, cumulativeProjection_def, pairProjection_def]
  have hsc_M1 := isSpectralCycle_cumulativeCycle hν hq (by omega : spectralThreshold ν q ≤ M + 1)
  rw [spectrum_inter_cutoff_succ_eq_union hν hq hM] at hsc_M1
  have hsc_M := isSpectralCycle_cumulativeCycle hν hq hM
  have hsc_pair := isSpectralCycle_pairCycle hν hq (by omega : spectralThreshold ν q ≤ M + 1)
  have hdisj : Disjoint
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩ Metric.ball 0 (spectralCutoffRadius ν M))
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (M + 1 : ℤ)) (localizationRadius q)) :=
    (disjoint_ball_unperturbedEigenvalue_closedBall_cutoff hν hq hM le_rfl).symm.mono
      (inter_subset_right.trans ball_subset_closedBall) inter_subset_right
  exact rieszProjection_union hsc_M1 hsc_M hsc_pair hdisj

/-- **Cumulative telescoping decomposition.** For `M ≥ spectralThreshold ν q`,
`cumulativeProjection ν q M` equals `cumulativeProjection ν q (spectralThreshold ν q)` plus
`∑ m ∈ Finset.Ioc (spectralThreshold ν q) M, pairProjection ν q m`. -/
theorem cumulativeProjection_eq_add_sum_Ioc {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {M : ℕ} (hM : spectralThreshold ν q ≤ M) :
    cumulativeProjection ν q M =
      cumulativeProjection ν q (spectralThreshold ν q) +
        ∑ m ∈ Finset.Ioc (spectralThreshold ν q) M, pairProjection ν q m := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [cumulativeProjection_succ hν hq hk, ih]
    have hIoc : Finset.Ioc (spectralThreshold ν q) (k + 1) =
        insert (k + 1) (Finset.Ioc (spectralThreshold ν q) k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), add_assoc, add_comm (pairProjection ν q (k + 1)),
      ← add_assoc]





/-! ### Wide-circle perturbation estimate and two-dimensionality of $V_m$ -/

private lemma pair_sum_inv_sq_offpair_pt {ν m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz_norm : ‖z - unperturbedEigenvalue ν (m : ℤ)‖ = ((2 * m + ν : ℕ) : ℝ) * Real.pi ^ 2)
    {k : ℤ} (hkm : ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ))) :
    1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 ≤
      (2 / (((2 * m + ν : ℕ) : ℝ) ^ 2 * Real.pi ^ 4)) *
        (1 / (((m : ℤ) - k : ℤ) : ℝ) ^ 2 +
          1 / ((((2 * m + ν : ℕ) : ℤ) - ((m : ℤ) - k) : ℤ) : ℝ) ^ 2) := by
  let K : ℕ := 2 * m + ν
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let R : ℝ := (K : ℝ) * Real.pi ^ 2
  have hσ_ne0 : (m : ℤ) - k ≠ 0 := by omega
  have hτ_ne0 : (K : ℤ) - ((m : ℤ) - k) ≠ 0 := by dsimp only [K]; omega
  have h2R : 2 * R ≤ ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ := by
    rw [norm_unperturbedEigenvalue_sub_eq]
    have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm hkm
    dsimp only [R, K]; push_cast
    nlinarith [sq_nonneg Real.pi]
  have hdiff_ge := half_unperturbed_diff_le_norm_sub hz_norm h2R
  have hfac :
      |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| =
        4 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by
    have h1 : (2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2 =
        -4 * ((m : ℤ) - k : ℝ) * ((K : ℤ) - ((m : ℤ) - k) : ℝ) := by
      dsimp only [K]; push_cast; ring
    rw [h1, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hσ_r : ((m : ℤ) - k : ℝ) ≠ 0 := by exact_mod_cast hσ_ne0
  have hτ_r : ((K : ℤ) - ((m : ℤ) - k) : ℝ) ≠ 0 := by exact_mod_cast hτ_ne0
  have hpos_den : 0 < 2 * Real.pi ^ 2 * |((m : ℤ) - k : ℝ)| *
      |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by positivity
  have h1 : 1 / ‖z - unperturbedEigenvalue ν k‖ ≤
      1 / (2 * Real.pi ^ 2 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) := by
    refine one_div_le_one_div_of_le hpos_den ?_
    calc
      2 * Real.pi ^ 2 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|
          = Real.pi ^ 2 * (4 * |((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) / 2 := by
            ring
      _ = Real.pi ^ 2 * |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| / 2 := by
            rw [hfac]
      _ ≤ ‖z - unperturbedEigenvalue ν k‖ := hdiff_ge
  have hpart : (K : ℝ) / (|((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) ≤
      1 / |((m : ℤ) - k : ℝ)| + 1 / |((K : ℤ) - ((m : ℤ) - k) : ℝ)| := by
    have hid : 1 / ((m : ℤ) - k : ℝ) + 1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) =
        (K : ℝ) / (((m : ℤ) - k : ℝ) * ((K : ℤ) - ((m : ℤ) - k) : ℝ)) := by
      push_cast at hσ_r hτ_r ⊢; field_simp [hσ_r, hτ_r]; ring
    have htri := abs_add_le (1 / ((m : ℤ) - k : ℝ)) (1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ))
    rw [hid] at htri
    rw [abs_div, abs_of_pos hK_real, abs_mul, abs_div, abs_div, abs_one] at htri
    exact htri
  have hsq_bound : 1 / (((m : ℤ) - k : ℝ) ^ 2 * ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2) ≤
      (2 / (K : ℝ) ^ 2) * (1 / ((m : ℤ) - k : ℝ) ^ 2 +
        1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2) := by
    have hpow := pow_le_pow_left₀ (by positivity) hpart 2
    have h2sq : (1 / |((m : ℤ) - k : ℝ)| + 1 / |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) ^ 2 ≤
        2 * (1 / ((m : ℤ) - k : ℝ) ^ 2 + 1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2) := by
      rw [add_sq, div_pow, div_pow, one_pow, sq_abs, sq_abs]
      have hsub : 0 ≤ (1 / |((m : ℤ) - k : ℝ)| - 1 / |((K : ℤ) - ((m : ℤ) - k) : ℝ)|) ^ 2 :=
        sq_nonneg _
      rw [sub_sq, div_pow, div_pow, one_pow, sq_abs, sq_abs] at hsub
      linarith
    have hle2 : ((K : ℝ) / (|((m : ℤ) - k : ℝ)| * |((K : ℤ) - ((m : ℤ) - k) : ℝ)|)) ^ 2 ≤
        2 * (1 / ((m : ℤ) - k : ℝ) ^ 2 + 1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2) :=
      hpow.trans h2sq
    rw [div_pow, mul_pow, sq_abs, sq_abs] at hle2
    have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hK_real.ne'
    calc
      1 / (((m : ℤ) - k : ℝ) ^ 2 * ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2)
          = ((K : ℝ) ^ 2 / (((m : ℤ) - k : ℝ) ^ 2 * ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2)) /
              (K : ℝ) ^ 2 := by
            field_simp [hK2]
      _ ≤ (2 * (1 / ((m : ℤ) - k : ℝ) ^ 2 + 1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2)) /
            (K : ℝ) ^ 2 := div_le_div_of_nonneg_right hle2 (by positivity)
      _ = (2 / (K : ℝ) ^ 2) * (1 / ((m : ℤ) - k : ℝ) ^ 2 +
            1 / ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2) := by ring
  have hnorm_sq : 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 ≤
      1 / (4 * Real.pi ^ 4 * (((m : ℤ) - k : ℝ) ^ 2 *
        ((K : ℤ) - ((m : ℤ) - k) : ℝ) ^ 2)) := by
    have h1sq := pow_le_pow_left₀ (by positivity) h1 2
    rw [one_div_pow, one_div_pow] at h1sq
    refine h1sq.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hnonneg : 0 ≤ 1 / ((m : ℝ) - (k : ℝ)) ^ 2 +
      1 / ((K : ℝ) - ((m : ℝ) - (k : ℝ))) ^ 2 := by positivity
  have hcoef' : (1 / (4 * Real.pi ^ 4)) * (2 / (K : ℝ) ^ 2) ≤
      2 / ((K : ℝ) ^ 2 * Real.pi ^ 4) := by
    have hden : 0 < (K : ℝ) ^ 2 * Real.pi ^ 4 := by positivity
    calc
      (1 / (4 * Real.pi ^ 4)) * (2 / (K : ℝ) ^ 2) =
          (1 / 2) / ((K : ℝ) ^ 2 * Real.pi ^ 4) := by ring
      _ ≤ 2 / ((K : ℝ) ^ 2 * Real.pi ^ 4) :=
          div_le_div_of_nonneg_right (by norm_num) hden.le
  push_cast at hsq_bound hnorm_sq
  have h_step1 : 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 ≤
      (1 / (4 * Real.pi ^ 4)) *
        (1 / (((m : ℝ) - k) ^ 2 * ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) := by
    have hnorm_sq' : 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2 ≤
        1 / (4 * Real.pi ^ 4 * (((m : ℝ) - k) ^ 2 * ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using hnorm_sq
    calc
      1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
          ≤ 1 / (4 * Real.pi ^ 4 * (((m : ℝ) - k) ^ 2 * ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) :=
        hnorm_sq'
      _ = (1 / (4 * Real.pi ^ 4)) *
          (1 / (((m : ℝ) - k) ^ 2 * ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) := by
        rw [one_div_mul_one_div, mul_assoc]
  calc
    1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
        ≤ (1 / (4 * Real.pi ^ 4)) *
            (1 / (((m : ℝ) - k) ^ 2 * ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) := h_step1
    _ ≤ (1 / (4 * Real.pi ^ 4)) * ((2 / (K : ℝ) ^ 2) * (1 / ((m : ℝ) - k) ^ 2 +
          1 / ((K : ℝ) - ((m : ℝ) - k)) ^ 2)) := by gcongr
    _ = ((1 / (4 * Real.pi ^ 4)) * (2 / (K : ℝ) ^ 2)) *
          (1 / ((m : ℝ) - k) ^ 2 + 1 / ((K : ℝ) - ((m : ℝ) - k)) ^ 2) := by ring
    _ ≤ (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) *
          (1 / ((m : ℝ) - k) ^ 2 + 1 / ((K : ℝ) - ((m : ℝ) - k)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef' hnonneg
    _ = (2 / (((2 * m + ν : ℕ) : ℝ) ^ 2 * Real.pi ^ 4)) *
          (1 / (((m : ℤ) - k : ℤ) : ℝ) ^ 2 +
            1 / ((((2 * m + ν : ℕ) : ℤ) - ((m : ℤ) - k) : ℤ) : ℝ) ^ 2) := by
        dsimp only [K]; push_cast; rfl

private lemma exists_pair_sum_inv_sq_sub_unperturbed_le (ν : ℕ) :
    ∃ C > 0, ∀ (m : ℕ) (z : ℂ),
      1 ≤ m →
      dist z (unperturbedEigenvalue ν (m : ℤ)) = (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2 →
      (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) ≤ C / (m : ℝ) ^ 2 := by
  refine ⟨1 / (2 * Real.pi ^ 4) +
      (4 / Real.pi ^ 4) * (∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2),
    ?_, fun m z hm hz ↦ ?_⟩
  · have hnn : 0 ≤ ∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2 :=
      tsum_nonneg fun n ↦ by split_ifs <;> positivity
    positivity
  · let K : ℕ := 2 * m + ν
    have hK_pos : 0 < K := by omega
    have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast show m ≤ K by omega
    let R : ℝ := (K : ℝ) * Real.pi ^ 2
    have hR_eq : R = (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2 := by
      dsimp only [R, K]; push_cast; ring
    have hz_norm : ‖z - unperturbedEigenvalue ν (m : ℤ)‖ = R := by
      rw [← dist_eq_norm, hz, ← hR_eq]
    have hz_ne : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k := fun k hzk ↦ by
      by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
      · have h0 := hz_norm
        have hkm' := (unperturbedEigenvalue_eq_iff (ν := ν) (k := k) (l := (m : ℤ))).mpr hkm
        rw [← hkm'] at h0
        rw [hzk, sub_self, norm_zero] at h0
        have hR_pos : 0 < R := mul_pos hK_real (pow_pos Real.pi_pos 2)
        linarith
      · have h2R : 2 * R ≤ ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ := by
          rw [norm_unperturbedEigenvalue_sub_eq]
          have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm hkm
          dsimp only [R, K]; push_cast
          nlinarith [sq_nonneg Real.pi]
        have hlow := half_unperturbed_diff_le_norm_sub hz_norm h2R
        rw [hzk, sub_self, norm_zero] at hlow
        have hpos_sq : 0 < |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| := by
          have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm hkm
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
          linarith
        have hpos :
            0 < Real.pi ^ 2 * |(2 * (k : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) ^ 2| / 2 :=
          by positivity
        linarith
    let f : ℤ → ℝ := fun k ↦ 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2
    let fpair : ℤ → ℝ := fun k ↦
      if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0
    let frest : ℤ → ℝ := fun k ↦
      if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then 0 else f k
    have hf_sum : Summable f := summable_inv_norm_sub_unperturbedEigenvalue_sq hz_ne
    have hfpair_sum : Summable fpair := summable_pair_finset (f := f) ν m
    have hfrest_sum : Summable frest :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [frest]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp only [frest]
          split_ifs
          · positivity
          · exact le_rfl) hf_sum
    have hf_split : ∑' k : ℤ, f k = (∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k := by
      have hfun : f = fun k ↦ fpair k + frest k := by
        ext k; dsimp only [fpair, frest]; split_ifs <;> ring
      rw [hfun, hfpair_sum.tsum_add hfrest_sum]
    have hfpair_le : ∑' k : ℤ, fpair k ≤ 1 / (2 * Real.pi ^ 4 * (m : ℝ) ^ 2) := by
      have hR_pos : 0 < R := mul_pos hK_real (pow_pos Real.pi_pos 2)
      have h2 : ∑' k : ℤ, fpair k ≤ 2 * (1 / R ^ 2) :=
        pair_finset_sum_le (f := f) (by positivity) fun k hkm ↦ by
          dsimp only [f]
          rw [unperturbedEigenvalue_eq_iff.mpr hkm, hz_norm]
      have hm_le_K2 : (2 : ℝ) * (m : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast show 2 * m ≤ K by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      calc
        ∑' k : ℤ, fpair k ≤ 2 * (1 / R ^ 2) := h2
        _ = 2 / ((K : ℝ) ^ 2 * Real.pi ^ 4) := by dsimp only [R]; ring
        _ ≤ 2 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 4) := by gcongr
        _ = 1 / (2 * Real.pi ^ 4 * (m : ℝ) ^ 2) := by ring
    let sqTerm : ℤ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2
    have hsqTerm_sum : Summable sqTerm := by
      have hint : Summable (fun n : ℤ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_int_pow.mpr one_lt_two
      refine Summable.of_nonneg_of_le (fun n ↦ by dsimp only [sqTerm]; split_ifs <;> positivity)
        (fun n ↦ by
          dsimp only [sqTerm]
          split_ifs
          · positivity
          · exact le_rfl) hint
    let σ : ℤ → ℤ := fun k ↦ (m : ℤ) - k
    have hσ_inj : Function.Injective σ := fun a b hab ↦ by dsimp only [σ] at hab; omega
    let τ : ℤ → ℤ := fun k ↦ (K : ℤ) - ((m : ℤ) - k)
    have hτ_inj : Function.Injective τ := fun a b hab ↦ by dsimp only [τ] at hab; omega
    have hfrest_pt : ∀ k : ℤ,
        frest k ≤ (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) * (sqTerm (σ k) + sqTerm (τ k)) := by
      intro k
      dsimp only [frest, f, sqTerm, σ, τ]
      by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
        split_ifs <;> positivity
      · have hσ_ne0 : (m : ℤ) - k ≠ 0 := by omega
        have hτ_ne0 : (K : ℤ) - ((m : ℤ) - k) ≠ 0 := by dsimp only [K]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
          ite_eq_right_iff.mpr fun h ↦ absurd h hσ_ne0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hτ_ne0]
        simpa only [K] using pair_sum_inv_sq_offpair_pt hm hz_norm hkm
    have hfrest_le : ∑' k : ℤ, frest k ≤
        (4 / Real.pi ^ 4) * (∑' n : ℤ, sqTerm n) / (m : ℝ) ^ 2 := by
      have hmaj_sum : Summable (fun k : ℤ ↦
          (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) * (sqTerm (σ k) + sqTerm (τ k))) :=
        ((hsqTerm_sum.comp_injective hσ_inj).add (hsqTerm_sum.comp_injective hτ_inj)).mul_left _
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hS_nn : 0 ≤ ∑' n : ℤ, sqTerm n :=
        tsum_nonneg fun n ↦ by dsimp only [sqTerm]; split_ifs <;> positivity
      have hsum_σ : ∑' k : ℤ, sqTerm (σ k) ≤ ∑' n : ℤ, sqTerm n :=
        (hsqTerm_sum.comp_injective hσ_inj).tsum_le_tsum_of_inj σ hσ_inj
          (fun _ _ ↦ by dsimp only [sqTerm]; split_ifs <;> positivity)
          (fun _ ↦ le_rfl) hsqTerm_sum
      have hsum_τ : ∑' k : ℤ, sqTerm (τ k) ≤ ∑' n : ℤ, sqTerm n :=
        (hsqTerm_sum.comp_injective hτ_inj).tsum_le_tsum_of_inj τ hτ_inj
          (fun _ _ ↦ by dsimp only [sqTerm]; split_ifs <;> positivity)
          (fun _ ↦ le_rfl) hsqTerm_sum
      calc
        ∑' k : ℤ, frest k
            ≤ ∑' k : ℤ, (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) * (sqTerm (σ k) + sqTerm (τ k)) :=
          hfrest_sum.tsum_le_tsum hfrest_pt hmaj_sum
        _ = (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) *
              ((∑' k : ℤ, sqTerm (σ k)) + (∑' k : ℤ, sqTerm (τ k))) := by
            rw [tsum_mul_left]
            congr 1
            exact (hsqTerm_sum.comp_injective hσ_inj).tsum_add
              (hsqTerm_sum.comp_injective hτ_inj)
        _ ≤ (2 / ((K : ℝ) ^ 2 * Real.pi ^ 4)) *
              ((∑' n : ℤ, sqTerm n) + (∑' n : ℤ, sqTerm n)) := by gcongr
        _ = (4 / Real.pi ^ 4) * (∑' n : ℤ, sqTerm n) / (K : ℝ) ^ 2 := by ring
        _ ≤ (4 / Real.pi ^ 4) * (∑' n : ℤ, sqTerm n) / (m : ℝ) ^ 2 := by
            gcongr
    calc
      ∑' k : ℤ, f k = (∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k := hf_split
      _ ≤ 1 / (2 * Real.pi ^ 4 * (m : ℝ) ^ 2) +
            (4 / Real.pi ^ 4) * (∑' n : ℤ, sqTerm n) / (m : ℝ) ^ 2 := add_le_add hfpair_le hfrest_le
      _ = (1 / (2 * Real.pi ^ 4) + (4 / Real.pi ^ 4) * (∑' n : ℤ, sqTerm n)) / (m : ℝ) ^ 2 := by
          ring

private lemma rieszProjection_circleCycle_sub_zero_le_of_bound {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume)
    {c : ℂ} {R : ℝ} (hR : 0 < R) {B : ℝ}
    (hsph : ∀ z ∈ Metric.sphere c R,
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
      ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 ∧
      ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤ B) :
    ‖rieszProjection (hillOperator q ((-1 : ℂ) ^ ν)) (TauCeti.Contour.circleCycle c R) -
      rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν)) (TauCeti.Contour.circleCycle c R)‖ ≤
        R * B := by
  let C_wide := TauCeti.Contour.circleCycle c R
  have htr : Cycle.trace C_wide = Metric.sphere c R := by
    dsimp only [C_wide]; rw [Cycle.trace_circleCycle, abs_of_pos hR]
  have hC_res_q : C_wide.IsIn (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet := by
    rw [Cycle.isIn_iff, htr]
    intro z hz
    obtain ⟨hze, hK, _⟩ := hsph z hz
    exact mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq hze
      (hK.trans_lt (by norm_num))
  have hC_res_0 : C_wide.IsIn (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := by
    rw [Cycle.isIn_iff, htr]
    intro z hz
    exact mem_resolventSet_hillOperator_zero hν (hsph z hz).1
  rw [rieszProjection_def, rieszProjection_def,
    rieszIntegral_def, rieszIntegral_def]
  simp only [one_smul]
  have hcont_q : ContinuousOn (hillOperator q ((-1 : ℂ) ^ ν)).resolvent (Cycle.trace C_wide) :=
    (hillOperator q ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hC_res_q)
  have hcont_0 : ContinuousOn (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent (Cycle.trace C_wide) :=
    (hillOperator 0 ((-1 : ℂ) ^ ν)).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hC_res_0)
  rw [← smul_sub (2 * (Real.pi : ℂ) * Complex.I)⁻¹ _ _, ← Cycle.integral_sub hcont_q hcont_0]
  have hcirc : ‖C_wide.integral (fun z ↦ (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z)‖ ≤
      2 * Real.pi * R * B := by
    dsimp only [C_wide]
    rw [Cycle.integral_circleCycle]
    exact circleIntegral.norm_integral_le_of_norm_le_const hR.le
      (by simpa [htr] using fun z hz ↦ (hsph z hz).2.2)
  have hsmul_norm : ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹)‖ = (2 * Real.pi)⁻¹ := by simp
  rw [norm_smul, hsmul_norm]
  calc
    (2 * Real.pi)⁻¹ *
        ‖C_wide.integral (fun z ↦ (hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
            (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * B) := by gcongr
    _ = R * B := by field_simp [Real.pi_ne_zero]

private lemma wide_pair_circle_sphere_bound {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {C₁ C₂ : ℝ}
    (hconv1 : ∀ K : ℕ, 1 ≤ K →
      (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = (K : ℤ) then (0 : ℝ) else 1 / ((|m₁| : ℝ) * |(K : ℤ) - m₁|)) ≤
        C₁ * Real.log ((K : ℝ) + 2) / (K : ℝ))
    (hconv2 : ∀ (m : ℕ) (z : ℂ), 1 ≤ m →
      dist z (unperturbedEigenvalue ν (m : ℤ)) = (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2 →
      (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) ≤ C₂ / (m : ℝ) ^ 2)
    {m : ℕ} (hm_ge_thr : spectralThreshold ν q ≤ m)
    (hm_M₁ : (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) *
      (2 / ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) +
        (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
          ((2 * m + ν : ℕ) : ℝ)) ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ))
      ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2)) :
    (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
    ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 ∧
    ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤
      (2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖) * C₂ + 1) / (m : ℝ) ^ 2 := by
  set Q₁ : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let R_m : ℝ := (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2
  have hm_ge1 : 1 ≤ m := (one_le_spectralThreshold ν q).trans hm_ge_thr
  have hrad_lt : localizationRadius q < R_m := by
    have h1 := (spectralThreshold_spec hν hq).2.1
    have hm' : (spectralThreshold ν q : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_thr
    have hpos : 0 < localizationRadius q := localizationRadius_pos q
    dsimp only [R_m]
    nlinarith [sq_nonneg Real.pi]
  rw [mem_sphere, dist_eq_norm] at hz
  have hR_pos : 0 < R_m := (localizationRadius_pos q).trans hrad_lt
  let K : ℕ := 2 * m + ν
  have hK : 1 ≤ K := by omega
  have htail_low : ∀ k : ℤ, ¬ (k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)) →
      Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 ≤
        ‖z - unperturbedEigenvalue ν k‖ := fun k hkm ↦ by
    have h2R : 2 * R_m ≤ ‖unperturbedEigenvalue ν k - unperturbedEigenvalue ν (m : ℤ)‖ := by
      rw [norm_unperturbedEigenvalue_sub_eq]
      have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm_ge1 hkm
      dsimp only [R_m, K]; push_cast
      nlinarith [sq_nonneg Real.pi]
    rw [abs_sub_comm]
    exact half_unperturbed_diff_le_norm_sub hz h2R
  have hz_ne : ∀ k : ℤ, z ≠ unperturbedEigenvalue ν k := fun k hzk ↦ by
    by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
    · have h0 := hz
      have hkm' := (unperturbedEigenvalue_eq_iff (ν := ν) (k := k) (l := (m : ℤ))).mpr hkm
      rw [← hkm'] at h0
      rw [hzk, sub_self, norm_zero] at h0
      linarith
    · have hlow := htail_low k hkm
      rw [hzk, sub_self, norm_zero] at hlow
      have hpos_sq : 0 < |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| := by
        have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm_ge1 hkm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hν0 : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
        rw [abs_sub_comm] at hsq
        linarith
      have hpos :
          0 < Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (k : ℝ) + (ν : ℝ)) ^ 2| / 2 :=
        by positivity
      linarith
  have hK_bound : ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 := by
    refine (norm_birmanSchwingerOp_le hq hz_ne).trans ?_
    let f : ℤ → ℝ := fun k ↦ 1 / ‖z - unperturbedEigenvalue ν k‖
    let fpair : ℤ → ℝ := fun k ↦
      if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then f k else 0
    let frest : ℤ → ℝ := fun k ↦
      if k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ) then 0 else f k
    have hf_sum : Summable f := summable_inv_norm_sub_unperturbedEigenvalue hz_ne
    have hfpair_sum : Summable fpair := summable_pair_finset (f := f) ν m
    have hfrest_sum : Summable frest :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [frest]; split_ifs <;> positivity)
        (fun k ↦ by
          dsimp only [frest]
          split_ifs
          · positivity
          · exact le_rfl) hf_sum
    have hf_split : ∑' k : ℤ, f k = (∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k := by
      have hfun : f = fun k ↦ fpair k + frest k := by
        ext k; dsimp only [fpair, frest]; split_ifs <;> ring
      rw [hfun, hfpair_sum.tsum_add hfrest_sum]
    have hfpair_le : ∑' k : ℤ, fpair k ≤ 2 / R_m := by
      have h2 : ∑' k : ℤ, fpair k ≤ 2 * (1 / R_m) :=
        pair_finset_sum_le (f := f) (by positivity)
          fun k hkm ↦ by
            dsimp only [f]
            rw [unperturbedEigenvalue_eq_iff.mpr hkm, hz]
      linarith [show 2 * (1 / R_m) = 2 / R_m by ring]
    have hfrest_le : ∑' k : ℤ, frest k ≤
        (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
          ((2 * m + ν : ℕ) : ℝ) := by
      simpa only [frest, f] using pair_tail_sum_inv_sub_le hconv1 hm_ge1 htail_low
    calc
      Q₁ * ∑' k : ℤ, f k = Q₁ * ((∑' k : ℤ, fpair k) + ∑' k : ℤ, frest k) := by rw [hf_split]
      _ ≤ Q₁ * (2 / R_m + (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
            ((2 * m + ν : ℕ) : ℝ)) := by
        gcongr
      _ ≤ 1 / 2 := hm_M₁
  have hdiff := norm_resolvent_hillOperator_sub_zero_le hν hq hz_ne
    (hK_bound.trans_lt (by norm_num))
  have hS₂ := hconv2 m z hm_ge1 (by rwa [dist_eq_norm])
  have hinv_le : (1 - ‖birmanSchwingerOp ν q z‖)⁻¹ ≤ 2 := by
    have : 1 / 2 ≤ 1 - ‖birmanSchwingerOp ν q z‖ := by linarith
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨hz_ne, hK_bound, ?_⟩
  calc
    ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖
        ≤ (1 - ‖birmanSchwingerOp ν q z‖)⁻¹ * Q₁ *
            (∑' k : ℤ, 1 / ‖z - unperturbedEigenvalue ν k‖ ^ 2) := hdiff
    _ ≤ 2 * Q₁ * (C₂ / (m : ℝ) ^ 2) := by gcongr
    _ = (2 * Q₁ * C₂) / (m : ℝ) ^ 2 := by ring
    _ ≤ (2 * Q₁ * C₂ + 1) / (m : ℝ) ^ 2 := by gcongr; linarith

private lemma exists_wide_pair_circle_resolvent_bound (ν : ℕ) (hν : ν = 0 ∨ ν = 1) (q : ℝ → ℂ)
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ M₂ : ℕ, spectralThreshold ν q + 1 ≤ M₂ ∧
      ∃ C > 0, ∀ m : ℕ, M₂ ≤ m →
        let R_m : ℝ := (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2
        localizationRadius q < R_m ∧
        (∀ z ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) R_m,
          (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
          ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 ∧
          ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
            (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤ C / (m : ℝ) ^ 2) ∧
        ‖rieszProjection (hillOperator q ((-1 : ℂ) ^ ν))
            (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m) -
          rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
            (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m)‖ ≤ C / (m : ℝ) := by
  obtain ⟨C₁, _, hconv1⟩ := exists_tsum_inv_natAbs_mul_sub_le
  obtain ⟨C₂, hC₂, hconv2⟩ := exists_pair_sum_inv_sq_sub_unperturbed_le ν
  set Q₁ : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, ‖q t‖
  have hQ₁_nn : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hlim :
      Tendsto (fun m : ℕ ↦
        Q₁ * (2 / ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) +
          (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
            ((2 * m + ν : ℕ) : ℝ))) Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ 2 / ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2))
        Filter.atTop (𝓝 0) := by
      have hden : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2)
          Filter.atTop Filter.atTop := by
        refine Tendsto.atTop_mul_const (pow_pos Real.pi_pos 2) ?_
        exact Tendsto.atTop_add (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have h2 : Tendsto (fun m : ℕ ↦
        (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
          ((2 * m + ν : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
      have hsub : Tendsto (fun m : ℕ ↦ 2 * m + ν) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro N
        refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by omega⟩
      have hcomp := (tendsto_log_add_two_div_atTop.comp tendsto_natCast_atTop_atTop).comp hsub
      have hscaled := hcomp.const_mul ((2 / Real.pi ^ 2) * C₁)
      rw [mul_zero] at hscaled
      refine hscaled.congr fun m ↦ ?_
      simp only [Function.comp_apply]; ring
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul Q₁
  obtain ⟨M₁, hM₁⟩ :=
    ((tendsto_order.1 hlim).2 (1 / 2) (by norm_num)).exists_forall_of_atTop
  have hM₁' : ∀ m ≥ M₁,
      Q₁ * (2 / ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) +
        (2 / Real.pi ^ 2) * C₁ * Real.log (((2 * m + ν : ℕ) : ℝ) + 2) /
          ((2 * m + ν : ℕ) : ℝ)) ≤ 1 / 2 := fun m hm ↦ (hM₁ m hm).le
  let M₂ : ℕ := max (spectralThreshold ν q + 1) M₁
  have hM₂_ge : spectralThreshold ν q + 1 ≤ M₂ := le_max_left _ _
  have hM₂_M₁ : M₁ ≤ M₂ := le_max_right _ _
  refine ⟨M₂, hM₂_ge, max (2 * Q₁ * C₂ + 1) ((2 * Q₁ * C₂ + 1) * (3 * Real.pi ^ 2)),
    by positivity, fun m hm ↦ ?_⟩
  let R_m : ℝ := (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2
  have hm_ge_thr : spectralThreshold ν q ≤ m := by omega
  have hm_ge1 : 1 ≤ m := (one_le_spectralThreshold ν q).trans hm_ge_thr
  have hrad_lt : localizationRadius q < R_m := by
    have h1 := (spectralThreshold_spec hν hq).2.1
    have hm' : (spectralThreshold ν q : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_thr
    have hpos : 0 < localizationRadius q := localizationRadius_pos q
    dsimp only [R_m]
    nlinarith [sq_nonneg Real.pi]
  have hsph_base : ∀ z ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) R_m,
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
      ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 ∧
      ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤
        (2 * Q₁ * C₂ + 1) / (m : ℝ) ^ 2 := fun z hz ↦
    wide_pair_circle_sphere_bound hν hq hconv1 hconv2 hm_ge_thr (hM₁' m (hM₂_M₁.trans hm)) hz
  have hsph_bound : ∀ z ∈ Metric.sphere (unperturbedEigenvalue ν (m : ℤ)) R_m,
      (∀ k : ℤ, z ≠ unperturbedEigenvalue ν k) ∧
      ‖birmanSchwingerOp ν q z‖ ≤ 1 / 2 ∧
      ‖(hillOperator q ((-1 : ℂ) ^ ν)).resolvent z -
        (hillOperator 0 ((-1 : ℂ) ^ ν)).resolvent z‖ ≤
        max (2 * Q₁ * C₂ + 1) ((2 * Q₁ * C₂ + 1) * (3 * Real.pi ^ 2)) / (m : ℝ) ^ 2 :=
    fun z hz ↦ by
      obtain ⟨h1, h2, h3⟩ := hsph_base z hz
      exact ⟨h1, h2, h3.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine ⟨hrad_lt, hsph_bound, ?_⟩
  have hR_pos : 0 < R_m := (localizationRadius_pos q).trans hrad_lt
  have hproj_le := rieszProjection_circleCycle_sub_zero_le_of_bound hν hq hR_pos hsph_base
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hRm_le : R_m ≤ 3 * (m : ℝ) * Real.pi ^ 2 := by
    dsimp only [R_m]
    have hν_le : (ν : ℝ) ≤ (m : ℝ) := by
      rcases hν with rfl | rfl <;> exact_mod_cast (by omega : _ ≤ m)
    nlinarith [sq_nonneg Real.pi]
  calc
    ‖rieszProjection (hillOperator q ((-1 : ℂ) ^ ν))
          (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m) -
        rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
          (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m)‖
        ≤ R_m * ((2 * Q₁ * C₂ + 1) / (m : ℝ) ^ 2) := hproj_le
    _ ≤ (3 * (m : ℝ) * Real.pi ^ 2) * ((2 * Q₁ * C₂ + 1) / (m : ℝ) ^ 2) := by gcongr
    _ = ((2 * Q₁ * C₂ + 1) * (3 * Real.pi ^ 2)) / (m : ℝ) := by field_simp [hm_pos.ne']
    _ ≤ max (2 * Q₁ * C₂ + 1) ((2 * Q₁ * C₂ + 1) * (3 * Real.pi ^ 2)) / (m : ℝ) := by
          gcongr; exact le_max_right _ _

private lemma rieszProjection_wide_pair_circle_eq_pairProjection {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {q : ℝ → ℂ} (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) {m : ℕ}
    (hm : spectralThreshold ν q + 1 ≤ m)
    (hrad : localizationRadius q < (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2)
    (hsph_q : Metric.sphere (unperturbedEigenvalue ν (m : ℤ))
      ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ⊆
      (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet)
    (hsph_0 : Metric.sphere (unperturbedEigenvalue ν (m : ℤ))
      ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ⊆
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet) :
    rieszProjection (hillOperator q ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ))
          ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2)) =
      pairProjection ν q m ∧
    rieszProjection (hillOperator 0 ((-1 : ℂ) ^ ν))
        (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ))
          ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2)) =
      pairProjection ν 0 m := by
  let R_m : ℝ := (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2
  have hR_pos : 0 < R_m := (localizationRadius_pos q).trans hrad
  have hm_thr : spectralThreshold ν q ≤ m := by omega
  have hm_ge1 : 1 ≤ m := (one_le_spectralThreshold ν q).trans hm_thr
  have hq_wide : IsSpectralCycle (hillOperator q ((-1 : ℂ) ^ ν))
      ((hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) R_m)
      (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m) :=
    isSpectralCycle_inter_ball_circleCycle hR_pos hsph_q
  have hq_pair := isSpectralCycle_pairCycle hν hq hm_thr
  have heq_set_q : (hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) R_m =
      (hillOperator q ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius q) := by
    ext z
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hz_spec, hz_R⟩ ↦ ⟨hz_spec, ?_⟩,
      fun ⟨hz_spec, hz_r⟩ ↦ ⟨hz_spec, mem_ball.mpr ((mem_ball.mp hz_r).trans hrad)⟩⟩
    rw [mem_ball] at hz_R
    rcases mem_spectrum_hillOperator_dichotomy hν hq hz_spec with hz_M₀ | ⟨m', hm', hm'_ball⟩
    · exfalso
      rw [mem_ball, dist_zero_right] at hz_M₀
      have hM₀_le : (spectralThreshold ν q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have htri : ‖unperturbedEigenvalue ν (m : ℤ)‖ - dist z (unperturbedEigenvalue ν (m : ℤ)) ≤
          ‖z‖ := by
        have h1 : ‖unperturbedEigenvalue ν (m : ℤ)‖ - ‖z‖ ≤
            ‖unperturbedEigenvalue ν (m : ℤ) - z‖ := norm_sub_norm_le _ _
        rw [norm_sub_rev] at h1
        rw [dist_eq_norm]
        linarith
      have hgap : spectralCutoffRadius ν (spectralThreshold ν q) ≤
          ‖unperturbedEigenvalue ν (m : ℤ)‖ - R_m := by
        rw [spectralCutoffRadius_def, norm_unperturbedEigenvalue]
        dsimp only [R_m]
        have h1 : (2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) ^ 2 ≤
            (2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ)) := by
          have h0 : 0 ≤ (spectralThreshold ν q : ℝ) := Nat.cast_nonneg _
          have hm1 : 2 * (spectralThreshold ν q : ℝ) + 2 ≤ 2 * (m : ℝ) := by linarith
          nlinarith
        have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
        calc
          ((2 * ((spectralThreshold ν q : ℤ) : ℝ) + 1 + (ν : ℝ)) * Real.pi) ^ 2
              = ((2 * (spectralThreshold ν q : ℝ) + 1 + (ν : ℝ)) ^ 2) * Real.pi ^ 2 := by
                  push_cast; ring
          _ ≤ ((2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m : ℝ) + (ν : ℝ))) * Real.pi ^ 2 :=
                mul_le_mul_of_nonneg_right h1 hpi2
          _ = ((2 * ((m : ℤ) : ℝ) + (ν : ℝ)) * Real.pi) ^ 2 -
                (2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2 := by
                push_cast; ring
      linarith
    · by_cases heq : m' = m
      · subst heq; exact hm'_ball
      · exfalso
        have hgap_pair : 2 * R_m ≤
            dist (unperturbedEigenvalue ν (m : ℤ)) (unperturbedEigenvalue ν (m' : ℤ)) := by
          rw [dist_eq_norm, norm_unperturbedEigenvalue_sub_eq]
          have hkm' : ¬ ((m' : ℤ) = (m : ℤ) ∨ (m' : ℤ) = -(m : ℤ) - (ν : ℤ)) := by
            rintro (h | h) <;> omega
          have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm_ge1 hkm'
          rw [abs_sub_comm] at hsq
          have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
          calc
            2 * R_m = Real.pi ^ 2 * (2 * (2 * (m : ℝ) + (ν : ℝ))) := by dsimp only [R_m]; ring
            _ ≤ Real.pi ^ 2 * |(2 * (m : ℝ) + (ν : ℝ)) ^ 2 - (2 * (m' : ℝ) + (ν : ℝ)) ^ 2| :=
                mul_le_mul_of_nonneg_left hsq hpi2
            _ = |(2 * ((m : ℤ) : ℝ) + (ν : ℝ)) ^ 2 - (2 * ((m' : ℤ) : ℝ) + (ν : ℝ)) ^ 2| *
                  Real.pi ^ 2 := by push_cast; ring
        rw [mem_ball] at hm'_ball
        have htri : dist (unperturbedEigenvalue ν (m : ℤ)) (unperturbedEigenvalue ν (m' : ℤ)) ≤
            dist z (unperturbedEigenvalue ν (m : ℤ)) + dist z (unperturbedEigenvalue ν (m' : ℤ)) :=
          dist_triangle_left _ _ _
        linarith
  have h0_wide : IsSpectralCycle (hillOperator 0 ((-1 : ℂ) ^ ν))
      ((hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) R_m)
      (TauCeti.Contour.circleCycle (unperturbedEigenvalue ν (m : ℤ)) R_m) :=
    isSpectralCycle_inter_ball_circleCycle hR_pos hsph_0
  have h0_pair := isSpectralCycle_pairCycle_zero hν m
  have heq_set_0 : (hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) R_m =
      (hillOperator 0 ((-1 : ℂ) ^ ν)).spectrum ∩
        Metric.ball (unperturbedEigenvalue ν (m : ℤ)) (localizationRadius 0) := by
    ext z
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hz_spec, hz_R⟩ ↦ ⟨hz_spec, ?_⟩,
      fun ⟨hz_spec, hz_r⟩ ↦ ⟨hz_spec, mem_ball.mpr ((mem_ball.mp hz_r).trans
        (by rw [localizationRadius_zero]; exact (one_le_localizationRadius q).trans_lt hrad))⟩⟩
    rw [mem_ball] at hz_R
    by_contra hnot
    rw [mem_ball, not_lt, localizationRadius_zero] at hnot
    have hnot_res : z ∉ (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet :=
      (LinearPMap.mem_spectrum_iff _ z).mp hz_spec
    apply hnot_res
    refine mem_resolventSet_hillOperator_zero hν fun k hzk ↦ ?_
    subst hzk
    by_cases hkm : k = (m : ℤ) ∨ k = -(m : ℤ) - (ν : ℤ)
    · rw [unperturbedEigenvalue_eq_iff.mpr hkm, dist_self] at hnot; linarith
    · have hgap_pair : 2 * R_m ≤
          dist (unperturbedEigenvalue ν (m : ℤ)) (unperturbedEigenvalue ν k) := by
        rw [dist_eq_norm, norm_unperturbedEigenvalue_sub_eq]
        have hsq := abs_sq_sub_ge_two_mul (ν := ν) hm_ge1 hkm
        rw [abs_sub_comm] at hsq
        dsimp only [R_m]; push_cast; nlinarith [sq_nonneg Real.pi]
      rw [dist_comm] at hgap_pair; linarith
  rw [heq_set_q] at hq_wide
  rw [heq_set_0] at h0_wide
  rw [pairProjection_def, pairProjection_def]
  exact ⟨rieszProjection_eq_of_isSpectralCycle hq_wide hq_pair,
    rieszProjection_eq_of_isSpectralCycle h0_wide h0_pair⟩

/-- **Wide-circle projection perturbation estimate.** There exist
$M_2 \ge \mathrm{spectralThreshold}\,\nu\,q$ and $C > 0$ such that
$\|P_{m,q,\nu} - P_{m,0,\nu}\| \le C / m$ for all $m \ge M_2$. -/
theorem exists_norm_pairProjection_sub_zero_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {q : ℝ → ℂ}
    (hq : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume) :
    ∃ M₂ : ℕ, spectralThreshold ν q ≤ M₂ ∧ ∃ C > 0,
      ∀ m : ℕ, M₂ ≤ m → ‖pairProjection ν q m - pairProjection ν 0 m‖ ≤ C / (m : ℝ) := by
  obtain ⟨M₂, hM₂, C, hC, hbound⟩ := exists_wide_pair_circle_resolvent_bound ν hν q hq
  refine ⟨M₂, by omega, C, hC, fun m hm ↦ ?_⟩
  obtain ⟨hrad, hsph, hproj⟩ := hbound m hm
  have hsph_q : Metric.sphere (unperturbedEigenvalue ν (m : ℤ))
      ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ⊆
      (hillOperator q ((-1 : ℂ) ^ ν)).resolventSet := fun z hz ↦
    mem_resolventSet_hillOperator_of_norm_birmanSchwingerOp_lt_one hν hq (hsph z hz).1
      ((hsph z hz).2.1.trans_lt (by norm_num))
  have hsph_0 : Metric.sphere (unperturbedEigenvalue ν (m : ℤ))
      ((2 * (m : ℝ) + (ν : ℝ)) * Real.pi ^ 2) ⊆
      (hillOperator 0 ((-1 : ℂ) ^ ν)).resolventSet := fun z hz ↦
    mem_resolventSet_hillOperator_zero hν (hsph z hz).1
  obtain ⟨heq_q, heq_0⟩ := rieszProjection_wide_pair_circle_eq_pairProjection hν hq
    (hM₂.trans hm) hrad hsph_q hsph_0
  rwa [← heq_q, ← heq_0]

end Papers.arxiv_1407_0216.SturmLiouville

end
