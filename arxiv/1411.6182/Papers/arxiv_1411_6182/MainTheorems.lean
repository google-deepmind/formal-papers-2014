module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyun Ma, Hongliang Gao, Tianlan Chen,
   "Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean
   and Minkowski spaces", arXiv:1411.6182 (v1), https://arxiv.org/abs/1411.6182. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1411_6182.QuadratureNeg
public import Papers.arxiv_1411_6182.QuadraturePos
public import Papers.arxiv_1411_6182.Rescaling

import all Papers.arxiv_1411_6182.Equations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Main Theorems (Theorems 3.2, 1.1, 1.2), Counterexamples, and Non-Vacuity (`arXiv:1411.6182v1`)

This module combines the $n = 1$ quadrature branches (`QuadraturePos`, `QuadratureNeg`) with the
exact nodal rescaling `[0, 1/n] ↔ [0, 1]` (`Rescaling`) to prove the main theorems of
`arXiv:1411.6182v1` for all $n \ge 1$ and $\nu \in \{+, -\}$:

* `nodalEuclSol`, `nodalEuclAmp`, `nodalEuclSingularLimit`, `theorem_3_2`, `theorem_1_1`:
  Euclidean (`κ > 0`) spectrum curves $\mathfrak{S}^\nu_n$, uniqueness on $(8n^2 B^2, n^2\pi^2)$,
  signed derivative monotonicity, amplitude limits, and singular-limit convergence.
* `nodalMinkSol`, `nodalMinkAmp`, `nodalMinkTentLimit`, `theorem_1_2`: Minkowski (`κ < 0`)
  spectrum curves $\mathfrak{S}^\nu_n$, uniqueness on $(n^2\pi^2, \infty)$, signed derivative
  monotonicity, amplitude limits, and piecewise-linear tent convergence.
* Statement-discrepancy counterexample theorems (`theorem_3_2_left_endpoint_counterexample`,
  `theorem_1_1_neg_sign_deriv_not_strictAntiOn`, `theorem_1_2_neg_sign_deriv_not_strictMonoOn`,
  `theorem_1_2_neg_sign_limit_deriv_erratum`) and `nodalClass_eq_naiveNodalSet_of_isCurvatureSol`.
* Non-vacuity witnesses on concrete parameters (`κ = 1, n = 2, ν = .pos` and
  `κ = -1, n = 2, ν = .neg`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 1 (`main.tex:187-254`): Theorems 1.1 and 1.2.
* Section 3 (`main.tex:500-558`): Theorem 3.2.
* Section 5 (`main.tex:825-856`): Proof of Theorem 1.2.

## Formalization notes

See `Papers/arxiv-1411.6182/README.md` (`## Formalization Notes`). Statement discrepancies in
Theorem 1.1, Theorem 1.2, and Theorem 3.2 are explicitly disproved
(`theorem_3_2_left_endpoint_counterexample`, `theorem_1_1_neg_sign_deriv_not_strictAntiOn`,
`theorem_1_2_neg_sign_deriv_not_strictMonoOn`, `theorem_1_2_neg_sign_limit_deriv_erratum`) and
repaired in `theorem_3_2`, `theorem_1_1`, and `theorem_1_2`.
-/

public section

open Filter Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### Helper Lemmas for `ContDiffIcc` Signs, Rescaling, and Eigenvalue Filters -/

private lemma derivMap_neg_apply {k : ℕ} {a b : ℝ} (u : ContDiffIcc k a b ℝ)
    (j : Fin (k + 1)) (x : Set.Icc a b) :
    (-u).derivMap j x = -(u.derivMap j x) := by
  rw [ContDiffIcc.derivMap_neg, ContinuousMap.neg_apply]

private lemma nodal_pos_one_rescaleUp_hyps {κ lam : ℝ} (hκ : κ ≠ 0) {v : ContDiffIcc 2 0 1 ℝ}
    (hv : IsNodalCurvatureSol κ .pos 1 lam v) :
    v ⟨0, by norm_num⟩ = 0 ∧ v ⟨1, by norm_num⟩ = 0 ∧
      v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩) ∧
      v.derivMap 2 ⟨0, by norm_num⟩ = 0 ∧ v.derivMap 2 ⟨1, by norm_num⟩ = 0 := by
  have hv_pos : ∀ (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
      0 < v ⟨y, Set.Ioo_subset_Icc_self hy⟩ := fun y hy ↦ by
    simpa using nodal_bump_first_hump_sign hκ hv (x := y) (by simpa using hy)
  have hv0 : v ⟨0, by norm_num⟩ = 0 := hv.to_sol.bc_left
  have hv1 : v ⟨1, by norm_num⟩ = 0 := hv.to_sol.bc_right
  have hvd := positive_bump_deriv_right_eq_neg_left (isCurvatureSol_iff.mp hv.to_sol) hκ hv_pos
  have hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0 := by
    have h := hv.to_sol.ode ⟨0, by norm_num⟩
    rw [hv0, mul_zero, zero_mul, neg_eq_zero] at h; exact h
  have hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0 := by
    have h := hv.to_sol.ode ⟨1, by norm_num⟩
    rw [hv1, mul_zero, zero_mul, neg_eq_zero] at h; exact h
  exact ⟨hv0, hv1, hvd, hvd20, hvd21⟩

private noncomputable def rescaleUpPosSol {κ lam : ℝ} {n : ℕ} (hn : 0 < n) (hκ : κ ≠ 0)
    {v : ContDiffIcc 2 0 1 ℝ}
    (hv : IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) v) :
    ContDiffIcc 2 0 1 ℝ :=
  have hκ' : (n : ℝ) ^ 2 * κ ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')) hκ
  let h := nodal_pos_one_rescaleUp_hyps hκ' hv
  rescaleUp n hn v h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private lemma rescaleUpPosSol_isNodal {κ lam : ℝ} {n : ℕ} (hn : 0 < n) (hκ : κ ≠ 0)
    {v : ContDiffIcc 2 0 1 ℝ}
    (hv : IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) v) :
    IsNodalCurvatureSol κ .pos n lam (rescaleUpPosSol hn hκ hv) := by
  obtain ⟨_, _, _, _, _, hsol⟩ := rescaleUp_isNodalCurvatureSol hn hκ hv
  exact hsol

private lemma rescaleDown_rescaleUpPosSol {κ lam : ℝ} {n : ℕ} (hn : 0 < n) (hκ : κ ≠ 0)
    {v : ContDiffIcc 2 0 1 ℝ}
    (hv : IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) v) :
    rescaleDown n hn (rescaleUpPosSol hn hκ hv) = v :=
  rescaleDown_rescaleUp n hn v _ _ _ _ _

private lemma rescaleUpPosSol_deriv_zero {κ lam : ℝ} {n : ℕ} (hn : 0 < n) (hκ : κ ≠ 0)
    {v : ContDiffIcc 2 0 1 ℝ}
    (hv : IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) v) :
    (rescaleUpPosSol hn hκ hv).derivMap 1 ⟨0, by norm_num⟩ =
      n * v.derivMap 1 ⟨0, by norm_num⟩ := by
  have hκ' : (n : ℝ) ^ 2 * κ ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne')) hκ
  let h := nodal_pos_one_rescaleUp_hyps hκ' hv
  have h0 := rescaleUp_derivMap_one_node n hn v h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    (j := 0) (Nat.zero_le n)
  have hpt : (⟨((0 : ℕ) : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast Nat.zero_le n) (Nat.cast_nonneg _)⟩⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext (by simp)
  rw [hpt, pow_zero, one_mul] at h0
  exact h0

private lemma eq_of_rescaleDown_eq {κ lam : ℝ} {n : ℕ} (hn : 0 < n) {u w : ContDiffIcc 2 0 1 ℝ}
    (hu : IsNodalCurvatureSol κ .pos n lam u) (hw : IsNodalCurvatureSol κ .pos n lam w)
    (heq : rescaleDown n hn u = rescaleDown n hn w) : u = w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine curvature_ivp_unique hu.to_sol.to_ode hw.to_sol.to_ode ⟨0, by norm_num⟩
    (by rw [hu.to_sol.bc_left, hw.to_sol.bc_left]) ?_
  have hd := congrArg (fun z : ContDiffIcc 2 0 1 ℝ ↦ z.derivMap 1 ⟨0, by norm_num⟩) heq
  rw [rescaleDown_derivMap_one, rescaleDown_derivMap_one] at hd
  have hpt : (⟨(0 : ℝ) / n, ⟨div_nonneg le_rfl (Nat.cast_nonneg n),
      div_le_one_of_le₀ (Nat.cast_nonneg n) (Nat.cast_nonneg n)⟩⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext (zero_div _)
  rw [hpt] at hd
  exact mul_left_cancel₀ (inv_ne_zero hn_ne) hd

private lemma nodal_pos_eval_rescale {κ lam : ℝ} {n : ℕ} (hκ : κ ≠ 0) (hn : 0 < n)
    {u v : ContDiffIcc 2 0 1 ℝ} (hu : IsNodalCurvatureSol κ .pos n lam u)
    (hdown : rescaleDown n hn u = v) {x : Set.Icc (0 : ℝ) 1} :
    ∃ ht : (n : ℝ) * x.1 - (⌊(n : ℝ) * x.1⌋₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1,
      u x = (-1 : ℝ) ^ ⌊(n : ℝ) * x.1⌋₊ * v ⟨(n : ℝ) * x.1 - ⌊(n : ℝ) * x.1⌋₊, ht⟩ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℕ := ⌊(n : ℝ) * x.1⌋₊
  let t : ℝ := (n : ℝ) * x.1 - m
  have hm_le : (m : ℝ) ≤ (n : ℝ) * x.1 := Nat.floor_le (mul_nonneg hn_pos.le x.2.1)
  have hm_lt1 : (n : ℝ) * x.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let s : ℝ := t / n
  have hs_icc : s ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) :=
    ⟨div_nonneg ht_icc.1 hn_pos.le, div_le_div_of_nonneg_right ht_icc.2 hn_pos.le⟩
  have hms : (m : ℝ) / n + s ∈ Set.Icc (0 : ℝ) 1 := by
    have : (m : ℝ) / n + s = x.1 := by dsimp [s, t]; field_simp [hn_pos.ne']; ring
    rw [this]; exact x.2
  have hsh := nodal_bump_shift_eq hκ hu hs_icc hms
  have hpt_x : (⟨(m : ℝ) / n + s, hms⟩ : Set.Icc (0 : ℝ) 1) = x :=
    Subtype.ext (by dsimp [s, t]; field_simp [hn_pos.ne']; ring)
  rw [hpt_x] at hsh
  have hdown_pt := congrArg (fun w : ContDiffIcc 2 0 1 ℝ ↦ w ⟨t, ht_icc⟩) hdown
  rw [rescaleDown_apply] at hdown_pt
  exact ⟨ht_icc, calc u x = (-1 : ℝ) ^ m * u ⟨s, _⟩ := hsh
    _ = (-1 : ℝ) ^ m * v ⟨t, ht_icc⟩ := by rw [← hdown_pt]⟩

private lemma scale_div_mem_Ioo_eucl {n : ℕ} (hn : 0 < n) {lam : ℝ} :
    lam / (n : ℝ) ^ 2 ∈ Set.Ioo (8 * constB ^ 2) (π ^ 2) ↔
      lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hn2, div_lt_iff₀ hn2]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, by linarith⟩

private lemma scale_div_mem_Ioi_mink {n : ℕ} (hn : 0 < n) {lam : ℝ} :
    lam / (n : ℝ) ^ 2 ∈ Set.Ioi (π ^ 2) ↔ lam ∈ Set.Ioi ((n : ℝ) ^ 2 * π ^ 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  rw [Set.mem_Ioi, Set.mem_Ioi, lt_div_iff₀ hn2]
  constructor <;> intro h <;> linarith

private lemma tendsto_div_sq_nhdsGT {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2) (𝓝[>] ((n : ℝ) ^ 2 * c)) (𝓝[>] c) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2) (𝓝 ((n : ℝ) ^ 2 * c))
        (𝓝 (((n : ℝ) ^ 2 * c) / (n : ℝ) ^ 2)) :=
      (continuous_id.div_const ((n : ℝ) ^ 2)).continuousAt.tendsto
    rw [mul_div_cancel_left₀ _ hn2.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    rw [Set.mem_Ioi, lt_div_iff₀ hn2]; linarith [Set.mem_Ioi.mp hlam]

private lemma tendsto_div_sq_nhdsGT_eight {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2)
      (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) (𝓝[>] (8 * constB ^ 2)) := by
  rw [show 8 * (n : ℝ) ^ 2 * constB ^ 2 = (n : ℝ) ^ 2 * (8 * constB ^ 2) by ring]
  exact tendsto_div_sq_nhdsGT hn (8 * constB ^ 2)

private lemma tendsto_div_sq_nhdsLT {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2) (𝓝[<] ((n : ℝ) ^ 2 * c)) (𝓝[<] c) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2) (𝓝 ((n : ℝ) ^ 2 * c))
        (𝓝 (((n : ℝ) ^ 2 * c) / (n : ℝ) ^ 2)) :=
      (continuous_id.div_const ((n : ℝ) ^ 2)).continuousAt.tendsto
    rw [mul_div_cancel_left₀ _ hn2.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    rw [Set.mem_Iio, div_lt_iff₀ hn2]; linarith [Set.mem_Iio.mp hlam]

private lemma tendsto_div_sq_atTop {n : ℕ} (hn : 0 < n) :
    Tendsto (fun lam : ℝ ↦ lam / (n : ℝ) ^ 2) atTop atTop :=
  tendsto_id.atTop_div_const (pow_pos (Nat.cast_pos.mpr hn) 2)

private lemma hasDerivAt_div_sq (n : ℕ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (n : ℝ) ^ 2) ((n : ℝ) ^ 2)⁻¹ lam := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id' lam).div_const ((n : ℝ) ^ 2)

private lemma floor_mul_eq_of_mem_Ioo {n j : ℕ} {x : ℝ} (hn : 0 < n)
    (hx : x ∈ Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) :
    ⌊(n : ℝ) * x⌋₊ = j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (j : ℝ) ≤ (n : ℝ) * x := by linarith [(div_lt_iff₀ hn_pos).mp hx.1]
  have h2 : (n : ℝ) * x < (j : ℝ) + 1 := by
    have hlt := (lt_div_iff₀ hn_pos).mp hx.2
    push_cast at hlt; linarith
  exact (Nat.floor_eq_iff (by nlinarith [h1] : 0 ≤ (n : ℝ) * x)).mpr ⟨h1, h2⟩

private lemma euclSingularLimit_differentiableAt {κ t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (euclSingularLimit κ) t := by
  obtain ⟨u, hu_eq, _⟩ := euclSingularLimit_isCurvatureODEOn hκ (a := t / 2) (b := (t + 1) / 2)
    (half_pos ht.1) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
  have hev : u.extend =ᶠ[𝓝 t] euclSingularLimit κ := by
    have hmem : Set.Ioo (t / 2) ((t + 1) / 2) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [hmem] with y hy
    have hy_icc : y ∈ Set.Icc (t / 2) ((t + 1) / 2) := Set.Ioo_subset_Icc_self hy
    rw [u.extend_of_mem hy_icc, hu_eq ⟨y, hy_icc⟩]
  have hd := hasDerivAt_extend_Ioo (by linarith [ht.1, ht.2] : t / 2 < (t + 1) / 2) u (x := t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hd.congr_of_eventuallyEq hev.symm).differentiableAt

/-! ### 1. Euclidean Nodal Solutions (`κ > 0`): Theorem 3.2 & Theorem 1.1 -/

/-- Amplitude `‖u_λ‖_∞` of the unique `S^ν_n`-solution for `κ > 0`. -/
noncomputable def nodalEuclAmp (κ : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  euclAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)

theorem nodalEuclAmp_def (κ : ℝ) (n : ℕ) (lam : ℝ) :
    nodalEuclAmp κ n lam = euclAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by rfl

private noncomputable def nodalEuclSolPosCore {κ lam : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n)
    (hlam : lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) :
    ContDiffIcc 2 0 1 ℝ :=
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos (Nat.cast_pos.mpr hn) 2) hκ
  rescaleUpPosSol hn hκ.ne'
    (euclSol_isNodalCurvatureSol hκ' ((scale_div_mem_Ioo_eucl hn).mpr hlam))

/-- Unique `S^ν_n`-solution `u_λ` of `(1.4)` for `κ > 0`, `n ≥ 1`,
`8 n² B² < λ < n² π²` (`0` outside this range). -/
noncomputable def nodalEuclSol (κ : ℝ) (ν : Sign) (n : ℕ) (lam : ℝ) : ContDiffIcc 2 0 1 ℝ :=
  if h : 0 < κ ∧ 0 < n ∧ lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)
  then
    let uPos := nodalEuclSolPosCore h.1 h.2.1 h.2.2
    match ν with
    | .pos => uPos
    | .neg => -uPos
  else 0

theorem nodalEuclSol_neg_eq (κ : ℝ) (n : ℕ) (lam : ℝ) :
    nodalEuclSol κ .neg n lam = -(nodalEuclSol κ .pos n lam) := by
  dsimp only [nodalEuclSol]
  split_ifs with h
  · rfl
  · simp

theorem nodalEuclSol_isNodalCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n)
    (hlam : lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) :
    IsNodalCurvatureSol κ ν n lam (nodalEuclSol κ ν n lam) := by
  have hpos : IsNodalCurvatureSol κ .pos n lam (nodalEuclSol κ .pos n lam) := by
    simp only [nodalEuclSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalEuclSolPosCore]
    exact rescaleUpPosSol_isNodal hn hκ.ne' _
  cases ν with
  | pos => exact hpos
  | neg => rw [nodalEuclSol_neg_eq, isNodalCurvatureSol_neg_iff, neg_neg]; exact hpos

theorem eq_nodalEuclSol_of_isNodalCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hκ : 0 < κ) (hu : IsNodalCurvatureSol κ ν n lam u) :
    8 * (n : ℝ) ^ 2 * constB ^ 2 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 ∧
      u = nodalEuclSol κ ν n lam := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hpos_sol : ∀ {w : ContDiffIcc 2 0 1 ℝ}, IsNodalCurvatureSol κ .pos n lam w →
      8 * (n : ℝ) ^ 2 * constB ^ 2 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 ∧
        w = nodalEuclSol κ .pos n lam := by
    intro w hw
    have hv_sol := rescaleDown_isNodalCurvatureSol hκ.ne' hw
    have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos (Nat.cast_pos.mpr hn) 2) hκ
    obtain ⟨h8, hpi, hv_eq⟩ := eq_euclSol_of_isNodalCurvatureSol hκ' hv_sol
    have hlam_ioo : lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2) :=
      (scale_div_mem_Ioo_eucl hn).mp ⟨h8, hpi⟩
    refine ⟨hlam_ioo.1, hlam_ioo.2, ?_⟩
    have hun := nodalEuclSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam_ioo
    refine eq_of_rescaleDown_eq hn hw hun ?_
    have hdown : rescaleDown n hn (nodalEuclSol κ .pos n lam) =
        euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
      simp only [nodalEuclSol, hκ, hn, hlam_ioo, and_self, ↓reduceDIte, nodalEuclSolPosCore]
      exact rescaleDown_rescaleUpPosSol hn hκ.ne' _
    exact hv_eq.trans hdown.symm
  cases ν with
  | pos => exact hpos_sol hu
  | neg =>
    obtain ⟨h1, h2, heq⟩ := hpos_sol (isNodalCurvatureSol_neg_iff.mp hu)
    refine ⟨h1, h2, ?_⟩
    rw [nodalEuclSol_neg_eq, ← heq, neg_neg]

theorem nodalEuclSol_norm_eq {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n)
    (hlam : lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) :
    ‖(nodalEuclSol κ ν n lam).derivMap 0‖ = nodalEuclAmp κ n lam ∧
      nodalEuclSol κ ν n lam
        ⟨1 / (2 * (n : ℝ)), ⟨by positivity, div_le_one_of_le₀
          (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
              exact this) (by positivity)⟩⟩ =
        ν.toReal * nodalEuclAmp κ n lam := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hlam' := (scale_div_mem_Ioo_eucl hn).mpr hlam
  have hpos_sol := nodalEuclSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam
  have hdown : rescaleDown n hn (nodalEuclSol κ .pos n lam) =
      euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
    simp only [nodalEuclSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalEuclSolPosCore]
    exact rescaleDown_rescaleUpPosSol hn hκ.ne' _
  have hnorm_pos : ‖(nodalEuclSol κ .pos n lam).derivMap 0‖ = nodalEuclAmp κ n lam := by
    rw [nodal_norm_eq_first_hump_norm hκ.ne' hpos_sol]
    change ‖(rescaleDown n hn (nodalEuclSol κ .pos n lam)).derivMap 0‖ = nodalEuclAmp κ n lam
    rw [hdown, (euclSol_norm_eq hκ' hlam').1, (euclSol_norm_eq hκ' hlam').2, ← nodalEuclAmp_def]
  have hhalf_pos : nodalEuclSol κ .pos n lam ⟨1 / (2 * (n : ℝ)), ⟨by positivity,
      div_le_one_of_le₀ (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
                            exact this) (by positivity)⟩⟩ = nodalEuclAmp κ n lam := by
    have hr := congrArg (fun w : ContDiffIcc 2 0 1 ℝ ↦ w ⟨1 / 2, by norm_num⟩) hdown
    rw [rescaleDown_apply, (euclSol_norm_eq hκ' hlam').2, ← nodalEuclAmp_def] at hr
    convert hr using 2; ext; field_simp [hn_pos.ne']
  cases ν with
  | pos =>
    rw [Sign.toReal_pos, one_mul]
    exact ⟨hnorm_pos, hhalf_pos⟩
  | neg =>
    refine ⟨?_, ?_⟩
    · rw [nodalEuclSol_neg_eq, ContDiffIcc.derivMap_neg, norm_neg]; exact hnorm_pos
    · rw [nodalEuclSol_neg_eq, ContDiffIcc.neg_apply, hhalf_pos, Sign.toReal_neg]; ring

theorem nodalEuclSol_deriv_zero {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n)
    (hlam : lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) :
    (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩ =
      ν.toReal * n *
        (euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩ := by
  have hpos_d : (nodalEuclSol κ .pos n lam).derivMap 1 ⟨0, by norm_num⟩ =
      n * (euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩ := by
    simp only [nodalEuclSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalEuclSolPosCore]
    exact rescaleUpPosSol_deriv_zero hn hκ.ne' _
  cases ν with
  | pos => simpa [Sign.toReal_pos] using hpos_d
  | neg => rw [nodalEuclSol_neg_eq, derivMap_neg_apply, hpos_d, Sign.toReal_neg]; ring

theorem spectrumCurve_eucl_eq {κ : ℝ} {ν : Sign} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    spectrumCurve κ ν n = (fun lam ↦ (lam, nodalEuclAmp κ n lam)) ''
      Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  ext ⟨lam, y⟩
  change (0 < lam ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
      IsNodalCurvatureSol κ ν n lam u ∧ y = ‖u.derivMap 0‖) ↔
    (lam, y) ∈ (fun lam ↦ (lam, nodalEuclAmp κ n lam)) ''
      Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨h8, hpi, rfl⟩ := eq_nodalEuclSol_of_isNodalCurvatureSol hκ hu
    exact ⟨lam, ⟨h8, hpi⟩, Prod.ext rfl (nodalEuclSol_norm_eq hκ hn ⟨h8, hpi⟩).1.symm⟩
  · rintro ⟨l, hl, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hl_pos : 0 < l :=
      lt_trans (mul_pos (mul_pos (by norm_num) hn2) (sq_pos_of_pos constB_pos)) hl.1
    exact ⟨hl_pos, nodalEuclSol κ ν n l, nodalEuclSol_isNodalCurvatureSol hκ hn hl,
      (nodalEuclSol_norm_eq hκ hn hl).1.symm⟩

theorem nodalEuclAmp_strictAntiOn {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    StrictAntiOn (nodalEuclAmp κ n)
      (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos hn2 hκ
  intro l₁ hl₁ l₂ hl₂ hlt
  exact euclAmp_strictAntiOn hκ'
    (Set.Ioo_subset_Icc_self ((scale_div_mem_Ioo_eucl hn).mpr hl₁))
    (Set.Ioo_subset_Icc_self ((scale_div_mem_Ioo_eucl hn).mpr hl₂))
    (div_lt_div_of_pos_right hlt hn2)

theorem nodalEuclAmp_differentiableOn {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    DifferentiableOn ℝ (nodalEuclAmp κ n)
      (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) := fun lam hlam ↦ by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  have hda := ((euclAmp_differentiableOn (mul_pos hn2 hκ)) (lam / (n : ℝ) ^ 2)
    ((scale_div_mem_Ioo_eucl hn).mpr hlam)).differentiableAt
    (isOpen_Ioo.mem_nhds ((scale_div_mem_Ioo_eucl hn).mpr hlam))
  exact (hda.comp lam (hasDerivAt_div_sq n lam).differentiableAt).differentiableWithinAt

theorem tendsto_nodalEuclSol_norm_at_left {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) :
    Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
      (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2))
      (𝓝 (1 / (2 * (n : ℝ) * constB * Real.sqrt κ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hsqrt : Real.sqrt ((n : ℝ) ^ 2 * κ) = (n : ℝ) * Real.sqrt κ := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have heq_lim : 1 / (2 * constB * Real.sqrt ((n : ℝ) ^ 2 * κ)) =
      1 / (2 * (n : ℝ) * constB * Real.sqrt κ) := by rw [hsqrt]; ring
  have hlim_pos := ((tendsto_euclSol_norm_at_eight_constB_sq hκ').congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT eight_constB_sq_lt_pi_sq) fun _ hl ↦
      (euclSol_norm_eq hκ' hl).1.trans (euclSol_norm_eq hκ' hl).2)).comp
    (tendsto_div_sq_nhdsGT_eight hn)
  dsimp only [Function.comp_def] at hlim_pos
  rw [heq_lim] at hlim_pos
  have hbd : 8 * (n : ℝ) ^ 2 * constB ^ 2 < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos hn_pos 2]
  have hev : (fun lam ↦ euclAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)) =ᶠ[𝓝[>]
      (8 * (n : ℝ) ^ 2 * constB ^ 2)]
      fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hbd) fun _ hlam ↦
      (nodalEuclSol_norm_eq hκ hn hlam).1.symm
  exact hlim_pos.congr' hev

theorem tendsto_nodalEuclSol_norm_at_right {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) :
    Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
      (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hlim_pos := ((tendsto_euclSol_norm_at_pi_sq hκ').congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT eight_constB_sq_lt_pi_sq) fun _ hl ↦
      (euclSol_norm_eq hκ' hl).1.trans (euclSol_norm_eq hκ' hl).2)).comp
    (tendsto_div_sq_nhdsLT hn (π ^ 2))
  dsimp only [Function.comp_def] at hlim_pos
  have hbd : 8 * (n : ℝ) ^ 2 * constB ^ 2 < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos hn_pos 2]
  have hev : (fun lam ↦ euclAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)) =ᶠ[𝓝[<]
      ((n : ℝ) ^ 2 * π ^ 2)]
      fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hbd) fun _ hlam ↦
      (nodalEuclSol_norm_eq hκ hn hlam).1.symm
  exact hlim_pos.congr' hev

theorem nodalEuclSol_signed_deriv_zero_strictAntiOn {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) :
    StrictAntiOn (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos hn2 hκ
  intro l₁ hl₁ l₂ hl₂ hlt; dsimp only
  rw [nodalEuclSol_deriv_zero hκ hn hl₁, nodalEuclSol_deriv_zero hκ hn hl₂]
  have heq : ∀ y : ℝ, ν.toReal * (ν.toReal * n * y) = n * y := fun y ↦ by
    rw [← mul_assoc, ← mul_assoc, Sign.toReal_mul_self, one_mul]
  rw [heq, heq]
  exact mul_lt_mul_of_pos_left (euclSol_deriv_zero_strictAntiOn hκ'
    ((scale_div_mem_Ioo_eucl hn).mpr hl₁) ((scale_div_mem_Ioo_eucl hn).mpr hl₂)
    (div_lt_div_of_pos_right hlt hn2)) hn_pos

theorem nodalEuclSol_signed_deriv_zero_differentiableOn {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) :
    DifferentiableOn ℝ
      (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos hn2 hκ
  intro lam hlam
  have hd_eucl := ((euclSol_deriv_zero_differentiableOn hκ') (lam / (n : ℝ) ^ 2)
    ((scale_div_mem_Ioo_eucl hn).mpr hlam)).differentiableAt
    (isOpen_Ioo.mem_nhds ((scale_div_mem_Ioo_eucl hn).mpr hlam))
  have hd_comp := (hd_eucl.comp lam (hasDerivAt_div_sq n lam).differentiableAt).const_mul (n : ℝ)
  have hev : (fun y : ℝ ↦ (n : ℝ) *
        (euclSol ((n : ℝ) ^ 2 * κ) (y / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩) =ᶠ[𝓝 lam]
      fun y ↦ ν.toReal * (nodalEuclSol κ ν n y).derivMap 1 ⟨0, by norm_num⟩ := by
    filter_upwards [isOpen_Ioo.mem_nhds hlam] with y hy
    rw [nodalEuclSol_deriv_zero hκ hn hy, ← mul_assoc, ← mul_assoc, Sign.toReal_mul_self, one_mul]
  exact (hd_comp.congr_of_eventuallyEq hev.symm).differentiableWithinAt

theorem tendsto_nodalEuclSol_signed_deriv_zero_at_left {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) :
    Tendsto (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hlim := ((tendsto_euclSol_deriv_zero_at_eight_constB_sq hκ').comp
    (tendsto_div_sq_nhdsGT_eight hn)).const_mul_atTop hn_pos
  dsimp only [Function.comp_def] at hlim
  have hbd : 8 * (n : ℝ) ^ 2 * constB ^ 2 < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos hn_pos 2]
  have hev : (fun lam ↦ (n : ℝ) *
        (euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩) =ᶠ[𝓝[>]
      (8 * (n : ℝ) ^ 2 * constB ^ 2)]
      fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩ := by
    filter_upwards [Ioo_mem_nhdsGT hbd] with y hy
    rw [nodalEuclSol_deriv_zero hκ hn hy, ← mul_assoc, ← mul_assoc, Sign.toReal_mul_self, one_mul]
  exact hlim.congr' hev

/-- Alternating periodic singular limit profile `u_{8n²B²}` on `[0, 1]` (`0` outside). -/
noncomputable def nodalEuclSingularLimit (κ : ℝ) (ν : Sign) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then
    ν.toReal * (-1 : ℝ) ^ ⌊(n : ℝ) * x⌋₊ *
      euclSingularLimit ((n : ℝ) ^ 2 * κ) ((n : ℝ) * x - ⌊(n : ℝ) * x⌋₊)
  else 0

theorem nodalEuclSingularLimit_node (κ : ℝ) (ν : Sign) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    nodalEuclSingularLimit κ ν n ((j : ℝ) / n) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp [nodalEuclSingularLimit, div_self hn_pos.ne']
  · have hx_ico : (j : ℝ) / n ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_lt_one hn_pos).mpr (by exact_mod_cast hlt)⟩
    have hfl : ⌊(n : ℝ) * ((j : ℝ) / n)⌋₊ = j := by
      have : (n : ℝ) * ((j : ℝ) / n) = (j : ℝ) := by field_simp [hn_pos.ne']
      rw [this, Nat.floor_natCast]
    simp only [nodalEuclSingularLimit, hx_ico, ↓reduceIte, hfl]
    have hdiff : (n : ℝ) * ((j : ℝ) / n) - (j : ℝ) = 0 := by field_simp [hn_pos.ne']; ring
    rw [hdiff, euclSingularLimit_zero, mul_zero]

theorem tendsto_nodalEuclSol_at_left {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam ↦ nodalEuclSol κ ν n lam x)
      (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2))
      (𝓝 (nodalEuclSingularLimit κ ν n x.1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hbd : 8 * (n : ℝ) ^ 2 * constB ^ 2 < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos hn_pos 2]
  rcases eq_or_lt_of_le x.2.2 with hx1 | hx_lt1
  · have hpt : x = ⟨1, by norm_num⟩ := Subtype.ext hx1
    have hlim0 : nodalEuclSingularLimit κ ν n x.1 = 0 := by
      rw [hx1]; simp [nodalEuclSingularLimit]
    rw [hlim0]
    refine tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hbd) fun lam hlam ↦ ?_)
    have hb := (nodalEuclSol_isNodalCurvatureSol (ν := ν) hκ hn hlam).to_sol.bc_right
    have heq : (nodalEuclSol κ ν n lam) x = 0 := by rwa [hpt]
    exact heq.symm
  · let m : ℕ := ⌊(n : ℝ) * x.1⌋₊
    let t : ℝ := (n : ℝ) * x.1 - m
    have hx_ico : x.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨x.2.1, hx_lt1⟩
    have hm_le : (m : ℝ) ≤ (n : ℝ) * x.1 := Nat.floor_le (mul_nonneg hn_pos.le x.2.1)
    have hm_lt1 : (n : ℝ) * x.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlim := ((tendsto_euclSol_at_eight_constB_sq hκ' ⟨t, ht_icc⟩).comp
      (tendsto_div_sq_nhdsGT_eight hn)).const_mul (ν.toReal * (-1 : ℝ) ^ m)
    dsimp only [Function.comp_def] at hlim
    have hlim_eq : ν.toReal * (-1 : ℝ) ^ m * euclSingularLimit ((n : ℝ) ^ 2 * κ) t =
        nodalEuclSingularLimit κ ν n x.1 := by
      simp only [nodalEuclSingularLimit, hx_ico, ↓reduceIte, m, t]
    rw [hlim_eq] at hlim
    refine hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hbd) fun lam hlam ↦ ?_)
    have hpos_sol := nodalEuclSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam
    have hdown : rescaleDown n hn (nodalEuclSol κ .pos n lam) =
        euclSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
      simp only [nodalEuclSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalEuclSolPosCore]
      exact rescaleDown_rescaleUpPosSol hn hκ.ne' _
    obtain ⟨_, hu_eq⟩ := nodal_pos_eval_rescale hκ.ne' hn hpos_sol hdown
    cases ν with
    | pos => simp only [Sign.toReal_pos, one_mul]; exact hu_eq.symm
    | neg =>
      dsimp only
      rw [nodalEuclSol_neg_eq, ContDiffIcc.neg_apply, hu_eq, Sign.toReal_neg]
      ring

theorem nodalEuclSingularLimit_isCurvatureODEOn {κ a b : ℝ} {ν : Sign} {n j : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) (hj : j < n)
    (ha : (j : ℝ) / n < a) (hab : a < b) (hb : b < ((j + 1 : ℕ) : ℝ) / n) :
    ∃ u : ContDiffIcc 2 a b ℝ,
      (∀ x : Set.Icc a b, u x = nodalEuclSingularLimit κ ν n x.1) ∧
      IsCurvatureODEOn κ (8 * (n : ℝ) ^ 2 * constB ^ 2) u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a' := (n : ℝ) * a - j
  let b' := (n : ℝ) * b - j
  have ha' : 0 < a' := by dsimp [a']; linarith [(div_lt_iff₀ hn_pos).mp ha]
  have ha'b' : a' < b' := by dsimp [a', b']; nlinarith [hn_pos, hab]
  have hb' : b' < 1 := by
    have h1 := (lt_div_iff₀ hn_pos).mp hb
    push_cast at h1; dsimp [b']; linarith
  obtain ⟨u₁, hu₁_eq, hu₁_ode⟩ := euclSingularLimit_isCurvatureODEOn
    (mul_pos (pow_pos hn_pos 2) hκ) ha' ha'b' hb'
  let c : ℝ := ν.toReal * (-1 : ℝ) ^ j
  have hc2 : c ^ 2 = 1 := by
    dsimp [c]; rw [mul_pow, Sign.toReal_sq, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  let J : ℕ → ℝ → ℝ
    | 0, t => c * u₁.extend ((n : ℝ) * t - j)
    | 1, t => c * (n : ℝ) * u₁.derivMap 1 (Set.projIcc a' b' ha'b'.le ((n : ℝ) * t - j))
    | 2, t => c * (n : ℝ) ^ 2 * u₁.derivMap 2 (Set.projIcc a' b' ha'b'.le ((n : ℝ) * t - j))
    | _ + 3, _ => 0
  have hcont : ∀ m ≤ 2, ContinuousOn (J m) (Set.Icc a b) := fun m _ ↦ by
    rcases m with _ | _ | _ | m
    · exact (continuous_const.mul (u₁.continuous_extend.comp
        ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
    · exact (continuous_const.mul ((u₁.derivMap 1).continuous.comp (continuous_projIcc.comp
        ((continuous_const.mul continuous_id).sub continuous_const)))).continuousOn
    · exact (continuous_const.mul ((u₁.derivMap 2).continuous.comp (continuous_projIcc.comp
        ((continuous_const.mul continuous_id).sub continuous_const)))).continuousOn
    · exact continuousOn_const
  have hdrv : ∀ m < 2, ∀ t ∈ Set.Ioo a b, HasDerivAt (J m) (J (m + 1) t) t := fun m hm t ht ↦ by
    have hmap : (n : ℝ) * t - j ∈ Set.Ioo a' b' := ⟨by dsimp [a']; nlinarith [ht.1, hn_pos],
      by dsimp [b']; nlinarith [ht.2, hn_pos]⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - j) (n : ℝ) t :=
      (((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (j : ℝ)).congr_deriv (by simp)
    rcases m with _ | _ | m
    · refine (((hasDerivAt_extend_Ioo ha'b' u₁ hmap).scomp t hlin).const_mul c).congr_deriv ?_
      change c * ((n : ℝ) * u₁.derivMap 1 ⟨(n : ℝ) * t - j, Set.Ioo_subset_Icc_self hmap⟩) = _
      dsimp only [J]; rw [Set.projIcc_of_mem ha'b'.le (Set.Ioo_subset_Icc_self hmap)]; ring
    · refine (((hasDerivAt_derivMap1_Ioo ha'b' u₁ hmap).scomp t hlin).const_mul
        (c * (n : ℝ))).congr_deriv ?_
      change c * (n : ℝ) * ((n : ℝ) *
        u₁.derivMap 2 ⟨(n : ℝ) * t - j, Set.Ioo_subset_Icc_self hmap⟩) = _
      dsimp only [J]; rw [Set.projIcc_of_mem ha'b'.le (Set.Ioo_subset_Icc_self hmap)]; ring
    · exfalso; omega
  let u := ContDiffIcc.ofJet (J := J) hab hcont hdrv
  have hmap : ∀ x : Set.Icc a b, (n : ℝ) * x.1 - j ∈ Set.Icc a' b' := fun x ↦
    ⟨by dsimp [a']; nlinarith [x.2.1, hn_pos], by dsimp [b']; nlinarith [x.2.2, hn_pos]⟩
  have hsq_eq : ∀ x : Set.Icc a b,
      κ * (c * (n : ℝ) * u₁.derivMap 1 ⟨(n : ℝ) * x.1 - j, hmap x⟩) ^ 2 =
      ((n : ℝ) ^ 2 * κ) * (u₁.derivMap 1 ⟨(n : ℝ) * x.1 - j, hmap x⟩) ^ 2 := fun x ↦ by
    rw [mul_pow, mul_pow, hc2]; ring
  refine ⟨u, fun x ↦ ?_, (isCurvatureODEOn_def _ _ _).mpr ⟨hab, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hx_ioo : x.1 ∈ Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n) :=
      ⟨ha.trans_le x.2.1, x.2.2.trans_lt hb⟩
    have hfl := floor_mul_eq_of_mem_Ioo hn hx_ioo
    have hx_ico : x.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans
      hx_ioo.1.le, hx_ioo.2.trans_le (div_le_one_of_le₀ (by exact_mod_cast hj) hn_pos.le)⟩
    dsimp only [u]; rw [ContDiffIcc.ofJet_apply]; dsimp only [J]
    rw [u₁.extend_of_mem (hmap x), hu₁_eq ⟨_, hmap x⟩]
    simp only [nodalEuclSingularLimit, hx_ico, ↓reduceIte, hfl, c]
  · dsimp only [u]; rw [ContDiffIcc.ofJet_derivMap_apply]; dsimp only [J]
    rw [Set.projIcc_of_mem ha'b'.le (hmap x), hsq_eq x]
    exact hu₁_ode.spacelike ⟨_, hmap x⟩
  · dsimp only [u]
    rw [ContDiffIcc.ofJet_apply, ContDiffIcc.ofJet_derivMap_apply, ContDiffIcc.ofJet_derivMap_apply]
    dsimp only [J]
    rw [u₁.extend_of_mem (hmap x), Set.projIcc_of_mem ha'b'.le (hmap x), hsq_eq x]
    rw [show -(c * (n : ℝ) ^ 2 * u₁.derivMap 2 ⟨(n : ℝ) * x.1 - j, hmap x⟩) =
        c * (n : ℝ) ^ 2 * -(u₁.derivMap 2 ⟨(n : ℝ) * x.1 - j, hmap x⟩) by ring,
      hu₁_ode.ode ⟨_, hmap x⟩]
    ring

private lemma deriv_nodalEuclSingularLimit_Ioo {κ : ℝ} {ν : Sign} {n k : ℕ} {x : ℝ}
    (hκ : 0 < κ) (hn : 0 < n) (hk : k < n)
    (hx : x ∈ Set.Ioo ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)) :
    deriv (nodalEuclSingularLimit κ ν n) x =
      ν.toReal * (-1 : ℝ) ^ k * (n : ℝ) *
        deriv (euclSingularLimit ((n : ℝ) ^ 2 * κ)) ((n : ℝ) * x - (k : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  have hev_fn : (fun y ↦ ν.toReal * (-1 : ℝ) ^ k *
        euclSingularLimit ((n : ℝ) ^ 2 * κ) ((n : ℝ) * y - (k : ℝ))) =ᶠ[𝓝 x]
      nodalEuclSingularLimit κ ν n := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy_ico : y ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hy.1.le,
        hy.2.trans_le (div_le_one_of_le₀ (by exact_mod_cast hk) hn_pos.le)⟩
    simp only [nodalEuclSingularLimit, hy_ico, ↓reduceIte, floor_mul_eq_of_mem_Ioo hn hy]
  have ht_ioo : (n : ℝ) * x - (k : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := (div_lt_iff₀ hn_pos).mp hx.1
    have h2 := (lt_div_iff₀ hn_pos).mp hx.2
    push_cast at h2; exact ⟨by linarith, by linarith⟩
  have hdiff := euclSingularLimit_differentiableAt hκ' ht_ioo
  rw [← hev_fn.deriv_eq]
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - (k : ℝ)) (n : ℝ) x :=
    (((hasDerivAt_id' x).const_mul (n : ℝ)).sub_const _).congr_deriv (by simp)
  have hd := (hdiff.hasDerivAt.scomp x hd_lin).const_mul (ν.toReal * (-1 : ℝ) ^ k)
  change HasDerivAt (fun y ↦ ν.toReal * (-1 : ℝ) ^ k *
    euclSingularLimit ((n : ℝ) ^ 2 * κ) ((n : ℝ) * y - (k : ℝ))) _ x at hd
  rw [hd.deriv]; ring

theorem tendsto_deriv_nodalEuclSingularLimit_node {κ : ℝ} {ν : Sign} {n j : ℕ}
    (hκ : 0 < κ) (hn : 0 < n) (hj : j ≤ n) :
    Tendsto (fun x ↦ ν.toReal * (-1 : ℝ) ^ j * deriv (nodalEuclSingularLimit κ ν n) x)
      (𝓝[Set.Icc 0 1 \ {(j : ℝ) / n}] ((j : ℝ) / n)) atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : 0 < (n : ℝ) ^ 2 * κ := mul_pos (pow_pos hn_pos 2) hκ
  let p : ℝ := (j : ℝ) / n
  have hsplit : Set.Icc (0 : ℝ) 1 \ {p} =
      (Set.Icc (0 : ℝ) 1 ∩ Set.Iio p) ∪ (Set.Icc (0 : ℝ) 1 ∩ Set.Ioi p) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Iio, Set.mem_Ioi]
    rcases lt_trichotomy x p with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  rw [hsplit, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · have hemp : Set.Icc (0 : ℝ) 1 ∩ Set.Iio (((0 : ℕ) : ℝ) / n) = ∅ := by
        ext x
        simp only [Nat.cast_zero, zero_div, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h0 ↦ h0.1
      dsimp only [p]; rw [hemp, nhdsWithin_empty]; exact tendsto_bot
    · have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hleft_lim : Tendsto
          (fun x ↦ ν.toReal * (-1 : ℝ) ^ j * deriv (nodalEuclSingularLimit κ ν n) x)
          (𝓝[<] p) atTop := by
        have hlin : Tendsto (fun x : ℝ ↦ (n : ℝ) * x - ((j - 1 : ℕ) : ℝ)) (𝓝[<] p) (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have heq : (n : ℝ) * p - ((j - 1 : ℕ) : ℝ) = 1 := by
              dsimp only [p]; rw [hj1]; field_simp [hn_pos.ne']; ring
            have hc : Tendsto (fun x : ℝ ↦ (n : ℝ) * x - ((j - 1 : ℕ) : ℝ)) (𝓝 p)
                (𝓝 ((n : ℝ) * p - ((j - 1 : ℕ) : ℝ))) :=
              (((continuous_const.mul continuous_id).sub continuous_const).continuousAt).tendsto
            rw [heq] at hc
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            rw [Set.mem_Iio, hj1]
            have h1 : (n : ℝ) * x < (n : ℝ) * p := mul_lt_mul_of_pos_left (Set.mem_Iio.mp hx) hn_pos
            have h2 : (n : ℝ) * p = j := by dsimp [p]; field_simp [hn_pos.ne']
            linarith
        have hcomp := (tendsto_neg_atBot_atTop.comp
          ((tendsto_deriv_euclSingularLimit_one hκ').comp hlin)).const_mul_atTop hn_pos
        dsimp only [Function.comp_def] at hcomp
        have hmem : Set.Ioo (((j - 1 : ℕ) : ℝ) / n) p ∈ 𝓝[<] p :=
          Ioo_mem_nhdsLT (div_lt_div_of_pos_right (by exact_mod_cast Nat.sub_lt hj_pos one_pos)
            hn_pos)
        refine hcomp.congr' (Filter.eventually_of_mem hmem fun x hx ↦ ?_)
        have hx_ioo : x ∈ Set.Ioo (((j - 1 : ℕ) : ℝ) / n) (((j - 1 + 1 : ℕ) : ℝ) / n) := by
          simpa [Nat.sub_add_cancel hj_pos] using hx
        have hdrv_eq := deriv_nodalEuclSingularLimit_Ioo (ν := ν) hκ hn (by omega : j - 1 < n)
          hx_ioo
        dsimp only; rw [hdrv_eq]
        have hpow_neg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1) = -1 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
          simp only [Nat.succ_sub_one, pow_succ]
          calc (-1 : ℝ) ^ k * -1 * (-1 : ℝ) ^ k = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
            _ = -1 := by rw [← mul_pow]; norm_num
        calc (n : ℝ) * (-deriv (euclSingularLimit ((n : ℝ) ^ 2 * κ))
              ((n : ℝ) * x - ((j - 1 : ℕ) : ℝ))) =
            (ν.toReal * ν.toReal) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j - 1)) * (n : ℝ) *
              deriv (euclSingularLimit ((n : ℝ) ^ 2 * κ)) ((n : ℝ) * x - ((j - 1 : ℕ) : ℝ)) := by
              rw [Sign.toReal_mul_self, hpow_neg]; ring
          _ = _ := by ring
      exact hleft_lim.mono_left (nhdsWithin_mono p Set.inter_subset_right)
  · rcases eq_or_lt_of_le hj with hjn | hj_lt
    · have hemp : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi (((j : ℕ) : ℝ) / n) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx hgt; have hp1 : (j : ℝ) / n = 1 := by rw [hjn, div_self hn_pos.ne']
        linarith
      dsimp only [p]; rw [hemp, nhdsWithin_empty]; exact tendsto_bot
    · have hright_lim : Tendsto
          (fun x ↦ ν.toReal * (-1 : ℝ) ^ j * deriv (nodalEuclSingularLimit κ ν n) x)
          (𝓝[>] p) atTop := by
        have hlin : Tendsto (fun x : ℝ ↦ (n : ℝ) * x - (j : ℝ)) (𝓝[>] p) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have heq : (n : ℝ) * p - (j : ℝ) = 0 := by
              dsimp only [p]; field_simp [hn_pos.ne']; ring
            have hc : Tendsto (fun x : ℝ ↦ (n : ℝ) * x - (j : ℝ)) (𝓝 p)
                (𝓝 ((n : ℝ) * p - (j : ℝ))) :=
              (((continuous_const.mul continuous_id).sub continuous_const).continuousAt).tendsto
            rw [heq] at hc
            exact hc.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            rw [Set.mem_Ioi, sub_pos]
            have h1 : (n : ℝ) * p < (n : ℝ) * x := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hx) hn_pos
            have h2 : (n : ℝ) * p = j := by dsimp [p]; field_simp [hn_pos.ne']
            linarith
        have hcomp := ((tendsto_deriv_euclSingularLimit_zero hκ').comp hlin).const_mul_atTop hn_pos
        dsimp only [Function.comp_def] at hcomp
        have hmem : Set.Ioo p (((j + 1 : ℕ) : ℝ) / n) ∈ 𝓝[>] p :=
          Ioo_mem_nhdsGT (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hn_pos)
        refine hcomp.congr' (Filter.eventually_of_mem hmem fun x hx ↦ ?_)
        have hdrv_eq := deriv_nodalEuclSingularLimit_Ioo (ν := ν) hκ hn hj_lt hx
        dsimp only; rw [hdrv_eq]
        have hpow_pos : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        calc (n : ℝ) * deriv (euclSingularLimit ((n : ℝ) ^ 2 * κ)) ((n : ℝ) * x - (j : ℝ)) =
            (ν.toReal * ν.toReal) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (n : ℝ) *
              deriv (euclSingularLimit ((n : ℝ) ^ 2 * κ)) ((n : ℝ) * x - (j : ℝ)) := by
              rw [Sign.toReal_mul_self, hpow_pos]; ring
          _ = _ := by ring
      exact hright_lim.mono_left (nhdsWithin_mono p Set.inter_subset_right)

/-- **Theorem 3.2** (`main.tex:500-558`) and **Theorem 1.1** (`main.tex:187-219`):
complete characterization of the `S^ν_n`-solution branch of `(1.4)` for `κ > 0`. -/
theorem theorem_3_2 {κ : ℝ} {ν : Sign} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    (spectrumCurve κ ν n = (fun lam ↦ (lam, nodalEuclAmp κ n lam)) ''
      Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      StrictAntiOn (nodalEuclAmp κ n)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ (nodalEuclAmp κ n)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
        (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2))
        (𝓝 (1 / (2 * (n : ℝ) * constB * Real.sqrt κ))) ∧
      Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
        (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ nodalEuclSol κ ν n lam
          ⟨1 / (2 * (n : ℝ)), ⟨by positivity, div_le_one_of_le₀
            (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
                exact this) (by positivity)⟩⟩)
        (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      (∀ lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2),
        IsNodalCurvatureSol κ ν n lam (nodalEuclSol κ ν n lam) ∧
          (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
            (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
            nodalEuclSol κ ν n lam ⟨(m : ℝ) / n + t, hmt⟩ = (-1 : ℝ) ^ m *
              nodalEuclSol κ ν n lam ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))),
            nodalEuclSol κ ν n lam ⟨1 / (n : ℝ) - x, ⟨by linarith [hx.2],
              by have h1n : 1 / (n : ℝ) ≤ 1 :=
                   div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
                 linarith [hx.1, h1n]⟩⟩ =
              nodalEuclSol κ ν n lam ⟨x, ⟨hx.1, hx.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩)) ∧
      (∀ (lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ), IsNodalCurvatureSol κ ν n lam u →
        8 * (n : ℝ) ^ 2 * constB ^ 2 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 ∧
          u = nodalEuclSol κ ν n lam) ∧
      StrictAntiOn (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ
        (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      Tendsto (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) atTop ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun lam ↦ nodalEuclSol κ ν n lam x)
          (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) (𝓝 (nodalEuclSingularLimit κ ν n x.1))) ∧
      (∀ {j : ℕ} {a b : ℝ}, j < n → (j : ℝ) / n < a → a < b → b < ((j + 1 : ℕ) : ℝ) / n →
        ∃ u : ContDiffIcc 2 a b ℝ,
          (∀ x : Set.Icc a b, u x = nodalEuclSingularLimit κ ν n x.1) ∧
          IsCurvatureODEOn κ (8 * (n : ℝ) ^ 2 * constB ^ 2) u) ∧
      (∀ j ≤ n, nodalEuclSingularLimit κ ν n ((j : ℝ) / n) = 0 ∧
        Tendsto (fun x ↦ ν.toReal * (-1 : ℝ) ^ j * deriv (nodalEuclSingularLimit κ ν n) x)
          (𝓝[Set.Icc 0 1 \ {(j : ℝ) / n}] ((j : ℝ) / n)) atTop) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbd : 8 * (n : ℝ) ^ 2 * constB ^ 2 < (n : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos hn_pos 2]
  refine ⟨spectrumCurve_eucl_eq hκ hn, nodalEuclAmp_strictAntiOn hκ hn,
    nodalEuclAmp_differentiableOn hκ hn, tendsto_nodalEuclSol_norm_at_left hκ hn,
    tendsto_nodalEuclSol_norm_at_right hκ hn, ?_, fun lam hlam ↦ ?_,
    fun _ _ hu ↦ eq_nodalEuclSol_of_isNodalCurvatureSol hκ hu,
    nodalEuclSol_signed_deriv_zero_strictAntiOn hκ hn,
    nodalEuclSol_signed_deriv_zero_differentiableOn hκ hn,
    tendsto_nodalEuclSol_signed_deriv_zero_at_left hκ hn,
    tendsto_nodalEuclSol_at_left hκ hn,
    fun hj ha hab hb ↦ nodalEuclSingularLimit_isCurvatureODEOn hκ hn hj ha hab hb,
    fun j hj ↦ ⟨nodalEuclSingularLimit_node κ ν hn hj,
      tendsto_deriv_nodalEuclSingularLimit_node hκ hn hj⟩⟩
  · have h0 : Tendsto (fun lam ↦ ν.toReal * ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
        (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) := by
      simpa using (tendsto_nodalEuclSol_norm_at_right (ν := ν) hκ hn).const_mul ν.toReal
    refine h0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hbd) fun lam hlam ↦ ?_)
    dsimp only
    rw [(nodalEuclSol_norm_eq (ν := ν) hκ hn hlam).2,
      (nodalEuclSol_norm_eq (ν := ν) hκ hn hlam).1]
  · have hu := nodalEuclSol_isNodalCurvatureSol (ν := ν) hκ hn hlam
    exact ⟨hu, fun m t ht hmt ↦ nodal_bump_shift_eq hκ.ne' hu ht hmt,
      fun x hx ↦ nodal_bump_first_hump_symm hκ.ne' hu x hx⟩

/-- **Theorem 1.1** (`main.tex:187-219`): Euclidean `S^ν_n` spectrum structure theorem. -/
theorem theorem_1_1 {κ : ℝ} {ν : Sign} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    (spectrumCurve κ ν n = (fun lam ↦ (lam, nodalEuclAmp κ n lam)) ''
      Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      StrictAntiOn (nodalEuclAmp κ n)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ (nodalEuclAmp κ n)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
        (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2))
        (𝓝 (1 / (2 * (n : ℝ) * constB * Real.sqrt κ))) ∧
      Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
        (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ nodalEuclSol κ ν n lam
          ⟨1 / (2 * (n : ℝ)), ⟨by positivity, div_le_one_of_le₀
            (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
                exact this) (by positivity)⟩⟩)
        (𝓝[<] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      (∀ lam ∈ Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2),
        IsNodalCurvatureSol κ ν n lam (nodalEuclSol κ ν n lam) ∧
          (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
            (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
            nodalEuclSol κ ν n lam ⟨(m : ℝ) / n + t, hmt⟩ = (-1 : ℝ) ^ m *
              nodalEuclSol κ ν n lam ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))),
            nodalEuclSol κ ν n lam ⟨1 / (n : ℝ) - x, ⟨by linarith [hx.2],
              by have h1n : 1 / (n : ℝ) ≤ 1 :=
                   div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
                 linarith [hx.1, h1n]⟩⟩ =
              nodalEuclSol κ ν n lam ⟨x, ⟨hx.1, hx.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩)) ∧
      (∀ (lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ), IsNodalCurvatureSol κ ν n lam u →
        8 * (n : ℝ) ^ 2 * constB ^ 2 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 ∧
          u = nodalEuclSol κ ν n lam) ∧
      StrictAntiOn (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ
        (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) ∧
      Tendsto (fun lam ↦ ν.toReal * (nodalEuclSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) atTop ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun lam ↦ nodalEuclSol κ ν n lam x)
          (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) (𝓝 (nodalEuclSingularLimit κ ν n x.1))) ∧
      (∀ {j : ℕ} {a b : ℝ}, j < n → (j : ℝ) / n < a → a < b → b < ((j + 1 : ℕ) : ℝ) / n →
        ∃ u : ContDiffIcc 2 a b ℝ,
          (∀ x : Set.Icc a b, u x = nodalEuclSingularLimit κ ν n x.1) ∧
          IsCurvatureODEOn κ (8 * (n : ℝ) ^ 2 * constB ^ 2) u) ∧
      (∀ j ≤ n, nodalEuclSingularLimit κ ν n ((j : ℝ) / n) = 0 ∧
        Tendsto (fun x ↦ ν.toReal * (-1 : ℝ) ^ j * deriv (nodalEuclSingularLimit κ ν n) x)
          (𝓝[Set.Icc 0 1 \ {(j : ℝ) / n}] ((j : ℝ) / n)) atTop) :=
  theorem_3_2 hκ hn

/-! ### 2. Minkowski Nodal Solutions (`κ < 0`): Theorem 1.2 -/

/-- Amplitude `‖u_λ‖_∞` of the unique `S^ν_n`-solution for `κ < 0`. -/
noncomputable def nodalMinkAmp (κ : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  minkAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)

theorem nodalMinkAmp_def (κ : ℝ) (n : ℕ) (lam : ℝ) :
    nodalMinkAmp κ n lam = minkAmp ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by rfl

private noncomputable def nodalMinkSolPosCore {κ lam : ℝ} {n : ℕ} (hκ : κ < 0) (hn : 0 < n)
    (hlam : (n : ℝ) ^ 2 * π ^ 2 < lam) : ContDiffIcc 2 0 1 ℝ :=
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.mpr hn) 2) hκ
  rescaleUpPosSol hn hκ.ne
    (minkSol_isNodalCurvatureSol hκ' ((scale_div_mem_Ioi_mink hn).mpr hlam))

/-- Unique `S^ν_n`-solution `u_λ` of `(1.4)` for `κ < 0`, `n ≥ 1`, `n² π² < λ` (`0` outside). -/
noncomputable def nodalMinkSol (κ : ℝ) (ν : Sign) (n : ℕ) (lam : ℝ) : ContDiffIcc 2 0 1 ℝ :=
  if h : κ < 0 ∧ 0 < n ∧ (n : ℝ) ^ 2 * π ^ 2 < lam then
    let uPos := nodalMinkSolPosCore h.1 h.2.1 h.2.2
    match ν with
    | .pos => uPos
    | .neg => -uPos
  else 0

theorem nodalMinkSol_neg_eq (κ : ℝ) (n : ℕ) (lam : ℝ) :
    nodalMinkSol κ .neg n lam = -(nodalMinkSol κ .pos n lam) := by
  dsimp only [nodalMinkSol]
  split_ifs with h
  · rfl
  · simp

theorem nodalMinkSol_isNodalCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hlam : (n : ℝ) ^ 2 * π ^ 2 < lam) :
    IsNodalCurvatureSol κ ν n lam (nodalMinkSol κ ν n lam) := by
  have hpos : IsNodalCurvatureSol κ .pos n lam (nodalMinkSol κ .pos n lam) := by
    simp only [nodalMinkSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalMinkSolPosCore]
    exact rescaleUpPosSol_isNodal hn hκ.ne _
  cases ν with
  | pos => exact hpos
  | neg => rw [nodalMinkSol_neg_eq, isNodalCurvatureSol_neg_iff, neg_neg]; exact hpos

theorem eq_nodalMinkSol_of_isNodalCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hκ : κ < 0) (hu : IsNodalCurvatureSol κ ν n lam u) :
    (n : ℝ) ^ 2 * π ^ 2 < lam ∧ u = nodalMinkSol κ ν n lam := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hpos_sol : ∀ {w : ContDiffIcc 2 0 1 ℝ}, IsNodalCurvatureSol κ .pos n lam w →
      (n : ℝ) ^ 2 * π ^ 2 < lam ∧ w = nodalMinkSol κ .pos n lam := by
    intro w hw
    have hv_sol := rescaleDown_isNodalCurvatureSol hκ.ne hw
    have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.mpr hn) 2) hκ
    obtain ⟨hpi, hv_eq⟩ := eq_minkSol_of_isNodalCurvatureSol hκ' hv_sol
    have hlam_gt : (n : ℝ) ^ 2 * π ^ 2 < lam := (scale_div_mem_Ioi_mink hn).mp hpi
    refine ⟨hlam_gt, ?_⟩
    have hun := nodalMinkSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam_gt
    refine eq_of_rescaleDown_eq hn hw hun ?_
    have hdown : rescaleDown n hn (nodalMinkSol κ .pos n lam) =
        minkSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
      simp only [nodalMinkSol, hκ, hn, hlam_gt, and_self, ↓reduceDIte, nodalMinkSolPosCore]
      exact rescaleDown_rescaleUpPosSol hn hκ.ne _
    exact hv_eq.trans hdown.symm
  cases ν with
  | pos => exact hpos_sol hu
  | neg =>
    obtain ⟨h1, heq⟩ := hpos_sol (isNodalCurvatureSol_neg_iff.mp hu)
    refine ⟨h1, ?_⟩
    rw [nodalMinkSol_neg_eq, ← heq, neg_neg]

theorem nodalMinkSol_norm_eq {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hlam : (n : ℝ) ^ 2 * π ^ 2 < lam) :
    ‖(nodalMinkSol κ ν n lam).derivMap 0‖ = nodalMinkAmp κ n lam ∧
      nodalMinkSol κ ν n lam
        ⟨1 / (2 * (n : ℝ)), ⟨by positivity, div_le_one_of_le₀
          (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
              exact this) (by positivity)⟩⟩ =
        ν.toReal * nodalMinkAmp κ n lam ∧
      nodalMinkAmp κ n lam < 1 / (2 * (n : ℝ) * Real.sqrt (-κ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos hn_pos 2) hκ
  have hlam' := (scale_div_mem_Ioi_mink hn).mpr hlam
  have hpos_sol := nodalMinkSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam
  have hdown : rescaleDown n hn (nodalMinkSol κ .pos n lam) =
      minkSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
    simp only [nodalMinkSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalMinkSolPosCore]
    exact rescaleDown_rescaleUpPosSol hn hκ.ne _
  have hnorm_pos : ‖(nodalMinkSol κ .pos n lam).derivMap 0‖ = nodalMinkAmp κ n lam := by
    rw [nodal_norm_eq_first_hump_norm hκ.ne hpos_sol]
    change ‖(rescaleDown n hn (nodalMinkSol κ .pos n lam)).derivMap 0‖ = nodalMinkAmp κ n lam
    rw [hdown, (minkSol_norm_eq hκ' hlam').1, (minkSol_norm_eq hκ' hlam').2.1, ← nodalMinkAmp_def]
  have hhalf_pos : nodalMinkSol κ .pos n lam ⟨1 / (2 * (n : ℝ)), ⟨by positivity,
      div_le_one_of_le₀ (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
                            exact this) (by positivity)⟩⟩ = nodalMinkAmp κ n lam := by
    have hr := congrArg (fun w : ContDiffIcc 2 0 1 ℝ ↦ w ⟨1 / 2, by norm_num⟩) hdown
    rw [rescaleDown_apply, (minkSol_norm_eq hκ' hlam').2.1, ← nodalMinkAmp_def] at hr
    convert hr using 2; ext; field_simp [hn_pos.ne']
  have hlt : nodalMinkAmp κ n lam < 1 / (2 * (n : ℝ) * Real.sqrt (-κ)) := by
    have hsqrt : Real.sqrt (-((n : ℝ) ^ 2 * κ)) = (n : ℝ) * Real.sqrt (-κ) := by
      rw [show -((n : ℝ) ^ 2 * κ) = (n : ℝ) ^ 2 * (-κ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
    have hm := (minkSol_norm_eq hκ' hlam').2.2
    rw [hsqrt] at hm
    simpa [nodalMinkAmp_def, mul_assoc, mul_left_comm] using hm
  cases ν with
  | pos =>
    rw [Sign.toReal_pos, one_mul]
    exact ⟨hnorm_pos, hhalf_pos, hlt⟩
  | neg =>
    refine ⟨?_, ?_, hlt⟩
    · rw [nodalMinkSol_neg_eq, ContDiffIcc.derivMap_neg, norm_neg]; exact hnorm_pos
    · rw [nodalMinkSol_neg_eq, ContDiffIcc.neg_apply, hhalf_pos, Sign.toReal_neg]; ring

theorem nodalMinkSol_deriv_zero {κ lam : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hlam : (n : ℝ) ^ 2 * π ^ 2 < lam) :
    (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩ =
      ν.toReal * n *
        (minkSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩ := by
  have hpos_d : (nodalMinkSol κ .pos n lam).derivMap 1 ⟨0, by norm_num⟩ =
      n * (minkSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩ := by
    simp only [nodalMinkSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalMinkSolPosCore]
    exact rescaleUpPosSol_deriv_zero hn hκ.ne _
  cases ν with
  | pos => simpa [Sign.toReal_pos] using hpos_d
  | neg => rw [nodalMinkSol_neg_eq, derivMap_neg_apply, hpos_d, Sign.toReal_neg]; ring

theorem spectrumCurve_mink_eq {κ : ℝ} {ν : Sign} {n : ℕ} (hκ : κ < 0) (hn : 0 < n) :
    spectrumCurve κ ν n =
      (fun lam ↦ (lam, nodalMinkAmp κ n lam)) '' Set.Ioi ((n : ℝ) ^ 2 * π ^ 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  ext ⟨lam, y⟩
  change (0 < lam ∧ ∃ u : ContDiffIcc 2 0 1 ℝ,
      IsNodalCurvatureSol κ ν n lam u ∧ y = ‖u.derivMap 0‖) ↔
    (lam, y) ∈ (fun lam ↦ (lam, nodalMinkAmp κ n lam)) '' Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, u, hu, rfl⟩
    obtain ⟨hpi, rfl⟩ := eq_nodalMinkSol_of_isNodalCurvatureSol hκ hu
    exact ⟨lam, hpi, Prod.ext rfl (nodalMinkSol_norm_eq hκ hn hpi).1.symm⟩
  · rintro ⟨l, hl, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hl_pos : 0 < l := lt_trans (mul_pos hn2 (sq_pos_of_pos Real.pi_pos)) hl
    exact ⟨hl_pos, nodalMinkSol κ ν n l, nodalMinkSol_isNodalCurvatureSol hκ hn hl,
      (nodalMinkSol_norm_eq hκ hn hl).1.symm⟩

theorem nodalMinkAmp_strictMonoOn {κ : ℝ} {n : ℕ} (hκ : κ < 0) (hn : 0 < n) :
    StrictMonoOn (nodalMinkAmp κ n) (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg hn2 hκ
  intro l₁ hl₁ l₂ hl₂ hlt
  exact minkAmp_strictMonoOn hκ' ((scale_div_mem_Ioi_mink hn).mpr hl₁).le
    ((scale_div_mem_Ioi_mink hn).mpr hl₂).le (div_lt_div_of_pos_right hlt hn2)

theorem nodalMinkAmp_differentiableOn {κ : ℝ} {n : ℕ} (hκ : κ < 0) (hn : 0 < n) :
    DifferentiableOn ℝ (nodalMinkAmp κ n) (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) := fun lam hlam ↦ by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
  have hda := ((minkAmp_differentiableOn (mul_neg_of_pos_of_neg hn2 hκ)) (lam / (n : ℝ) ^ 2)
    ((scale_div_mem_Ioi_mink hn).mpr hlam)).differentiableAt
    (isOpen_Ioi.mem_nhds ((scale_div_mem_Ioi_mink hn).mpr hlam))
  exact (hda.comp lam (hasDerivAt_div_sq n lam).differentiableAt).differentiableWithinAt

theorem tendsto_nodalMinkSol_norm_at_left {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) :
    Tendsto (fun lam ↦ ‖(nodalMinkSol κ ν n lam).derivMap 0‖)
      (𝓝[>] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) := by
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos (Nat.cast_pos.mpr hn) 2) hκ
  have hlim := (tendsto_minkAmp_nhdsWithin_pi_sq hκ').comp (tendsto_div_sq_nhdsGT hn (π ^ 2))
  dsimp only [Function.comp_def] at hlim
  exact hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hlam ↦
    (nodalMinkSol_norm_eq hκ hn hlam).1.symm)

theorem tendsto_nodalMinkSol_norm_atTop {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) :
    Tendsto (fun lam ↦ ‖(nodalMinkSol κ ν n lam).derivMap 0‖)
      atTop (𝓝 (1 / (2 * (n : ℝ) * Real.sqrt (-κ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos hn_pos 2) hκ
  have hsqrt : Real.sqrt (-((n : ℝ) ^ 2 * κ)) = (n : ℝ) * Real.sqrt (-κ) := by
    rw [show -((n : ℝ) ^ 2 * κ) = (n : ℝ) ^ 2 * (-κ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have heq : 1 / (2 * Real.sqrt (-((n : ℝ) ^ 2 * κ))) =
      1 / (2 * (n : ℝ) * Real.sqrt (-κ)) := by rw [hsqrt]; ring
  have hlim := (tendsto_minkAmp_atTop hκ').comp (tendsto_div_sq_atTop hn)
  dsimp only [Function.comp_def] at hlim
  exact (heq ▸ hlim).congr'
    ((Filter.eventually_gt_atTop ((n : ℝ) ^ 2 * π ^ 2)).mono fun _ hlam ↦
      (nodalMinkSol_norm_eq hκ hn hlam).1.symm)

theorem nodalMinkSol_signed_deriv_zero_strictMonoOn {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) :
    StrictMonoOn (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg hn2 hκ
  intro l₁ hl₁ l₂ hl₂ hlt; dsimp only
  rw [nodalMinkSol_deriv_zero hκ hn hl₁, nodalMinkSol_deriv_zero hκ hn hl₂]
  have heq : ∀ y : ℝ, ν.toReal * (ν.toReal * n * y) = n * y := fun y ↦ by
    rw [← mul_assoc, ← mul_assoc, Sign.toReal_mul_self, one_mul]
  rw [heq, heq]
  exact mul_lt_mul_of_pos_left (minkSol_deriv_zero_strictMonoOn hκ'
    ((scale_div_mem_Ioi_mink hn).mpr hl₁) ((scale_div_mem_Ioi_mink hn).mpr hl₂)
    (div_lt_div_of_pos_right hlt hn2)) hn_pos

theorem nodalMinkSol_signed_deriv_zero_differentiableOn {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) :
    DifferentiableOn ℝ
      (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg hn2 hκ
  intro lam hlam
  have hd_mink := ((minkSol_deriv_zero_differentiableOn hκ') (lam / (n : ℝ) ^ 2)
    ((scale_div_mem_Ioi_mink hn).mpr hlam)).differentiableAt
    (isOpen_Ioi.mem_nhds ((scale_div_mem_Ioi_mink hn).mpr hlam))
  have hd_comp := (hd_mink.comp lam (hasDerivAt_div_sq n lam).differentiableAt).const_mul (n : ℝ)
  have hev : (fun y : ℝ ↦ (n : ℝ) *
        (minkSol ((n : ℝ) ^ 2 * κ) (y / (n : ℝ) ^ 2)).derivMap 1 ⟨0, by norm_num⟩) =ᶠ[𝓝 lam]
      fun y ↦ ν.toReal * (nodalMinkSol κ ν n y).derivMap 1 ⟨0, by norm_num⟩ := by
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with y hy
    rw [nodalMinkSol_deriv_zero hκ hn hy, ← mul_assoc, ← mul_assoc, Sign.toReal_mul_self, one_mul]
  exact (hd_comp.congr_of_eventuallyEq hev.symm).differentiableWithinAt

theorem tendsto_nodalMinkSol_signed_deriv_zero_atTop {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) :
    Tendsto (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
      atTop (𝓝 (1 / Real.sqrt (-κ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos hn_pos 2) hκ
  have hlim := ((tendsto_minkSol_deriv_zero_atTop hκ').comp
    (tendsto_div_sq_atTop hn)).const_mul (n : ℝ)
  dsimp only [Function.comp_def] at hlim
  have hsqrt : Real.sqrt (-((n : ℝ) ^ 2 * κ)) = (n : ℝ) * Real.sqrt (-κ) := by
    rw [show -((n : ℝ) ^ 2 * κ) = (n : ℝ) ^ 2 * (-κ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  have heq : (n : ℝ) * (1 / Real.sqrt (-((n : ℝ) ^ 2 * κ))) = 1 / Real.sqrt (-κ) := by
    rw [hsqrt]; field_simp [hn_pos.ne']
  exact (heq ▸ hlim).congr'
    ((Filter.eventually_gt_atTop ((n : ℝ) ^ 2 * π ^ 2)).mono fun y hy ↦ by
      dsimp only
      rw [nodalMinkSol_deriv_zero hκ hn hy, ← mul_assoc, ← mul_assoc,
        Sign.toReal_mul_self, one_mul])

/-- Alternating piecewise-linear tent limit `u_∞` on `[0, 1]` (`0` outside). -/
noncomputable def nodalMinkTentLimit (κ : ℝ) (ν : Sign) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then
    ν.toReal * (-1 : ℝ) ^ ⌊(n : ℝ) * x⌋₊ *
      minkTentLimit ((n : ℝ) ^ 2 * κ) ((n : ℝ) * x - ⌊(n : ℝ) * x⌋₊)
  else 0

theorem tendsto_nodalMinkSol_atTop {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam ↦ nodalMinkSol κ ν n lam x) atTop
      (𝓝 (nodalMinkTentLimit κ ν n x.1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ' : (n : ℝ) ^ 2 * κ < 0 := mul_neg_of_pos_of_neg (pow_pos hn_pos 2) hκ
  rcases eq_or_lt_of_le x.2.2 with hx1 | hx_lt1
  · have hpt : x = ⟨1, by norm_num⟩ := Subtype.ext hx1
    have hlim0 : nodalMinkTentLimit κ ν n x.1 = 0 := by
      rw [hx1]; simp [nodalMinkTentLimit]
    rw [hlim0]
    refine tendsto_const_nhds.congr'
      ((Filter.eventually_gt_atTop ((n : ℝ) ^ 2 * π ^ 2)).mono fun lam hlam ↦ ?_)
    have hb := (nodalMinkSol_isNodalCurvatureSol (ν := ν) hκ hn hlam).to_sol.bc_right
    have heq : nodalMinkSol κ ν n lam x = 0 := by rwa [hpt]
    exact heq.symm
  · let m : ℕ := ⌊(n : ℝ) * x.1⌋₊
    let t : ℝ := (n : ℝ) * x.1 - m
    have hx_ico : x.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨x.2.1, hx_lt1⟩
    have hm_le : (m : ℝ) ≤ (n : ℝ) * x.1 := Nat.floor_le (mul_nonneg hn_pos.le x.2.1)
    have hm_lt1 : (n : ℝ) * x.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlim := ((tendsto_minkSol_atTop hκ' t ht_icc).comp
      (tendsto_div_sq_atTop hn)).const_mul (ν.toReal * (-1 : ℝ) ^ m)
    dsimp only [Function.comp_def] at hlim
    have hlim_eq : ν.toReal * (-1 : ℝ) ^ m * minkTentLimit ((n : ℝ) ^ 2 * κ) t =
        nodalMinkTentLimit κ ν n x.1 := by
      simp only [nodalMinkTentLimit, hx_ico, ↓reduceIte, m, t]
    rw [hlim_eq] at hlim
    refine hlim.congr' ((Filter.eventually_gt_atTop ((n : ℝ) ^ 2 * π ^ 2)).mono fun lam hlam ↦ ?_)
    have hpos_sol := nodalMinkSol_isNodalCurvatureSol (ν := .pos) hκ hn hlam
    have hdown : rescaleDown n hn (nodalMinkSol κ .pos n lam) =
        minkSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) := by
      simp only [nodalMinkSol, hκ, hn, hlam, and_self, ↓reduceDIte, nodalMinkSolPosCore]
      exact rescaleDown_rescaleUpPosSol hn hκ.ne _
    obtain ⟨_, hu_eq⟩ := nodal_pos_eval_rescale hκ.ne hn hpos_sol hdown
    cases ν with
    | pos => simp only [Sign.toReal_pos, one_mul]; exact hu_eq.symm
    | neg =>
      dsimp only
      rw [nodalMinkSol_neg_eq, ContDiffIcc.neg_apply, hu_eq, Sign.toReal_neg]
      ring

theorem hasDerivWithinAt_nodalMinkTentLimit_node {κ : ℝ} {ν : Sign} {n j : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hj : j ≤ n) :
    HasDerivWithinAt (nodalMinkTentLimit κ ν n)
      (ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ)) (Set.Icc 0 1) ((j : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_ne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
  have hsqrt : Real.sqrt (-((n : ℝ) ^ 2 * κ)) = (n : ℝ) * Real.sqrt (-κ) := by
    rw [show -((n : ℝ) ^ 2 * κ) = (n : ℝ) ^ 2 * (-κ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
  let p : ℝ := (j : ℝ) / n
  let g : ℝ → ℝ := fun x ↦ (ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ)) * (x - p)
  have hg : HasDerivWithinAt g (ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ)) (Set.Icc 0 1) p :=
    ((((hasDerivAt_id' p).sub_const p : HasDerivAt _ _ _).const_mul
      (ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ))).congr_deriv
      (by simp)).hasDerivWithinAt
  have hnbhd : Set.Ioo (p - 1 / (2 * (n : ℝ))) (p + 1 / (2 * (n : ℝ))) ∩ Set.Icc (0 : ℝ) 1 ∈
      𝓝[Set.Icc 0 1] p :=
    mem_nhdsWithin.mpr ⟨Set.Ioo (p - 1 / (2 * (n : ℝ))) (p + 1 / (2 * (n : ℝ))), isOpen_Ioo,
      ⟨by linarith [div_pos one_pos (by positivity : 0 < 2 * (n : ℝ))],
       by linarith [div_pos one_pos (by positivity : 0 < 2 * (n : ℝ))]⟩,
      fun _ hy ↦ ⟨hy.1, hy.2⟩⟩
  refine hg.congr_of_eventuallyEq_of_mem (eventually_iff.mpr (Filter.mem_of_superset hnbhd
    fun x hx ↦ ?_)) ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast hj) hn_pos.le⟩
  have hdx_lt : |x - p| < 1 / (2 * (n : ℝ)) := abs_lt.mpr
    ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hn_lt : |(n : ℝ) * x - j| < 1 / 2 := by
    have heq : (n : ℝ) * x - j = (n : ℝ) * (x - p) := by dsimp [p]; field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |x - p| < (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_lt_mul_of_pos_left hdx_lt hn_pos
      _ = 1 / 2 := by field_simp [hn_pos.ne']
  rcases eq_or_lt_of_le hx.2.2 with hx1 | hx_lt1
  · have hjn : j = n := by
      by_contra hne
      have hj_lt : j < n := lt_of_le_of_ne hj hne
      have hsub : |(n : ℝ) - j| < 1 / 2 := by simpa [hx1] using hn_lt
      have hge : (1 : ℝ) ≤ (n : ℝ) - j := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj_lt
        linarith
      linarith [(abs_lt.mp hsub).2]
    have hp1 : p = 1 := by dsimp [p]; rw [hjn, div_self hn_pos.ne']
    change nodalMinkTentLimit κ ν n x = g x
    dsimp only [g]
    rw [hx1, hp1]
    simp [nodalMinkTentLimit]
  · have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.2.1, hx_lt1⟩
    change nodalMinkTentLimit κ ν n x = g x
    rcases le_or_gt p x with hpx | hxp
    · have hfl : ⌊(n : ℝ) * x⌋₊ = j := by
        refine (Nat.floor_eq_iff (mul_nonneg hn_pos.le hx.2.1)).mpr ⟨?_, ?_⟩
        · have : (j : ℝ) = (n : ℝ) * p := by dsimp [p]; field_simp [hn_pos.ne']
          rw [this]; exact mul_le_mul_of_nonneg_left hpx hn_pos.le
        · linarith [(abs_lt.mp hn_lt).2]
      have ht_le : (n : ℝ) * x - j ≤ 1 / 2 := by linarith [(abs_lt.mp hn_lt).2]
      have ht_nn : 0 ≤ (n : ℝ) * x - j := by
        have : (j : ℝ) = (n : ℝ) * p := by dsimp [p]; field_simp [hn_pos.ne']
        rw [this]; nlinarith [hpx, hn_pos]
      have heq : (n : ℝ) * x - j = (n : ℝ) * (x - p) := by dsimp [p]; field_simp [hn_pos.ne']
      rw [nodalMinkTentLimit]
      simp only [hx_ico, ↓reduceIte]
      rw [hfl, minkTentLimit_def, hsqrt, min_eq_left (by linarith), heq]
      dsimp only [g]; field_simp [hn_pos.ne', hs_ne]
    · have hj_pos : 0 < j := by
        by_contra hj0
        have : j = 0 := by omega
        subst this; dsimp [p] at hxp; rw [Nat.cast_zero, zero_div] at hxp; linarith [hx.2.1]
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hfl : ⌊(n : ℝ) * x⌋₊ = j - 1 := by
        refine (Nat.floor_eq_iff (mul_nonneg hn_pos.le hx.2.1)).mpr ⟨?_, ?_⟩
        · rw [hcast]; linarith [(abs_lt.mp hn_lt).1]
        · have h2 : (n : ℝ) * p = j := by dsimp [p]; field_simp [hn_pos.ne']
          rw [hcast]; linarith [mul_lt_mul_of_pos_left hxp hn_pos]
      have ht_ge : 1 / 2 ≤ (n : ℝ) * x - ((j - 1 : ℕ) : ℝ) := by
        rw [hcast]; linarith [(abs_lt.mp hn_lt).1]
      have hpow_neg : (-1 : ℝ) ^ (j - 1) = -((-1 : ℝ) ^ j) := by
        conv_rhs => rw [← Nat.sub_add_cancel hj_pos]
        rw [pow_add, pow_one]; ring
      have h1m : 1 - ((n : ℝ) * x - ((j - 1 : ℕ) : ℝ)) = (n : ℝ) * (p - x) := by
        rw [hcast]; dsimp [p]; field_simp [hn_pos.ne']; ring
      rw [nodalMinkTentLimit]
      simp only [hx_ico, ↓reduceIte]
      rw [hfl, minkTentLimit_def, hsqrt, min_eq_right (by linarith), hpow_neg, h1m]
      dsimp only [g]; field_simp [hn_pos.ne', hs_ne]; ring

theorem derivWithin_nodalMinkTentLimit_node {κ : ℝ} {ν : Sign} {n j : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hj : j ≤ n) :
    derivWithin (nodalMinkTentLimit κ ν n) (Set.Icc 0 1) ((j : ℝ) / n) =
      ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ) :=
  (hasDerivWithinAt_nodalMinkTentLimit_node hκ hn hj).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)⟩)

/-- **Theorem 1.2** (`main.tex:226-254, 825-856`): Minkowski `S^ν_n` spectrum structure theorem. -/
theorem theorem_1_2 {κ : ℝ} {ν : Sign} {n : ℕ} (hκ : κ < 0) (hn : 0 < n) :
    (spectrumCurve κ ν n =
      (fun lam ↦ (lam, nodalMinkAmp κ n lam)) '' Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) ∧
      StrictMonoOn (nodalMinkAmp κ n) (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ (nodalMinkAmp κ n) (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) ∧
      (∀ lam ∈ Set.Ioi ((n : ℝ) ^ 2 * π ^ 2),
        IsNodalCurvatureSol κ ν n lam (nodalMinkSol κ ν n lam) ∧
          ‖(nodalMinkSol κ ν n lam).derivMap 0‖ < 1 / (2 * (n : ℝ) * Real.sqrt (-κ)) ∧
          (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
            (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
            nodalMinkSol κ ν n lam ⟨(m : ℝ) / n + t, hmt⟩ = (-1 : ℝ) ^ m *
              nodalMinkSol κ ν n lam ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))),
            nodalMinkSol κ ν n lam ⟨1 / (n : ℝ) - x, ⟨by linarith [hx.2],
              by have h1n : 1 / (n : ℝ) ≤ 1 :=
                   div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
                 linarith [hx.1, h1n]⟩⟩ =
              nodalMinkSol κ ν n lam ⟨x, ⟨hx.1, hx.2.trans (div_le_one_of_le₀
                (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n) (by positivity))⟩⟩)) ∧
      (∀ (lam : ℝ) (u : ContDiffIcc 2 0 1 ℝ), IsNodalCurvatureSol κ ν n lam u →
        (n : ℝ) ^ 2 * π ^ 2 < lam ∧ u = nodalMinkSol κ ν n lam) ∧
      StrictMonoOn (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) ∧
      DifferentiableOn ℝ
        (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) ∧
      Tendsto (fun lam ↦ ‖(nodalMinkSol κ ν n lam).derivMap 0‖)
        atTop (𝓝 (1 / (2 * (n : ℝ) * Real.sqrt (-κ)))) ∧
      Tendsto (fun lam ↦ ‖(nodalMinkSol κ ν n lam).derivMap 0‖)
        (𝓝[>] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ nodalMinkSol κ ν n lam
          ⟨1 / (2 * (n : ℝ)), ⟨by positivity, div_le_one_of_le₀
            (by have : (1 : ℝ) ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt (by omega)
                exact this) (by positivity)⟩⟩)
        (𝓝[>] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) ∧
      Tendsto (fun lam ↦ ν.toReal * (nodalMinkSol κ ν n lam).derivMap 1 ⟨0, by norm_num⟩)
        atTop (𝓝 (1 / Real.sqrt (-κ))) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        Tendsto (fun lam ↦ nodalMinkSol κ ν n lam x) atTop
          (𝓝 (nodalMinkTentLimit κ ν n x.1))) ∧
      (∀ j ≤ n, HasDerivWithinAt (nodalMinkTentLimit κ ν n)
          (ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ)) (Set.Icc 0 1) ((j : ℝ) / n) ∧
        derivWithin (nodalMinkTentLimit κ ν n) (Set.Icc 0 1) ((j : ℝ) / n) =
          ν.toReal * (-1 : ℝ) ^ j / Real.sqrt (-κ)) := by
  refine ⟨spectrumCurve_mink_eq hκ hn, nodalMinkAmp_strictMonoOn hκ hn,
    nodalMinkAmp_differentiableOn hκ hn, fun lam hlam ↦ ?_,
    fun _ _ hu ↦ eq_nodalMinkSol_of_isNodalCurvatureSol hκ hu,
    nodalMinkSol_signed_deriv_zero_strictMonoOn hκ hn,
    nodalMinkSol_signed_deriv_zero_differentiableOn hκ hn,
    tendsto_nodalMinkSol_norm_atTop hκ hn, tendsto_nodalMinkSol_norm_at_left hκ hn, ?_,
    tendsto_nodalMinkSol_signed_deriv_zero_atTop hκ hn, tendsto_nodalMinkSol_atTop hκ hn,
    fun j hj ↦ ⟨hasDerivWithinAt_nodalMinkTentLimit_node hκ hn hj,
      derivWithin_nodalMinkTentLimit_node hκ hn hj⟩⟩
  · have hu := nodalMinkSol_isNodalCurvatureSol (ν := ν) hκ hn hlam
    have hnorm := nodalMinkSol_norm_eq (ν := ν) hκ hn hlam
    refine ⟨hu, hnorm.1.symm ▸ hnorm.2.2,
      fun m t ht hmt ↦ nodal_bump_shift_eq hκ.ne hu ht hmt,
      fun x hx ↦ nodal_bump_first_hump_symm hκ.ne hu x hx⟩
  · have h0 : Tendsto (fun lam ↦ ν.toReal * ‖(nodalMinkSol κ ν n lam).derivMap 0‖)
        (𝓝[>] ((n : ℝ) ^ 2 * π ^ 2)) (𝓝 0) := by
      simpa using (tendsto_nodalMinkSol_norm_at_left (ν := ν) hκ hn).const_mul ν.toReal
    refine h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun lam hlam ↦ ?_)
    dsimp only
    rw [(nodalMinkSol_norm_eq (ν := ν) hκ hn hlam).2.1,
      (nodalMinkSol_norm_eq (ν := ν) hκ hn hlam).1]

/-! ### 3. Statement-Discrepancy Counterexamples & Sharp Repairs -/

/-- Counterexample to the missing `n` in Theorem 3.2's printed left endpoint (`main.tex:504-505`):
`(8n² B², 1 / (2 B √κ))` fails whenever `n ≥ 2`. -/
theorem theorem_3_2_left_endpoint_counterexample {κ : ℝ} {ν : Sign} {n : ℕ}
    (hκ : 0 < κ) (hn : 2 ≤ n) :
    ¬ Tendsto (fun lam ↦ ‖(nodalEuclSol κ ν n lam).derivMap 0‖)
      (𝓝[>] (8 * (n : ℝ) ^ 2 * constB ^ 2)) (𝓝 (1 / (2 * constB * Real.sqrt κ))) := by
  intro hbad
  have heq := tendsto_nhds_unique
    (tendsto_nodalEuclSol_norm_at_left (ν := ν) hκ (by omega : 0 < n)) hbad
  have hden : 2 * (n : ℝ) * constB * Real.sqrt κ = 2 * constB * Real.sqrt κ := by
    simpa [one_div] using congrArg Inv.inv heq
  have hn_eq : (n : ℝ) = 1 := by nlinarith [mul_pos constB_pos (Real.sqrt_pos.mpr hκ)]
  exact absurd hn_eq (by exact_mod_cast (by omega : n ≠ 1))

/-- Counterexample to the missing sign factor `ν` in Theorem 1.1(4) (`main.tex:205`) and Theorem
3.2 (`main.tex:509`): for `ν = .neg`, `u_λ'(0)` is strictly increasing rather than decreasing. -/
theorem theorem_1_1_neg_sign_deriv_not_strictAntiOn {κ : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : 0 < n) :
    ¬ StrictAntiOn (fun lam ↦ (nodalEuclSol κ .neg n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioo (8 * (n : ℝ) ^ 2 * constB ^ 2) ((n : ℝ) ^ 2 * π ^ 2)) := by
  intro hanti
  let a := 8 * (n : ℝ) ^ 2 * constB ^ 2
  let b := (n : ℝ) ^ 2 * π ^ 2
  have hab : a < b := by
    nlinarith [eight_constB_sq_lt_pi_sq, pow_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) 2]
  have hl₁ : (3 * a + b) / 4 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hl₂ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hl12 : (3 * a + b) / 4 < (a + b) / 2 := by linarith
  have h1 := hanti hl₁ hl₂ hl12
  have h2 := nodalEuclSol_signed_deriv_zero_strictAntiOn (ν := .neg) hκ hn hl₁ hl₂ hl12
  simp only [Sign.toReal_neg, neg_one_mul, neg_lt_neg_iff] at h2
  linarith

/-- Counterexample to the missing sign factor `ν` in Theorem 1.2(4) (`main.tex:239`): for
`ν = .neg`, `u_λ'(0)` is strictly decreasing rather than increasing. -/
theorem theorem_1_2_neg_sign_deriv_not_strictMonoOn {κ : ℝ} {n : ℕ} (hκ : κ < 0) (hn : 0 < n) :
    ¬ StrictMonoOn (fun lam ↦ (nodalMinkSol κ .neg n lam).derivMap 1 ⟨0, by norm_num⟩)
      (Set.Ioi ((n : ℝ) ^ 2 * π ^ 2)) := by
  intro hmono
  let b := (n : ℝ) ^ 2 * π ^ 2
  have hl₁ : b + 1 ∈ Set.Ioi b := Set.mem_Ioi.mpr (by linarith)
  have hl₂ : b + 2 ∈ Set.Ioi b := Set.mem_Ioi.mpr (by linarith)
  have hl12 : b + 1 < b + 2 := by linarith
  have h1 := hmono hl₁ hl₂ hl12
  have h2 := nodalMinkSol_signed_deriv_zero_strictMonoOn (ν := .neg) hκ hn hl₁ hl₂ hl12
  simp only [Sign.toReal_neg, neg_one_mul, neg_lt_neg_iff] at h2
  linarith

/-- Counterexample to the missing sign factor `ν` in Theorem 1.2(6) (`main.tex:253`): for
`ν = .neg`, `u_∞'(j/n) = -((-1)^j / √(-κ)) ≠ (-1)^j / √(-κ)`. -/
theorem theorem_1_2_neg_sign_limit_deriv_erratum {κ : ℝ} {n j : ℕ}
    (hκ : κ < 0) (hn : 0 < n) (hj : j ≤ n) :
    derivWithin (nodalMinkTentLimit κ .neg n) (Set.Icc 0 1) ((j : ℝ) / n) =
        -((-1 : ℝ) ^ j / Real.sqrt (-κ)) ∧
      derivWithin (nodalMinkTentLimit κ .neg n) (Set.Icc 0 1) ((j : ℝ) / n) ≠
        (-1 : ℝ) ^ j / Real.sqrt (-κ) := by
  have hd := derivWithin_nodalMinkTentLimit_node (ν := .neg) hκ hn hj
  rw [Sign.toReal_neg, neg_one_mul, neg_div] at hd
  refine ⟨hd, fun hbad ↦ ?_⟩
  have hne : (-1 : ℝ) ^ j / Real.sqrt (-κ) ≠ 0 :=
    div_ne_zero (pow_ne_zero j (by norm_num)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
  exact hne (by linarith)

/-- On nontrivial solutions of `(1.4)`, `nodalClass` (simple zeros on `[0, 1]`) and
`naiveNodalSet` (`main.tex:188-190`, interior simplicity only) coincide. -/
theorem nodalClass_eq_naiveNodalSet_of_isCurvatureSol {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hsol : IsCurvatureSol κ lam u) (hne : u ≠ 0) :
    toC1Zero u hsol.bc_left hsol.bc_right ∈ nodalClass ν n ↔
      toC1Zero u hsol.bc_left hsol.bc_right ∈ naiveNodalSet ν n := by
  constructor
  · intro h
    obtain ⟨hn, hsimp, hcard, hδ⟩ := mem_nodalClass_iff.mp h
    have hfin : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
        (toC1Zero u hsol.bc_left hsol.bc_right).1
          ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}.Finite :=
      (finite_zeros_of_simple hsimp).subset fun _ ⟨hx, hzx⟩ ↦
        ⟨Set.Ioo_subset_Icc_self hx, hzx⟩
    exact ⟨hn, fun x _ hx hzx ↦ hsimp ⟨x, hx⟩ hzx, hfin, hcard, hδ⟩
  · rintro ⟨hn, _, _, hcard, hδ⟩
    refine mem_nodalClass_iff.mpr ⟨hn, fun x hzx ↦ ?_, hcard, hδ⟩
    rw [toC1Zero_derivMap_one]
    exact simple_zeros_of_isCurvatureSol hsol hne x (by simpa [toC1Zero_apply] using hzx)

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Theorem 1.1 / Theorem 3.2 at `κ = 1, ν = .pos, n = 2`. -/
theorem nonvacuity_theorem_3_2_witness :
    ∃ lam u, IsNodalCurvatureSol (1 : ℝ) .pos 2 lam u ∧
      8 * (2 : ℝ) ^ 2 * constB ^ 2 < lam ∧ lam < (2 : ℝ) ^ 2 * π ^ 2 ∧
      u = nodalEuclSol 1 .pos 2 lam := by
  let lam := (8 * (2 : ℝ) ^ 2 * constB ^ 2 + (2 : ℝ) ^ 2 * π ^ 2) / 2
  have hbd : 8 * (2 : ℝ) ^ 2 * constB ^ 2 < (2 : ℝ) ^ 2 * π ^ 2 := by
    nlinarith [eight_constB_sq_lt_pi_sq]
  have hlam : lam ∈ Set.Ioo (8 * (2 : ℝ) ^ 2 * constB ^ 2) ((2 : ℝ) ^ 2 * π ^ 2) :=
    ⟨by dsimp [lam]; linarith, by dsimp [lam]; linarith⟩
  exact ⟨lam, nodalEuclSol 1 .pos 2 lam,
    nodalEuclSol_isNodalCurvatureSol one_pos (by norm_num) hlam, hlam.1, hlam.2, rfl⟩

/-- Non-vacuity witness for Theorem 1.2 at `κ = -1, ν = .neg, n = 2`. -/
theorem nonvacuity_theorem_1_2_witness :
    ∃ lam u, IsNodalCurvatureSol (-1 : ℝ) .neg 2 lam u ∧
      (2 : ℝ) ^ 2 * π ^ 2 < lam ∧ u = nodalMinkSol (-1) .neg 2 lam := by
  let lam := (2 : ℝ) ^ 2 * π ^ 2 + 1
  have hlam : (2 : ℝ) ^ 2 * π ^ 2 < lam := by dsimp [lam]; linarith
  exact ⟨lam, nodalMinkSol (-1) .neg 2 lam,
    nodalMinkSol_isNodalCurvatureSol (by norm_num) (by norm_num) hlam, hlam, rfl⟩

end Papers.arxiv_1411_6182
