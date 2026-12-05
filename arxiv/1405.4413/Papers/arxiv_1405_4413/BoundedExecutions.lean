module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Leike, Matthias Heizmann, "Geometric
   Series as Nontermination Arguments for Linear Lasso Programs", arXiv:1405.4413,
   https://arxiv.org/abs/1405.4413. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_4413.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Bounded Infinite Executions and the Fixed Point Lemma

This module formalizes Section 4 of Jan Leike and Matthias Heizmann,
*Geometric Series as Nontermination Arguments for Linear Lasso Programs* (`arXiv:1405.4413`):

- **Norm equivalence** (`exists_norm_bounds_of_seminorm`, `isBoundedExecutionWithNorm_iff`):
  boundedness of an execution on `ℝ^n` is independent of the choice of norm.
- **Lemma 1 (Fixed Point)** (`lem:fixed-point`, `main.tex:318–365`): a linear loop program
  `P = (true, loop)` has a bounded infinite execution iff there is a fixed point `x* ∈ ℝ^n` with
  `(x*, x*) ∈ loop`. Our proof bounds the adjacent differences of the Cesàro averages
  `z_k = (1/k) ∑_{t=1}^k x_t` by `2d / (k + 1)` as in `main.tex:330–338`, extracts a convergent
  subsequence by compactness of closed balls in `ℝ^n` (Bolzano–Weierstrass), and passes to the
  limit using convexity and closedness of the loop transition polyhedron.
- **Corollary** (`main.tex:370–382`): every linear loop program with a bounded infinite execution
  admits a geometric nontermination argument (via `(x*, x*, 0, 1)`).
- **Example 3** (`ex:strict`, `main.tex:387–402`): the strict-guard loop
  `while (x > 0): x := (1/2) x` has a bounded infinite execution `(2⁻ᵗ)_{t ≥ 0}` and no fixed
  point in `LOOP`, while `(0, 0)` belongs to the topological closure `closure LOOP`.
-/

public section

namespace Papers.arxiv_1405_4413

open Filter Topology

/-! ### Equivalence of Arbitrary Norms on `ℝ^n` -/

private theorem seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero, le_refl]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

private theorem seminorm_upper_bound {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) :
    ∀ v : Fin n → ℝ, N v ≤ (∑ i : Fin n, N (Pi.single i 1)) * ‖v‖ := by
  intro v
  have hv : v = ∑ i : Fin n, (v i) • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    N v = N (∑ i : Fin n, (v i) • Pi.single i (1 : ℝ)) := by rw [← hv]
    _ ≤ ∑ i : Fin n, N ((v i) • Pi.single i (1 : ℝ)) := seminorm_sum_le N _ _
    _ = ∑ i : Fin n, |v i| * N (Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖v‖ * N (Pi.single i 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : |v i| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact mul_le_mul_of_nonneg_right hcoord (apply_nonneg N _)
    _ = (∑ i : Fin n, N (Pi.single i 1)) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

private theorem seminorm_continuous {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ)) : Continuous N := by
  let M : ℝ := ∑ i : Fin n, N (Pi.single i 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
  have h1 : N v - N u ≤ N (v - u) := by
    have hadd : N v ≤ N (v - u) + N u := by
      simpa only [sub_add_cancel] using map_add_le_add N (v - u) u
    linarith
  have h2 : N u - N v ≤ N (v - u) := by
    have hadd : N u ≤ N (u - v) + N v := by
      simpa only [sub_add_cancel] using map_add_le_add N (u - v) v
    have hneg : N (u - v) = N (v - u) := by
      rw [← neg_sub v u, map_neg_eq_map]
    linarith
  have habs : |N v - N u| ≤ N (v - u) := abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hbound : N (v - u) ≤ M * dist v u := by
    simpa only [dist_eq_norm] using seminorm_upper_bound N (v - u)
  rw [Real.dist_eq]
  have hlt : M * dist v u < (M + 1) * (ε / (M + 1)) := by
    have hstep1 : M * dist v u ≤ (M + 1) * dist v u :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have hstep2 : (M + 1) * dist v u < (M + 1) * (ε / (M + 1)) :=
      mul_lt_mul_of_pos_left hv (by linarith)
    linarith
  have hcancel : (M + 1) * (ε / (M + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

/-- Every definite seminorm (norm) `N` on `ℝ^n` is equivalent to the standard norm `‖·‖`. -/
theorem exists_norm_bounds_of_seminorm {n : ℕ} (N : Seminorm ℝ (Fin n → ℝ))
    (hN : ∀ v, N v = 0 → v = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : Fin n → ℝ, c * ‖v‖ ≤ N v ∧ N v ≤ C * ‖v‖ := by
  let M : ℝ := ∑ i : Fin n, N (Pi.single i 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
  have hupper : ∀ v : Fin n → ℝ, N v ≤ (M + 1) * ‖v‖ := fun v ↦ by
    have h1 := seminorm_upper_bound N v
    have h2 : M * ‖v‖ ≤ (M + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    exact h1.trans h2
  cases n with
  | zero =>
      refine ⟨1, M + 1, by norm_num, by linarith, fun v ↦ ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      simp only [norm_zero, mul_zero, map_zero, le_refl, and_self]
  | succ n' =>
      let S : Set (Fin (n' + 1) → ℝ) := Metric.sphere 0 1
      have hS_compact : IsCompact S := isCompact_sphere 0 1
      have hS_nonempty : S.Nonempty := by
        refine ⟨Pi.single 0 1, ?_⟩
        simp only [S, Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        hS_compact.exists_isMinOn hS_nonempty (seminorm_continuous N).continuousOn
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have hnorm : ‖v₀‖ = 1 := by
          simpa only [S, Metric.mem_sphere, dist_zero_right] using hv₀_mem
        rw [h0, norm_zero] at hnorm
        norm_num at hnorm
      have hc_pos : 0 < N v₀ := by
        have hne : N v₀ ≠ 0 := fun h0 ↦ hv₀_ne (hN v₀ h0)
        exact lt_of_le_of_ne (apply_nonneg N v₀) hne.symm
      refine ⟨N v₀, M + 1, hc_pos, by linarith, fun v ↦ ⟨?_, hupper v⟩⟩
      by_cases hv : v = 0
      · subst hv
        simp only [norm_zero, mul_zero, map_zero, le_refl]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : Fin (n' + 1) → ℝ := (‖v‖⁻¹) • v
        have hu_mem : u ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hmin : N v₀ ≤ N u := hv₀_min hu_mem
        have hNu : N u = ‖v‖⁻¹ * N v := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
        rw [hNu] at hmin
        have hmul := mul_le_mul_of_nonneg_left hmin (le_of_lt hnorm_pos)
        have hcancel : ‖v‖ * (‖v‖⁻¹ * N v) = N v := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_mul]
        linarith

/-- Boundedness of an execution under any norm `N` on `ℝ^n` is equivalent to standard
boundedness (`IsBoundedExecution`). -/
theorem isBoundedExecutionWithNorm_iff_isBoundedExecution {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (N : Seminorm ℝ (Fin n → ℝ))
    (hN : ∀ v, N v = 0 → v = 0) (x : ℕ → Fin n → ℝ) :
    P.IsBoundedExecutionWithNorm N x ↔ P.IsBoundedExecution x := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := exists_norm_bounds_of_seminorm N hN
  rw [LinearLassoProgram.isBoundedExecutionWithNorm_iff,
    LinearLassoProgram.isBoundedExecution_iff]
  constructor
  · rintro ⟨hexec, d, hd⟩
    refine ⟨hexec, d / c, fun t ↦ ?_⟩
    have h1 : c * ‖x t‖ ≤ d := (hbounds (x t)).1.trans (hd t)
    exact (le_div_iff₀ hc).mpr (by linarith)
  · rintro ⟨hexec, d, hd⟩
    refine ⟨hexec, C * d, fun t ↦ ?_⟩
    have h1 : N (x t) ≤ C * ‖x t‖ := (hbounds (x t)).2
    have h2 : C * ‖x t‖ ≤ C * d := mul_le_mul_of_nonneg_left (hd t) (le_of_lt hC)
    exact h1.trans h2

/-! ### Cesàro Averages and Lemma 1 (Fixed Point) -/

private noncomputable def cesaroAvg {n : ℕ} (x : ℕ → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  ((k + 1 : ℝ)⁻¹) • ∑ t ∈ Finset.range (k + 1), x (t + 1)

private theorem cesaroAvg_norm_le {n : ℕ} (x : ℕ → Fin n → ℝ) {d : ℝ}
    (hd : ∀ t : ℕ, ‖x t‖ ≤ d) (k : ℕ) :
    ‖cesaroAvg x k‖ ≤ d := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [cesaroAvg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
  have hsum : ‖∑ t ∈ Finset.range (k + 1), x (t + 1)‖ ≤ (k + 1 : ℝ) * d := by
    calc
      ‖∑ t ∈ Finset.range (k + 1), x (t + 1)‖
        ≤ ∑ t ∈ Finset.range (k + 1), ‖x (t + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range (k + 1), d := Finset.sum_le_sum fun t _ ↦ hd (t + 1)
      _ = (k + 1 : ℝ) * d := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    (k + 1 : ℝ)⁻¹ * ‖∑ t ∈ Finset.range (k + 1), x (t + 1)‖
      ≤ (k + 1 : ℝ)⁻¹ * ((k + 1 : ℝ) * d) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hk_pos))
    _ = d := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hk_pos), one_mul]

private theorem cesaroAvg_adj_diff_le {n : ℕ} (x : ℕ → Fin n → ℝ) {d : ℝ}
    (hd : ∀ t : ℕ, ‖x t‖ ≤ d) (k : ℕ) :
    ‖cesaroAvg x k - cesaroAvg x (k + 1)‖ ≤ 2 * d / (k + 2 : ℝ) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  let S : Fin n → ℝ := ∑ t ∈ Finset.range (k + 1), x (t + 1)
  have hdiff :
      cesaroAvg x k - cesaroAvg x (k + 1) =
        (((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹) • (S - (k + 1 : ℝ) • x (k + 2)) := by
    ext j
    simp only [cesaroAvg, S, Finset.sum_range_succ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos hk1 hk2))]
  have hS : ‖S‖ ≤ (k + 1 : ℝ) * d := by
    calc
      ‖S‖ ≤ ∑ t ∈ Finset.range (k + 1), ‖x (t + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range (k + 1), d := Finset.sum_le_sum fun t _ ↦ hd (t + 1)
      _ = (k + 1 : ℝ) * d := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hsub : ‖S - (k + 1 : ℝ) • x (k + 2)‖ ≤ 2 * ((k + 1 : ℝ) * d) := by
    calc
      ‖S - (k + 1 : ℝ) • x (k + 2)‖
        ≤ ‖S‖ + ‖(k + 1 : ℝ) • x (k + 2)‖ := norm_sub_le _ _
      _ = ‖S‖ + (k + 1 : ℝ) * ‖x (k + 2)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk1]
      _ ≤ (k + 1 : ℝ) * d + (k + 1 : ℝ) * d :=
          add_le_add hS (mul_le_mul_of_nonneg_left (hd (k + 2)) (le_of_lt hk1))
      _ = 2 * ((k + 1 : ℝ) * d) := by ring
  calc
    ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ * ‖S - (k + 1 : ℝ) • x (k + 2)‖
      ≤ ((k + 1 : ℝ) * (k + 2 : ℝ))⁻¹ * (2 * ((k + 1 : ℝ) * d)) :=
        mul_le_mul_of_nonneg_left hsub (le_of_lt (inv_pos.mpr (mul_pos hk1 hk2)))
    _ = 2 * d / (k + 2 : ℝ) := by
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2]

private theorem tendsto_inv_add_const_nat (c : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + c)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp h1

/-- **Lemma 1 (Fixed Point)** (`lem:fixed-point`, `main.tex:318–365`):
Let `P = (true, loop)` be a linear loop program. Then `P` has a bounded infinite execution if and
only if there is a fixed point `x* ∈ ℝ^n` such that `(x*, x*) ∈ loop`. -/
theorem fixedPoint_iff_exists_boundedExecution {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (hLoop : P.IsLoopProgram) :
    (∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecution x) ↔
      ∃ xStar : Fin n → ℝ, P.IsFixedPoint xStar := by
  constructor
  · rintro ⟨x, hBound⟩
    rw [LinearLassoProgram.isBoundedExecution_iff, LinearLassoProgram.isInfiniteExecution_iff]
      at hBound
    obtain ⟨⟨_, hstep⟩, d, hd⟩ := hBound
    -- Step 1: Cesàro averages lie in the compact closed ball `closedBall 0 d`.
    have hmem_ball : ∀ k : ℕ, cesaroAvg x k ∈ Metric.closedBall (0 : Fin n → ℝ) d := fun k ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact cesaroAvg_norm_le x hd k
    obtain ⟨zStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) d).tendsto_subseq hmem_ball
    have hφ_atTop : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
    -- Step 2: Adjacent Cesàro differences vanish, so `cesaroAvg x (φ j + 1) → zStar`.
    have hdiff_zero :
        Tendsto (fun j : ℕ ↦ cesaroAvg x (φ j + 1) - cesaroAvg x (φ j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound :
          ∀ j : ℕ, ‖cesaroAvg x (φ j + 1) - cesaroAvg x (φ j)‖ ≤ 2 * d * ((φ j : ℝ) + 2)⁻¹ := by
        intro j
        rw [norm_sub_rev, ← div_eq_mul_inv]
        exact cesaroAvg_adj_diff_le x hd (φ j)
      have hupper : Tendsto (fun j : ℕ ↦ 2 * d * ((φ j : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
        have h := ((tendsto_inv_add_const_nat 2).comp hφ_atTop).const_mul (2 * d)
        simp only [Function.comp_apply, mul_zero] at h
        exact h
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hupper
    have hφ_succ_tendsto : Tendsto (fun j : ℕ ↦ cesaroAvg x (φ j + 1)) atTop (𝓝 zStar) := by
      have hadd := hdiff_zero.add hφ_tendsto
      simp only [Function.comp_apply, zero_add, sub_add_cancel] at hadd
      exact hadd
    -- Step 3: Pair averages lie in the convex polyhedron `P.loop.relSet`.
    let pairAvg : ℕ → (Fin n → ℝ) × (Fin n → ℝ) := fun k ↦
      (Finset.range (k + 1)).centerMass (fun _ ↦ (1 : ℝ)) (fun t ↦ (x (t + 1), x (t + 2)))
    have hpair_mem : ∀ k : ℕ, pairAvg k ∈ P.loop.relSet := fun k ↦ by
      refine P.loop.convex_relSet.centerMass_mem (fun _ _ ↦ by norm_num) ?_ ?_
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        positivity
      · intro t _
        rw [LinearTransition.mem_relSet_iff]
        exact hstep (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
    -- Step 4: Identify the coordinates of `pairAvg k` in terms of `cesaroAvg`.
    have hpair_fst : ∀ k : ℕ, (pairAvg k).1 = cesaroAvg x k := fun k ↦ by
      simp only [pairAvg, cesaroAvg, Finset.centerMass, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, one_smul, Prod.smul_fst, Prod.fst_sum, Nat.cast_add, Nat.cast_one]
    have hpair_snd :
        ∀ k : ℕ, (pairAvg k).2 =
          ((1 : ℝ) + ((k : ℝ) + 1)⁻¹) • cesaroAvg x (k + 1) - ((k : ℝ) + 1)⁻¹ • x 1 := fun k ↦ by
      ext j
      simp only [pairAvg, cesaroAvg, Finset.centerMass, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, one_smul, Prod.smul_snd, Prod.snd_sum, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply, Nat.cast_add, Nat.cast_one]
      have hshift :
          (∑ t ∈ Finset.range (k + 1 + 1), x (t + 1) j) =
            x 1 j + ∑ t ∈ Finset.range (k + 1), x (t + 2) j := by
        rw [Finset.sum_range_succ', add_comm]
      rw [hshift]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    -- Step 5: Pass to the limit along `φ` using closedness of `P.loop.relSet`.
    have hinv1 : Tendsto (fun j : ℕ ↦ ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_add_const_nat 1).comp hφ_atTop
    have hcoeff : Tendsto (fun j : ℕ ↦ (1 : ℝ) + ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv1
    have hsnd_tendsto : Tendsto (fun j : ℕ ↦ (pairAvg (φ j)).2) atTop (𝓝 zStar) := by
      have h1 : Tendsto (fun j : ℕ ↦ ((1 : ℝ) + ((φ j : ℝ) + 1)⁻¹) • cesaroAvg x (φ j + 1))
          atTop (𝓝 ((1 : ℝ) • zStar)) := hcoeff.smul hφ_succ_tendsto
      have h2 : Tendsto (fun j : ℕ ↦ ((φ j : ℝ) + 1)⁻¹ • x 1) atTop (𝓝 ((0 : ℝ) • x 1)) :=
        hinv1.smul tendsto_const_nhds
      have hsub := h1.sub h2
      simp only [one_smul, zero_smul, sub_zero] at hsub
      exact hsub.congr (fun j ↦ (hpair_snd (φ j)).symm)
    have hfst_tendsto : Tendsto (fun j : ℕ ↦ (pairAvg (φ j)).1) atTop (𝓝 zStar) :=
      hφ_tendsto.congr (fun j ↦ (hpair_fst (φ j)).symm)
    have hpair_tendsto : Tendsto (fun j : ℕ ↦ pairAvg (φ j)) atTop (𝓝 (zStar, zStar)) :=
      hfst_tendsto.prodMk_nhds hsnd_tendsto
    have hmem_lim : (zStar, zStar) ∈ P.loop.relSet :=
      P.loop.isClosed_relSet.mem_of_tendsto hpair_tendsto (Eventually.of_forall fun j ↦ hpair_mem _)
    exact ⟨zStar, (LinearLassoProgram.isFixedPoint_iff P zStar).mpr
      ((LinearTransition.mem_relSet_iff P.loop _).mp hmem_lim)⟩
  · rintro ⟨xStar, hFix⟩
    refine ⟨fun _ ↦ xStar, ?_⟩
    rw [LinearLassoProgram.isBoundedExecution_iff, LinearLassoProgram.isInfiniteExecution_iff]
    exact ⟨⟨(LinearLassoProgram.isLoopProgram_iff P).mp hLoop xStar xStar,
      fun _ _ ↦ (LinearLassoProgram.isFixedPoint_iff P xStar).mp hFix⟩, ‖xStar‖, fun _ ↦ le_rfl⟩

/-- **Lemma 1 (Fixed Point) for any norm `N` on `ℝ^n`** (`lem:fixed-point`, `main.tex:308–324`). -/
theorem fixedPoint_iff_exists_boundedExecutionWithNorm {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (hLoop : P.IsLoopProgram)
    (N : Seminorm ℝ (Fin n → ℝ)) (hN : ∀ v, N v = 0 → v = 0) :
    (∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecutionWithNorm N x) ↔
      ∃ xStar : Fin n → ℝ, P.IsFixedPoint xStar := by
  have heq :
      (∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecutionWithNorm N x) ↔
        (∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecution x) := by
    refine exists_congr fun x ↦ isBoundedExecutionWithNorm_iff_isBoundedExecution N hN x
  exact heq.trans (fixedPoint_iff_exists_boundedExecution hLoop)

/-! ### Corollary (`main.tex:370–382`) -/

/-- A fixed point `xStar` of a linear loop program gives rise to the trivial geometric
nontermination argument `(xStar, xStar, 0, 1)` (`main.tex:377–381`). -/
def GeometricNonterminationArgument.ofFixedPoint {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (hLoop : P.IsLoopProgram)
    {xStar : Fin n → ℝ} (hFix : P.IsFixedPoint xStar) :
    GeometricNonterminationArgument P where
  x₀ := xStar
  x₁ := xStar
  y := 0
  lam := 1
  lam_pos := by norm_num
  init := (LinearLassoProgram.isLoopProgram_iff P).mp hLoop xStar xStar
  point := by simpa only [add_zero] using (LinearLassoProgram.isFixedPoint_iff P xStar).mp hFix
  ray := by
    have h0 : Sum.elim (0 : Fin n → ℝ) ((1 : ℝ) • (0 : Fin n → ℝ)) = 0 := by
      ext s
      cases s <;> simp only [Sum.elim_inl, Sum.elim_inr, smul_zero, Pi.zero_apply]
    rw [h0, Matrix.mulVec_zero]

/-- **Corollary** (`main.tex:370–382`): If a linear loop program `P = (true, loop)` has a bounded
infinite execution, then it has a geometric nontermination argument. -/
theorem exists_geometricArgument_of_boundedExecution {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (hLoop : P.IsLoopProgram)
    (hBound : ∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecution x) :
    Nonempty (GeometricNonterminationArgument P) := by
  obtain ⟨xStar, hFix⟩ := (fixedPoint_iff_exists_boundedExecution hLoop).mp hBound
  exact ⟨GeometricNonterminationArgument.ofFixedPoint hLoop hFix⟩

/-- **Corollary for any norm `N` on `ℝ^n`** (`main.tex:370–382`). -/
theorem exists_geometricArgument_of_boundedExecutionWithNorm {n mStem mLoop : ℕ}
    {P : LinearLassoProgram n mStem mLoop} (hLoop : P.IsLoopProgram)
    (N : Seminorm ℝ (Fin n → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (hBound : ∃ x : ℕ → Fin n → ℝ, P.IsBoundedExecutionWithNorm N x) :
    Nonempty (GeometricNonterminationArgument P) := by
  obtain ⟨xStar, hFix⟩ := (fixedPoint_iff_exists_boundedExecutionWithNorm hLoop N hN).mp hBound
  exact ⟨GeometricNonterminationArgument.ofFixedPoint hLoop hFix⟩

/-! ### Example 3 (`ex:strict`, `main.tex:387–402`) -/

/-- The strict-inequality loop relation of Example 3 (`ex:strict`, `main.tex:396–397`):
`while (x > 0): x := (1/2) * x`. -/
def example3StrictRel : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 = (1 / 2 : ℝ) * p.1}

/-- Example 3 (`ex:strict`, `main.tex:390`): `example3StrictRel` has the bounded infinite execution
`x_t = (1/2)^t`, bounded in norm by `1`. -/
theorem example3_has_boundedExecution :
    ∃ x : ℕ → ℝ, (∀ t : ℕ, (x t, x (t + 1)) ∈ example3StrictRel) ∧
      ∃ d : ℝ, ∀ t : ℕ, ‖x t‖ ≤ d := by
  refine ⟨fun t ↦ (1 / 2 : ℝ) ^ t, fun t ↦ ?_, 1, fun t ↦ ?_⟩
  · refine ⟨by positivity, ?_⟩
    dsimp only
    rw [pow_succ']
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Example 3 (`ex:strict`, `main.tex:391`): `example3StrictRel` has no fixed point `(x, x)`. -/
theorem example3_no_fixedPoint : ∀ x : ℝ, (x, x) ∉ example3StrictRel := by
  intro x hx
  rcases hx with ⟨hpos, heq⟩
  linarith

/-- Example 3 (`ex:strict`, `main.tex:392`): the topological closure of `example3StrictRel`
contains the fixed point `(0, 0)`. -/
theorem example3_zero_mem_closure : ((0 : ℝ), (0 : ℝ)) ∈ closure example3StrictRel := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun k ↦ ((1 / 2 : ℝ) ^ k, (1 / 2 : ℝ) ^ (k + 1)), fun k ↦ ?_, ?_⟩
  · exact ⟨by positivity, pow_succ' _ _⟩
  · have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    exact h1.prodMk_nhds h2

/-! ### Non-Degenerate Joint Witness for Lemma 1 and Corollary -/

/-- Non-degenerate linear loop program `while (x ≥ 0): x := (1/2) * x` on `ℝ^1` admitting a
non-constant bounded infinite execution `(1/2)^t` and the fixed point `0`. -/
theorem boundedExecution_nonvacuity_witness :
    ∃ (P : LinearLassoProgram 1 0 3) (x : ℕ → Fin 1 → ℝ),
      P.IsLoopProgram ∧ P.IsBoundedExecution x ∧ x 1 ≠ x 2 ∧
        ∃ xStar : Fin 1 → ℝ, P.IsFixedPoint xStar := by
  let loop : LinearTransition 1 3 :=
    LinearTransition.ofBlocks
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => -1 | ⟨1, _⟩ => -(1 / 2) | ⟨2, _⟩ => 1 / 2)
      (Matrix.of fun i _ ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1)
      (fun _ ↦ 0)
  let P : LinearLassoProgram 1 0 3 := LinearLassoProgram.ofLoop loop
  let x : ℕ → Fin 1 → ℝ := fun t _ ↦ (1 / 2 : ℝ) ^ t
  have hLoop : P.IsLoopProgram := LinearLassoProgram.isLoopProgram_ofLoop loop
  have hBound : P.IsBoundedExecution x := by
    rw [LinearLassoProgram.isBoundedExecution_iff, LinearLassoProgram.isInfiniteExecution_iff]
    refine ⟨⟨LinearTransition.holds_trueRel _ _, fun t _ ↦ ?_⟩, 1, fun t ↦ ?_⟩
    · change loop.holds (x t) (x (t + 1))
      rw [LinearTransition.holds_ofBlocks_iff]
      intro i
      fin_cases i <;>
        simp only [x, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          pow_succ']
      · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
        linarith
      · linarith
      · linarith
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro _
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
      simp only [x, Real.norm_eq_abs, abs_of_pos hpos]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hne : x 1 ≠ x 2 := by
    intro h
    have h0 := congrFun h 0
    simp only [x] at h0
    norm_num at h0
  exact ⟨P, x, hLoop, hBound, hne,
    (fixedPoint_iff_exists_boundedExecution hLoop).mp ⟨x, hBound⟩⟩

end Papers.arxiv_1405_4413
