module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Sadeghi, "Cauchy's Equations and Ulam's
   Problem", arXiv:1406.1979v1, https://arxiv.org/abs/1406.1979v1. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_1979.Defs
public import PaperLib.Topology.EMetricSpace.WeightedFunctionSpace
public import PaperLib.Topology.EMetricSpace.DiazMargolis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 5: Stability for Single-Variable and Pexiderized Linear Equations

Formalizes the single-variable and Pexiderized linear equation results of Section 5
(Theorems 5.1–5.8) of `arXiv:1406.1979v1` (under
standard Lean axioms), together with the shared contraction kernel used by
`Papers.«arxiv-1406.1979».CommonLinearSystems`: single-variable linear HUR/HU stability via
weighted extended metric spaces and Diaz–Margolis fixed-point bounds, Gajda-type `L = 1`
counterexamples, scaling-homogeneous corollaries, and Pexiderized linear counterexamples and
sharp repairs.

## Main declarations

- `thm_6_1_linear_hur`, `thm_6_1_linear_hur_stable`: HUR-stability for `f (ρ x) = p x • f x + q x`.
- `cor_gaj_linear_counterexample`, `cor_1824_half_counterexample`: `L = 1` counterexamples.
- `cor_1744_linear_hu`, `thm_6_5_linear_perm_hur`, `cor_1832_linear_perm_hu`,
  `cor_1841_scaling_homog_hur`, `cor_1841_scaling_homog_hur_nonzero`: HU-stability, permutation
  HUR-stability, and four-case scaling law (for `0 ≤ p` on `X` and all four cases on `X \ {0}`).
- `thm_6_10_counterexample`, `thm_6_10_small_p_counterexample`, `thm_6_10_pexider_linear_repair`,
  `thm_6_10_pexider_linear_repair_weighted`: Pexiderized linear counterexamples and sharp repairs.
- `iterProd`, `churTheta`, `linear_contraction_core`: shared iterated products, `θ_n`, and the
  weighted-space contraction core for linear and `CHUR` systems.

## Source correspondence

- Theorem 5.1: `thm_6_1_linear_hur`, `thm_6_1_linear_hur_stable`.
- Corollary 5.2: `cor_gaj_linear_counterexample`.
- Corollary 5.3: `cor_1744_linear_hu`.
- Theorem 5.4: `thm_6_5_linear_perm_hur`.
- Corollary 5.5: `cor_1824_half_counterexample`.
- Corollary 5.6: `cor_1832_linear_perm_hu`.
- Corollary 5.7: `cor_1841_scaling_homog_hur`, `cor_1841_scaling_homog_hur_nonzero`.
- Theorem 5.8: `thm_6_10_counterexample`,
  `thm_6_10_small_p_counterexample`, `thm_6_10_pexider_linear_repair`,
  `thm_6_10_pexider_linear_repair_weighted`.
- Section 5.1: `iterProd`, `churTheta`.

## Formalization notes

- In Theorem 5.8, the printed second bound
  `(L / (1 - L)) * ((ψ̃ x + ψ x) / |p x|)` is false (`thm_6_10_counterexample`, `1/100 > 1/300`),
  and `ψ̃(ρ x) ≤ L |p(ρ x)| ψ̃(x)` fails without `1 ≤ |p x|` or weighted contraction
  (`thm_6_10_small_p_counterexample`). The sharp bound is
  `((1 - L) ψ x + L ψ̃ x) / ((1 - L) |p x|)`.
- In Corollary 5.7 (`cor_1841_scaling_homog_hur`), `a ≠ 0` is required and `‖x‖ ^ p` is
  restricted to `0 ≤ p` on all of `X` (with `p = 0` in the first two cases), while
  `cor_1841_scaling_homog_hur_nonzero` covers all four cases including `p < 0` on
  `{x : X // x ≠ 0}` so `0 ^ p` for `p < 0` is never evaluated.
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Function Set
open scoped NNReal ENNReal Topology

section LinearSingleVar

private lemma isSingleVarHURStable_of_unique {S B : Type*} [PseudoMetricSpace B]
    {E : SingleVarFuncEq S B} {φ ψ : S → ℝ} (h : IsSingleVarHURStableUnique E φ ψ) :
    IsSingleVarHURStable E φ ψ := by
  rw [isSingleVarHURStable_iff]
  rw [isSingleVarHURStableUnique_iff] at h
  intro f hf
  obtain ⟨T, hT, -⟩ := h f hf
  exact ⟨T, hT⟩

/-- A vector bounded in norm by `C * r ^ n` for all `n : ℕ` with `0 ≤ r < 1` is zero. -/
theorem norm_eq_zero_of_le_mul_pow {B : Type*} [NormedAddCommGroup B] {v : B}
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hbd : ∀ n : ℕ, ‖v‖ ≤ C * r ^ n) : v = 0 := by
  have htend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbd)

/-- Iterated product `P_n(x) = ∏_{k=0}^{n-1} p (ρ^[k] x)` along the orbit of `ρ`. -/
def iterProd {S F : Type*} [CommMonoid F] (ρ : S → S) (p : S → F) (n : ℕ) (x : S) : F :=
  ∏ k ∈ Finset.range n, p (ρ^[k] x)

/-- Definitional formula for `iterProd`. -/
theorem iterProd_def {S F : Type*} [CommMonoid F] (ρ : S → S) (p : S → F) (n : ℕ) (x : S) :
    iterProd ρ p n x = ∏ k ∈ Finset.range n, p (ρ^[k] x) := by rfl

@[simp]
theorem iterProd_zero {S F : Type*} [CommMonoid F] (ρ : S → S) (p : S → F) (x : S) :
    iterProd ρ p 0 x = 1 := by simp [iterProd]

@[simp]
theorem iterProd_succ {S F : Type*} [CommMonoid F] (ρ : S → S) (p : S → F) (n : ℕ) (x : S) :
    iterProd ρ p (n + 1) x = iterProd ρ p n x * p (ρ^[n] x) := by
  simp [iterProd, Finset.prod_range_succ]

theorem iterProd_succ' {S F : Type*} [CommMonoid F] (ρ : S → S) (p : S → F) (n : ℕ) (x : S) :
    iterProd ρ p (n + 1) x = p x * iterProd ρ p n (ρ x) := by
  simp only [iterProd, Finset.prod_range_succ', iterate_zero, id_eq, iterate_succ_apply, mul_comm]

/-- If `p` is nowhere zero, then `iterProd ρ p n x ≠ 0`. -/
theorem iterProd_ne_zero {S F : Type*} [NormedField F] {ρ : S → S} {p : S → F}
    (hp : ∀ x : S, p x ≠ 0) (n : ℕ) (x : S) : iterProd ρ p n x ≠ 0 := by
  rw [iterProd_def]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hp (ρ^[k] x)

/-- Auxiliary step function `θ_n(x) = ((1 - L^n) * ψ x) / ((1 - L) * ‖p x‖)` for CHUR-stability.
-/
noncomputable def churTheta {S F : Type*} [NormedField F] (p : S → F) (ψ : S → ℝ) (L : ℝ)
    (n : ℕ) (x : S) : ℝ :=
  (1 - L ^ n) * ψ x / ((1 - L) * ‖p x‖)

/-- Definitional formula for `churTheta`. -/
theorem churTheta_def {S F : Type*} [NormedField F] (p : S → F) (ψ : S → ℝ) (L : ℝ)
    (n : ℕ) (x : S) : churTheta p ψ L n x = (1 - L ^ n) * ψ x / ((1 - L) * ‖p x‖) := by rfl

@[simp]
theorem churTheta_zero {S F : Type*} [NormedField F] (p : S → F) (ψ : S → ℝ) (L : ℝ)
    (x : S) : churTheta p ψ L 0 x = 0 := by simp [churTheta]

/-- Nonnegativity of `churTheta p ψ L n x` when `ψ ≥ 0` and `0 ≤ L < 1`. -/
theorem churTheta_nonneg {S F : Type*} [NormedField F] {p : S → F} {ψ : S → ℝ}
    (hψ : ∀ x : S, 0 ≤ ψ x) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1) (n : ℕ) (x : S) :
    0 ≤ churTheta p ψ L n x := by
  rw [churTheta_def]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hL0 hL1.le)) (hψ x))
    (mul_nonneg (sub_pos.mpr hL1).le (norm_nonneg _))

/-- Weighted extended-metric contraction kernel solving `T (ρ x) = p x • T x + q x` together
with uniqueness, error estimate, and homogeneous `q = 0` orbit limits and `churTheta` bounds. -/
theorem linear_contraction_core {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp : ∀ x : S, p x ≠ 0) (q : S → B)
    (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hψρ : ∀ x : S, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x)
    (f : S → B) (hf : ∀ x : S, ‖f (ρ x) - (p x • f x + q x)‖ ≤ ψ x) :
    ∃ T : S → B,
      (∀ x : S, T (ρ x) = p x • T x + q x) ∧
      (∀ x : S, ‖f x - T x‖ ≤ ψ x / ((1 - L) * ‖p x‖)) ∧
      (∀ T' : S → B, (∀ x : S, T' (ρ x) = p x • T' x + q x) →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ x : S, ‖f x - T' x‖ ≤ M * (ψ x / ‖p x‖)) → T' = T) ∧
      (q = 0 → ∀ x : S,
        Tendsto (fun n : ℕ ↦ (iterProd ρ p n x)⁻¹ • f (ρ^[n] x)) atTop (𝓝 (T x))) ∧
      (q = 0 → ∀ (n : ℕ) (x : S),
        ‖f (ρ^[n] x) - iterProd ρ p n x • f x‖ ≤ ‖iterProd ρ p n x‖ * churTheta p ψ L n x) := by
  let w : S → ℝ≥0 := fun x ↦ Real.toNNReal (ψ x / ‖p x‖)
  have hw_coe : ∀ x : S, (w x : ℝ) = ψ x / ‖p x‖ := fun x ↦
    Real.coe_toNNReal _ (div_nonneg (hψ x) (norm_nonneg (p x)))
  let Lnn : ℝ≥0 := ⟨L, hL0.le⟩
  have hLnn_pos : (0 : ℝ≥0) < Lnn := by exact_mod_cast hL0
  have hLnn_lt : Lnn < 1 := by exact_mod_cast hL1
  let J : WeightedFunctionSpace w B → WeightedFunctionSpace w B :=
    fun u ↦ WeightedFunctionSpace.ofFun (fun x ↦ (p x)⁻¹ • (u (ρ x) - q x))
  have hJ_apply : ∀ u x, J u x = (p x)⁻¹ • (u (ρ x) - q x) := fun _ _ ↦ rfl
  have hJ : ContractingWith Lnn J := by
    refine ⟨hLnn_lt, fun u v ↦ ?_⟩
    by_cases huv : edist u v = ⊤
    · rw [huv, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hLnn_pos.ne')]; exact le_top
    · let C : ℝ≥0 := (edist u v).toNNReal
      have hC : ∀ x : S, ‖u x - v x‖ ≤ (C : ℝ) * (w x : ℝ) :=
        WeightedFunctionSpace.edist_le_coe_iff_norm.mp (ENNReal.coe_toNNReal huv).ge
      have hle : edist (J u) (J v) ≤ ((Lnn * C : ℝ≥0) : ℝ≥0∞) := by
        rw [WeightedFunctionSpace.edist_le_coe_iff_norm]
        intro x
        have hpρ_pos : 0 < ‖p (ρ x)‖ := norm_pos_iff.mpr (hp (ρ x))
        have hsub : J u x - J v x = (p x)⁻¹ • (u (ρ x) - v (ρ x)) := by
          rw [hJ_apply, hJ_apply, ← smul_sub, sub_sub_sub_cancel_right]
        have hψ_div : ψ (ρ x) / ‖p (ρ x)‖ ≤ L * ψ x := by
          rw [div_le_iff₀ hpρ_pos]; linarith [hψρ x]
        calc
          ‖J u x - J v x‖ = ‖p x‖⁻¹ * ‖u (ρ x) - v (ρ x)‖ := by rw [hsub, norm_smul, norm_inv]
          _ ≤ ‖p x‖⁻¹ * ((C : ℝ) * (ψ (ρ x) / ‖p (ρ x)‖)) := by
            gcongr; simpa only [hw_coe (ρ x)] using hC (ρ x)
          _ ≤ ‖p x‖⁻¹ * ((C : ℝ) * (L * ψ x)) := by gcongr
          _ = ((Lnn * C : ℝ≥0) : ℝ) * (w x : ℝ) := by
            rw [hw_coe x, NNReal.coe_mul]
            change ‖p x‖⁻¹ * ((C : ℝ) * (L * ψ x)) = L * (C : ℝ) * (ψ x / ‖p x‖); ring
      rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal huv] at hle
  let f₀ : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun f
  have hfJ : edist (J f₀) f₀ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [WeightedFunctionSpace.edist_le_coe_iff_norm]
    intro x
    have hdiff : J f₀ x - f₀ x = (p x)⁻¹ • (f (ρ x) - (p x • f x + q x)) := by
      rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, smul_sub, smul_sub, smul_add,
        inv_smul_smul₀ (hp x)]; abel
    calc
      ‖J f₀ x - f₀ x‖ = ‖p x‖⁻¹ * ‖f (ρ x) - (p x • f x + q x)‖ := by
        rw [hdiff, norm_smul, norm_inv]
      _ ≤ ‖p x‖⁻¹ * ψ x := mul_le_mul_of_nonneg_left (hf x) (by positivity)
      _ = ((1 : ℝ≥0) : ℝ) * (w x : ℝ) := by
        rw [hw_coe x, NNReal.coe_one, one_mul, div_eq_inv_mul]
  obtain ⟨yStar, _, hy_fix, hy_lim, hy_err, _, hy_uniq⟩ := hJ.exists_fixedPoint_of_edist_le hfJ
  have h1L : (1 : ℝ≥0) - Lnn ≠ 0 := (tsub_pos_iff_lt.mpr hLnn_lt).ne'
  have hy_coe_err : edist f₀ yStar ≤ ((1 / (1 - Lnn) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div h1L, ENNReal.coe_sub, ENNReal.coe_one]; exact hy_err
  have hJ_hom : q = 0 → ∀ (n : ℕ) (x : S),
      (J^[n] f₀) x = (iterProd ρ p n x)⁻¹ • f (ρ^[n] x) := fun hq n x ↦ by
    subst hq
    induction n generalizing x with
    | zero => simp [f₀]
    | succ n ih =>
      rw [iterate_succ_apply', hJ_apply, Pi.zero_apply, sub_zero, ih (ρ x), ← mul_smul,
        ← mul_inv_rev, mul_comm (iterProd ρ p n (ρ x)) (p x), ← iterProd_succ',
        iterate_succ_apply]
  refine ⟨⇑yStar, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hy := DFunLike.congr_fun hy_fix.eq x
    rw [hJ_apply] at hy
    have hy2 := congrArg (fun z : B ↦ p x • z) hy
    rw [smul_inv_smul₀ (hp x)] at hy2
    exact eq_add_of_sub_eq hy2
  · intro x
    have hpt := WeightedFunctionSpace.edist_le_coe_iff_norm.mp hy_coe_err x
    rw [WeightedFunctionSpace.coe_ofFun, hw_coe x, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_sub hLnn_lt.le, NNReal.coe_one] at hpt
    have hL_coe : (Lnn : ℝ) = L := rfl
    rw [hL_coe] at hpt
    refine hpt.trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  · intro T' hT'_eq ⟨M, hM, hT'_bd⟩
    let T'₀ : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun T'
    have hT'_fix : IsFixedPt J T'₀ := DFunLike.ext _ _ fun x ↦ by
      rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, hT'_eq x, add_sub_cancel_right,
        inv_smul_smul₀ (hp x)]
    have hT'_dist : edist f₀ T'₀ < ⊤ := by
      rw [WeightedFunctionSpace.edist_lt_top_iff_norm]
      refine ⟨M, hM, fun x ↦ ?_⟩
      change ‖f x - T' x‖ ≤ M * (w x : ℝ)
      rw [hw_coe x]; exact hT'_bd x
    exact congrArg DFunLike.coe (hy_uniq T'₀ hT'_dist hT'_fix)
  · intro hq x
    exact (WeightedFunctionSpace.tendsto_apply hy_lim x).congr fun n ↦ hJ_hom hq n x
  · intro hq n x
    have hsum_nn : ∀ m : ℕ, edist (J^[m] f₀) f₀ ≤
        ((∑ k ∈ Finset.range m, Lnn ^ k : ℝ≥0) : ℝ≥0∞) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        have htri := edist_triangle (J^[m + 1] f₀) (J f₀) f₀
        have hstep : edist (J^[m + 1] f₀) (J f₀) ≤ (Lnn : ℝ≥0∞) * edist (J^[m] f₀) f₀ := by
          rw [iterate_succ_apply']; exact hJ.toLipschitzWith (J^[m] f₀) f₀
        have hm1 : edist (J^[m + 1] f₀) f₀ ≤
            (Lnn : ℝ≥0∞) * ((∑ k ∈ Finset.range m, Lnn ^ k : ℝ≥0) : ℝ≥0∞) +
              ((1 : ℝ≥0) : ℝ≥0∞) :=
          htri.trans
            (add_le_add (hstep.trans (mul_le_mul_of_nonneg_left ihm (by positivity))) hfJ)
        refine hm1.trans_eq ?_
        rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
        refine congrArg ((↑) : ℝ≥0 → ℝ≥0∞) ?_
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' Lnn k).symm
    have hden_nn : 0 ≤ (1 - L ^ n) / (1 - L) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ hL0.le hL1.le)) (sub_pos.mpr hL1).le
    have hed_iter : edist (J^[n] f₀) f₀ ≤
        ((Real.toNNReal ((1 - L ^ n) / (1 - L)) : ℝ≥0) : ℝ≥0∞) := by
      have hgeom_eq : ((∑ k ∈ Finset.range n, Lnn ^ k : ℝ≥0) : ℝ) = (1 - L ^ n) / (1 - L) := by
        rw [NNReal.coe_sum]
        have hcoe : (∑ k ∈ Finset.range n, ((Lnn ^ k : ℝ≥0) : ℝ)) =
            ∑ k ∈ Finset.range n, L ^ k := Finset.sum_congr rfl fun k _ ↦ rfl
        rw [hcoe, geom_sum_eq hL1.ne]
        field_simp [(sub_pos.mpr hL1).ne', sub_ne_zero.mpr hL1.ne]; ring
      have hnn_eq : ∑ k ∈ Finset.range n, Lnn ^ k = Real.toNNReal ((1 - L ^ n) / (1 - L)) := by
        ext; rw [hgeom_eq, Real.coe_toNNReal _ hden_nn]
      simpa only [hnn_eq] using hsum_nn n
    have hpt := WeightedFunctionSpace.edist_le_coe_iff_norm.mp hed_iter x
    rw [hJ_hom hq n x, WeightedFunctionSpace.coe_ofFun, hw_coe x,
      Real.coe_toNNReal _ hden_nn] at hpt
    have hP_ne : iterProd ρ p n x ≠ 0 := iterProd_ne_zero hp n x
    have hdiff : f (ρ^[n] x) - iterProd ρ p n x • f x =
        iterProd ρ p n x • ((iterProd ρ p n x)⁻¹ • f (ρ^[n] x) - f x) := by
      rw [smul_sub, smul_inv_smul₀ hP_ne]
    rw [hdiff, norm_smul, churTheta_def]
    refine (mul_le_mul_of_nonneg_left hpt (norm_nonneg _)).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Theorem 6.1** (`\label{6.1}`): fixed-point HUR-stability (with uniqueness) of the
single-variable linear functional equation `f (ρ x) = p x • f x + q x`. -/
theorem thm_6_1_linear_hur {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp : ∀ x : S, p x ≠ 0) (q : S → B)
    (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hψρ : ∀ x : S, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x) :
    IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) ψ
      (fun x ↦ ψ x / ((1 - L) * ‖p x‖)) := by
  rw [isSingleVarHURStableUnique_iff]
  intro f hf
  have hf' : ∀ x : S, ‖f (ρ x) - (p x • f x + q x)‖ ≤ ψ x := fun x ↦ by
    simpa only [linearSingleVarEq_lhs, linearSingleVarEq_rhs, dist_eq_norm] using hf x
  obtain ⟨T, hT_eq, hT_bd, hT_uniq, -, -⟩ :=
    linear_contraction_core ρ p hp q ψ hψ hL0 hL1 hψρ f hf'
  refine ⟨T, ⟨(linearSingleVarEq_isSolution_iff ρ p q T).mpr hT_eq, fun x ↦ ?_⟩, ?_⟩
  · simpa only [dist_eq_norm] using hT_bd x
  · rintro T' ⟨hT'_sol, hT'_bd⟩
    refine hT_uniq T' ((linearSingleVarEq_isSolution_iff ρ p q T').mp hT'_sol)
      ⟨(1 - L)⁻¹, inv_nonneg.mpr (sub_pos.mpr hL1).le, fun x ↦ ?_⟩
    have hx := hT'_bd x
    rw [dist_eq_norm] at hx
    refine hx.trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (ψ x) (1 - L)⁻¹, div_eq_mul_inv, mul_assoc]

/-- Non-unique `IsSingleVarHURStable` corollary of Theorem 6.1 (`\label{6.1}`). -/
theorem thm_6_1_linear_hur_stable {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp : ∀ x : S, p x ≠ 0) (q : S → B)
    (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hψρ : ∀ x : S, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x) :
    IsSingleVarHURStable (linearSingleVarEq ρ p q) ψ
      (fun x ↦ ψ x / ((1 - L) * ‖p x‖)) :=
  isSingleVarHURStable_of_unique (thm_6_1_linear_hur ρ p hp q ψ hψ hL0 hL1 hψρ)

private noncomputable def gajdaLogFun (θ x : ℝ) : ℝ :=
  if x = 0 then 0 else (θ / (2 * Real.log 2)) * x * Real.log |x|

private lemma gajdaLogFun_two_mul {θ : ℝ} (x : ℝ) :
    gajdaLogFun θ (2 * x) - 2 * gajdaLogFun θ x = θ * x := by
  by_cases hx : x = 0
  · subst hx; simp [gajdaLogFun]
  · have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hlog_eq : Real.log |2 * x| = Real.log 2 + Real.log |x| := by
      rw [abs_mul, abs_of_pos two_pos, Real.log_mul two_ne_zero (abs_ne_zero.mpr hx)]
    simp only [gajdaLogFun, h2x, hx, ↓reduceIte, hlog_eq]
    field_simp [hlog2]; ring

private lemma gajdaLogFun_half_mul {θ : ℝ} (x : ℝ) :
    gajdaLogFun θ (2⁻¹ * x) - 2⁻¹ * gajdaLogFun θ x = -(θ / 4) * x := by
  by_cases hx : x = 0
  · subst hx; simp [gajdaLogFun]
  · have hhx : (2⁻¹ : ℝ) * x ≠ 0 := mul_ne_zero (inv_ne_zero two_ne_zero) hx
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hlog_eq : Real.log |(2⁻¹ : ℝ) * x| = Real.log |x| - Real.log 2 := by
      rw [abs_mul, abs_of_pos (by positivity), Real.log_mul (by norm_num) (abs_ne_zero.mpr hx),
        Real.log_inv]; ring
    simp only [gajdaLogFun, hhx, hx, ↓reduceIte, hlog_eq]
    field_simp [hlog2]; ring

private lemma gajdaLogFun_contra {θ δ : ℝ} (hθ : 0 < θ) {T : ℝ → ℝ}
    (hT_eq : ∀ x : ℝ, T (2 * x) = 2 * T x)
    (hT_bd : ∀ x : ℝ, dist (gajdaLogFun θ x) (T x) ≤ δ * |x|) : False := by
  have hsol : ∀ n : ℕ, T ((2 : ℝ) ^ n) = (2 : ℝ) ^ n * T 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hT_eq ((2 : ℝ) ^ n), ih]; ring
  have hpow : ∀ n : ℕ, gajdaLogFun θ ((2 : ℝ) ^ n) = (θ / 2) * (n : ℝ) * (2 : ℝ) ^ n := fun n ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp only [gajdaLogFun, hpos.ne', ↓reduceIte]
    rw [abs_of_pos hpos, Real.log_pow]
    field_simp [hlog2]
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ + |T 1|) / (θ / 2))
  have hposN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hbd := hT_bd ((2 : ℝ) ^ N)
  rw [Real.dist_eq, hpow, hsol, abs_of_pos hposN] at hbd
  have hfact : (θ / 2) * (N : ℝ) * (2 : ℝ) ^ N - (2 : ℝ) ^ N * T 1 =
      (2 : ℝ) ^ N * ((θ / 2) * (N : ℝ) - T 1) := by ring
  rw [hfact, abs_mul, abs_of_pos hposN] at hbd
  have hle : |(θ / 2) * (N : ℝ) - T 1| ≤ δ := by nlinarith
  have h1 : (θ / 2) * (N : ℝ) - T 1 ≤ δ := (abs_le.mp hle).2
  have h2 : δ + |T 1| < (θ / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ (half_pos hθ)).mp hN; linarith
  linarith [le_abs_self (T 1)]

/-- **Corollary** (`\label{gaj}`): for `θ > 0`, `f (2 * x) = 2 * f x` on `ℝ` is not `HUR`-stable
with controls `(θ * |x|, δ * |x|)` for any `δ ≥ 0`. -/
theorem cor_gaj_linear_counterexample {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ δ : ℝ, 0 ≤ δ ∧ IsSingleVarHURStable
      (linearSingleVarEq (fun x : ℝ ↦ 2 * x) (fun _ ↦ (2 : ℝ)) (0 : ℝ → ℝ))
      (fun x : ℝ ↦ θ * |x|) (fun x : ℝ ↦ δ * |x|) := by
  rintro ⟨δ, -, hstab⟩
  rw [isSingleVarHURStable_iff] at hstab
  obtain ⟨T, hT_sol, hT_bd⟩ := hstab (gajdaLogFun θ) fun x ↦ by
    rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, Pi.zero_apply, add_zero, smul_eq_mul,
      Real.dist_eq, gajdaLogFun_two_mul, abs_mul, abs_of_pos hθ]
  rw [linearSingleVarEq_isSolution_iff] at hT_sol
  exact gajdaLogFun_contra hθ
    (fun x ↦ by simpa only [Pi.zero_apply, add_zero, smul_eq_mul] using hT_sol x) hT_bd

/-- **Corollary** (`1744`): if `1 < a` and `a ≤ ‖p x‖` for all `x`, then for any `δ > 0`,
`f (ρ x) = p x • f x + q x` is `HU`-stable with controls `(δ, a * δ / (a - 1))` and unique
approximating solution. -/
theorem cor_1744_linear_hu {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (q : S → B) {a : ℝ} (ha : 1 < a) (hp : ∀ x : S, a ≤ ‖p x‖)
    {δ : ℝ} (hδ : 0 < δ) :
    IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) (fun _ ↦ δ)
      (fun _ ↦ a * δ / (a - 1)) ∧
    IsSingleVarHUStable (linearSingleVarEq ρ p q) δ (a * δ / (a - 1)) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hp_ne : ∀ x : S, p x ≠ 0 := fun x ↦ norm_pos_iff.mp (ha_pos.trans_le (hp x))
  have hL0 : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have hL1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hψρ : ∀ x : S, δ ≤ a⁻¹ * ‖p (ρ x)‖ * δ := fun x ↦ by
    calc
      δ = a⁻¹ * a * δ := by field_simp [ha_pos.ne']
      _ ≤ a⁻¹ * ‖p (ρ x)‖ * δ := by gcongr; exact hp (ρ x)
  have h61 := thm_6_1_linear_hur ρ p hp_ne q (fun _ ↦ δ) (fun _ ↦ hδ.le) hL0 hL1 hψρ
  have huniq_main : IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) (fun _ ↦ δ)
      (fun _ ↦ a * δ / (a - 1)) := by
    rw [isSingleVarHURStableUnique_iff] at h61 ⊢
    intro f hf
    obtain ⟨T, ⟨hT_sol, hT_bd⟩, -⟩ := h61 f hf
    have hbd_main : ∀ x : S, dist (f x) (T x) ≤ a * δ / (a - 1) := fun x ↦ by
      have ha1 : 0 < a - 1 := sub_pos.mpr ha
      have hden_le : a - 1 ≤ (1 - a⁻¹) * ‖p x‖ := by
        calc
          a - 1 = (1 - a⁻¹) * a := by field_simp [ha_pos.ne']
          _ ≤ (1 - a⁻¹) * ‖p x‖ := mul_le_mul_of_nonneg_left (hp x) (sub_nonneg.mpr hL1.le)
      have hle1 : δ / ((1 - a⁻¹) * ‖p x‖) ≤ δ / (a - 1) := by gcongr
      have hle2 : δ / (a - 1) ≤ a * δ / (a - 1) := by
        have h1 : 1 * δ ≤ a * δ := mul_le_mul_of_nonneg_right ha.le hδ.le
        rw [one_mul] at h1
        exact div_le_div_of_nonneg_right h1 ha1.le
      exact (hT_bd x).trans (hle1.trans hle2)
    refine ⟨T, ⟨hT_sol, hbd_main⟩, ?_⟩
    rintro T' ⟨hT'_sol, hT'_bd⟩
    rw [linearSingleVarEq_isSolution_iff] at hT_sol hT'_sol
    ext x
    let M : ℝ := 2 * (a * δ / (a - 1))
    have hiter : ∀ (n : ℕ) (y : S), a ^ n * ‖T' y - T y‖ ≤ M := fun n y ↦ by
      induction n generalizing y with
      | zero =>
        rw [pow_zero, one_mul, ← dist_eq_norm]
        linarith [hT'_bd y, hbd_main y, dist_triangle (T' y) (f y) (T y),
          dist_comm (T' y) (f y)]
      | succ n ih =>
        have hstep : T' (ρ y) - T (ρ y) = p y • (T' y - T y) := by
          rw [hT'_sol y, hT_sol y, add_sub_add_right_eq_sub, ← smul_sub]
        have hnorm : a * ‖T' y - T y‖ ≤ ‖T' (ρ y) - T (ρ y)‖ := by
          rw [hstep, norm_smul]; exact mul_le_mul_of_nonneg_right (hp y) (norm_nonneg _)
        calc
          a ^ (n + 1) * ‖T' y - T y‖ = a ^ n * (a * ‖T' y - T y‖) := by rw [pow_succ']; ring
          _ ≤ a ^ n * ‖T' (ρ y) - T (ρ y)‖ := by gcongr
          _ ≤ M := ih (ρ y)
    have hsub : T' x - T x = 0 := norm_eq_zero_of_le_mul_pow hL0.le hL1 fun n ↦ by
      rw [inv_pow]
      exact (le_div_iff₀' (pow_pos ha_pos n)).mpr (hiter n x) |>.trans_eq (div_eq_mul_inv _ _)
    exact sub_eq_zero.mp hsub
  refine ⟨huniq_main, ?_⟩
  rw [isSingleVarHUStable_iff]
  intro f hf
  obtain ⟨T, hT, -⟩ := (isSingleVarHURStableUnique_iff _ _ _).mp huniq_main f hf
  exact ⟨T, hT⟩

/-- **Theorem 6.5** (`\label{6.5}`): fixed-point HUR-stability (with uniqueness) of
`f (ρ x) = p x • f x + q x` when `ρ : S ≃ S` is a permutation and
`‖p x‖ * ψ (ρ.symm x) ≤ L * ψ x`. -/
theorem thm_6_5_linear_perm_hur {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S ≃ S) (p : S → F) (q : S → B) (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hψρ : ∀ x : S, ‖p x‖ * ψ (ρ.symm x) ≤ L * ψ x) :
    IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) ψ
      (fun x ↦ (1 - L)⁻¹ * ψ (ρ.symm x)) := by
  rw [isSingleVarHURStableUnique_iff]
  intro f hf
  let w : S → ℝ≥0 := fun x ↦ Real.toNNReal (ψ (ρ.symm x))
  have hw_coe : ∀ x : S, (w x : ℝ) = ψ (ρ.symm x) := fun x ↦ Real.coe_toNNReal _ (hψ (ρ.symm x))
  let Lnn : ℝ≥0 := ⟨L, hL0.le⟩
  have hLnn_pos : (0 : ℝ≥0) < Lnn := by exact_mod_cast hL0
  have hLnn_lt : Lnn < 1 := by exact_mod_cast hL1
  let J : WeightedFunctionSpace w B → WeightedFunctionSpace w B :=
    fun u ↦ WeightedFunctionSpace.ofFun (fun x ↦ p (ρ.symm x) • u (ρ.symm x) + q (ρ.symm x))
  have hJ_apply : ∀ u x, J u x = p (ρ.symm x) • u (ρ.symm x) + q (ρ.symm x) := fun _ _ ↦ rfl
  have hJ : ContractingWith Lnn J := by
    refine ⟨hLnn_lt, fun u v ↦ ?_⟩
    by_cases huv : edist u v = ⊤
    · rw [huv, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hLnn_pos.ne')]; exact le_top
    · let C : ℝ≥0 := (edist u v).toNNReal
      have hC : ∀ x : S, ‖u x - v x‖ ≤ (C : ℝ) * (w x : ℝ) :=
        WeightedFunctionSpace.edist_le_coe_iff_norm.mp (ENNReal.coe_toNNReal huv).ge
      have hle : edist (J u) (J v) ≤ ((Lnn * C : ℝ≥0) : ℝ≥0∞) := by
        rw [WeightedFunctionSpace.edist_le_coe_iff_norm]
        intro x
        have hsub : J u x - J v x = p (ρ.symm x) • (u (ρ.symm x) - v (ρ.symm x)) := by
          rw [hJ_apply, hJ_apply, add_sub_add_right_eq_sub, ← smul_sub]
        calc
          ‖J u x - J v x‖ = ‖p (ρ.symm x)‖ * ‖u (ρ.symm x) - v (ρ.symm x)‖ := by
            rw [hsub, norm_smul]
          _ ≤ ‖p (ρ.symm x)‖ * ((C : ℝ) * ψ (ρ.symm (ρ.symm x))) := by
            gcongr; simpa only [hw_coe (ρ.symm x)] using hC (ρ.symm x)
          _ = (C : ℝ) * (‖p (ρ.symm x)‖ * ψ (ρ.symm (ρ.symm x))) := by ring
          _ ≤ (C : ℝ) * (L * ψ (ρ.symm x)) :=
            mul_le_mul_of_nonneg_left (hψρ (ρ.symm x)) (NNReal.coe_nonneg C)
          _ = ((Lnn * C : ℝ≥0) : ℝ) * (w x : ℝ) := by
            rw [hw_coe x, NNReal.coe_mul]
            change (C : ℝ) * (L * ψ (ρ.symm x)) = L * (C : ℝ) * ψ (ρ.symm x); ring
      rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal huv] at hle
  let f₀ : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun f
  have hfJ : edist (J f₀) f₀ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [WeightedFunctionSpace.edist_le_coe_iff_norm]
    intro x
    have hfx := hf (ρ.symm x)
    rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, ρ.apply_symm_apply, dist_eq_norm,
      norm_sub_rev] at hfx
    rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, hw_coe x, NNReal.coe_one, one_mul]
    exact hfx
  obtain ⟨yStar, _, hy_fix, _, hy_err, _, hy_uniq⟩ := hJ.exists_fixedPoint_of_edist_le hfJ
  have h1L : (1 : ℝ≥0) - Lnn ≠ 0 := (tsub_pos_iff_lt.mpr hLnn_lt).ne'
  have hy_coe_err : edist f₀ yStar ≤ ((1 / (1 - Lnn) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div h1L, ENNReal.coe_sub, ENNReal.coe_one]; exact hy_err
  refine ⟨⇑yStar, ⟨(linearSingleVarEq_isSolution_iff ρ p q ⇑yStar).mpr fun x ↦ ?_,
      fun x ↦ ?_⟩, ?_⟩
  · have hy := DFunLike.congr_fun hy_fix.eq (ρ x)
    rw [hJ_apply, ρ.symm_apply_apply] at hy; exact hy.symm
  · have hpt := WeightedFunctionSpace.edist_le_coe_iff_norm.mp hy_coe_err x
    rw [WeightedFunctionSpace.coe_ofFun, hw_coe x, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_sub hLnn_lt.le, NNReal.coe_one, one_div] at hpt
    rwa [dist_eq_norm]
  · rintro T' ⟨hT'_sol, hT'_bd⟩
    rw [linearSingleVarEq_isSolution_iff] at hT'_sol
    let T'₀ : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun T'
    have hT'_fix : IsFixedPt J T'₀ := DFunLike.ext _ _ fun x ↦ by
      rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, ← hT'_sol (ρ.symm x), ρ.apply_symm_apply]
    have hT'_dist : edist f₀ T'₀ < ⊤ := by
      rw [WeightedFunctionSpace.edist_lt_top_iff_norm]
      refine ⟨(1 - L)⁻¹, inv_nonneg.mpr (sub_pos.mpr hL1).le, fun x ↦ ?_⟩
      change ‖f x - T' x‖ ≤ (1 - L)⁻¹ * (w x : ℝ)
      rw [hw_coe x]; simpa only [dist_eq_norm] using hT'_bd x
    exact congrArg DFunLike.coe (hy_uniq T'₀ hT'_dist hT'_fix)

/-- **Corollary** (`1824`): for `θ > 0`, `f ((1 / 2) * x) = (1 / 2) * f x` on `ℝ` is not
`HUR`-stable with controls `(θ * |x|, δ * |x|)` for any `δ ≥ 0`. -/
theorem cor_1824_half_counterexample {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ δ : ℝ, 0 ≤ δ ∧ IsSingleVarHURStable
      (linearSingleVarEq (fun x : ℝ ↦ (2⁻¹ : ℝ) * x) (fun _ ↦ (2⁻¹ : ℝ)) (0 : ℝ → ℝ))
      (fun x : ℝ ↦ θ * |x|) (fun x : ℝ ↦ δ * |x|) := by
  rintro ⟨δ, -, hstab⟩
  rw [isSingleVarHURStable_iff] at hstab
  obtain ⟨T, hT_sol, hT_bd⟩ := hstab (gajdaLogFun θ) fun x ↦ by
    rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, Pi.zero_apply, add_zero, smul_eq_mul,
      Real.dist_eq, gajdaLogFun_half_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
    gcongr; linarith
  rw [linearSingleVarEq_isSolution_iff] at hT_sol
  refine gajdaLogFun_contra hθ (fun x ↦ ?_) hT_bd
  have hx := hT_sol (2 * x)
  simp only [Pi.zero_apply, add_zero, smul_eq_mul] at hx
  rw [show (2⁻¹ : ℝ) * (2 * x) = x by ring] at hx
  linarith

/-- **Corollary** (`1832`): if `ρ : S ≃ S` is a permutation and `‖p x‖ ≤ L < 1` with `0 < L`,
then for any `δ > 0`, `f (ρ x) = p x • f x + q x` is `HU`-stable with controls `(δ, δ / (1 - L))`
and unique approximating solution. -/
theorem cor_1832_linear_perm_hu {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S ≃ S) (p : S → F) (q : S → B) {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hp : ∀ x : S, ‖p x‖ ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) (fun _ ↦ δ) (fun _ ↦ δ / (1 - L)) ∧
    IsSingleVarHUStable (linearSingleVarEq ρ p q) δ (δ / (1 - L)) := by
  have h65 := thm_6_5_linear_perm_hur ρ p q (fun _ ↦ δ) (fun _ ↦ hδ.le) hL0 hL1
    (fun x ↦ mul_le_mul_of_nonneg_right (hp x) hδ.le)
  have hmain : IsSingleVarHURStableUnique (linearSingleVarEq ρ p q) (fun _ ↦ δ)
      (fun _ ↦ δ / (1 - L)) := by
    simpa only [inv_mul_eq_div] using h65
  refine ⟨hmain, ?_⟩
  rw [isSingleVarHUStable_iff]
  intro f hf
  obtain ⟨T, hT, -⟩ := (isSingleVarHURStableUnique_iff _ _ _).mp hmain f hf
  exact ⟨T, hT⟩

private lemma scaling_perm_unique {F S B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B]
    (ρ : S ≃ S) {k : F} (hk1 : ‖k‖ < 1) (ψ : S → ℝ)
    (hψ_step : ∀ x : S, ψ (ρ.symm x) ≤ ψ x)
    {f T₁ T₂ : S → B}
    (h1_sol : ∀ x : S, T₁ (ρ x) = k • T₁ x)
    (h2_sol : ∀ x : S, T₂ (ρ x) = k • T₂ x)
    (h1_bd : ∀ x : S, dist (f x) (T₁ x) ≤ ψ x / (1 - ‖k‖))
    (h2_bd : ∀ x : S, dist (f x) (T₂ x) ≤ ψ x / (1 - ‖k‖)) :
    T₁ = T₂ := by
  ext x
  let C : ℝ := 2 / (1 - ‖k‖)
  have hiter : ∀ (n : ℕ) (y : S), ‖T₁ y - T₂ y‖ ≤ (C * ψ y) * ‖k‖ ^ n := fun n y ↦ by
    induction n generalizing y with
    | zero =>
      calc
        ‖T₁ y - T₂ y‖ ≤ dist (f y) (T₁ y) + dist (f y) (T₂ y) := by
          rw [← dist_eq_norm, dist_comm (f y) (T₁ y)]; exact dist_triangle _ _ _
        _ ≤ ψ y / (1 - ‖k‖) + ψ y / (1 - ‖k‖) := add_le_add (h1_bd y) (h2_bd y)
        _ = (C * ψ y) * ‖k‖ ^ 0 := by simp [C]; ring
    | succ n ih =>
      have hT1 : T₁ y = k • T₁ (ρ.symm y) := by rw [← h1_sol (ρ.symm y), ρ.apply_symm_apply]
      have hT2 : T₂ y = k • T₂ (ρ.symm y) := by rw [← h2_sol (ρ.symm y), ρ.apply_symm_apply]
      have hC_nn : 0 ≤ C := div_nonneg zero_le_two (sub_pos.mpr hk1).le
      calc
        ‖T₁ y - T₂ y‖ = ‖k‖ * ‖T₁ (ρ.symm y) - T₂ (ρ.symm y)‖ := by
          rw [hT1, hT2, ← smul_sub, norm_smul]
        _ ≤ ‖k‖ * ((C * ψ (ρ.symm y)) * ‖k‖ ^ n) := by gcongr; exact ih (ρ.symm y)
        _ ≤ ‖k‖ * ((C * ψ y) * ‖k‖ ^ n) := by gcongr; exact hψ_step y
        _ = (C * ψ y) * ‖k‖ ^ (n + 1) := by rw [pow_succ]; ring
  exact sub_eq_zero.mp (norm_eq_zero_of_le_mul_pow (norm_nonneg k) hk1 fun n ↦ hiter n x)

private lemma scaling_homog_hur_of_norm {F S B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (a k : F) (hk : k ≠ 0) (p : ℝ) (ρ : S ≃ S) (nrm : S → ℝ)
    (hnrm_nn : ∀ x : S, 0 ≤ nrm x)
    (hmul : ∀ x : S, nrm (ρ x) = ‖a‖ * nrm x)
    (hmul_inv : ∀ x : S, nrm (ρ.symm x) = ‖a⁻¹‖ * nrm x)
    (hcase : (1 < ‖k‖ ∧ ‖a‖ ^ p ≤ 1) ∨ (‖k‖ < 1 ∧ ‖a⁻¹‖ ^ p ≤ 1)) :
    IsSingleVarHURStableUnique (linearSingleVarEq (⇑ρ) (fun _ ↦ k) (0 : S → B))
      (fun x : S ↦ nrm x ^ p) (fun x : S ↦ nrm x ^ p / |‖k‖ - 1|) := by
  have hψ_nn : ∀ x : S, 0 ≤ nrm x ^ p := fun x ↦ Real.rpow_nonneg (hnrm_nn x) p
  rcases hcase with ⟨hk1, hap⟩ | ⟨hk1, hap⟩
  · have hk_pos : 0 < ‖k‖ := zero_lt_one.trans hk1
    have hψρ : ∀ x : S, nrm (ρ x) ^ p ≤ ‖k‖⁻¹ * ‖k‖ * nrm x ^ p := fun x ↦ by
      rw [inv_mul_cancel₀ hk_pos.ne', one_mul, hmul x,
        Real.mul_rpow (norm_nonneg a) (hnrm_nn x)]
      exact mul_le_of_le_one_left (hψ_nn x) hap
    have h61 := thm_6_1_linear_hur (⇑ρ) (fun _ ↦ k) (fun _ ↦ hk) (0 : S → B)
      (fun x : S ↦ nrm x ^ p) hψ_nn (inv_pos.mpr hk_pos) (inv_lt_one_of_one_lt₀ hk1) hψρ
    have heq_ctrl : (fun x : S ↦ nrm x ^ p / ((1 - ‖k‖⁻¹) * ‖k‖)) =
        (fun x : S ↦ nrm x ^ p / |‖k‖ - 1|) := by
      ext x; rw [abs_of_pos (sub_pos.mpr hk1)]; field_simp [hk_pos.ne']
    rwa [← heq_ctrl]
  · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hψ_step : ∀ x : S, nrm (ρ.symm x) ^ p ≤ nrm x ^ p := fun x ↦ by
      rw [hmul_inv x, Real.mul_rpow (norm_nonneg a⁻¹) (hnrm_nn x)]
      exact mul_le_of_le_one_left (hψ_nn x) hap
    have h65 := thm_6_5_linear_perm_hur ρ (fun _ ↦ k) (0 : S → B) (fun x : S ↦ nrm x ^ p)
      hψ_nn hk_pos hk1 (fun x ↦ mul_le_mul_of_nonneg_left (hψ_step x) hk_pos.le)
    rw [isSingleVarHURStableUnique_iff] at h65 ⊢
    intro f hf
    obtain ⟨T, ⟨hT_sol, hT_bd⟩, -⟩ := h65 f hf
    have habs : |‖k‖ - 1| = 1 - ‖k‖ := (abs_of_neg (sub_neg.mpr hk1)).trans (by ring)
    have hT_bd' : ∀ x : S, dist (f x) (T x) ≤ nrm x ^ p / |‖k‖ - 1| := fun x ↦ by
      have hle : (1 - ‖k‖)⁻¹ * nrm (ρ.symm x) ^ p ≤ (1 - ‖k‖)⁻¹ * nrm x ^ p :=
        mul_le_mul_of_nonneg_left (hψ_step x) (inv_nonneg.mpr (sub_pos.mpr hk1).le)
      exact (hT_bd x).trans (hle.trans_eq (by rw [habs, div_eq_inv_mul]))
    refine ⟨T, ⟨hT_sol, hT_bd'⟩, fun T' ⟨hT'_sol, hT'_bd⟩ ↦ ?_⟩
    rw [linearSingleVarEq_isSolution_iff] at hT_sol hT'_sol
    exact scaling_perm_unique ρ hk1 (fun x ↦ nrm x ^ p) hψ_step
      (fun x ↦ by simpa only [Pi.zero_apply, add_zero] using hT'_sol x)
      (fun x ↦ by simpa only [Pi.zero_apply, add_zero] using hT_sol x)
      (fun x ↦ by simpa only [habs] using hT'_bd x)
      (fun x ↦ by simpa only [habs] using hT_bd' x)

/-- **Corollary** (`1841`, `0 ≤ p` on `X`): HUR-stability with uniqueness of
`f (a • x) = k • f x` with controls `(‖x‖ ^ p, ‖x‖ ^ p / |‖k‖ - 1|)` on `X` when `0 ≤ p`
(in the first two cases `p = 0`; see `cor_1841_scaling_homog_hur_nonzero` for `p < 0` on
`X \ {0}`). -/
theorem cor_1841_scaling_homog_hur {F X B : Type*}
    [NormedField F] [NormedAddCommGroup X] [NormedSpace F X]
    [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (a k : F) (ha : a ≠ 0) (hk : k ≠ 0) (p : ℝ)
    (hp : (p = 0 ∧ 1 < ‖a‖ ∧ 1 < ‖k‖) ∨
          (p = 0 ∧ ‖a‖ < 1 ∧ ‖k‖ < 1) ∨
          (0 ≤ p ∧ 1 < ‖a‖ ∧ ‖k‖ < 1) ∨
          (0 ≤ p ∧ ‖a‖ < 1 ∧ 1 < ‖k‖)) :
    IsSingleVarHURStableUnique (linearSingleVarEq (fun x : X ↦ a • x) (fun _ ↦ k) (0 : X → B))
      (fun x : X ↦ ‖x‖ ^ p) (fun x : X ↦ ‖x‖ ^ p / |‖k‖ - 1|) := by
  let ρ : X ≃ X :=
    { toFun := fun x ↦ a • x, invFun := fun x ↦ a⁻¹ • x
      left_inv := inv_smul_smul₀ ha, right_inv := smul_inv_smul₀ ha }
  refine scaling_homog_hur_of_norm a k hk p ρ norm norm_nonneg
    (fun x ↦ norm_smul a x) (fun x ↦ norm_smul a⁻¹ x) ?_
  rcases hp with ⟨rfl, _, hk1⟩ | ⟨rfl, _, hk1⟩ | ⟨hp0, ha1, hk1⟩ | ⟨hp0, ha1, hk1⟩
  · exact Or.inl ⟨hk1, by rw [Real.rpow_zero]⟩
  · exact Or.inr ⟨hk1, by rw [Real.rpow_zero]⟩
  · exact Or.inr ⟨hk1, Real.rpow_le_one (norm_nonneg a⁻¹)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha1.le) hp0⟩
  · exact Or.inl ⟨hk1, Real.rpow_le_one (norm_nonneg a) ha1.le hp0⟩

/-- **Corollary** (`1841`, all four cases on `{x : X // x ≠ 0}`): guards `‖x‖ ^ p` for `p < 0`
away from `x = 0`. -/
theorem cor_1841_scaling_homog_hur_nonzero {F X B : Type*}
    [NormedField F] [NormedAddCommGroup X] [NormedSpace F X]
    [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (a k : F) (ha : a ≠ 0) (hk : k ≠ 0) (p : ℝ)
    (hp : (p ≤ 0 ∧ 1 < ‖a‖ ∧ 1 < ‖k‖) ∨
          (p ≤ 0 ∧ ‖a‖ < 1 ∧ ‖k‖ < 1) ∨
          (0 ≤ p ∧ 1 < ‖a‖ ∧ ‖k‖ < 1) ∨
          (0 ≤ p ∧ ‖a‖ < 1 ∧ 1 < ‖k‖)) :
    let X₀ := {x : X // x ≠ 0}
    let ρ : X₀ → X₀ := fun x ↦ ⟨a • x.1, smul_ne_zero ha x.2⟩
    IsSingleVarHURStableUnique (linearSingleVarEq ρ (fun _ ↦ k) (0 : X₀ → B))
      (fun x : X₀ ↦ ‖x.1‖ ^ p) (fun x : X₀ ↦ ‖x.1‖ ^ p / |‖k‖ - 1|) := by
  intro X₀ ρ
  let ρE : X₀ ≃ X₀ :=
    { toFun := ρ, invFun := fun x ↦ ⟨a⁻¹ • x.1, smul_ne_zero (inv_ne_zero ha) x.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_smul_smul₀ ha x.1)
      right_inv := fun x ↦ Subtype.ext (smul_inv_smul₀ ha x.1) }
  refine scaling_homog_hur_of_norm a k hk p ρE (fun x : X₀ ↦ ‖x.1‖) (fun x ↦ norm_nonneg x.1)
    (fun x ↦ norm_smul a x.1) (fun x ↦ norm_smul a⁻¹ x.1) ?_
  rcases hp with ⟨hp0, ha1, hk1⟩ | ⟨hp0, ha1, hk1⟩ | ⟨hp0, ha1, hk1⟩ | ⟨hp0, ha1, hk1⟩
  · exact Or.inl ⟨hk1, Real.rpow_le_one_of_one_le_of_nonpos ha1.le hp0⟩
  · refine Or.inr ⟨hk1, Real.rpow_le_one_of_one_le_of_nonpos ?_ hp0⟩
    rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr ha)).mpr ha1.le
  · exact Or.inr ⟨hk1, Real.rpow_le_one (norm_nonneg a⁻¹)
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha1.le) hp0⟩
  · exact Or.inl ⟨hk1, Real.rpow_le_one (norm_nonneg a) ha1.le hp0⟩

end LinearSingleVar

section PexiderLinear

/-- Counterexample refuting the second inequality of verbatim Theorem 6.10 (`\label{6.10}`):
on `S = ℕ` with `ρ n = n + 1`, `p _ = 100`, `q _ = 0`, `L = 1 / 10`, `ψ _ = 1`, `f _ = 0`, and
`g 0 = -1 / 100`, `g (n + 1) = 0`, all hypotheses hold yet `‖g 0 - T 0‖ = 1 / 100 > 1 / 300`. -/
theorem thm_6_10_counterexample :
    ∃ (ρ : ℕ → ℕ) (p : ℕ → ℝ) (q f g : ℕ → ℝ) (ψ : ℕ → ℝ) (L : ℝ),
      (∀ x : ℕ, p x ≠ 0) ∧ 0 < L ∧ L < 1 ∧ (∀ x : ℕ, 0 ≤ ψ x) ∧
      (∀ x : ℕ, ‖f (ρ x) - p x * g x - q x‖ ≤ ψ x) ∧
      (∀ x : ℕ, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x) ∧
      (∀ x : ℕ, ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖f x - g x‖) ∧
      ¬ ∃ T : ℕ → ℝ, (∀ x : ℕ, T (ρ x) = p x * T x + q x) ∧
        (∀ x : ℕ, ‖f x - T x‖ ≤ (ψ x + ‖p x‖ * ‖f x - g x‖) / ((1 - L) * ‖p x‖)) ∧
        (∀ x : ℕ, ‖g x - T x‖ ≤ (L / (1 - L)) *
          (((ψ x + ‖p x‖ * ‖f x - g x‖) + ψ x) / ‖p x‖)) := by
  let ρ : ℕ → ℕ := fun n ↦ n + 1
  let p : ℕ → ℝ := fun _ ↦ 100
  let q : ℕ → ℝ := fun _ ↦ 0
  let f : ℕ → ℝ := fun _ ↦ 0
  let g : ℕ → ℝ := fun n ↦ if n = 0 then -1 / 100 else 0
  let ψ : ℕ → ℝ := fun _ ↦ 1
  let L : ℝ := 1 / 10
  refine ⟨ρ, p, q, f, g, ψ, L, fun _ ↦ by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x; cases x <;> dsimp [ρ, p, q, f, g, ψ] <;> norm_num
  · intro x; dsimp [ρ, p, ψ, L]; norm_num
  · intro x; cases x <;> dsimp [ρ, f, g, L] <;> norm_num
  · rintro ⟨T, hT_eq, hTf, hTg⟩
    have hT_pow : ∀ n : ℕ, T n = (100 : ℝ) ^ n * T 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have hstep := hT_eq n; dsimp [ρ, p, q] at hstep; rw [hstep, ih]; ring
    have hT0 : T 0 = 0 := norm_eq_zero_of_le_mul_pow
      (C := (1 / 90 : ℝ) * (100 : ℝ)⁻¹) (r := (100 : ℝ)⁻¹) (by norm_num) (by norm_num) fun n ↦ by
        have hx := hTf (n + 1)
        dsimp [p, f, g, ψ, L] at hx
        rw [zero_sub, abs_neg] at hx
        norm_num at hx
        rw [hT_pow (n + 1), abs_mul,
          abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 100) (n + 1))] at hx
        have hle : ‖T 0‖ ≤ (1 / 90 : ℝ) * ((100 : ℝ)⁻¹) ^ (n + 1) := by
          rw [inv_pow, Real.norm_eq_abs]
          exact (le_div_iff₀' (by positivity)).mpr hx |>.trans_eq (div_eq_mul_inv _ _)
        exact hle.trans_eq (by rw [pow_succ']; ring)
    have h0 := hTg 0; dsimp [p, f, g, ψ, L] at h0; rw [hT0] at h0; norm_num at h0

/-- Counterexample showing that without `1 ≤ ‖p x‖` (or weighted `(6.13)`), even the first
inequality `‖f x - T x‖ ≤ ψ̃ x / ((1 - L) * ‖p x‖)` of Theorem 6.10 fails (`51 > 2`). -/
theorem thm_6_10_small_p_counterexample :
    ∃ (ρ : ℕ → ℕ) (p : ℕ → ℝ) (q f g : ℕ → ℝ) (ψ : ℕ → ℝ) (L : ℝ),
      (∀ x : ℕ, p x ≠ 0) ∧ 0 < L ∧ L < 1 ∧ (∀ x : ℕ, 0 ≤ ψ x) ∧
      (∀ x : ℕ, ‖f (ρ x) - p x * g x - q x‖ ≤ ψ x) ∧
      (∀ x : ℕ, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x) ∧
      (∀ x : ℕ, ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖f x - g x‖) ∧
      ¬ ∃ T : ℕ → ℝ, (∀ x : ℕ, T (ρ x) = p x * T x + q x) ∧
        (∀ x : ℕ, ‖f x - T x‖ ≤ (ψ x + ‖p x‖ * ‖f x - g x‖) / ((1 - L) * ‖p x‖)) := by
  let ρ : ℕ → ℕ := fun n ↦ n + 1
  let p : ℕ → ℝ := fun _ ↦ 1 / 100
  let q : ℕ → ℝ := fun _ ↦ 0
  let f : ℕ → ℝ
    | 0 => 1
    | 1 => 0
    | n + 2 => (-1 / 2 : ℝ) * (1 / 100 : ℝ) ^ (n + 1)
  let g : ℕ → ℝ
    | 0 => 0
    | 1 => -1 / 2
    | n + 2 => (-1 / 2 : ℝ) * (1 / 100 : ℝ) ^ (n + 1)
  let ψ : ℕ → ℝ := fun _ ↦ 0
  let L : ℝ := 1 / 2
  refine ⟨ρ, p, q, f, g, ψ, L, fun _ ↦ by norm_num, by norm_num, by norm_num,
    fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases x with _ | _ | k
    · dsimp [ρ, p, q, f, g, ψ]; norm_num
    · dsimp [ρ, p, q, f, g, ψ]; norm_num
    · dsimp [ρ, p, q, f, g, ψ]
      rw [show (-1 / 2 : ℝ) * (1 / 100 : ℝ) ^ (k + 1 + 1) -
          (1 / 100 : ℝ) * ((-1 / 2 : ℝ) * (1 / 100 : ℝ) ^ (k + 1)) - 0 = 0 by ring]
      norm_num
  · intro x; dsimp [ψ]; rw [mul_zero]
  · intro x; rcases x with _ | _ | k <;> dsimp [ρ, f, g, L] <;> norm_num
  · rintro ⟨T, hT_eq, hTf⟩
    have h2 := hTf 2; dsimp [p, f, g, ψ, L] at h2; norm_num at h2
    have hT2 : T 2 = -1 / 200 := by linarith
    have hT12 : T 2 = (1 / 100 : ℝ) * T 1 := by simpa [ρ, p, q] using hT_eq 1
    have hT01 : T 1 = (1 / 100 : ℝ) * T 0 := by simpa [ρ, p, q] using hT_eq 0
    have hT0 : T 0 = -50 := by linarith
    have h0 := hTf 0; dsimp [p, f, g, ψ, L] at h0; rw [hT0] at h0; norm_num at h0

private lemma pexider_linear_core {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp : ∀ x : S, p x ≠ 0) (q : S → B)
    (f g : S → B) (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hfg : ∀ x : S, ‖f (ρ x) - p x • g x - q x‖ ≤ ψ x)
    (hψ_tilde : ∀ x : S,
      ψ (ρ x) + ‖p (ρ x)‖ * ‖f (ρ x) - g (ρ x)‖ ≤
        L * ‖p (ρ x)‖ * (ψ x + ‖p x‖ * ‖f x - g x‖)) :
    ∃! T : S → B, (∀ x : S, T (ρ x) = p x • T x + q x) ∧
      (∀ x : S, ‖f x - T x‖ ≤ (ψ x + ‖p x‖ * ‖f x - g x‖) / ((1 - L) * ‖p x‖)) ∧
      (∀ x : S, ‖g x - T x‖ ≤
        ((1 - L) * ψ x + L * (ψ x + ‖p x‖ * ‖f x - g x‖)) / ((1 - L) * ‖p x‖)) := by
  let ψTilde : S → ℝ := fun x ↦ ψ x + ‖p x‖ * ‖f x - g x‖
  have hψTilde_nn : ∀ x : S, 0 ≤ ψTilde x := fun x ↦
    add_nonneg (hψ x) (mul_nonneg (norm_nonneg (p x)) (norm_nonneg _))
  have hf_bd : ∀ x : S, dist ((linearSingleVarEq ρ p q).lhs f x)
      ((linearSingleVarEq ρ p q).rhs f x) ≤ ψTilde x := fun x ↦ by
    rw [linearSingleVarEq_lhs, linearSingleVarEq_rhs, dist_eq_norm]
    have hsplit : f (ρ x) - (p x • f x + q x) =
        (f (ρ x) - p x • g x - q x) + p x • (g x - f x) := by rw [smul_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (hfg x) ?_)
    rw [norm_smul, norm_sub_rev]
  have h61 := thm_6_1_linear_hur ρ p hp q ψTilde hψTilde_nn hL0 hL1 hψ_tilde
  rw [isSingleVarHURStableUnique_iff] at h61
  obtain ⟨T, ⟨hT_sol, hT_bd⟩, hT_uniq⟩ := h61 f hf_bd
  rw [linearSingleVarEq_isSolution_iff] at hT_sol
  have hT_g_bd : ∀ x : S,
      ‖g x - T x‖ ≤ ((1 - L) * ψ x + L * ψTilde x) / ((1 - L) * ‖p x‖) := fun x ↦ by
    have hp_pos : 0 < ‖p x‖ := norm_pos_iff.mpr (hp x)
    have hpρ_pos : 0 < ‖p (ρ x)‖ := norm_pos_iff.mpr (hp (ρ x))
    have h1L_pos : 0 < 1 - L := sub_pos.mpr hL1
    have hmul : ‖p x‖ * ‖g x - T x‖ ≤ ψ x + L * ψTilde x / (1 - L) := by
      have hid : p x • (g x - T x) = (p x • g x + q x - f (ρ x)) + (f (ρ x) - T (ρ x)) := by
        rw [smul_sub, hT_sol x]; abel
      have h2 : ‖p x • g x + q x - f (ρ x)‖ ≤ ψ x := by
        rw [norm_sub_rev]; simpa only [sub_sub] using hfg x
      have h3 : ‖f (ρ x) - T (ρ x)‖ ≤ ψTilde (ρ x) / ((1 - L) * ‖p (ρ x)‖) := by
        simpa only [dist_eq_norm] using hT_bd (ρ x)
      have h4 : ψTilde (ρ x) / ((1 - L) * ‖p (ρ x)‖) ≤ L * ψTilde x / (1 - L) := by
        rw [div_le_div_iff₀ (mul_pos h1L_pos hpρ_pos) h1L_pos]
        calc
          ψTilde (ρ x) * (1 - L) ≤ (L * ‖p (ρ x)‖ * ψTilde x) * (1 - L) :=
            mul_le_mul_of_nonneg_right (hψ_tilde x) h1L_pos.le
          _ = L * ψTilde x * ((1 - L) * ‖p (ρ x)‖) := by ring
      rw [← norm_smul, hid]
      exact (norm_add_le _ _).trans (add_le_add h2 (h3.trans h4))
    have hrhs : ψ x + L * ψTilde x / (1 - L) = ((1 - L) * ψ x + L * ψTilde x) / (1 - L) := by
      field_simp [h1L_pos.ne']
    rw [hrhs] at hmul
    refine ((le_div_iff₀' hp_pos).mpr hmul).trans_eq ?_
    rw [div_div, mul_comm (1 - L) ‖p x‖]
  refine ⟨T, ⟨hT_sol, fun x ↦ by simpa only [dist_eq_norm] using hT_bd x, hT_g_bd⟩, ?_⟩
  rintro T' ⟨hT'_eq, hT'_f, -⟩
  exact hT_uniq T' ⟨(linearSingleVarEq_isSolution_iff ρ p q T').mpr hT'_eq,
    fun x ↦ by simpa only [dist_eq_norm] using hT'_f x⟩

/-- **Repaired Theorem 6.10** (`\label{6.10,6.11,6.12,6.13}`): under `1 ≤ ‖p x‖`, the Pexiderized
linear equation admits a unique approximating solution `T` with sharp bound
`((1 - L) * ψ x + L * ψ̃ x) / ((1 - L) * ‖p x‖)` for `‖g x - T x‖`. -/
theorem thm_6_10_pexider_linear_repair {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp1 : ∀ x : S, 1 ≤ ‖p x‖) (q : S → B)
    (f g : S → B) (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hfg : ∀ x : S, ‖f (ρ x) - p x • g x - q x‖ ≤ ψ x)
    (hψρ : ∀ x : S, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x)
    (hdiff : ∀ x : S, ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖f x - g x‖) :
    let ψTilde : S → ℝ := fun x ↦ ψ x + ‖p x‖ * ‖f x - g x‖
    ∃! T : S → B,
      (∀ x : S, T (ρ x) = p x • T x + q x) ∧
      (∀ x : S, ‖f x - T x‖ ≤ ψTilde x / ((1 - L) * ‖p x‖)) ∧
      (∀ x : S, ‖g x - T x‖ ≤ ((1 - L) * ψ x + L * ψTilde x) / ((1 - L) * ‖p x‖)) := by
  have hp : ∀ x : S, p x ≠ 0 := fun x ↦ norm_pos_iff.mp (zero_lt_one.trans_le (hp1 x))
  refine pexider_linear_core ρ p hp q f g ψ hψ hL0 hL1 hfg fun x ↦ ?_
  have h1 : ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x := hψρ x
  have h2 : ‖p (ρ x)‖ * ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖p (ρ x)‖ * (‖p x‖ * ‖f x - g x‖) := by
    calc
      ‖p (ρ x)‖ * ‖f (ρ x) - g (ρ x)‖ ≤ ‖p (ρ x)‖ * (L * ‖f x - g x‖) :=
        mul_le_mul_of_nonneg_left (hdiff x) (norm_nonneg _)
      _ ≤ ‖p (ρ x)‖ * (L * (‖p x‖ * ‖f x - g x‖)) := by
        gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (hp1 x)
      _ = L * ‖p (ρ x)‖ * (‖p x‖ * ‖f x - g x‖) := by ring
  linarith

/-- **Weighted-difference Theorem 6.10 repair**: replacing `(6.13)` by
`‖f (ρ x) - g (ρ x)‖ ≤ L * ‖p x‖ * ‖f x - g x‖` removes the requirement `1 ≤ ‖p x‖`. -/
theorem thm_6_10_pexider_linear_repair_weighted {S F B : Type*}
    [NormedField F] [NormedAddCommGroup B] [NormedSpace F B] [CompleteSpace B]
    (ρ : S → S) (p : S → F) (hp : ∀ x : S, p x ≠ 0) (q : S → B)
    (f g : S → B) (ψ : S → ℝ) (hψ : ∀ x : S, 0 ≤ ψ x)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hfg : ∀ x : S, ‖f (ρ x) - p x • g x - q x‖ ≤ ψ x)
    (hψρ : ∀ x : S, ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x)
    (hdiff : ∀ x : S, ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖p x‖ * ‖f x - g x‖) :
    let ψTilde : S → ℝ := fun x ↦ ψ x + ‖p x‖ * ‖f x - g x‖
    ∃! T : S → B,
      (∀ x : S, T (ρ x) = p x • T x + q x) ∧
      (∀ x : S, ‖f x - T x‖ ≤ ψTilde x / ((1 - L) * ‖p x‖)) ∧
      (∀ x : S, ‖g x - T x‖ ≤ ((1 - L) * ψ x + L * ψTilde x) / ((1 - L) * ‖p x‖)) := by
  refine pexider_linear_core ρ p hp q f g ψ hψ hL0 hL1 hfg fun x ↦ ?_
  have h1 : ψ (ρ x) ≤ L * ‖p (ρ x)‖ * ψ x := hψρ x
  have h2 : ‖p (ρ x)‖ * ‖f (ρ x) - g (ρ x)‖ ≤ L * ‖p (ρ x)‖ * (‖p x‖ * ‖f x - g x‖) :=
    (mul_le_mul_of_nonneg_left (hdiff x) (norm_nonneg _)).trans_eq (by ring)
  linarith

end PexiderLinear

end Papers.arxiv_1406_1979
