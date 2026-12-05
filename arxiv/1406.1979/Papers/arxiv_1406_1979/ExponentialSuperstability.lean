module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Sadeghi, "Cauchy's Equations and Ulam's
   Problem", arXiv:1406.1979v1, https://arxiv.org/abs/1406.1979v1. Original paper copyright (c) 2014
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.EMetricSpace.DiazMargolis
public import PaperLib.Topology.EMetricSpace.WeightedFunctionSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_1406_1979.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 2: Superstability of the Cauchy Exponential Functional Equation

Formalizes Section 2 of `arXiv:1406.1979v1`:

- Contraction proof of Baker's theorem (Theorem 1.8, Section 2 proof):
  `baker_eq_mul_of_unbounded`, `baker_superstable_sharp`, `baker_proof_via_contraction`.
- Theorem 2.3 and Corollaries 2.4–2.6:
  `thm_3_3_pexider_exp_hur`, `cor_897_counterexample`, `cor_897_repair`, `cor_912_exp_superstab`,
  `cor_homo3_counterexample`, `cor_homo3_repair`.
- Theorem 2.7 and Corollaries 2.8–2.9:
  `thm_3_10_banach_alg_hur`, `cor_1014_repair`, `cor_homo4_repair`.
- Theorem 2.10 and Corollaries 2.11–2.12:
  `thm_3_12_counterexample`, `thm_3_12_pexider_banach_alg`,
  `cor_homo5_counterexample`, `cor_q0_1_repair`, `cor_homo5_sharp_stability`, `cor_homo5_repair`.
- Theorem 2.13 (Czerwik's homogeneous stability theorem):
  `czerwik_homogeneous_stability`.

## Formalization notes

- Corollaries 2.4, 2.5, 2.6, 2.8, and 2.9 omit the standing stability inequality
  `‖f(x * y) - g x * f y‖ ≤ ψ x y`, and Corollaries 2.6 and 2.9 omit an identity element when
  writing `f(1)`. Moreover, unboundedness of `f(N_{f,ψ})` or `g(N_{g,ψ})` does not force
  `⨅ a ∈ N, ψ a y / (‖g a‖ - 1) = 0` when `ψ a y` grows with `a` (`cor_897_counterexample`,
  `cor_homo3_counterexample`).
- Theorem 2.10 assumes only `g x₀ = 1` without requiring `x₀` to act as
  an identity (`∀ y, x₀ * y = y`), which fails on `(Multiplicative ℕ, *)` with `x₀ = ofAdd 1`
  (`thm_3_12_counterexample`).
- Corollaries 2.11 and 2.12 assert `f = h` when `ψ ≡ ε > 0` and `g`
  is unbounded, overlooking that `ψ̃(a, y) / (|g a| - 1) ≥ ε` (`cor_homo5_counterexample`);
  `h` is exact and `‖f y - h y‖ ≤ ε` (`cor_homo5_sharp_stability`).
- Theorem 2.13 (Czerwik's theorem) prints `h : ℝ × E → ℝ⁺` instead of `h : ℝ → V → ℝ⁺`.
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Function Set
open scoped NNReal ENNReal Topology

section ContractionCore

private lemma iterate_mul_assoc_left {S : Type*} [Semigroup S] (a x y : S) (n : ℕ) :
    (fun z : S ↦ a * z)^[n] (x * y) = (fun z : S ↦ a * z)^[n] x * y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, mul_assoc]

private lemma iterate_mul_assoc_right {S : Type*} [Semigroup S] (a x y : S) (n : ℕ) :
    (fun z : S ↦ z * a)^[n] (x * y) = x * (fun z : S ↦ z * a)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, mul_assoc]

private lemma iterate_smul_fixedPoint {S B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (σ : S → S) (c : ℂ) (hc : 1 < ‖c‖) (w : S → ℝ≥0)
    (hw : ∀ y : S, w (σ y) ≤ w y) (f : S → B)
    (hf : ∀ y : S, ‖f (σ y) - c • f y‖ ≤ (w y : ℝ)) :
    ∃ T : S → B, (∀ y : S, T (σ y) = c • T y) ∧
      (∀ y : S, Tendsto (fun n : ℕ ↦ (c⁻¹) ^ n • f (σ^[n] y)) atTop (𝓝 (T y))) ∧
      (∀ y : S, ‖f y - T y‖ ≤ (w y : ℝ) / (‖c‖ - 1)) ∧
      (∀ T' : S → B, (∀ y : S, T' (σ y) = c • T' y) →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ y : S, ‖f y - T' y‖ ≤ M * (w y : ℝ)) → T' = T) := by
  have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hc_nn : (1 : ℝ≥0) < ‖c‖₊ := by exact_mod_cast hc
  let L : ℝ≥0 := ‖c‖₊⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (zero_lt_one.trans hc_nn)
  have hL_lt : L < 1 := inv_lt_one_of_one_lt₀ hc_nn
  have hL_coe : (L : ℝ) = ‖c‖⁻¹ := by simp [L, NNReal.coe_inv, coe_nnNorm]
  let J : WeightedFunctionSpace w B → WeightedFunctionSpace w B :=
    fun u ↦ WeightedFunctionSpace.ofFun (fun y ↦ c⁻¹ • u (σ y))
  have hJ_apply : ∀ u y, J u y = c⁻¹ • u (σ y) := fun _ _ ↦ rfl
  have hJ_iter : ∀ (n : ℕ) (u : WeightedFunctionSpace w B) (y : S),
      (J^[n] u) y = (c⁻¹) ^ n • u (σ^[n] y) := by
    intro n u y
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', hJ_apply, ih (σ y), ← mul_smul, ← pow_succ', iterate_succ_apply]
  have hJ : ContractingWith L J := by
    refine ⟨hL_lt, fun u v ↦ ?_⟩
    by_cases huv : edist u v = ⊤
    · rw [huv, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hL_pos.ne')]; exact le_top
    · let C : ℝ≥0 := (edist u v).toNNReal
      have hC := WeightedFunctionSpace.edist_le_coe_iff_norm.mp (ENNReal.coe_toNNReal huv).ge
      have hle : edist (J u) (J v) ≤ ((L * C : ℝ≥0) : ℝ≥0∞) :=
        WeightedFunctionSpace.edist_le_coe_iff_norm.mpr fun y ↦ calc
          ‖J u y - J v y‖ = ‖c‖⁻¹ * ‖u (σ y) - v (σ y)‖ := by
            rw [hJ_apply, hJ_apply, ← smul_sub, norm_smul, norm_inv]
          _ ≤ (L : ℝ) * ((C : ℝ) * (w (σ y) : ℝ)) := by
            rw [hL_coe]; exact mul_le_mul_of_nonneg_left (hC (σ y)) (by positivity)
          _ ≤ (L : ℝ) * ((C : ℝ) * (w y : ℝ)) := by
            gcongr; exact NNReal.coe_le_coe.mpr (hw y)
          _ = ((L * C : ℝ≥0) : ℝ) * (w y : ℝ) := by rw [NNReal.coe_mul, mul_assoc]
      rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal huv] at hle
  let f₀ : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun f
  have hfJ : edist (J f₀) f₀ ≤ (L : ℝ≥0∞) :=
    WeightedFunctionSpace.edist_le_coe_iff_norm.mpr fun y ↦ calc
      ‖J f₀ y - f₀ y‖ = ‖c⁻¹ • (f (σ y) - c • f y)‖ := by
        rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, smul_sub, inv_smul_smul₀ hc_ne]
      _ = (L : ℝ) * ‖f (σ y) - c • f y‖ := by rw [norm_smul, norm_inv, hL_coe]
      _ ≤ (L : ℝ) * (w y : ℝ) := mul_le_mul_of_nonneg_left (hf y) (NNReal.coe_nonneg L)
  obtain ⟨yStar, _, hy_fix, hy_lim, hy_err, _, hy_uniq⟩ := hJ.exists_fixedPoint_of_edist_le hfJ
  have h1L : (1 : ℝ≥0) - L ≠ 0 := (tsub_pos_iff_lt.mpr hL_lt).ne'
  have hdiv : (L : ℝ) / (1 - (L : ℝ)) = 1 / (‖c‖ - 1) := by
    rw [hL_coe]; have h1 : ‖c‖ ≠ 0 := hc_pos.ne'; have h2 : ‖c‖ - 1 ≠ 0 := (sub_pos.mpr hc).ne'
    field_simp [h1, h2]
  have hy_coe_err : edist f₀ yStar ≤ ((L / (1 - L) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div h1L, ENNReal.coe_sub, ENNReal.coe_one]; exact hy_err
  refine ⟨⇑yStar, ?_, ?_, ?_, ?_⟩
  · intro y; have hy := DFunLike.congr_fun hy_fix.eq y
    rw [hJ_apply] at hy; rw [← hy, smul_inv_smul₀ hc_ne]
  · intro y
    refine (WeightedFunctionSpace.tendsto_apply hy_lim y).congr fun n ↦ ?_
    have h := hJ_iter n f₀ y; simpa only [f₀, WeightedFunctionSpace.coe_ofFun] using h
  · intro y
    have hpt := WeightedFunctionSpace.edist_le_coe_iff_norm.mp hy_coe_err y
    rw [WeightedFunctionSpace.coe_ofFun, NNReal.coe_div, NNReal.coe_sub hL_lt.le,
      NNReal.coe_one, hdiv] at hpt
    rwa [mul_comm, ← div_eq_mul_one_div] at hpt
  · intro T' hT'_eq ⟨M, hM, hT'_bd⟩
    let u' : WeightedFunctionSpace w B := WeightedFunctionSpace.ofFun T'
    have hu'_dist : edist f₀ u' < ⊤ := WeightedFunctionSpace.edist_lt_top_iff_norm.mpr
      ⟨M, hM, fun y ↦ by simpa only [f₀, u', WeightedFunctionSpace.coe_ofFun] using hT'_bd y⟩
    have hu'_fix : IsFixedPt J u' := DFunLike.ext _ _ fun y ↦ by
      rw [hJ_apply, WeightedFunctionSpace.coe_ofFun, hT'_eq y, inv_smul_smul₀ hc_ne]
    exact congrArg DFunLike.coe (hy_uniq u' hu'_dist hu'_fix)

end ContractionCore

section BakerProof

private lemma baker_unbounded_of_exists_gt {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε)
    {f : S → ℂ} (hf : ∀ x y : S, dist (f (x * y)) (f x * f y) ≤ ε)
    {x₀ : S} (hx₀ : (1 + Real.sqrt (1 + 4 * ε)) / 2 < ‖f x₀‖) :
    ∀ M : ℝ, ∃ x : S, M < ‖f x‖ := by
  let r : ℝ := (1 + Real.sqrt (1 + 4 * ε)) / 2
  have hsq : Real.sqrt (1 + 4 * ε) ^ 2 = 1 + 4 * ε := Real.sq_sqrt (by linarith)
  have hr_sq : r ^ 2 - r = ε := by
    have h1 : (1 + Real.sqrt (1 + 4 * ε)) ^ 2 = 1 + 2 * Real.sqrt (1 + 4 * ε) + (1 + 4 * ε) := by
      nlinarith [hsq]
    dsimp [r]; linarith
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * ε) :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < 1 + 4 * ε)
  have hr_gt : 1 < r := by dsimp [r]; linarith
  let δ : ℝ := ‖f x₀‖ - r
  have hδ : 0 < δ := sub_pos.mpr hx₀
  let seq : ℕ → S := fun n ↦ (fun x : S ↦ x * x)^[n] x₀
  have hgrow : ∀ n : ℕ, r + (2 : ℝ) ^ n * δ ≤ ‖f (seq n)‖ := by
    intro n; induction n with
    | zero => simp only [seq, iterate_zero, id_eq, pow_zero, one_mul]; dsimp [δ]; linarith
    | succ n ih =>
      have hseq : seq (n + 1) = seq n * seq n := iterate_succ_apply' _ n x₀
      have htri := hf (seq n) (seq n); rw [dist_eq_norm] at htri
      have hsub : ‖f (seq n)‖ ^ 2 - ‖f (seq (n + 1))‖ ≤ ε := calc
        ‖f (seq n)‖ ^ 2 - ‖f (seq (n + 1))‖ = ‖f (seq n) * f (seq n)‖ - ‖f (seq (n + 1))‖ := by
          rw [norm_mul, sq]
        _ ≤ ‖f (seq n) * f (seq n) - f (seq (n + 1))‖ := norm_sub_norm_le _ _
        _ = ‖f (seq (n + 1)) - f (seq n) * f (seq n)‖ := norm_sub_rev _ _
        _ ≤ ε := by rw [hseq]; exact htri
      have hpos : 0 ≤ (2 : ℝ) ^ n * δ := by positivity
      have hsq_ge : (r + (2 : ℝ) ^ n * δ) ^ 2 ≤ ‖f (seq n)‖ ^ 2 := by nlinarith
      have hstep : r + (2 : ℝ) ^ (n + 1) * δ ≤ (r + (2 : ℝ) ^ n * δ) ^ 2 - ε := by
        have h2 : (2 : ℝ) ^ (n + 1) * δ = 2 * ((2 : ℝ) ^ n * δ) := by ring
        nlinarith [hr_sq, hr_gt, hpos]
      linarith
  intro M; obtain ⟨N, hN⟩ := exists_nat_gt ((M - r) / δ)
  have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hM : M - r < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  exact ⟨seq N, (by nlinarith : M < r + (2 : ℝ) ^ N * δ).trans_le (hgrow N)⟩

/-- Unbounded-function step of Sadeghi's contraction proof of Baker's theorem: on any
semigroup `S`, every unbounded function `f : S → ℂ` satisfying `‖f(x * y) - f x * f y‖ ≤ ε`
for all `x, y ∈ S` (`0 < ε`) is exactly exponential. -/
theorem baker_eq_mul_of_unbounded {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε)
    {f : S → ℂ} (hf : ∀ x y : S, dist (f (x * y)) (f x * f y) ≤ ε)
    (hunb : ∀ M : ℝ, ∃ x : S, M < ‖f x‖) :
    (cauchyMulEq S ℂ).IsSolution f := by
  obtain ⟨a, ha⟩ := hunb 1
  let σ : S → S := fun y ↦ a * y
  let w : S → ℝ≥0 := fun _ ↦ Real.toNNReal ε
  have hw_coe : (Real.toNNReal ε : ℝ) = ε := Real.coe_toNNReal ε hε.le
  obtain ⟨T, -, hlim, herr, -⟩ := iterate_smul_fixedPoint σ (f a) ha w (fun _ ↦ le_rfl) f
    (fun y ↦ by simpa only [σ, w, hw_coe, smul_eq_mul, ← dist_eq_norm] using hf a y)
  have hTf : ∀ x y : S, T (x * y) = T x * f y := fun x y ↦ by
    have hstep : ∀ n : ℕ, ‖((f a)⁻¹) ^ n * f (σ^[n] (x * y)) -
        (((f a)⁻¹) ^ n * f (σ^[n] x)) * f y‖ ≤ ε * ‖f a‖⁻¹ ^ n := fun n ↦ by
      rw [show ((f a)⁻¹) ^ n * f (σ^[n] (x * y)) - (((f a)⁻¹) ^ n * f (σ^[n] x)) * f y =
          ((f a)⁻¹) ^ n * (f (σ^[n] x * y) - f (σ^[n] x) * f y) by
          rw [iterate_mul_assoc_left a x y n]; ring,
        norm_mul, norm_pow, norm_inv, mul_comm (‖f a‖⁻¹ ^ n)]
      exact mul_le_mul_of_nonneg_right (by simpa only [← dist_eq_norm] using hf (σ^[n] x) y)
        (by positivity)
    have ht_lhs : Tendsto (fun n : ℕ ↦ ‖((f a)⁻¹) ^ n * f (σ^[n] (x * y)) -
        (((f a)⁻¹) ^ n * f (σ^[n] x)) * f y‖) atTop (𝓝 ‖T (x * y) - T x * f y‖) :=
      (((hlim (x * y)).sub ((hlim x).mul_const (f y))).norm).congr fun n ↦ by simp
    have ht_rhs : Tendsto (fun n : ℕ ↦ ε * ‖f a‖⁻¹ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hstep)))
  have hT_ne : ∃ x : S, T x ≠ 0 := by
    by_contra hzero; push Not at hzero
    obtain ⟨x, hx⟩ := hunb (ε / (‖f a‖ - 1))
    have hx_le := herr x; rw [hzero x, sub_zero, hw_coe] at hx_le; linarith
  obtain ⟨x₀, hx₀⟩ := hT_ne
  rw [cauchyMulEq_isSolution_iff]; intro y z
  have hprod : T x₀ * (f (y * z) - f y * f z) = 0 := by
    have h1 : T (x₀ * (y * z)) = T x₀ * f (y * z) := hTf x₀ (y * z)
    have h2 : T ((x₀ * y) * z) = T x₀ * f y * f z := by rw [hTf (x₀ * y) z, hTf x₀ y]
    rw [mul_assoc, mul_assoc] at h2; rw [mul_sub, ← h1, ← h2, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hx₀)

/-- Sharp form of Baker's superstability theorem proved via contraction on weighted function
spaces, yielding the tight bound `(1 + √(1 + 4ε)) / 2`. -/
theorem baker_superstable_sharp {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε) :
    IsSuperstable (0 : ℂ) (cauchyMulEq S ℂ) (fun _ _ ↦ ε)
      (fun _ ↦ (1 + Real.sqrt (1 + 4 * ε)) / 2) := by
  rw [isSuperstable_iff]; intro f hf
  simp only [cauchyMulEq_lhs, cauchyMulEq_rhs] at hf
  by_cases hbd : ∀ x : S, dist (f x) 0 ≤ (1 + Real.sqrt (1 + 4 * ε)) / 2
  · exact Or.inr hbd
  · push Not at hbd; obtain ⟨x₀, hx₀⟩ := hbd; rw [dist_zero_right] at hx₀
    exact Or.inl (baker_eq_mul_of_unbounded hε hf (baker_unbounded_of_exists_gt hε hf hx₀))

/-- Contraction proof of Baker's superstability theorem (`b1`): for every `ε > 0`, the Cauchy
exponential equation `f (x * y) = f x * f y` on any semigroup `S` is superstable on `(S, ℂ)`
with controls `(ε, 1 + √(1 + 4ε) / 2)`. -/
theorem baker_proof_via_contraction {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε) :
    IsSuperstable (0 : ℂ) (cauchyMulEq S ℂ) (fun _ _ ↦ ε)
      (fun _ ↦ 1 + Real.sqrt (1 + 4 * ε) / 2) := by
  rw [isSuperstable_iff]; intro f hf
  rcases (isSuperstable_iff _ _ _ _).mp (baker_superstable_sharp (S := S) hε) f hf with
    hsol | hbd
  · exact Or.inl hsol
  · exact Or.inr fun x ↦ (hbd x).trans (by linarith)

end BakerProof

section PexiderBanachSpace

private lemma psi_iterate_right_le {S : Type*} [Mul S] (ψ : S → S → ℝ) {a : S}
    (hdec : ∀ x y : S, ψ x (y * a) ≤ ψ x y) (n : ℕ) (x y : S) :
    ψ x ((fun z : S ↦ z * a)^[n] y) ≤ ψ x y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply]; exact (ih (y * a)).trans (hdec x y)

private lemma pexider_core {S B : Type*} [CommSemigroup S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (g₀ : S → ℂ) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet g₀ ψ).Nonempty)
    (f : S → B) (hf : ∀ a ∈ superstabSet g₀ ψ, ∀ y : S, ‖f (y * a) - g₀ a • f y‖ ≤ ψ a y) :
    ∃ T : S → B,
      (∀ a ∈ superstabSet g₀ ψ, ∀ y : S,
        Tendsto (fun n : ℕ ↦ (g₀ a)⁻¹ ^ n • f ((fun z : S ↦ z * a)^[n] y)) atTop (𝓝 (T y))) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet g₀ ψ}, ψ a.1 y / (‖g₀ a.1‖ - 1)) ∧
      (∀ T' : S → B, (∀ a ∈ superstabSet g₀ ψ, ∀ y : S, T' (y * a) = g₀ a • T' y) →
        (∃ a ∈ superstabSet g₀ ψ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : S, ‖f y - T' y‖ ≤ M * ψ a y) →
        T' = T) := by
  have : Nonempty {a : S // a ∈ superstabSet g₀ ψ} := hne.to_subtype
  have hTa : ∀ a : {a : S // a ∈ superstabSet g₀ ψ},
      ∃ Ta : S → B, (∀ y : S, Ta (y * a.1) = g₀ a.1 • Ta y) ∧
        (∀ y : S, Tendsto (fun n : ℕ ↦ (g₀ a.1)⁻¹ ^ n • f ((fun z : S ↦ z * a.1)^[n] y))
          atTop (𝓝 (Ta y))) ∧
        (∀ y : S, ‖f y - Ta y‖ ≤ ψ a.1 y / (‖g₀ a.1‖ - 1)) ∧
        (∀ T' : S → B, (∀ y : S, T' (y * a.1) = g₀ a.1 • T' y) →
          (∃ M : ℝ, 0 ≤ M ∧ ∀ y : S, ‖f y - T' y‖ ≤ M * ψ a.1 y) → T' = Ta) := by
    intro a
    obtain ⟨ha1, hadec⟩ := (mem_superstabSet_iff).mp a.2
    let w : S → ℝ≥0 := fun y ↦ Real.toNNReal (ψ a.1 y)
    have hw_coe : ∀ y : S, (w y : ℝ) = ψ a.1 y := fun y ↦ Real.coe_toNNReal _ (hψ a.1 y)
    obtain ⟨Ta, hfix, hlim, herr, huniq⟩ := iterate_smul_fixedPoint (fun y ↦ y * a.1) (g₀ a.1)
      ha1 w (fun y ↦ Real.toNNReal_le_toNNReal (hadec a.1 y)) f
      (fun y ↦ by rw [hw_coe]; exact hf a.1 a.2 y)
    exact ⟨Ta, hfix, hlim, fun y ↦ by simpa only [hw_coe] using herr y,
      fun T' hT'_fix ⟨M, hM, hT'_bd⟩ ↦ huniq T' hT'_fix ⟨M, hM, fun y ↦ by
        simpa only [hw_coe] using hT'_bd y⟩⟩
  choose Ta hTa_fix hTa_lim hTa_err hTa_uniq using hTa
  have hstep_bound : ∀ (a : {a : S // a ∈ superstabSet g₀ ψ}) (y : S) (n : ℕ),
      ‖(g₀ a.1)⁻¹ ^ n • f ((fun z : S ↦ z * a.1)^[n] y) - f y‖ ≤
        ψ a.1 y / (‖g₀ a.1‖ - 1) := by
    intro a y n
    obtain ⟨ha1, hadec⟩ := (mem_superstabSet_iff).mp a.2
    have hden : 0 < ‖g₀ a.1‖ - 1 := sub_pos.mpr ha1
    have hga_ne : g₀ a.1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha1)
    have h_iter : ∀ m : ℕ, ‖f ((fun z : S ↦ z * a.1)^[m] y) - g₀ a.1 ^ m • f y‖ ≤
        ψ a.1 y * (‖g₀ a.1‖ ^ m - 1) / (‖g₀ a.1‖ - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        have hdecomp : f ((fun z : S ↦ z * a.1)^[m + 1] y) - g₀ a.1 ^ (m + 1) • f y =
            (f ((fun z : S ↦ z * a.1)^[m] y * a.1) -
              g₀ a.1 • f ((fun z : S ↦ z * a.1)^[m] y)) +
              g₀ a.1 • (f ((fun z : S ↦ z * a.1)^[m] y) - g₀ a.1 ^ m • f y) := by
          rw [iterate_succ_apply', pow_succ', mul_smul, smul_sub, sub_add_sub_cancel]
        rw [hdecomp]
        have h1 : ‖f ((fun z : S ↦ z * a.1)^[m] y * a.1) -
            g₀ a.1 • f ((fun z : S ↦ z * a.1)^[m] y)‖ ≤ ψ a.1 y :=
          (hf a.1 a.2 _).trans (psi_iterate_right_le ψ hadec m a.1 y)
        have h2 : ‖g₀ a.1 • (f ((fun z : S ↦ z * a.1)^[m] y) - g₀ a.1 ^ m • f y)‖ ≤
            ‖g₀ a.1‖ * (ψ a.1 y * (‖g₀ a.1‖ ^ m - 1) / (‖g₀ a.1‖ - 1)) := by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left ihm (norm_nonneg _)
        refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
        have hden_ne : ‖g₀ a.1‖ - 1 ≠ 0 := hden.ne'; field_simp [hden_ne]; ring
    have hcancel : (g₀ a.1)⁻¹ ^ n • f ((fun z : S ↦ z * a.1)^[n] y) - f y =
        (g₀ a.1)⁻¹ ^ n • (f ((fun z : S ↦ z * a.1)^[n] y) - g₀ a.1 ^ n • f y) := by
      rw [smul_sub, ← mul_smul, ← mul_pow, inv_mul_cancel₀ hga_ne, one_pow, one_smul]
    rw [hcancel, norm_smul, norm_pow, norm_inv]
    calc
      ‖g₀ a.1‖⁻¹ ^ n * ‖f ((fun z : S ↦ z * a.1)^[n] y) - g₀ a.1 ^ n • f y‖ ≤
          ‖g₀ a.1‖⁻¹ ^ n * (ψ a.1 y * (‖g₀ a.1‖ ^ n - 1) / (‖g₀ a.1‖ - 1)) :=
        mul_le_mul_of_nonneg_left (h_iter n) (by positivity)
      _ ≤ ‖g₀ a.1‖⁻¹ ^ n * (ψ a.1 y * ‖g₀ a.1‖ ^ n / (‖g₀ a.1‖ - 1)) := by
        gcongr
        · exact hψ a.1 y
        · exact sub_le_self _ zero_le_one
      _ = ψ a.1 y / (‖g₀ a.1‖ - 1) := by
        have hpow_ne : ‖g₀ a.1‖ ^ n ≠ 0 := pow_ne_zero n (zero_lt_one.trans ha1).ne'
        rw [inv_pow]; field_simp [hpow_ne]
  have hagree : ∀ (a b : {a : S // a ∈ superstabSet g₀ ψ}), Ta a = Ta b := by
    intro a b; ext y
    obtain ⟨ha1, hadec⟩ := (mem_superstabSet_iff).mp a.2
    obtain ⟨hb1, hbdec⟩ := (mem_superstabSet_iff).mp b.2
    have hcomm_r : ∀ (c d : S) (m : ℕ) (w : S),
        (fun z : S ↦ z * c)^[m] (w * d) = (fun z : S ↦ z * c)^[m] w * d := fun c d m w ↦ by
      induction m generalizing w with
      | zero => rfl
      | succ m ihm => rw [iterate_succ_apply, iterate_succ_apply, mul_right_comm, ihm]
    have hcomm : ∀ n : ℕ, (fun z : S ↦ z * a.1)^[n] ((fun z : S ↦ z * b.1)^[n] y) =
        (fun z : S ↦ z * b.1)^[n] ((fun z : S ↦ z * a.1)^[n] y) := by
      intro n; induction n generalizing y with
      | zero => rfl
      | succ n ihn => calc
        (fun z : S ↦ z * a.1)^[n + 1] ((fun z : S ↦ z * b.1)^[n + 1] y) =
            (fun z : S ↦ z * a.1)^[n] ((fun z : S ↦ z * b.1)^[n] y * b.1) * a.1 := by
          rw [iterate_succ_apply' (fun z ↦ z * a.1), iterate_succ_apply' (fun z ↦ z * b.1)]
        _ = ((fun z : S ↦ z * a.1)^[n] ((fun z : S ↦ z * b.1)^[n] y) * b.1) * a.1 := by
          rw [hcomm_r]
        _ = ((fun z : S ↦ z * b.1)^[n] ((fun z : S ↦ z * a.1)^[n] y) * a.1) * b.1 := by
          rw [ihn, mul_right_comm]
        _ = (fun z : S ↦ z * b.1)^[n] ((fun z : S ↦ z * a.1)^[n] y * a.1) * b.1 := by
          rw [← hcomm_r]
        _ = (fun z : S ↦ z * b.1)^[n + 1] ((fun z : S ↦ z * a.1)^[n + 1] y) := by
          rw [← iterate_succ_apply' (fun z ↦ z * b.1), ← iterate_succ_apply' (fun z ↦ z * a.1)]
    let u : S → ℕ → B := fun a' n ↦ (g₀ a')⁻¹ ^ n • f ((fun z : S ↦ z * a')^[n] y)
    have hcross : ∀ n : ℕ, ‖u a.1 n - u b.1 n‖ ≤
        (ψ b.1 y / (‖g₀ b.1‖ - 1)) * ‖g₀ a.1‖⁻¹ ^ n +
        (ψ a.1 y / (‖g₀ a.1‖ - 1)) * ‖g₀ b.1‖⁻¹ ^ n := fun n ↦ by
      let yb := (fun z : S ↦ z * b.1)^[n] y
      let ya := (fun z : S ↦ z * a.1)^[n] y
      let mid := (g₀ a.1)⁻¹ ^ n • ((g₀ b.1)⁻¹ ^ n • f ((fun z : S ↦ z * b.1)^[n] ya))
      have hmid : mid =
          (g₀ b.1)⁻¹ ^ n • ((g₀ a.1)⁻¹ ^ n • f ((fun z : S ↦ z * a.1)^[n] yb)) := by
        dsimp [mid, ya, yb]; rw [hcomm n, smul_comm]
      have h1 : ‖u a.1 n - mid‖ ≤ (ψ b.1 y / (‖g₀ b.1‖ - 1)) * ‖g₀ a.1‖⁻¹ ^ n := by
        have heq : u a.1 n - mid =
            (g₀ a.1)⁻¹ ^ n • (f ya - (g₀ b.1)⁻¹ ^ n • f ((fun z : S ↦ z * b.1)^[n] ya)) := by
          dsimp [u, mid, ya]; rw [smul_sub]
        rw [heq, norm_smul, norm_pow, norm_inv, norm_sub_rev, mul_comm (‖g₀ a.1‖⁻¹ ^ n)]
        exact mul_le_mul_of_nonneg_right ((hstep_bound b ya n).trans
          (div_le_div_of_nonneg_right (psi_iterate_right_le ψ hadec n b.1 y)
            (sub_pos.mpr hb1).le)) (by positivity)
      have h2 : ‖mid - u b.1 n‖ ≤ (ψ a.1 y / (‖g₀ a.1‖ - 1)) * ‖g₀ b.1‖⁻¹ ^ n := by
        have heq : mid - u b.1 n =
            (g₀ b.1)⁻¹ ^ n • ((g₀ a.1)⁻¹ ^ n • f ((fun z : S ↦ z * a.1)^[n] yb) - f yb) := by
          rw [hmid]; dsimp [u, yb]; rw [smul_sub]
        rw [heq, norm_smul, norm_pow, norm_inv, mul_comm (‖g₀ b.1‖⁻¹ ^ n)]
        exact mul_le_mul_of_nonneg_right ((hstep_bound a yb n).trans
          (div_le_div_of_nonneg_right (psi_iterate_right_le ψ hbdec n a.1 y)
            (sub_pos.mpr ha1).le)) (by positivity)
      rw [show u a.1 n - u b.1 n = (u a.1 n - mid) + (mid - u b.1 n) by abel]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have ht_lhs : Tendsto (fun n : ℕ ↦ ‖u a.1 n - u b.1 n‖) atTop (𝓝 ‖Ta a y - Ta b y‖) :=
      ((hTa_lim a y).sub (hTa_lim b y)).norm
    have ht_rhs : Tendsto (fun n : ℕ ↦
        (ψ b.1 y / (‖g₀ b.1‖ - 1)) * ‖g₀ a.1‖⁻¹ ^ n +
        (ψ a.1 y / (‖g₀ a.1‖ - 1)) * ‖g₀ b.1‖⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1))).add
        (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hcross)))
  obtain ⟨a₀⟩ := ‹Nonempty {a : S // a ∈ superstabSet g₀ ψ}›
  refine ⟨Ta a₀, fun a ha y ↦ ?_, fun y ↦ le_ciInf fun a ↦ ?_, ?_⟩
  · rw [← hagree ⟨a, ha⟩ a₀]; exact hTa_lim ⟨a, ha⟩ y
  · rw [← hagree a a₀]; exact hTa_err a y
  · rintro T' hT'_eq ⟨a, ha, M, hM, hT'_bd⟩
    rw [← hagree ⟨a, ha⟩ a₀]; exact hTa_uniq ⟨a, ha⟩ T' (hT'_eq a ha) ⟨M, hM, hT'_bd⟩

private theorem pexider_smul_limit {S B : Type*} [CommSemigroup S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (g : S → ℂ) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet g ψ).Nonempty)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x • f y‖ ≤ ψ x y) :
    ∃ T : S → B, (∀ x y : S, T (x * y) = g x • T y) ∧
      (∀ a ∈ superstabSet g ψ, ∀ y : S,
        Tendsto (fun n : ℕ ↦ (g a)⁻¹ ^ n • f ((fun z : S ↦ z * a)^[n] y)) atTop (𝓝 (T y))) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet g ψ}, ψ a.1 y / (‖g a.1‖ - 1)) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) • T z = 0) ∧
      (∀ T' : S → B, (∀ x y : S, T' (x * y) = g x • T' y) →
        (∃ a ∈ superstabSet g ψ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : S, ‖f y - T' y‖ ≤ M * ψ a y) →
        T' = T) := by
  obtain ⟨T, hlim, herr, huniq⟩ := pexider_core g ψ hψ hne f
    (fun a _ y ↦ by rw [mul_comm y a]; exact hf a y)
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀1, ha₀dec⟩ := (mem_superstabSet_iff).mp ha₀
  have hT_eq : ∀ x y : S, T (x * y) = g x • T y := fun x y ↦ by
    have hstep : ∀ n : ℕ, ‖(g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] (x * y)) -
        g x • ((g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y))‖ ≤
        ψ x y * ‖g a₀‖⁻¹ ^ n := fun n ↦ by
      rw [iterate_mul_assoc_right a₀ x y n, smul_comm (g x) ((g a₀)⁻¹ ^ n), ← smul_sub,
        norm_smul, norm_pow, norm_inv, mul_comm (‖g a₀‖⁻¹ ^ n)]
      exact mul_le_mul_of_nonneg_right
        ((hf x _).trans (psi_iterate_right_le ψ ha₀dec n x y)) (by positivity)
    have ht_lhs : Tendsto (fun n : ℕ ↦
        ‖(g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] (x * y)) -
          g x • ((g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y))‖)
        atTop (𝓝 ‖T (x * y) - g x • T y‖) :=
      ((hlim a₀ ha₀ (x * y)).sub (tendsto_const_nhds.smul (hlim a₀ ha₀ y))).norm
    have ht_rhs : Tendsto (fun n : ℕ ↦ ψ x y * ‖g a₀‖⁻¹ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha₀1))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hstep)))
  have hT_33_2 : ∀ x y z : S, (g (x * y) - g x * g y) • T z = 0 := fun x y z ↦ by
    rw [sub_smul, ← hT_eq (x * y) z, mul_assoc, hT_eq x (y * z), hT_eq y z, ← mul_smul, sub_self]
  exact ⟨T, hT_eq, hlim, herr, hT_33_2, fun T' hT'_eq hT'_bd ↦
    huniq T' (fun a _ y ↦ by rw [mul_comm y a]; exact hT'_eq a y) hT'_bd⟩

/-- **Theorem 3.3** (`\label{3.3,33.2}`): for any commutative semigroup `S`, complex Banach space
`B`, function `g : S → ℂ`, and nonnegative control `ψ : S → S → ℝ` with `N_{g, ψ}` nonempty,
every `f : S → B` satisfying `‖f(x * y) - g x • f y‖ ≤ ψ x y` admits a unique exact solution
`T : S → B` of `T(x * y) = g x • T y` within `⨅ a ∈ N_{g,ψ}, ψ a y / (‖g a‖ - 1)` of `f`, and
this `T` satisfies `(g(x * y) - g x * g y) • T z = 0` for all `x, y, z ∈ S`. -/
theorem thm_3_3_pexider_exp_hur {S B : Type*} [CommSemigroup S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (g : S → ℂ) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet g ψ).Nonempty)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x • f y‖ ≤ ψ x y) :
    ∃ T : S → B, (∀ x y : S, T (x * y) = g x • T y) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet g ψ}, ψ a.1 y / (‖g a.1‖ - 1)) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) • T z = 0) ∧
      (∀ T' : S → B, (∀ x y : S, T' (x * y) = g x • T' y) →
        (∀ y : S, ‖f y - T' y‖ ≤
          ⨅ a : {a : S // a ∈ superstabSet g ψ}, ψ a.1 y / (‖g a.1‖ - 1)) →
        T' = T) := by
  obtain ⟨T, hT_eq, -, hT_err, hT_33_2, hT_uniq⟩ := pexider_smul_limit g ψ hψ hne f hf
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀1 : 1 < ‖g a₀‖ := (mem_superstabSet_iff.mp ha₀).1
  refine ⟨T, hT_eq, hT_err, hT_33_2, fun T' hT'_eq hT'_bd ↦ hT_uniq T' hT'_eq ⟨a₀, ha₀, ?_⟩⟩
  refine ⟨1 / (‖g a₀‖ - 1), div_nonneg zero_le_one (sub_pos.mpr ha₀1).le, fun y ↦ ?_⟩
  have hbb : BddBelow (Set.range fun b : {b : S // b ∈ superstabSet g ψ} ↦
      ψ b.1 y / (‖g b.1‖ - 1)) :=
    ⟨0, Set.forall_mem_range.mpr fun b ↦
      div_nonneg (hψ b.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
  have hle := (hT'_bd y).trans (ciInf_le hbb ⟨a₀, ha₀⟩)
  rwa [mul_comm, ← div_eq_mul_one_div]

/-- Natural numbers equipped with constant-zero multiplication `x * y = 0`, forming a commutative
semigroup used to test `N_{f, ψ}` unboundedness claims. -/
@[ext]
structure ZeroMulNat where
  /-- Underlying natural number. -/
  val : ℕ

instance ZeroMulNat.instMul : Mul ZeroMulNat where
  mul _ _ := ⟨0⟩

instance ZeroMulNat.instCommSemigroup : CommSemigroup ZeroMulNat where
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl

/-- Counterexample refuting the literal Section 2 corollary on unbounded `f(N_{f, ψ})`: on
`ZeroMulNat` with `f n = n` and `ψ x y = x * y`, `f` satisfies `‖f(x * y) - f x * f y‖ ≤ ψ x y`
and `f(N_{f, ψ})` is unbounded, yet `f(2 * 2) ≠ f 2 * f 2`. -/
theorem cor_897_counterexample :
    ∃ (f : ZeroMulNat → ℂ) (ψ : ZeroMulNat → ZeroMulNat → ℝ),
      (∀ x y : ZeroMulNat, 0 ≤ ψ x y) ∧
      (∀ x y : ZeroMulNat, dist (f (x * y)) (f x * f y) ≤ ψ x y) ∧
      (superstabSet f ψ).Nonempty ∧
      ¬ BddAbove (norm '' (f '' superstabSet f ψ)) ∧
      ¬ (cauchyMulEq ZeroMulNat ℂ).IsSolution f := by
  let f : ZeroMulNat → ℂ := fun n ↦ (n.val : ℂ)
  let ψ : ZeroMulNat → ZeroMulNat → ℝ := fun x y ↦ (x.val : ℝ) * (y.val : ℝ)
  have hmem : ∀ n : ℕ, 2 ≤ n → (⟨n⟩ : ZeroMulNat) ∈ superstabSet f ψ := fun n hn ↦
    mem_superstabSet_iff.mpr
      ⟨by dsimp [f]; rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < n),
        fun x y ↦ by
          have hmul : y * ⟨n⟩ = ⟨0⟩ := rfl
          rw [hmul]; dsimp [ψ]; simp only [Nat.cast_zero, mul_zero]; positivity⟩
  refine ⟨f, ψ, fun x y ↦ by dsimp [ψ]; positivity, fun x y ↦ ?_, ⟨⟨2⟩, hmem 2 le_rfl⟩, ?_, ?_⟩
  · have hmul : x * y = ⟨0⟩ := rfl
    rw [hmul, dist_eq_norm]; dsimp [f, ψ]
    rw [Nat.cast_zero, zero_sub, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  · intro ⟨M, hM⟩; obtain ⟨N, hN⟩ := exists_nat_gt M
    have hle := hM ⟨f ⟨max N 2⟩, ⟨⟨max N 2⟩, hmem (max N 2) (le_max_right N 2), rfl⟩, rfl⟩
    dsimp [f] at hle; rw [Complex.norm_natCast] at hle
    have hlt : M < ((max N 2 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 2)
    linarith
  · intro hsol; rw [cauchyMulEq_isSolution_iff] at hsol
    have h2 := hsol ⟨2⟩ ⟨2⟩; have hmul : (⟨2⟩ : ZeroMulNat) * ⟨2⟩ = ⟨0⟩ := rfl
    rw [hmul] at h2; dsimp [f] at h2; norm_num at h2

/-- Repaired first corollary of Theorem 3.3: if `‖f(x * y) - f x * f y‖ ≤ ψ x y`,
`N_{f, ψ}` is nonempty, and `⨅ a ∈ N_{f, ψ}, ψ a y / (‖f a‖ - 1) = 0` for all `y ∈ S`, then
`f` is exactly exponential (`f ∈ Z_{ℑ(S, ℂ)}`). -/
theorem cor_897_repair {S : Type*} [CommSemigroup S]
    (f : S → ℂ) (ψ : S → S → ℝ)
    (hf : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ψ x y)
    (hne : (superstabSet f ψ).Nonempty)
    (hinf : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet f ψ}, ψ a.1 y / (‖f a.1‖ - 1)) = 0) :
    f ∈ (cauchyMulEq S ℂ).solutionSet := by
  have hψ : ∀ x y : S, 0 ≤ ψ x y := fun x y ↦ (norm_nonneg _).trans (hf x y)
  obtain ⟨T, hT_eq, hT_err, -, -⟩ := thm_3_3_pexider_exp_hur f ψ hψ hne f
    (fun x y ↦ by simpa only [smul_eq_mul] using hf x y)
  have hfT : f = T := funext fun y ↦ by
    have hle := hT_err y; rw [hinf y] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [TwoVarFuncEq.mem_solutionSet_iff, cauchyMulEq_isSolution_iff]
  intro x y; rw [hfT]; simpa only [smul_eq_mul, ← hfT] using hT_eq x y

/-- Second corollary of Theorem 3.3: if `f : S → ℂ` satisfies `‖f(x * y) - f x * f y‖ ≤ ψ x y`
and there exists `a ∈ N_{f, ψ}` such that either `ψ a y = 0` for all `y` or for some `x₀ ∈ S`
the limit `lim_{n → ∞} f(x₀ * a^{n+1}) / (f a)^{n+1}` exists and is nonzero, then
`f ∈ Z_{ℑ(S, ℂ)}`. -/
theorem cor_912_exp_superstab {S : Type*} [CommSemigroup S]
    (f : S → ℂ) (ψ : S → S → ℝ)
    (hf : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ψ x y)
    {a : S} (ha : a ∈ superstabSet f ψ)
    (hcase : (∀ y : S, ψ a y = 0) ∨
      ∃ x₀ : S, ∃ L : ℂ, L ≠ 0 ∧
        Tendsto (fun n : ℕ ↦ f ((fun z : S ↦ z * a)^[n + 1] x₀) / f a ^ (n + 1))
          atTop (𝓝 L)) :
    f ∈ (cauchyMulEq S ℂ).solutionSet := by
  have hψ : ∀ x y : S, 0 ≤ ψ x y := fun x y ↦ (norm_nonneg _).trans (hf x y)
  obtain ⟨T, hT_eq, hT_lim, hT_err, hT_33_2, -⟩ := pexider_smul_limit f ψ hψ ⟨a, ha⟩ f
    (fun x y ↦ by simpa only [smul_eq_mul] using hf x y)
  rw [TwoVarFuncEq.mem_solutionSet_iff, cauchyMulEq_isSolution_iff]
  rcases hcase with hzero | ⟨x₀, L, hL_ne, hL_lim⟩
  · have hfT : f = T := funext fun y ↦ by
      have hbb : BddBelow (Set.range fun b : {b : S // b ∈ superstabSet f ψ} ↦
          ψ b.1 y / (‖f b.1‖ - 1)) :=
        ⟨0, Set.forall_mem_range.mpr fun b ↦
          div_nonneg (hψ b.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
      have hle := (hT_err y).trans (ciInf_le hbb ⟨a, ha⟩)
      rw [hzero y, zero_div] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    intro x y; rw [hfT]; simpa only [smul_eq_mul, ← hfT] using hT_eq x y
  · have hlim_shift : Tendsto (fun n : ℕ ↦ f ((fun z : S ↦ z * a)^[n + 1] x₀) / f a ^ (n + 1))
        atTop (𝓝 (T x₀)) := by
      have h := (tendsto_add_atTop_iff_nat 1).mpr
        (by simpa only [smul_eq_mul] using hT_lim a ha x₀)
      refine h.congr fun n ↦ ?_; rw [inv_pow, div_eq_inv_mul]
    have hTx₀_ne : T x₀ ≠ 0 := (tendsto_nhds_unique hlim_shift hL_lim) ▸ hL_ne
    intro x y; have h0 := hT_33_2 x y x₀; rw [smul_eq_mul] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hTx₀_ne)

/-- Counterexample to literal Corollary `homo3` on `(ℕ, *)`: with `g n = n`, `f _ = 1`, and
`ψ x _ = x + 1`, `g` is multiplicative, `‖f(x * y) - g x • f y‖ ≤ ψ x y` holds, and `g(N_{g, ψ})`
is unbounded, yet neither `f(x * y) = g x • f y` nor `f x = g x • f 1` holds. -/
theorem cor_homo3_counterexample :
    ∃ (g : ℕ → ℂ) (f : ℕ → ℂ) (ψ : ℕ → ℕ → ℝ),
      (∀ x y : ℕ, 0 ≤ ψ x y) ∧
      (∀ x y : ℕ, ‖f (x * y) - g x • f y‖ ≤ ψ x y) ∧
      (superstabSet g ψ).Nonempty ∧
      ¬ BddAbove (norm '' (g '' superstabSet g ψ)) ∧
      (¬ ∀ x y : ℕ, f (x * y) = g x • f y) ∧
      (¬ ∀ x : ℕ, f x = g x • f 1) := by
  let g : ℕ → ℂ := fun n ↦ (n : ℂ)
  let f : ℕ → ℂ := fun _ ↦ 1
  let ψ : ℕ → ℕ → ℝ := fun x _ ↦ (x : ℝ) + 1
  have hmem : ∀ n : ℕ, 2 ≤ n → n ∈ superstabSet g ψ := fun n hn ↦
    mem_superstabSet_iff.mpr
      ⟨by dsimp [g]; rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < n),
        fun _ _ ↦ le_rfl⟩
  refine ⟨g, f, ψ, fun x _ ↦ by dsimp [ψ]; positivity, fun x y ↦ ?_, ⟨2, hmem 2 le_rfl⟩,
    ?_, ?_, ?_⟩
  · dsimp [f, g, ψ]; rw [mul_one]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, Complex.norm_natCast]; ring)
  · intro ⟨M, hM⟩; obtain ⟨N, hN⟩ := exists_nat_gt M
    have hle := hM ⟨g (max N 2), ⟨max N 2, hmem (max N 2) (le_max_right N 2), rfl⟩, rfl⟩
    dsimp [g] at hle; rw [Complex.norm_natCast] at hle
    have hlt : M < ((max N 2 : ℕ) : ℝ) := hN.trans_le (by exact_mod_cast le_max_left N 2)
    linarith
  · intro h; have h2 := h 2 1; dsimp [f, g] at h2; norm_num at h2
  · intro h; have h2 := h 2; dsimp [f, g] at h2; norm_num at h2

/-- Repaired Corollary `homo3` on a commutative monoid `S`: under `N_{g, ψ}` nonempty and
`⨅ a ∈ N_{g, ψ}, ψ a y / (‖g a‖ - 1) = 0` for all `y`, `f(x * y) = g x • f y` is hyperstable
with control `ψ`, `f x = g x • f 1`, and if `f` is nonzero then `g` is exponential. -/
theorem cor_homo3_repair {S B : Type*} [CommMonoid S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (g : S → ℂ) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet g ψ).Nonempty)
    (hinf : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet g ψ}, ψ a.1 y / (‖g a.1‖ - 1)) = 0)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x • f y‖ ≤ ψ x y) :
    (∀ x y : S, f (x * y) = g x • f y) ∧
      (∀ x : S, f x = g x • f 1) ∧
      ((∃ z : S, f z ≠ 0) → ∀ x y : S, g (x * y) = g x * g y) := by
  obtain ⟨T, hT_eq, hT_err, hT_33_2, -⟩ := thm_3_3_pexider_exp_hur g ψ hψ hne f hf
  have hfT : f = T := funext fun y ↦ by
    have hle := hT_err y; rw [hinf y] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hf_eq : ∀ x y : S, f (x * y) = g x • f y := fun x y ↦ by rw [hfT]; exact hT_eq x y
  refine ⟨hf_eq, fun x ↦ by simpa only [mul_one] using hf_eq x 1, ?_⟩
  rintro ⟨z, hz⟩ x y; have h0 := hT_33_2 x y z; rw [← hfT] at h0
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hz)

end PexiderBanachSpace

section BanachAlgebraStability

private lemma scalarExtract_smul_of_mem_superstabSet {S B : Type*}
    [Mul S] [NormedRing B] [NormedAlgebra ℂ B]
    {g : S → B} {ψ : S → S → ℝ} {a : S} (ha : a ∈ superstabSet (scalarExtract g) ψ) :
    ∀ b : B, g a * b = scalarExtract g a • b := by
  by_cases h0 : (1 : B) = 0
  · have : Subsingleton B := subsingleton_of_zero_eq_one h0.symm
    exact fun _ ↦ Subsingleton.elim _ _
  · have : Nontrivial B := nontrivial_of_ne _ _ h0
    have ha_loc : a ∈ scalarLocus g := by
      by_contra hna
      have hnorm : ‖scalarExtract g a‖ = 1 := by
        rw [scalarExtract_eq_one_of_not_mem hna, norm_one]
      linarith [(mem_superstabSet_iff.mp ha).1]
    have hg_smul : scalarExtract g a • (1 : B) = g a := scalarExtract_smul_one ha_loc
    intro b; rw [← hg_smul, smul_mul_assoc, one_mul]

private lemma pexider_alg_limit {S B : Type*} [CommSemigroup S]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (g : S → B) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet (scalarExtract g) ψ).Nonempty)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ ψ x y) :
    ∃ T : S → B, (∀ x y : S, T (x * y) = g x * T y) ∧
      (∀ a ∈ superstabSet (scalarExtract g) ψ, ∀ y : S,
        Tendsto (fun n : ℕ ↦ (scalarExtract g a)⁻¹ ^ n • f ((fun z : S ↦ z * a)^[n] y))
          atTop (𝓝 (T y))) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
          ψ a.1 y / (‖scalarExtract g a.1‖ - 1)) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) * T z = 0) ∧
      (∀ T' : S → B, (∀ x y : S, T' (x * y) = g x * T' y) →
        (∃ a ∈ superstabSet (scalarExtract g) ψ,
          ∃ M : ℝ, 0 ≤ M ∧ ∀ y : S, ‖f y - T' y‖ ≤ M * ψ a y) →
        T' = T) := by
  obtain ⟨T, hlim, herr, huniq⟩ := pexider_core (scalarExtract g) ψ hψ hne f
    (fun a ha y ↦ by
      rw [mul_comm y a, ← scalarExtract_smul_of_mem_superstabSet ha (f y)]; exact hf a y)
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀1, ha₀dec⟩ := (mem_superstabSet_iff).mp ha₀
  have hT_eq : ∀ x y : S, T (x * y) = g x * T y := fun x y ↦ by
    have hstep : ∀ n : ℕ,
        ‖(scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] (x * y)) -
          g x * ((scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y))‖ ≤
        ψ x y * ‖scalarExtract g a₀‖⁻¹ ^ n := fun n ↦ by
      rw [iterate_mul_assoc_right a₀ x y n, mul_smul_comm ((scalarExtract g a₀)⁻¹ ^ n) (g x),
        ← smul_sub, norm_smul, norm_pow, norm_inv, mul_comm (‖scalarExtract g a₀‖⁻¹ ^ n)]
      exact mul_le_mul_of_nonneg_right
        ((hf x _).trans (psi_iterate_right_le ψ ha₀dec n x y)) (by positivity)
    have ht_lhs : Tendsto (fun n : ℕ ↦
        ‖(scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] (x * y)) -
          g x * ((scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y))‖)
        atTop (𝓝 ‖T (x * y) - g x * T y‖) :=
      ((hlim a₀ ha₀ (x * y)).sub (tendsto_const_nhds.mul (hlim a₀ ha₀ y))).norm
    have ht_rhs : Tendsto (fun n : ℕ ↦ ψ x y * ‖scalarExtract g a₀‖⁻¹ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha₀1))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hstep)))
  have hT_33_2 : ∀ x y z : S, (g (x * y) - g x * g y) * T z = 0 := fun x y z ↦ by
    rw [sub_mul, ← hT_eq (x * y) z, mul_assoc, hT_eq x (y * z), hT_eq y z, ← mul_assoc, sub_self]
  exact ⟨T, hT_eq, hlim, herr, hT_33_2, fun T' hT'_eq hT'_bd ↦ huniq T'
    (fun a ha y ↦ by
      rw [mul_comm y a, ← scalarExtract_smul_of_mem_superstabSet ha (T' y)]; exact hT'_eq a y)
    hT'_bd⟩

/-- **Theorem 3.10** (`\label{3.10,33.2}`): for a commutative semigroup `S`, unital complex Banach
algebra `B`, `g : S → B`, and nonnegative control `ψ : S → S → ℝ` with `N_{ĝ, ψ}` nonempty,
every `f : S → B` satisfying `‖f(x * y) - g x * f y‖ ≤ ψ x y` admits a unique exact solution
`T : S → B` of `T(x * y) = g x * T y` within `⨅ a ∈ N_{ĝ, ψ}, ψ a y / (‖ĝ a‖ - 1)` of `f`,
and `(g(x * y) - g x * g y) * T z = 0` for all `x, y, z ∈ S`. -/
theorem thm_3_10_banach_alg_hur {S B : Type*} [CommSemigroup S]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (g : S → B) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet (scalarExtract g) ψ).Nonempty)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ ψ x y) :
    ∃ T : S → B, (∀ x y : S, T (x * y) = g x * T y) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
          ψ a.1 y / (‖scalarExtract g a.1‖ - 1)) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) * T z = 0) ∧
      (∀ T' : S → B, (∀ x y : S, T' (x * y) = g x * T' y) →
        (∀ y : S, ‖f y - T' y‖ ≤
          ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
            ψ a.1 y / (‖scalarExtract g a.1‖ - 1)) →
        T' = T) := by
  obtain ⟨T, hT_eq, -, hT_err, hT_33_2, hT_uniq⟩ := pexider_alg_limit g ψ hψ hne f hf
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀1 : 1 < ‖scalarExtract g a₀‖ := (mem_superstabSet_iff.mp ha₀).1
  refine ⟨T, hT_eq, hT_err, hT_33_2, fun T' hT'_eq hT'_bd ↦ hT_uniq T' hT'_eq ⟨a₀, ha₀, ?_⟩⟩
  refine ⟨1 / (‖scalarExtract g a₀‖ - 1), div_nonneg zero_le_one (sub_pos.mpr ha₀1).le,
    fun y ↦ ?_⟩
  have hbb : BddBelow (Set.range fun b : {b : S // b ∈ superstabSet (scalarExtract g) ψ} ↦
      ψ b.1 y / (‖scalarExtract g b.1‖ - 1)) :=
    ⟨0, Set.forall_mem_range.mpr fun b ↦
      div_nonneg (hψ b.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
  have hle := (hT'_bd y).trans (ciInf_le hbb ⟨a₀, ha₀⟩)
  rwa [mul_comm, ← div_eq_mul_one_div]

/-- Repaired first corollary of Theorem 3.10: in a unital complex Banach algebra `B`, if
`‖f(x * y) - f x * f y‖ ≤ ψ x y`, `N_{f̂, ψ}` is nonempty, and
`⨅ a ∈ N_{f̂, ψ}, ψ a y / (‖f̂ a‖ - 1) = 0` for all `y ∈ S`, then `f ∈ Z_{ℑ(S, B)}`. -/
theorem cor_1014_repair {S B : Type*} [CommSemigroup S]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f : S → B) (ψ : S → S → ℝ)
    (hf : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ψ x y)
    (hne : (superstabSet (scalarExtract f) ψ).Nonempty)
    (hinf : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet (scalarExtract f) ψ},
        ψ a.1 y / (‖scalarExtract f a.1‖ - 1)) = 0) :
    f ∈ (cauchyMulEq S B).solutionSet := by
  have hψ : ∀ x y : S, 0 ≤ ψ x y := fun x y ↦ (norm_nonneg _).trans (hf x y)
  obtain ⟨T, hT_eq, hT_err, -, -⟩ := thm_3_10_banach_alg_hur f ψ hψ hne f hf
  have hfT : f = T := funext fun y ↦ by
    have hle := hT_err y; rw [hinf y] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [TwoVarFuncEq.mem_solutionSet_iff, cauchyMulEq_isSolution_iff]
  intro x y; rw [hfT]; simpa only [← hfT] using hT_eq x y

/-- Repaired Corollary `homo4` in a unital complex Banach algebra `B` over a commutative monoid
`S`: if `N_{ĝ, ψ}` is nonempty and `⨅ a ∈ N_{ĝ, ψ}, ψ a y / (‖ĝ a‖ - 1) = 0` for all `y`, then
any `f` satisfying `‖f(x * y) - g x * f y‖ ≤ ψ x y` satisfies `f(x * y) = g x * f y`,
`f x = g x * f 1`, and `(g(x * y) - g x * g y) * f z = 0`. -/
theorem cor_homo4_repair {S B : Type*} [CommMonoid S]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (g : S → B) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hne : (superstabSet (scalarExtract g) ψ).Nonempty)
    (hinf : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
        ψ a.1 y / (‖scalarExtract g a.1‖ - 1)) = 0)
    (f : S → B) (hf : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ ψ x y) :
    (∀ x y : S, f (x * y) = g x * f y) ∧
      (∀ x : S, f x = g x * f 1) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) * f z = 0) := by
  obtain ⟨T, hT_eq, hT_err, hT_33_2, -⟩ := thm_3_10_banach_alg_hur g ψ hψ hne f hf
  have hfT : f = T := funext fun y ↦ by
    have hle := hT_err y; rw [hinf y] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hf_eq : ∀ x y : S, f (x * y) = g x * f y := fun x y ↦ by rw [hfT]; exact hT_eq x y
  refine ⟨hf_eq, fun x ↦ by simpa only [mul_one] using hf_eq x 1, fun x y z ↦ ?_⟩
  rw [hfT]; exact hT_33_2 x y z

end BanachAlgebraStability

section PexiderThreeMaps

private lemma scalarExtract_complex {S : Type*} (g : S → ℂ) : scalarExtract g = g := by
  ext a; exact scalarExtract_eq_of_smul_one (by rw [smul_eq_mul, mul_one])

/-- Counterexample showing Theorem 3.12 needs `x₀` to act as an identity (`∀ y, x₀ * y = y`):
on `Multiplicative ℕ` with `x₀ = Multiplicative.ofAdd 1`, `g n = 2^n / 2`, `h n = 2^n`,
`f n = 2^n / 2`, and `ψ = 0`, we have `g x₀ = 1`, `‖f(x * y) - g x * h y‖ = 0 ≤ ψ x y`, and
`N_{ĝ, ψ}` nonempty, yet no `T` satisfies both error bounds since `f(1) = 1/2 ≠ 1 = h(1)`. -/
theorem thm_3_12_counterexample :
    ∃ (f g h : Multiplicative ℕ → ℂ) (x₀ : Multiplicative ℕ)
      (ψ : Multiplicative ℕ → Multiplicative ℕ → ℝ),
      g x₀ = 1 ∧ (∀ x y, 0 ≤ ψ x y) ∧ (∀ x y, ‖f (x * y) - g x * h y‖ ≤ ψ x y) ∧
      (superstabSet (scalarExtract g) ψ).Nonempty ∧
      ¬ ∃ T : Multiplicative ℕ → ℂ, (∀ x y, T (x * y) = g x * T y) ∧
        (∀ y, ‖f y - T y‖ ≤ ⨅ a : {a // a ∈ superstabSet (scalarExtract g) ψ},
          (ψ a.1 y + ‖g a.1‖ * ψ x₀ y) / (‖scalarExtract g a.1‖ - 1)) ∧
        (∀ y, ‖h y - T y‖ ≤ ⨅ a : {a // a ∈ superstabSet (scalarExtract g) ψ},
          (ψ a.1 y + ψ x₀ (a.1 * y)) / (‖scalarExtract g a.1‖ - 1)) := by
  let x₀ : Multiplicative ℕ := Multiplicative.ofAdd 1
  let g : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd / 2
  let h : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd
  let f : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd / 2
  let ψ : Multiplicative ℕ → Multiplicative ℕ → ℝ := fun _ _ ↦ 0
  have ha2 : Multiplicative.ofAdd 2 ∈ superstabSet (scalarExtract g) ψ := by
    rw [mem_superstabSet_iff, scalarExtract_complex]
    exact ⟨by dsimp [g]; norm_num, fun _ _ ↦ le_rfl⟩
  refine ⟨f, g, h, x₀, ψ, by dsimp [g, x₀]; norm_num, fun _ _ ↦ le_rfl, fun x y ↦ ?_,
    ⟨Multiplicative.ofAdd 2, ha2⟩, ?_⟩
  · dsimp [f, g, h, ψ]; rw [pow_add]
    rw [show (2 : ℂ) ^ x.toAdd * (2 : ℂ) ^ y.toAdd / 2 -
        (2 : ℂ) ^ x.toAdd / 2 * (2 : ℂ) ^ y.toAdd = 0 by ring, norm_zero]
  · rintro ⟨T, -, hTf, hTh⟩
    have h0f := hTf 1; have h0h := hTh 1
    have hinf0 : (⨅ _ : {a // a ∈ superstabSet (scalarExtract g) ψ}, (0 : ℝ)) = 0 := by simp
    simp only [ψ, mul_zero, add_zero, zero_div, hinf0] at h0f h0h
    have hfT : f 1 = T 1 := sub_eq_zero.mp (norm_le_zero_iff.mp h0f)
    have hhT : h 1 = T 1 := sub_eq_zero.mp (norm_le_zero_iff.mp h0h)
    have hfh := hfT.trans hhT.symm
    dsimp [f, h] at hfh; norm_num at hfh

/-- **Theorem 3.12** (`\label{3.12}`): on a commutative semigroup `S` and unital complex Banach
algebra `B` with `[NormOneClass B]`, if `x₀ ∈ S` is an identity (`∀ y, x₀ * y = y`), `g x₀ = 1`,
`‖f(x * y) - g x * h y‖ ≤ ψ x y`, and `N_{ĝ, ψ}` is nonempty, then there exists a unique
`T : S → B` satisfying `T(x * y) = g x * T y` and the `ψ̃`, `ψ̂` error bounds, and
`(g(x * y) - g x * g y) * T z = 0` for all `x, y, z ∈ S`. -/
theorem thm_3_12_pexider_banach_alg {S B : Type*} [CommSemigroup S]
    [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B] [CompleteSpace B]
    (f g h : S → B) (x₀ : S) (hx₀id : ∀ y : S, x₀ * y = y) (hx₀ : g x₀ = 1)
    (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hbound : ∀ x y : S, ‖f (x * y) - g x * h y‖ ≤ ψ x y)
    (hne : (superstabSet (scalarExtract g) ψ).Nonempty) :
    let ψTilde : S → S → ℝ := fun x y ↦ ψ x y + ‖g x‖ * ψ x₀ y
    let ψHat : S → S → ℝ := fun x y ↦ ψ x y + ψ x₀ (x * y)
    ∃ T : S → B, (∀ x y : S, T (x * y) = g x * T y) ∧
      (∀ x y z : S, (g (x * y) - g x * g y) * T z = 0) ∧
      (∀ y : S, ‖f y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
          ψTilde a.1 y / (‖scalarExtract g a.1‖ - 1)) ∧
      (∀ y : S, ‖h y - T y‖ ≤
        ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
          ψHat a.1 y / (‖scalarExtract g a.1‖ - 1)) ∧
      (∀ T' : S → B, (∀ x y : S, T' (x * y) = g x * T' y) →
        (∀ y : S, ‖f y - T' y‖ ≤
          ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
            ψTilde a.1 y / (‖scalarExtract g a.1‖ - 1)) →
        (∀ y : S, ‖h y - T' y‖ ≤
          ⨅ a : {a : S // a ∈ superstabSet (scalarExtract g) ψ},
            ψHat a.1 y / (‖scalarExtract g a.1‖ - 1)) →
        T' = T) := by
  intro ψTilde ψHat
  have : Nonempty {a : S // a ∈ superstabSet (scalarExtract g) ψ} := hne.to_subtype
  have hψTilde_nn : ∀ x y : S, 0 ≤ ψTilde x y := fun x y ↦
    add_nonneg (hψ x y) (mul_nonneg (norm_nonneg _) (hψ x₀ y))
  have hψHat_nn : ∀ x y : S, 0 ≤ ψHat x y := fun x y ↦ add_nonneg (hψ x y) (hψ x₀ (x * y))
  have hfh_y : ∀ y : S, ‖f y - h y‖ ≤ ψ x₀ y := fun y ↦ by
    simpa only [hx₀id y, hx₀, one_mul] using hbound x₀ y
  have hf_eq : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ ψTilde x y := fun x y ↦ by
    rw [show f (x * y) - g x * f y = (f (x * y) - g x * h y) + g x * (h y - f y) by
      rw [mul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add (hbound x y) ((norm_mul_le _ _).trans ?_))
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hfh_y y) (norm_nonneg _)
  have hh_eq : ∀ x y : S, ‖h (x * y) - g x * h y‖ ≤ ψHat x y := fun x y ↦ by
    rw [show h (x * y) - g x * h y = (h (x * y) - f (x * y)) + (f (x * y) - g x * h y) by abel]
    have h1 : ‖h (x * y) - f (x * y)‖ ≤ ‖g x₀‖ * ψ x₀ (x * y) := by
      rw [hx₀, norm_one, one_mul, norm_sub_rev]; exact hfh_y (x * y)
    rw [hx₀, norm_one, one_mul] at h1
    exact ((norm_add_le _ _).trans (add_le_add h1 (hbound x y))).trans_eq (add_comm _ _)
  have hsubTilde : ∀ {a}, a ∈ superstabSet (scalarExtract g) ψ →
      a ∈ superstabSet (scalarExtract g) ψTilde := fun {a} ha ↦ by
    obtain ⟨ha1, hadec⟩ := mem_superstabSet_iff.mp ha
    exact mem_superstabSet_iff.mpr ⟨ha1, fun x y ↦
      add_le_add (hadec x y) (mul_le_mul_of_nonneg_left (hadec x₀ y) (norm_nonneg _))⟩
  have hsubHat : ∀ {a}, a ∈ superstabSet (scalarExtract g) ψ →
      a ∈ superstabSet (scalarExtract g) ψHat := fun {a} ha ↦ by
    obtain ⟨ha1, hadec⟩ := mem_superstabSet_iff.mp ha
    exact mem_superstabSet_iff.mpr ⟨ha1, fun x y ↦
      add_le_add (hadec x y) (by rw [← mul_assoc]; exact hadec x₀ (x * y))⟩
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀1, ha₀dec⟩ := mem_superstabSet_iff.mp ha₀
  obtain ⟨H, hH_eq, hH_lim, hH_err, hH_33_2, hH_uniq⟩ :=
    pexider_alg_limit g ψTilde hψTilde_nn ⟨a₀, hsubTilde ha₀⟩ f hf_eq
  obtain ⟨F, -, hF_lim, hF_err, -, -⟩ :=
    pexider_alg_limit g ψHat hψHat_nn ⟨a₀, hsubHat ha₀⟩ h hh_eq
  have hHF : H = F := funext fun y ↦ by
    have hdiff : ∀ n : ℕ, ‖(scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y) -
        (scalarExtract g a₀)⁻¹ ^ n • h ((fun z : S ↦ z * a₀)^[n] y)‖ ≤
        ψ x₀ y * ‖scalarExtract g a₀‖⁻¹ ^ n := fun n ↦ by
      rw [← smul_sub, norm_smul, norm_pow, norm_inv, mul_comm (‖scalarExtract g a₀‖⁻¹ ^ n)]
      exact mul_le_mul_of_nonneg_right
        ((hfh_y _).trans (psi_iterate_right_le ψ ha₀dec n x₀ y)) (by positivity)
    have ht_lhs : Tendsto (fun n : ℕ ↦
        ‖(scalarExtract g a₀)⁻¹ ^ n • f ((fun z : S ↦ z * a₀)^[n] y) -
          (scalarExtract g a₀)⁻¹ ^ n • h ((fun z : S ↦ z * a₀)^[n] y)‖)
        atTop (𝓝 ‖H y - F y‖) :=
      ((hH_lim a₀ (hsubTilde ha₀) y).sub (hF_lim a₀ (hsubHat ha₀) y)).norm
    have ht_rhs : Tendsto (fun n : ℕ ↦ ψ x₀ y * ‖scalarExtract g a₀‖⁻¹ ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha₀1))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hdiff)))
  refine ⟨H, hH_eq, hH_33_2, ?_, ?_, fun T' hT'_eq hT'_f _ ↦ ?_⟩
  · intro y; refine le_ciInf fun a ↦ (hH_err y).trans ?_
    have hbb : BddBelow
        (Set.range fun b : {b : S // b ∈ superstabSet (scalarExtract g) ψTilde} ↦
          ψTilde b.1 y / (‖scalarExtract g b.1‖ - 1)) :=
      ⟨0, Set.forall_mem_range.mpr fun b ↦
        div_nonneg (hψTilde_nn b.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
    exact ciInf_le hbb ⟨a.1, hsubTilde a.2⟩
  · intro y; rw [hHF]; refine le_ciInf fun a ↦ (hF_err y).trans ?_
    have hbb : BddBelow
        (Set.range fun b : {b : S // b ∈ superstabSet (scalarExtract g) ψHat} ↦
          ψHat b.1 y / (‖scalarExtract g b.1‖ - 1)) :=
      ⟨0, Set.forall_mem_range.mpr fun b ↦
        div_nonneg (hψHat_nn b.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
    exact ciInf_le hbb ⟨a.1, hsubHat a.2⟩
  · refine hH_uniq T' hT'_eq ⟨a₀, hsubTilde ha₀, 1 / (‖scalarExtract g a₀‖ - 1),
      div_nonneg zero_le_one (sub_pos.mpr ha₀1).le, fun y ↦ ?_⟩
    have hbb : BddBelow (Set.range fun a : {a : S // a ∈ superstabSet (scalarExtract g) ψ} ↦
        ψTilde a.1 y / (‖scalarExtract g a.1‖ - 1)) :=
      ⟨0, Set.forall_mem_range.mpr fun a ↦
        div_nonneg (hψTilde_nn a.1 y) (sub_pos.mpr (mem_superstabSet_iff.mp a.2).1).le⟩
    have hle := (hT'_f y).trans (ciInf_le hbb ⟨a₀, ha₀⟩)
    rwa [mul_comm, ← div_eq_mul_one_div]

/-- Counterexample refuting the literal Corollaries `q0.1` and `homo5`: on
`(Multiplicative ℕ, *)` with `g n = 2^n`, `h n = 2^n`, `f n = 2^n + 1`, and `ψ ≡ 1`, we have
`g 1 = 1`, `‖f(x * y) - g x * h y‖ ≤ 1`, and `g(N_{g, ψ})` unbounded, yet
`f(x * y) = g x * h y`, `f = h`, and `f x = f 1 * g x` all fail. -/
theorem cor_homo5_counterexample :
    ∃ (f g h : Multiplicative ℕ → ℂ),
      g 1 = 1 ∧
      (∀ x y : Multiplicative ℕ, ‖f (x * y) - g x * h y‖ ≤ 1) ∧
      (superstabSet g (fun _ _ ↦ 1)).Nonempty ∧
      ¬ BddAbove (norm '' (g '' superstabSet g (fun _ _ ↦ 1))) ∧
      ¬ BddAbove (norm '' Set.range g) ∧
      (¬ ∀ x y : Multiplicative ℕ, f (x * y) = g x * h y) ∧
      f ≠ h ∧
      (¬ ∀ x : Multiplicative ℕ, f x = f 1 * g x) := by
  let g : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd
  let h : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd
  let f : Multiplicative ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n.toAdd + 1
  let ψ : Multiplicative ℕ → Multiplicative ℕ → ℝ := fun _ _ ↦ 1
  have hmem : ∀ n : ℕ, 1 ≤ n → Multiplicative.ofAdd n ∈ superstabSet g ψ := fun n hn ↦
    mem_superstabSet_iff.mpr ⟨by
      dsimp [g]; rw [norm_pow, Complex.norm_ofNat]
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      linarith, fun _ _ ↦ le_rfl⟩
  refine ⟨f, g, h, by dsimp [g]; simp, fun x y ↦ ?_, ⟨Multiplicative.ofAdd 1, hmem 1 le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f, g, h]; rw [pow_add]
    rw [show (2 : ℂ) ^ x.toAdd * (2 : ℂ) ^ y.toAdd + 1 -
        (2 : ℂ) ^ x.toAdd * (2 : ℂ) ^ y.toAdd = 1 by ring, norm_one]
  · intro ⟨M, hM⟩; obtain ⟨N, hN⟩ := exists_nat_gt M
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hle := hM ⟨g (Multiplicative.ofAdd (max N 1)),
      ⟨Multiplicative.ofAdd (max N 1), hmem (max N 1) (le_max_right N 1), rfl⟩, rfl⟩
    dsimp [g] at hle; rw [norm_pow, Complex.norm_ofNat] at hle
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ max N 1 :=
      pow_le_pow_right₀ (by norm_num) (le_max_left N 1)
    linarith
  · intro ⟨M, hM⟩; obtain ⟨N, hN⟩ := exists_nat_gt M
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have hle := hM ⟨g (Multiplicative.ofAdd N), ⟨Multiplicative.ofAdd N, rfl⟩, rfl⟩
    dsimp [g] at hle; rw [norm_pow, Complex.norm_ofNat] at hle; linarith
  · intro heq; have h0 := heq 1 1; dsimp [f, g, h] at h0; norm_num at h0
  · intro heq; have h0 := congrFun heq 1; dsimp [f, h] at h0; norm_num at h0
  · intro heq; have h1 := heq (Multiplicative.ofAdd 1); dsimp [f, g] at h1; norm_num at h1

/-- Repaired Corollary `q0.1` on a commutative monoid `S`: when `g 1 = 1`,
`‖f(x * y) - g x * h y‖ ≤ ψ x y`, `N_{g, ψ}` is nonempty, and both `ψ̃` and `ψ̂` infima vanish
at every `y ∈ S`, then `f(x * y) = g x * h y`, `f = h`, and `f x = f 1 * g x`. -/
theorem cor_q0_1_repair {S : Type*} [CommMonoid S]
    (f g h : S → ℂ) (ψ : S → S → ℝ) (hψ : ∀ x y : S, 0 ≤ ψ x y)
    (hg1 : g 1 = 1)
    (hbound : ∀ x y : S, ‖f (x * y) - g x * h y‖ ≤ ψ x y)
    (hne : (superstabSet g ψ).Nonempty)
    (hinf_f : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet g ψ},
        (ψ a.1 y + ‖g a.1‖ * ψ 1 y) / (‖g a.1‖ - 1)) = 0)
    (hinf_h : ∀ y : S,
      (⨅ a : {a : S // a ∈ superstabSet g ψ},
        (ψ a.1 y + ψ 1 (a.1 * y)) / (‖g a.1‖ - 1)) = 0) :
    (∀ x y : S, f (x * y) = g x * h y) ∧ f = h ∧ (∀ x : S, f x = f 1 * g x) := by
  have : Nonempty {a : S // a ∈ superstabSet g ψ} := hne.to_subtype
  have hne' : (superstabSet (scalarExtract g) ψ).Nonempty := by rwa [scalarExtract_complex]
  obtain ⟨T, hT_eq, -, hT_f, hT_h, -⟩ :=
    thm_3_12_pexider_banach_alg f g h 1 (fun y ↦ one_mul y) hg1 ψ hψ hbound hne'
  dsimp only at hT_f hT_h
  have hbb_f : ∀ y : S, BddBelow
      (Set.range fun a : {a : S // a ∈ superstabSet (scalarExtract g) ψ} ↦
        (ψ a.1 y + ‖g a.1‖ * ψ 1 y) / (‖scalarExtract g a.1‖ - 1)) := fun y ↦
    ⟨0, Set.forall_mem_range.mpr fun a ↦
      div_nonneg (add_nonneg (hψ a.1 y) (mul_nonneg (norm_nonneg _) (hψ 1 y)))
        (sub_pos.mpr (mem_superstabSet_iff.mp a.2).1).le⟩
  have hbb_h : ∀ y : S, BddBelow
      (Set.range fun a : {a : S // a ∈ superstabSet (scalarExtract g) ψ} ↦
        (ψ a.1 y + ψ 1 (a.1 * y)) / (‖scalarExtract g a.1‖ - 1)) := fun y ↦
    ⟨0, Set.forall_mem_range.mpr fun a ↦
      div_nonneg (add_nonneg (hψ a.1 y) (hψ 1 (a.1 * y)))
        (sub_pos.mpr (mem_superstabSet_iff.mp a.2).1).le⟩
  have hfT : f = T := funext fun y ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_forall_pos_le_add fun δ hδ ↦ by
      rw [zero_add]
      have hlt : (⨅ a : {a : S // a ∈ superstabSet g ψ},
          (ψ a.1 y + ‖g a.1‖ * ψ 1 y) / (‖g a.1‖ - 1)) < δ := by rw [hinf_f y]; exact hδ
      obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt hlt
      have ha' : a.1 ∈ superstabSet (scalarExtract g) ψ := by
        simpa only [scalarExtract_complex] using a.2
      have hle := (hT_f y).trans (ciInf_le (hbb_f y) ⟨a.1, ha'⟩)
      dsimp only at hle
      rw [scalarExtract_complex] at hle
      exact hle.trans ha.le))
  have hhT : h = T := funext fun y ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_forall_pos_le_add fun δ hδ ↦ by
      rw [zero_add]
      have hlt : (⨅ a : {a : S // a ∈ superstabSet g ψ},
          (ψ a.1 y + ψ 1 (a.1 * y)) / (‖g a.1‖ - 1)) < δ := by rw [hinf_h y]; exact hδ
      obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt hlt
      have ha' : a.1 ∈ superstabSet (scalarExtract g) ψ := by
        simpa only [scalarExtract_complex] using a.2
      have hle := (hT_h y).trans (ciInf_le (hbb_h y) ⟨a.1, ha'⟩)
      dsimp only at hle
      rw [scalarExtract_complex] at hle
      exact hle.trans ha.le))
  have hfh : f = h := hfT.trans hhT.symm
  have hfeq : ∀ x y : S, f (x * y) = g x * h y := fun x y ↦ by rw [← hfh, hfT]; exact hT_eq x y
  refine ⟨hfeq, hfh, fun x ↦ ?_⟩
  rw [← mul_one x, hfeq x 1, ← hfh, mul_comm, mul_one]

/-- Sharp stability form of Corollary `homo5`: under `g 1 = 1`, `‖f(x * y) - g x * h y‖ ≤ ε`
(`ε > 0`), and `g` unbounded on a commutative monoid `S`, `h` satisfies `h(x * y) = g x * h y`
and `h x = h 1 * g x`, while `‖f y - h y‖ ≤ ε` for all `y ∈ S`. -/
theorem cor_homo5_sharp_stability {S : Type*} [CommMonoid S]
    (f g h : S → ℂ) (hg1 : g 1 = 1) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x y : S, ‖f (x * y) - g x * h y‖ ≤ ε)
    (hunb : ¬ BddAbove (norm '' Set.range g)) :
    (∀ x y : S, h (x * y) = g x * h y) ∧
      (∀ x : S, h x = h 1 * g x) ∧
      (∀ y : S, ‖f y - h y‖ ≤ ε) := by
  let ψ : S → S → ℝ := fun _ _ ↦ ε
  have hunb_pick : ∀ M : ℝ, ∃ a : S, M < ‖g a‖ := fun M ↦ by
    by_contra hnot; push Not at hnot
    exact hunb ⟨M, by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact hnot a⟩
  obtain ⟨a₀, ha₀⟩ := hunb_pick 1
  have hmem : ∀ a : S, 1 < ‖g a‖ → a ∈ superstabSet (scalarExtract g) ψ := fun a ha ↦ by
    rw [mem_superstabSet_iff, scalarExtract_complex]; exact ⟨ha, fun _ _ ↦ le_rfl⟩
  obtain ⟨T, hT_eq, -, -, hT_h, -⟩ := thm_3_12_pexider_banach_alg f g h 1 (fun y ↦ one_mul y)
    hg1 ψ (fun _ _ ↦ hε.le) hbound ⟨a₀, hmem a₀ ha₀⟩
  have hhT : h = T := funext fun y ↦ by
    have hle : ‖h y - T y‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
      obtain ⟨a, ha⟩ := hunb_pick (1 + (2 * ε) / δ)
      have h1 : 1 < ‖g a‖ := by have : 0 < (2 * ε) / δ := div_pos (by positivity) hδ; linarith
      have hbb : BddBelow (Set.range fun b : {b : S // b ∈ superstabSet (scalarExtract g) ψ} ↦
          (ψ b.1 y + ψ 1 (b.1 * y)) / (‖scalarExtract g b.1‖ - 1)) :=
        ⟨0, Set.forall_mem_range.mpr fun b ↦
          div_nonneg (by dsimp [ψ]; linarith)
            (sub_pos.mpr (mem_superstabSet_iff.mp b.2).1).le⟩
      have hterm := (hT_h y).trans (ciInf_le hbb ⟨a, hmem a h1⟩)
      change ‖h y - T y‖ ≤ (ψ a y + ψ 1 (a * y)) / (‖scalarExtract g a‖ - 1) at hterm
      rw [scalarExtract_complex] at hterm
      have hdiv : (2 * ε) / (‖g a‖ - 1) < δ := by
        have hpos : 0 < ‖g a‖ - 1 := sub_pos.mpr h1
        rw [div_lt_iff₀ hpos]
        have hgt : (2 * ε) / δ < ‖g a‖ - 1 := by linarith
        calc
          2 * ε = ((2 * ε) / δ) * δ := by field_simp [hδ.ne']
          _ < (‖g a‖ - 1) * δ := mul_lt_mul_of_pos_right hgt hδ
          _ = δ * (‖g a‖ - 1) := mul_comm _ _
      dsimp [ψ] at hterm; rw [show ε + ε = 2 * ε by ring] at hterm; linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hheq : ∀ x y : S, h (x * y) = g x * h y := fun x y ↦ by rw [hhT]; exact hT_eq x y
  refine ⟨hheq, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← mul_one x, hheq x 1, mul_comm, mul_one]
  · simpa only [one_mul, hg1] using hbound 1 y

/-- Repaired Corollary `homo5` on a commutative monoid `S`: under `g 1 = 1`,
`‖f(x * y) - g x * h y‖ ≤ ε` (`ε > 0`), `g` unbounded, and `f = h`, we obtain
`f(x * y) = g x * h y`, `f = h`, and `f x = f 1 * g x`. -/
theorem cor_homo5_repair {S : Type*} [CommMonoid S]
    (f g h : S → ℂ) (hg1 : g 1 = 1) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ x y : S, ‖f (x * y) - g x * h y‖ ≤ ε)
    (hmatch : f = h)
    (hunb : ¬ BddAbove (norm '' Set.range g)) :
    (∀ x y : S, f (x * y) = g x * h y) ∧ f = h ∧ (∀ x : S, f x = f 1 * g x) := by
  obtain ⟨hheq, hh1, -⟩ := cor_homo5_sharp_stability f g h hg1 hε hbound hunb
  subst hmatch; exact ⟨hheq, rfl, hh1⟩

end PexiderThreeMaps

section CzerwikHomogeneous

/-- **Czerwik's stability theorem for `φ`-homogeneous mappings**: for a real vector space `V`,
real Banach space `E`, `f, g : V → E`, `φ : ℝ → ℝ` with `φ 1 = 1`, and nonnegative
`h : ℝ → V → ℝ` satisfying `‖f(α • x) - φ α • g x‖ ≤ h α x`, if there exists `β : ℝ` with
`φ β ≠ 0` such that `∑_{n=1}^∞ |φ β|^{-n} H(β, β^n • x)` converges for all `x` and
`liminf_{n → ∞} |φ β|^{-n} H(α, β^n • x) = 0` for all `(α, x)`, then there exists a unique
`φ`-homogeneous map `A : V → E` satisfying the `H` and `G` series error bounds. -/
theorem czerwik_homogeneous_stability {V E : Type*}
    [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : V → E) (φ : ℝ → ℝ) (h : ℝ → V → ℝ)
    (hh_nn : ∀ α : ℝ, ∀ x : V, 0 ≤ h α x)
    (hf : ∀ α : ℝ, ∀ x : V, ‖f (α • x) - φ α • g x‖ ≤ h α x)
    (hφ1 : φ 1 = 1)
    (β : ℝ) (hβ : φ β ≠ 0)
    (hsum : ∀ x : V, Summable (fun n : ℕ ↦
      |φ β|⁻¹ ^ (n + 1) * (h β (β ^ (n + 1) • x) + |φ β| * h 1 (β ^ (n + 1) • x))))
    (hliminf_bdd : ∀ α : ℝ, ∀ x : V,
      IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        |φ β|⁻¹ ^ n * (h α (β ^ n • x) + |φ α| * h 1 (β ^ n • x))))
    (hliminf : ∀ α : ℝ, ∀ x : V,
      liminf (fun n : ℕ ↦
        |φ β|⁻¹ ^ n * (h α (β ^ n • x) + |φ α| * h 1 (β ^ n • x))) atTop = 0) :
    let H : ℝ → V → ℝ := fun α x ↦ h α x + |φ α| * h 1 x
    let G : ℝ → V → ℝ := fun α x ↦ h α x + h 1 (α • x)
    ∃! A : V → E, (∀ α : ℝ, ∀ x : V, A (α • x) = φ α • A x) ∧
      (∀ x : V, ‖f x - A x‖ ≤
        ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x)) ∧
      (∀ x : V, ‖g x - A x‖ ≤
        ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * G β (β ^ n • x)) := by
  intro H G
  have hG_nn : ∀ α x, 0 ≤ G α x := fun α x ↦ add_nonneg (hh_nn α x) (hh_nn 1 (α • x))
  have hfg : ∀ x : V, ‖f x - g x‖ ≤ h 1 x := fun x ↦ by
    simpa only [one_smul, hφ1] using hf 1 x
  have hH_step : ∀ α x, ‖f (α • x) - φ α • f x‖ ≤ H α x := fun α x ↦ by
    rw [show f (α • x) - φ α • f x = (f (α • x) - φ α • g x) + φ α • (g x - f x) by
      rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add (hf α x) ?_)
    rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hfg x) (abs_nonneg _)
  have hG_step : ∀ α x, ‖g (α • x) - φ α • g x‖ ≤ G α x := fun α x ↦ by
    rw [show g (α • x) - φ α • g x = (g (α • x) - f (α • x)) + (f (α • x) - φ α • g x) by abel]
    refine (norm_add_le _ _).trans ?_; rw [norm_sub_rev]
    exact (add_le_add (hfg (α • x)) (hf α x)).trans_eq (add_comm _ _)
  have hsum_H_shift : ∀ x : V,
      Summable (fun n : ℕ ↦ |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x)) := fun x ↦ by
    rw [← summable_nat_add_iff 1]
    refine ((hsum x).mul_left |φ β|⁻¹).congr fun n ↦ ?_; dsimp [H]; ring
  have hsum_G_shift : ∀ x : V,
      Summable (fun n : ℕ ↦ |φ β|⁻¹ ^ (n + 1) * G β (β ^ n • x)) := fun x ↦ by
    have hdom : Summable (fun n : ℕ ↦ |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x) +
        |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) * H β (β ^ (n + 1) • x))) :=
      (hsum_H_shift x).add ((hsum x).mul_left |φ β|⁻¹)
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hG_nn _ _)) ?_ hdom
    intro n; dsimp [G, H]; have habs_ne : |φ β| ≠ 0 := abs_ne_zero.mpr hβ
    have h1 : |φ β|⁻¹ ^ (n + 1) * h β (β ^ n • x) ≤
        |φ β|⁻¹ ^ (n + 1) * (h β (β ^ n • x) + |φ β| * h 1 (β ^ n • x)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (hh_nn 1 _)))
        (by positivity)
    have h2 : |φ β|⁻¹ ^ (n + 1) * h 1 (β • (β ^ n • x)) ≤
        |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) *
          (h β (β ^ (n + 1) • x) + |φ β| * h 1 (β ^ (n + 1) • x))) := by
      rw [← mul_smul, ← pow_succ']
      calc
        |φ β|⁻¹ ^ (n + 1) * h 1 (β ^ (n + 1) • x) =
            |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) * (|φ β| * h 1 (β ^ (n + 1) • x))) := by
          field_simp [habs_ne]
        _ ≤ |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) *
            (h β (β ^ (n + 1) • x) + |φ β| * h 1 (β ^ (n + 1) • x))) := by
          gcongr; exact le_add_of_nonneg_left (hh_nn _ _)
    rw [mul_add]; exact add_le_add h1 h2
  let u : V → ℕ → E := fun x n ↦ (φ β)⁻¹ ^ n • f (β ^ n • x)
  let v : V → ℕ → E := fun x n ↦ (φ β)⁻¹ ^ n • g (β ^ n • x)
  have hmul_inv : ∀ n : ℕ, (φ β)⁻¹ ^ (n + 1) * φ β = (φ β)⁻¹ ^ n := fun n ↦ by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hβ, mul_one]
  have hu_step : ∀ x n, ‖u x (n + 1) - u x n‖ ≤ |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x) :=
    fun x n ↦ by
      have heq : u x (n + 1) - u x n =
          (φ β)⁻¹ ^ (n + 1) • (f (β • (β ^ n • x)) - φ β • f (β ^ n • x)) := by
        dsimp [u]; rw [← mul_smul, ← pow_succ', smul_sub, ← mul_smul, hmul_inv n]
      rw [heq, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hH_step β (β ^ n • x)) (by positivity)
  have hv_step : ∀ x n, ‖v x (n + 1) - v x n‖ ≤ |φ β|⁻¹ ^ (n + 1) * G β (β ^ n • x) :=
    fun x n ↦ by
      have heq : v x (n + 1) - v x n =
          (φ β)⁻¹ ^ (n + 1) • (g (β • (β ^ n • x)) - φ β • g (β ^ n • x)) := by
        dsimp [v]; rw [← mul_smul, ← pow_succ', smul_sub, ← mul_smul, hmul_inv n]
      rw [heq, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hG_step β (β ^ n • x)) (by positivity)
  have hu_lim : ∀ x : V, ∃ a : E, Tendsto (u x) atTop (𝓝 a) := fun x ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (fun n ↦ |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x))
      (fun n ↦ by rw [dist_comm, dist_eq_norm]; exact hu_step x n) (hsum_H_shift x))
  choose A hA_lim using hu_lim
  have hA_f_bd : ∀ x : V, ‖f x - A x‖ ≤ ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x) :=
    fun x ↦ by
      have hpar : ∀ N : ℕ, ‖u x N - f x‖ ≤
          ∑ n ∈ Finset.range N, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • x) := fun N ↦ by
        induction N with
        | zero => simp [u]
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have htri : ‖u x (N + 1) - f x‖ ≤ ‖u x (N + 1) - u x N‖ + ‖u x N - f x‖ := by
            rw [show u x (N + 1) - f x = (u x (N + 1) - u x N) + (u x N - f x) by abel]
            exact norm_add_le _ _
          linarith [hu_step x N]
      have hle := le_of_tendsto_of_tendsto (((hA_lim x).sub tendsto_const_nhds).norm)
        (hsum_H_shift x).hasSum.tendsto_sum_nat (Eventually.of_forall hpar)
      rwa [norm_sub_rev] at hle
  have hv_lim : ∀ x : V, Tendsto (v x) atTop (𝓝 (A x)) := fun x ↦ by
    have hdiff_tend : Tendsto (fun n : ℕ ↦ ‖u x (n + 1) - v x (n + 1)‖) atTop (𝓝 0) := by
      have hbd : ∀ n : ℕ, ‖u x (n + 1) - v x (n + 1)‖ ≤
          |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) * H β (β ^ (n + 1) • x)) := fun n ↦ by
        have heq : u x (n + 1) - v x (n + 1) =
            (φ β)⁻¹ ^ (n + 1) • (f (β ^ (n + 1) • x) - g (β ^ (n + 1) • x)) := by
          dsimp [u, v]; rw [smul_sub]
        rw [heq, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs]
        have habs_ne : |φ β| ≠ 0 := abs_ne_zero.mpr hβ
        calc
          |φ β|⁻¹ ^ (n + 1) * ‖f (β ^ (n + 1) • x) - g (β ^ (n + 1) • x)‖ ≤
              |φ β|⁻¹ ^ (n + 1) * h 1 (β ^ (n + 1) • x) :=
            mul_le_mul_of_nonneg_left (hfg _) (by positivity)
          _ = |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) * (|φ β| * h 1 (β ^ (n + 1) • x))) := by
            field_simp [habs_ne]
          _ ≤ |φ β|⁻¹ * (|φ β|⁻¹ ^ (n + 1) * H β (β ^ (n + 1) • x)) := by
            gcongr; exact le_add_of_nonneg_left (hh_nn _ _)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul (hsum x).tendsto_atTop_zero
    have hsub_lim : Tendsto (fun n : ℕ ↦ v x (n + 1)) atTop (𝓝 (A x)) := by
      rw [show (fun n : ℕ ↦ v x (n + 1)) = fun n ↦ u x (n + 1) - (u x (n + 1) - v x (n + 1)) by
        ext n; abel]
      have hu_s := (tendsto_add_atTop_iff_nat 1).mpr (hA_lim x)
      simpa only [sub_zero] using hu_s.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_tend)
    exact (tendsto_add_atTop_iff_nat 1).mp hsub_lim
  have hA_g_bd : ∀ x : V, ‖g x - A x‖ ≤ ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * G β (β ^ n • x) :=
    fun x ↦ by
      have hpar : ∀ N : ℕ, ‖v x N - g x‖ ≤
          ∑ n ∈ Finset.range N, |φ β|⁻¹ ^ (n + 1) * G β (β ^ n • x) := fun N ↦ by
        induction N with
        | zero => simp [v]
        | succ N ih =>
          rw [Finset.sum_range_succ]
          have htri : ‖v x (N + 1) - g x‖ ≤ ‖v x (N + 1) - v x N‖ + ‖v x N - g x‖ := by
            rw [show v x (N + 1) - g x = (v x (N + 1) - v x N) + (v x N - g x) by abel]
            exact norm_add_le _ _
          linarith [hv_step x N]
      have hle := le_of_tendsto_of_tendsto (((hv_lim x).sub tendsto_const_nhds).norm)
        (hsum_G_shift x).hasSum.tendsto_sum_nat (Eventually.of_forall hpar)
      rwa [norm_sub_rev] at hle
  have hA_hom : ∀ α : ℝ, ∀ x : V, A (α • x) = φ α • A x := fun α x ↦ by
    have hdiff : ∀ n : ℕ, ‖u (α • x) n - φ α • u x n‖ ≤
        |φ β|⁻¹ ^ n * H α (β ^ n • x) := fun n ↦ by
      have heq : u (α • x) n - φ α • u x n =
          (φ β)⁻¹ ^ n • (f (α • (β ^ n • x)) - φ α • f (β ^ n • x)) := by
        dsimp [u]; rw [smul_comm (β ^ n) α x, smul_sub, smul_comm (φ α) ((φ β)⁻¹ ^ n)]
      rw [heq, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hH_step α (β ^ n • x)) (by positivity)
    have ht_lhs : Tendsto (fun n : ℕ ↦ ‖u (α • x) n - φ α • u x n‖)
        atTop (𝓝 ‖A (α • x) - φ α • A x‖) :=
      ((hA_lim (α • x)).sub (tendsto_const_nhds (x := φ α).smul (hA_lim x))).norm
    have hle : ‖A (α • x) - φ α • A x‖ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hev : ∀ᶠ n in atTop, ‖A (α • x) - φ α • A x‖ / 2 ≤
          |φ β|⁻¹ ^ n * H α (β ^ n • x) := by
        filter_upwards [ht_lhs.eventually (le_mem_nhds (by linarith :
          ‖A (α • x) - φ α • A x‖ / 2 < ‖A (α • x) - φ α • A x‖))] with n hn
        exact hn.trans (hdiff n)
      have hlim_le := Filter.le_liminf_of_le (hliminf_bdd α x) hev
      rw [hliminf α x] at hlim_le; linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  refine ⟨A, ⟨hA_hom, hA_f_bd, hA_g_bd⟩, ?_⟩
  rintro A' ⟨hA'_hom, hA'_f_bd, -⟩; ext x
  have hpow_hom : ∀ (F : V → E), (∀ α y, F (α • y) = φ α • F y) →
      ∀ (k : ℕ), F x = (φ β)⁻¹ ^ k • F (β ^ k • x) := fun F hF k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' β k, mul_smul, hF β (β ^ k • x), pow_succ (φ β)⁻¹ k, mul_smul,
        ← mul_smul (φ β)⁻¹ (φ β), inv_mul_cancel₀ hβ, one_smul]
      exact ih
  have hbound_k : ∀ k : ℕ, ‖A' x - A x‖ ≤
      2 * ∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x) := fun k ↦ by
    have heq : A' x - A x = (φ β)⁻¹ ^ k • (A' (β ^ k • x) - A (β ^ k • x)) := by
      rw [smul_sub, ← hpow_hom A' hA'_hom k, ← hpow_hom A hA_hom k]
    rw [heq, norm_smul, norm_pow, norm_inv, Real.norm_eq_abs]
    have htri : ‖A' (β ^ k • x) - A (β ^ k • x)‖ ≤
        ‖f (β ^ k • x) - A' (β ^ k • x)‖ + ‖f (β ^ k • x) - A (β ^ k • x)‖ := by
      rw [show A' (β ^ k • x) - A (β ^ k • x) =
          (f (β ^ k • x) - A (β ^ k • x)) - (f (β ^ k • x) - A' (β ^ k • x)) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hsum_bd : ‖f (β ^ k • x) - A' (β ^ k • x)‖ + ‖f (β ^ k • x) - A (β ^ k • x)‖ ≤
        2 * ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • (β ^ k • x)) := by
      linarith [hA'_f_bd (β ^ k • x), hA_f_bd (β ^ k • x)]
    have hshift_sum : |φ β|⁻¹ ^ k *
        ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • (β ^ k • x)) =
        ∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x) := by
      rw [← tsum_mul_left]; congr 1; ext n
      rw [← mul_smul, ← pow_add, ← mul_assoc, ← pow_add, show k + (n + 1) = n + k + 1 by omega]
    calc
      |φ β|⁻¹ ^ k * ‖A' (β ^ k • x) - A (β ^ k • x)‖ ≤
          |φ β|⁻¹ ^ k * (2 * ∑' n : ℕ, |φ β|⁻¹ ^ (n + 1) * H β (β ^ n • (β ^ k • x))) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_bd) (by positivity)
      _ = 2 * ∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x) := by
        rw [← hshift_sum]; ring
  have htail : Tendsto (fun k : ℕ ↦
      2 * ∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x)) atTop (𝓝 0) := by
    have h_eq : ∀ k : ℕ, (∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x)) =
        (∑' m : ℕ, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x)) -
          ∑ m ∈ Finset.range k, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x) := fun k ↦ by
      have heq := (hsum_H_shift x).sum_add_tsum_nat_add k
      have hsh : (∑' n : ℕ, |φ β|⁻¹ ^ (n + k + 1) * H β (β ^ (n + k) • x)) =
          ∑' n : ℕ, (fun m : ℕ ↦ |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x)) (n + k) := rfl
      rw [hsh]; linarith
    have h0 : Tendsto (fun k : ℕ ↦
        (∑' m : ℕ, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x)) -
          ∑ m ∈ Finset.range k, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' m : ℕ, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x))).sub
          (hsum_H_shift x).hasSum.tendsto_sum_nat
    have hmul : Tendsto (fun k : ℕ ↦
        2 * ((∑' m : ℕ, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x)) -
          ∑ m ∈ Finset.range k, |φ β|⁻¹ ^ (m + 1) * H β (β ^ m • x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    exact hmul.congr fun k ↦ by rw [h_eq k]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htail (Eventually.of_forall hbound_k)))

end CzerwikHomogeneous

end Papers.arxiv_1406_1979
