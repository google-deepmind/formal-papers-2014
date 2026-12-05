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
public import PaperLib.Topology.EMetricSpace.ScalingContraction
public import PaperLib.Topology.EMetricSpace.DiazMargolis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 1: Classical Stability, Superstability, Asymptotics, and Fixed-Point Results

Formalizes all results of Section 1 of `arXiv:1406.1979v1` (
under standard Lean axioms): Hyers's theorem, Rassias's theorem, Gajda's `p = 1` counterexample,
Baker's exponential superstability theorem (together with the non-multiplicative norm
counterexample), Székelyhidi's exponential superstability theorem (with verbatim and
quantifier-order counterexamples and the sharp repair), Găvruta's mixed superstability theorem,
Skof's restricted and asymptotic additivity theorems (with the trivial-domain counterexample),
the Diaz–Margolis fixed-point alternative, and Banach's contraction principle.

## Main declarations

- `hyers_additive_stability`, `hyers_additive_huStable`: Hyers's stability theorem.
- `rassias_additive_stability`, `rassias_additive_hurStable`: Rassias's stability theorem.
- `gajda_counterexample`: Gajda's counterexample at `p = 1`.
- `baker_exponential_superstability`, `baker_exponential_superstability_paper`,
  `baker_nonmultiplicative_counterexample`: Baker's superstability theorem and `ℂ × ℂ` example.
- `szekelyhidi_counterexample`, `szekelyhidi_quantifier_counterexample`,
  `szekelyhidi_exponential_superstability`: counterexamples to verbatim Theorem 1.9 and
  repaired Székelyhidi superstability.
- `gavruta_mixed_superstability`: Găvruta's mixed superstability theorem.
- `skof_restricted_additive_sharp`, `skof_restricted_additive`: Skof's restricted-domain theorem.
- `skof_asymptotic_additive`, `skof_trivial_domain_counterexample`: Skof's asymptotic theorem.
- `diaz_margolis_alternative_paper`, `banach_contraction_principle_paper`: fixed-point theorems.

## Source correspondence

- Theorem 1.5 (Hyers): `hyers_additive_stability`, `hyers_additive_huStable`.
- Theorem 1.6 (Rassias): `rassias_additive_stability`, `rassias_additive_hurStable`.
- Theorem 1.7 (Gajda): `gajda_counterexample`.
- Theorem 1.8 (Baker): `baker_exponential_superstability`, `baker_exponential_superstability_paper`,
  `baker_nonmultiplicative_counterexample`.
- Theorem 1.9 (Székelyhidi): `szekelyhidi_counterexample`,
  `szekelyhidi_quantifier_counterexample`, `szekelyhidi_exponential_superstability`.
- Theorem 1.10 (Găvruţa): `gavruta_mixed_superstability`.
- Theorem 1.11 (Skof restricted): `skof_restricted_additive_sharp`, `skof_restricted_additive`.
- Theorem 1.12 (Skof asymptotic): `skof_asymptotic_additive`,
  `skof_trivial_domain_counterexample`.
- Theorem 1.14 (Diaz–Margolis): `diaz_margolis_alternative_paper`.
- Theorem 1.15 (Banach contraction principle): `banach_contraction_principle_paper`.

## Formalization notes

- In Theorem 1.9, the printed equation `f(1) f(x y) = g(x) f(y)` fails
  when `f(1) = 0` and `g = 0`, and even for `f(x y) = g(x) f(y)` the bound `δ > 0` must depend
  on `f`. We exhibit explicit counterexamples (`szekelyhidi_counterexample`,
  `szekelyhidi_quantifier_counterexample`) and prove the sharp repair
  `szekelyhidi_exponential_superstability`.
- In Theorem 1.8, the printed bound is `1 + \frac{\sqrt{1+4\varepsilon}}{2}`
  whereas Baker's sharp bound is `(1 + \sqrt{1+4\varepsilon}) / 2`. Both are formalized.
- In Theorems 1.11 and 1.12 (Skof's theorems), `E₁` is formalized with `[Nontrivial E₁]`
  (`skof_trivial_domain_counterexample` shows the degenerate behavior on `{0}`), and the
  constant `9δ` is sharpened to `3δ` (`skof_restricted_additive_sharp`).
- In Theorem 1.14, inequality `(4)` is stated on the finite-distance component
  `Y = {y | edist (J^[n₀] x) y < ⊤}`; in Theorem 1.15, `[Nonempty X]` is
  included as a standing assumption.
-/

public section

namespace Papers.arxiv_1406_1979

open Filter Function Set
open scoped NNReal ENNReal Topology

section AdditiveStabilityAndGajda

private def addHomOfSol {S B : Type*} [AddZeroClass S] [AddCancelMonoid B]
    {T : S → B} (hT : (cauchyAdditiveEq S B).IsSolution T) : S →+ B where
  toFun := T
  map_zero' := by
    have h0 := (cauchyAdditiveEq_isSolution_iff T).mp hT 0 0
    rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero (T 0)).symm)
  map_add' := (cauchyAdditiveEq_isSolution_iff T).mp hT

/-- **Hyers's theorem** (`main.tex` L238-244, `\label{Hyers}`): on a normed additive commutative
group `S` and a real Banach space `B` (generalizing the real Banach domain `S` in `main.tex`),
the Cauchy additive equation `f (x + y) = f x + f y` is `HUR`-stable with unique approximating
solution for controls `(ε, ε)`. -/
theorem hyers_additive_stability {S B : Type*} [NormedAddCommGroup S]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {ε : ℝ} (hε : 0 < ε) :
    IsHURStableUnique (cauchyAdditiveEq S B) (fun _ _ ↦ ε) (fun _ ↦ ε) := by
  rw [isHURStableUnique_iff]
  intro f hf
  have hf' : ∀ x y : S, ‖f (x + y) - (f x + f y)‖ ≤ ε := fun x y ↦ by
    simpa only [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm] using hf x y
  obtain ⟨T, -, hbd, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers hε.le hf'
  refine ⟨⇑T, ⟨(cauchyAdditiveEq_isSolution_iff _).mpr T.map_add, fun x ↦ ?_⟩, ?_⟩
  · simpa only [dist_eq_norm] using hbd x
  · rintro T' ⟨hT'_sol, hT'_bd⟩
    exact congrArg DFunLike.coe (huniq (addHomOfSol hT'_sol) ⟨ε, fun x ↦ by
      change ‖f x - T' x‖ ≤ ε
      simpa only [dist_eq_norm] using hT'_bd x⟩)

/-- **Hyers's theorem** (`HU`-stable formulation, `main.tex` L238-244, `\label{Hyers}`). -/
theorem hyers_additive_huStable {S B : Type*} [NormedAddCommGroup S]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {ε : ℝ} (hε : 0 < ε) :
    IsHUStable (cauchyAdditiveEq S B) ε ε := by
  rw [isHUStable_iff]
  intro f hf
  have h := hyers_additive_stability (S := S) (B := B) hε
  rw [isHURStableUnique_iff] at h
  obtain ⟨T, hT, -⟩ := h f hf
  exact ⟨T, hT⟩

/-- **Rassias's theorem** (`main.tex` L263-271, `\label{Rassias}`): on a real normed space `S`
and a real Banach space `B` (generalizing completeness of `S` in `main.tex`), for `ε > 0` and
`0 ≤ p < 1`, the Cauchy additive equation is `HUR`-stable with unique approximating solution for
controls `(ε * (‖x‖ ^ p + ‖y‖ ^ p), (2 * ε / (2 - 2 ^ p)) * ‖x‖ ^ p)`. -/
theorem rassias_additive_stability {S B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsHURStableUnique (cauchyAdditiveEq S B)
      (fun x y : S ↦ ε * (‖x‖ ^ p + ‖y‖ ^ p))
      (fun x : S ↦ (2 * ε / (2 - (2 : ℝ) ^ p)) * ‖x‖ ^ p) := by
  rw [isHURStableUnique_iff]
  intro f hf
  let q : ℝ≥0 := Real.toNNReal p
  have hq_coe : (q : ℝ) = p := Real.coe_toNNReal p hp0
  have hq_lt : q < 1 := by
    rw [← NNReal.coe_lt_coe, hq_coe, NNReal.coe_one]
    exact hp1
  have hf' : ∀ x y : S, ‖f (x + y) - (f x + f y)‖ ≤ ε * (‖x‖ ^ (q : ℝ) + ‖y‖ ^ (q : ℝ)) := by
    intro x y
    rw [hq_coe]
    simpa only [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, dist_eq_norm] using hf x y
  obtain ⟨T, -, hbd, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_rassias hε.le hq_lt hf'
  have h2p_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  refine ⟨⇑T, ⟨(cauchyAdditiveEq_isSolution_iff _).mpr T.map_add, fun x ↦ ?_⟩, ?_⟩
  · simpa only [dist_eq_norm, hq_coe] using hbd x
  · rintro T' ⟨hT'_sol, hT'_bd⟩
    have hden_pos : 0 < 2 - (2 : ℝ) ^ p := sub_pos.mpr h2p_lt
    exact congrArg DFunLike.coe
      (huniq (addHomOfSol hT'_sol) ⟨1 / (2 - (2 : ℝ) ^ p), by positivity, fun x ↦ by
        change ‖f x - T' x‖ ≤ _
        have hbx := hT'_bd x
        rw [dist_eq_norm] at hbx
        refine hbx.trans_eq ?_
        rw [hq_coe]
        field_simp [hden_pos.ne']
        ring⟩)

/-- **Rassias's theorem** (`HUR`-stable formulation, `main.tex` L263-271, `\label{Rassias}`). -/
theorem rassias_additive_hurStable {S B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsHURStable (cauchyAdditiveEq S B)
      (fun x y : S ↦ ε * (‖x‖ ^ p + ‖y‖ ^ p))
      (fun x : S ↦ (2 * ε / (2 - (2 : ℝ) ^ p)) * ‖x‖ ^ p) := by
  rw [isHURStable_iff]
  intro f hf
  have h := rassias_additive_stability (S := S) (B := B) hε hp0 hp1
  rw [isHURStableUnique_iff] at h
  obtain ⟨T, hT, -⟩ := h f hf
  exact ⟨T, hT⟩

private noncomputable def gajdaPhi (θ t : ℝ) : ℝ :=
  if |t| < 1 then (θ / 6) * t else if 1 ≤ t then θ / 6 else -(θ / 6)

private noncomputable def gajdaFun (θ x : ℝ) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * gajdaPhi θ ((2 : ℝ) ^ n * x)

private lemma abs_gajdaPhi_le {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : |gajdaPhi θ t| ≤ θ / 6 := by
  dsimp only [gajdaPhi]
  split_ifs with h1 _
  · rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) h1.le
  · rw [abs_of_pos (by linarith)]
  · rw [abs_neg, abs_of_pos (by linarith)]

private lemma summable_gajdaFun {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * gajdaPhi θ ((2 : ℝ) ^ n * x)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_right
      (θ / 6)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_gajdaPhi_le hθ _) (by positivity)

private lemma abs_gajdaFun_le {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : |gajdaFun θ x| ≤ θ / 3 := by
  have hsum : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (θ / 6)) :=
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_right (θ / 6)
  have hle : ‖gajdaFun θ x‖ ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * (θ / 6) :=
    tsum_of_norm_bounded hsum.hasSum fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_gajdaPhi_le hθ _) (by positivity)
  rw [Real.norm_eq_abs, tsum_mul_right,
    tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)] at hle
  linarith

private lemma exists_dyadic_bracket {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, (2 : ℝ)⁻¹ ^ (N + 1) ≤ r ∧ r < (2 : ℝ)⁻¹ ^ N := by
  classical
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlt : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ r := by
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hr0)).exists
    exact ⟨m, hm.le⟩
  let m := Nat.find hlt
  have hm_spec : (2 : ℝ)⁻¹ ^ m ≤ r := Nat.find_spec hlt
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, pow_zero] at hm_spec
      linarith
    · exact hm_pos
  refine ⟨m - 1, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel hm_pos] using hm_spec
  · exact lt_of_not_ge (Nat.find_min hlt (Nat.sub_lt hm_pos zero_lt_one))

private lemma gajdaFun_approx_add {θ : ℝ} (hθ : 0 < θ) (x y : ℝ) :
    dist ((cauchyAdditiveEq ℝ ℝ).lhs (gajdaFun θ) x y)
        ((cauchyAdditiveEq ℝ ℝ).rhs (gajdaFun θ) x y) ≤ θ * (|x| + |y|) := by
  rw [cauchyAdditiveEq_lhs, cauchyAdditiveEq_rhs, Real.dist_eq]
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg x) (abs_nonneg y)) with hzero | hpos
  · have hx0 : x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    have hy0 : y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg x, abs_nonneg y])
    subst hx0; subst hy0
    have hg0 : gajdaFun θ 0 = 0 := by simp [gajdaFun, gajdaPhi]
    simp [hg0]
  by_cases hge : 1 ≤ |x| + |y|
  · calc
      |gajdaFun θ (x + y) - (gajdaFun θ x + gajdaFun θ y)|
          ≤ |gajdaFun θ (x + y)| + |gajdaFun θ x + gajdaFun θ y| := abs_sub _ _
      _ ≤ |gajdaFun θ (x + y)| + (|gajdaFun θ x| + |gajdaFun θ y|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ θ / 3 + (θ / 3 + θ / 3) :=
        add_le_add (abs_gajdaFun_le hθ _) (add_le_add (abs_gajdaFun_le hθ _) (abs_gajdaFun_le hθ _))
      _ = θ * 1 := by ring
      _ ≤ θ * (|x| + |y|) := mul_le_mul_of_nonneg_left hge hθ.le
  · obtain ⟨N, hN_le, hN_lt⟩ := exists_dyadic_bracket hpos (not_le.mp hge)
    let g : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n *
      (gajdaPhi θ ((2 : ℝ) ^ n * (x + y)) -
        (gajdaPhi θ ((2 : ℝ) ^ n * x) + gajdaPhi θ ((2 : ℝ) ^ n * y)))
    have hg_eq : gajdaFun θ (x + y) - (gajdaFun θ x + gajdaFun θ y) = ∑' n : ℕ, g n := by
      have h1 := summable_gajdaFun hθ (x + y)
      have h2 := summable_gajdaFun hθ x
      have h3 := summable_gajdaFun hθ y
      rw [gajdaFun, gajdaFun, gajdaFun, ← h2.tsum_add h3, ← h1.tsum_sub (h2.add h3)]
      exact tsum_congr fun n ↦ by dsimp only [g]; ring
    have hg_sum : Summable g :=
      ((summable_gajdaFun hθ (x + y)).sub
        ((summable_gajdaFun hθ x).add (summable_gajdaFun hθ y))).congr
          fun n ↦ by dsimp only [g]; ring
    have hg_init : ∀ n ∈ Finset.range (N + 1), g n = 0 := by
      intro n hn
      have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      have hprod_lt : (2 : ℝ) ^ n * (|x| + |y|) < 1 := by
        calc
          (2 : ℝ) ^ n * (|x| + |y|) ≤ (2 : ℝ) ^ N * (|x| + |y|) :=
            mul_le_mul_of_nonneg_right hpow_le (add_nonneg (abs_nonneg x) (abs_nonneg y))
          _ < (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N := mul_lt_mul_of_pos_left hN_lt (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have hx_lt : |(2 : ℝ) ^ n * x| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg y))
          (by positivity)).trans_lt hprod_lt
      have hy_lt : |(2 : ℝ) ^ n * y| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg x))
          (by positivity)).trans_lt hprod_lt
      have hxy_lt : |(2 : ℝ) ^ n * (x + y)| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (abs_add_le x y) (by positivity)).trans_lt hprod_lt
      simp only [g, gajdaPhi, hxy_lt, hx_lt, hy_lt, ↓reduceIte]
      ring
    have hg_tail : ∑' n : ℕ, g n = ∑' k : ℕ, g (k + (N + 1)) := by
      rw [← hg_sum.sum_add_tsum_nat_add (N + 1), Finset.sum_eq_zero hg_init, zero_add]
    have htail_sum : Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (N + 1) * (θ / 2)) * (2 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left _
    have htail_bd : |∑' k : ℕ, g (k + (N + 1))| ≤
        ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (N + 1) * (θ / 2)) * (2 : ℝ)⁻¹ ^ k := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded htail_sum.hasSum fun k ↦ ?_
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), add_comm k (N + 1), pow_add]
      have hphi_bd : |gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * (x + y)) -
          (gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * x) +
            gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * y))| ≤ θ / 2 := by
        calc
          |gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * (x + y)) -
              (gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * x) +
                gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * y))|
              ≤ |gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * (x + y))| +
                (|gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * x)| +
                  |gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * y)|) :=
            (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
          _ ≤ θ / 6 + (θ / 6 + θ / 6) :=
            add_le_add (abs_gajdaPhi_le hθ _)
              (add_le_add (abs_gajdaPhi_le hθ _) (abs_gajdaPhi_le hθ _))
          _ = θ / 2 := by ring
      calc
        (2 : ℝ)⁻¹ ^ (N + 1) * (2 : ℝ)⁻¹ ^ k *
            |gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * (x + y)) -
              (gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * x) +
                gajdaPhi θ ((2 : ℝ) ^ (N + 1 + k) * y))|
            ≤ (2 : ℝ)⁻¹ ^ (N + 1) * (2 : ℝ)⁻¹ ^ k * (θ / 2) :=
          mul_le_mul_of_nonneg_left hphi_bd (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (N + 1) * (θ / 2) * (2 : ℝ)⁻¹ ^ k := by ring
    rw [hg_eq, hg_tail]
    calc
      |∑' k : ℕ, g (k + (N + 1))|
          ≤ ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (N + 1) * (θ / 2)) * (2 : ℝ)⁻¹ ^ k := htail_bd
      _ = ((2 : ℝ)⁻¹ ^ (N + 1) * (θ / 2)) * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := tsum_mul_left
      _ = θ * (2 : ℝ)⁻¹ ^ (N + 1) := by
        rw [tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)]
        ring
      _ ≤ θ * (|x| + |y|) := mul_le_mul_of_nonneg_left hN_le hθ.le

private lemma gajdaFun_pow_two_inv_ge {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    (m : ℝ) * (θ / 6) * (2 : ℝ)⁻¹ ^ m ≤ gajdaFun θ ((2 : ℝ)⁻¹ ^ m) := by
  have hsum := summable_gajdaFun hθ ((2 : ℝ)⁻¹ ^ m)
  rw [gajdaFun, ← hsum.sum_add_tsum_nat_add m]
  have hinit : ∀ n ∈ Finset.range m,
      (2 : ℝ)⁻¹ ^ n * gajdaPhi θ ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ m) = (θ / 6) * (2 : ℝ)⁻¹ ^ m := by
    intro n hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hn)
    have hpow : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [hk, show n + k + 1 = n + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have hlt1 : |(2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ m| < 1 := by
      rw [hpow, abs_of_pos (by positivity), pow_succ']
      have hle1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    simp only [gajdaPhi, hlt1, ↓reduceIte]
    calc
      (2 : ℝ)⁻¹ ^ n * ((θ / 6) * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ m))
          = (θ / 6) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * (2 : ℝ)⁻¹ ^ m := by ring
      _ = (θ / 6) * (2 : ℝ)⁻¹ ^ m := by rw [← mul_pow]; norm_num
  have htail :
      0 ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m) * gajdaPhi θ ((2 : ℝ) ^ (k + m) * (2 : ℝ)⁻¹ ^ m) := by
    refine tsum_nonneg fun k ↦ mul_nonneg (by positivity) ?_
    have hge1 : 1 ≤ (2 : ℝ) ^ (k + m) * (2 : ℝ)⁻¹ ^ m := by
      rw [pow_add, mul_assoc, ← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)
    have hnot : ¬ |(2 : ℝ) ^ (k + m) * (2 : ℝ)⁻¹ ^ m| < 1 :=
      not_lt.mpr (by rw [abs_of_nonneg (by linarith)]; exact hge1)
    simp only [gajdaPhi, hnot, hge1, ↓reduceIte]
    linarith
  rw [Finset.sum_congr rfl hinit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **Gajda's counterexample** (`main.tex` L284-292, `\label{Gajda}`): for every `θ > 0`, there is
no `δ ≥ 0` making the Cauchy additive equation `HUR`-stable on `(ℝ, ℝ)` with controls
`(θ * (|x| + |y|), δ * |x|)`. -/
theorem gajda_counterexample {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ δ : ℝ, 0 ≤ δ ∧
      IsHURStable (cauchyAdditiveEq ℝ ℝ) (fun x y : ℝ ↦ θ * (|x| + |y|))
        (fun x : ℝ ↦ δ * |x|) := by
  rintro ⟨δ, -, hstab⟩
  rw [isHURStable_iff] at hstab
  obtain ⟨T, hT_sol, hT_bd⟩ := hstab (gajdaFun θ) (gajdaFun_approx_add hθ)
  have hT_add : ∀ x y : ℝ, T (x + y) = T x + T y :=
    (cauchyAdditiveEq_isSolution_iff T).mp hT_sol
  have hT_pow : ∀ m : ℕ, (2 : ℝ) ^ m * T ((2 : ℝ)⁻¹ ^ m) = T 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : T ((2 : ℝ)⁻¹ ^ m) = 2 * T ((2 : ℝ)⁻¹ ^ (m + 1)) := by
        have harg : (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) := by
          rw [pow_succ]; ring
        rw [harg, hT_add]; ring
      calc
        (2 : ℝ) ^ (m + 1) * T ((2 : ℝ)⁻¹ ^ (m + 1))
            = (2 : ℝ) ^ m * (2 * T ((2 : ℝ)⁻¹ ^ (m + 1))) := by rw [pow_succ]; ring
        _ = (2 : ℝ) ^ m * T ((2 : ℝ)⁻¹ ^ m) := by rw [h2]
        _ = T 1 := ih
  obtain ⟨m, hm⟩ := exists_nat_gt ((δ + T 1) / (θ / 6))
  have hm_lt : δ + T 1 < (m : ℝ) * (θ / 6) := (div_lt_iff₀ (by linarith)).mp hm
  have hbd_m := hT_bd ((2 : ℝ)⁻¹ ^ m)
  rw [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)] at hbd_m
  have hdiff : gajdaFun θ ((2 : ℝ)⁻¹ ^ m) - T ((2 : ℝ)⁻¹ ^ m) ≤ δ * (2 : ℝ)⁻¹ ^ m :=
    (le_abs_self _).trans hbd_m
  have hTm : T ((2 : ℝ)⁻¹ ^ m) = (2 : ℝ)⁻¹ ^ m * T 1 := by
    have hmul := congrArg ((2 : ℝ)⁻¹ ^ m * ·) (hT_pow m)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul] at hmul
    exact hmul
  have hlower := gajdaFun_pow_two_inv_ge hθ m
  rw [hTm] at hdiff
  have hmul : (m : ℝ) * (θ / 6) - T 1 ≤ δ := by
    have hcomb : ((m : ℝ) * (θ / 6) - T 1) * (2 : ℝ)⁻¹ ^ m ≤ δ * (2 : ℝ)⁻¹ ^ m := by linarith
    exact le_of_mul_le_mul_right hcomb (by positivity)
  linarith

end AdditiveStabilityAndGajda

section ExponentialSuperstability

private def sqIterate {S : Type*} [Mul S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => sqIterate a n * sqIterate a n

private lemma baker_norm_mul_sub_le {S B : Type*} [Semigroup S] [NormedRing B] [NormMulClass B]
    {f : S → B} {ε : ℝ} (hf : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ε) (x y z : S) :
    ‖f (x * y) - f x * f y‖ * ‖f z‖ ≤ (2 + ‖f x‖) * ε := by
  have h1 : ‖f (x * y) * f z - f ((x * y) * z)‖ ≤ ε := by
    rw [norm_sub_rev]
    exact hf (x * y) z
  have h2 : ‖f (x * (y * z)) - f x * f (y * z)‖ ≤ ε := hf x (y * z)
  have h3 : ‖f x * f (y * z) - f x * (f y * f z)‖ ≤ ‖f x‖ * ε := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf y z) (norm_nonneg _)
  have hid : (f (x * y) - f x * f y) * f z =
      (f (x * y) * f z - f ((x * y) * z)) + (f (x * (y * z)) - f x * f (y * z)) +
        (f x * f (y * z) - f x * (f y * f z)) := by
    rw [mul_assoc x y z]
    noncomm_ring
  calc
    ‖f (x * y) - f x * f y‖ * ‖f z‖ = ‖(f (x * y) - f x * f y) * f z‖ := (norm_mul _ _).symm
    _ ≤ ‖(f (x * y) * f z - f ((x * y) * z)) + (f (x * (y * z)) - f x * f (y * z))‖ +
        ‖f x * f (y * z) - f x * (f y * f z)‖ := by
      rw [hid]; exact norm_add_le _ _
    _ ≤ (‖f (x * y) * f z - f ((x * y) * z)‖ + ‖f (x * (y * z)) - f x * f (y * z)‖) +
        ‖f x * f (y * z) - f x * (f y * f z)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (ε + ε) + ‖f x‖ * ε := add_le_add (add_le_add h1 h2) h3
    _ = (2 + ‖f x‖) * ε := by ring

private lemma baker_superstability_aux {S B : Type*} [Semigroup S] [NormedRing B] [NormMulClass B]
    {ε : ℝ} (hε : 0 ≤ ε) {f : S → B} (hf : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ε) :
    (∀ x y : S, f (x * y) = f x * f y) ∨
      ∀ x : S, ‖f x‖ ≤ (1 + Real.sqrt (1 + 4 * ε)) / 2 := by
  let δ : ℝ := (1 + Real.sqrt (1 + 4 * ε)) / 2
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * ε) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * ε)
  have hδ_ge : 1 ≤ δ := by dsimp [δ]; linarith
  have hδ_sq : δ ^ 2 - ε = δ := by
    have hsq : (2 * δ - 1) ^ 2 = 1 + 4 * ε := by
      rw [show 2 * δ - 1 = Real.sqrt (1 + 4 * ε) by dsimp [δ]; ring]
      exact Real.sq_sqrt (by linarith)
    linarith
  by_cases hbd : ∀ x : S, ‖f x‖ ≤ δ
  · exact Or.inr hbd
  · push Not at hbd
    obtain ⟨a, ha⟩ := hbd
    let r : ℝ := ‖f a‖ - δ
    have hr : 0 < r := sub_pos.mpr ha
    have hgrow : ∀ n : ℕ, δ + (2 : ℝ) ^ n * r ≤ ‖f (sqIterate a n)‖ := by
      intro n
      induction n with
      | zero => simp [sqIterate, r]
      | succ n ih =>
        have hstep : ‖f (sqIterate a n)‖ ^ 2 - ε ≤ ‖f (sqIterate a (n + 1))‖ := by
          have hdef : sqIterate a (n + 1) = sqIterate a n * sqIterate a n := rfl
          have htri := norm_sub_norm_le (f (sqIterate a n) * f (sqIterate a n))
            (f (sqIterate a (n + 1)))
          rw [norm_mul, ← sq] at htri
          have hfn := hf (sqIterate a n) (sqIterate a n)
          rw [← hdef, norm_sub_rev] at hfn
          linarith
        have hnonneg : 0 ≤ δ + (2 : ℝ) ^ n * r := by positivity
        have hsq_le : (δ + (2 : ℝ) ^ n * r) ^ 2 ≤ ‖f (sqIterate a n)‖ ^ 2 :=
          pow_le_pow_left₀ hnonneg ih 2
        have hpol : δ + (2 : ℝ) ^ (n + 1) * r ≤ (δ + (2 : ℝ) ^ n * r) ^ 2 - ε := by
          have h1 : 0 ≤ 2 * (δ - 1) * ((2 : ℝ) ^ n * r) + ((2 : ℝ) ^ n * r) ^ 2 := by
            have h2n : 0 ≤ (2 : ℝ) ^ n * r := by positivity
            nlinarith [hδ_ge]
          calc
            δ + (2 : ℝ) ^ (n + 1) * r = (δ ^ 2 - ε) + 2 * ((2 : ℝ) ^ n * r) := by
              rw [hδ_sq, pow_succ']; ring
            _ ≤ (δ ^ 2 - ε) + 2 * ((2 : ℝ) ^ n * r) +
                (2 * (δ - 1) * ((2 : ℝ) ^ n * r) + ((2 : ℝ) ^ n * r) ^ 2) :=
              le_add_of_nonneg_right h1
            _ = (δ + (2 : ℝ) ^ n * r) ^ 2 - ε := by ring
        linarith
    refine Or.inl fun x y ↦ ?_
    by_contra hne
    let η : ℝ := ‖f (x * y) - f x * f y‖
    have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 + ‖f x‖) * ε / (η * r))
    have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    have hbd_n := baker_norm_mul_sub_le hf x y (sqIterate a n)
    have hlow : η * (δ + (2 : ℝ) ^ n * r) ≤ η * ‖f (sqIterate a n)‖ :=
      mul_le_mul_of_nonneg_left (hgrow n) hη.le
    have hgt : (2 + ‖f x‖) * ε < η * (δ + (2 : ℝ) ^ n * r) := by
      have h1 : (2 + ‖f x‖) * ε < (n : ℝ) * (η * r) := (div_lt_iff₀ (mul_pos hη hr)).mp hn
      have h2 : (n : ℝ) * (η * r) < (2 : ℝ) ^ n * (η * r) :=
        mul_lt_mul_of_pos_right hpow_gt (mul_pos hη hr)
      have h3 : 0 ≤ η * δ := mul_nonneg hη.le (by positivity)
      linarith [show η * (δ + (2 : ℝ) ^ n * r) = η * δ + (2 : ℝ) ^ n * (η * r) by ring]
    linarith

/-- **Baker's exponential superstability theorem** (`main.tex` L343-349, `\label{b1}`): for every
semigroup `S` and `ε > 0`, `f (x * y) = f x * f y` is superstable on `(S, ℂ)` with sharp
controls `(ε, (1 + Real.sqrt (1 + 4 * ε)) / 2)`. -/
theorem baker_exponential_superstability {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε) :
    IsSuperstable (0 : ℂ) (cauchyMulEq S ℂ) (fun _ _ ↦ ε)
      (fun _ ↦ (1 + Real.sqrt (1 + 4 * ε)) / 2) := by
  rw [isSuperstable_iff]
  intro f hf
  have hf' : ∀ x y : S, ‖f (x * y) - f x * f y‖ ≤ ε := fun x y ↦ by
    simpa only [cauchyMulEq_lhs, cauchyMulEq_rhs, dist_eq_norm] using hf x y
  rcases baker_superstability_aux hε.le hf' with hsol | hbd
  · exact Or.inl ((cauchyMulEq_isSolution_iff f).mpr hsol)
  · exact Or.inr fun x ↦ by simpa only [dist_zero_right] using hbd x

/-- **Baker's theorem** with the weaker printed bound `1 + Real.sqrt (1 + 4 * ε) / 2` from
`main.tex` L348 (`\label{b1}`). -/
theorem baker_exponential_superstability_paper {S : Type*} [Semigroup S] {ε : ℝ} (hε : 0 < ε) :
    IsSuperstable (0 : ℂ) (cauchyMulEq S ℂ) (fun _ _ ↦ ε)
      (fun _ ↦ 1 + Real.sqrt (1 + 4 * ε) / 2) := by
  rw [isSuperstable_iff]
  intro f hf
  have h := baker_exponential_superstability (S := S) hε
  rw [isSuperstable_iff] at h
  rcases h f hf with hsol | hbd
  · exact Or.inl hsol
  · exact Or.inr fun x ↦ (hbd x).trans (by linarith)

/-- **Baker's non-multiplicative norm counterexample** (`main.tex` L357-368): on `ℂ × ℂ` equipped
with the supremum norm `‖(λ, μ)‖ = max ‖λ‖ ‖μ‖`, for every `ε > 0`, `f z = (Complex.exp z, δ)`
(where `δ² - δ = ε`) satisfies `‖f (x + y) - f x * f y‖ = ε` for all `x, y : ℂ`, `f` is
unbounded, yet `f` is not multiplicative. -/
theorem baker_nonmultiplicative_counterexample {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ × ℂ,
      (∀ x y : ℂ, ‖f (x + y) - f x * f y‖ = ε) ∧
      (∀ B : ℝ, ∃ x : ℂ, B < ‖f x‖) ∧
      ¬ (∀ x y : ℂ, f (x + y) = f x * f y) := by
  let δ : ℝ := (1 + Real.sqrt (1 + 4 * ε)) / 2
  have hsq : δ ^ 2 - δ = ε := by
    have h1 : (2 * δ - 1) ^ 2 = 1 + 4 * ε := by
      rw [show 2 * δ - 1 = Real.sqrt (1 + 4 * ε) by dsimp [δ]; ring]
      exact Real.sq_sqrt (by linarith)
    linarith
  let f : ℂ → ℂ × ℂ := fun z ↦ (Complex.exp z, (δ : ℂ))
  refine ⟨f, fun x y ↦ ?_, fun B ↦ ?_, fun hmul ↦ ?_⟩
  · have hdiff : f (x + y) - f x * f y = (0, ((δ - δ ^ 2 : ℝ) : ℂ)) := by
      ext <;> simp [f, Complex.exp_add, sq]
    rw [hdiff, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      show δ - δ ^ 2 = -ε by linarith, abs_neg, abs_of_pos hε]
    exact max_eq_right hε.le
  · obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨((n : ℝ) : ℂ), ?_⟩
    have hexp : B < Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
    refine hexp.trans_le ?_
    calc
      Real.exp (n : ℝ) = ‖Complex.exp ((n : ℝ) : ℂ)‖ := by
        rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos (n : ℝ))]
      _ ≤ max ‖Complex.exp ((n : ℝ) : ℂ)‖ ‖(δ : ℂ)‖ := le_max_left _ _
      _ = ‖f ((n : ℝ) : ℂ)‖ := rfl
  · have h0 := congrArg Prod.snd (hmul 0 0)
    simp only [f, Prod.snd_mul] at h0
    have h0r := congrArg Complex.re h0
    simp only [Complex.ofReal_re, ← Complex.ofReal_mul] at h0r
    linarith [hsq]

/-- **Counterexample to verbatim Theorem `\label{sze}`** (`main.tex` L374-384): with
`S = Multiplicative ℝ`, `g _ = 0`, `M₁ _ = 1`, `M₂ _ = 1`, and for any `δ > 0`, the map
`f x = if x = 1 then 0 else δ + 1` satisfies `f 1 * f (x * y) = g x * f y` identically,
yet fails both `∀ x, ‖f x‖ ≤ δ` and `∀ x, f x = g x * f 1`. -/
theorem szekelyhidi_counterexample :
    ¬ (∀ (S : Type) [CommGroup S] (g : S → ℂ) (M₁ M₂ : S → ℝ),
        (∀ x : S, 0 ≤ M₁ x) → (∀ y : S, 0 ≤ M₂ y) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ f : S → ℂ,
          (∀ x y : S, ‖f 1 * f (x * y) - g x * f y‖ ≤ min (M₁ x) (M₂ y)) →
          (∀ x : S, ‖f x‖ ≤ δ) ∨ (∀ x : S, f x = g x * f 1)) := by
  intro h
  obtain ⟨δ, hδ, hf⟩ := h (Multiplicative ℝ) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
  let f : Multiplicative ℝ → ℂ := fun x ↦ if x = 1 then 0 else ((δ + 1 : ℝ) : ℂ)
  have hf1 : f 1 = 0 := by simp [f]
  have hbound : ∀ x y : Multiplicative ℝ, ‖f 1 * f (x * y) - (0 : ℂ) * f y‖ ≤ min 1 1 := by
    intro x y
    rw [hf1, zero_mul, zero_mul, sub_zero, norm_zero]
    norm_num
  have hx1 : Multiplicative.ofAdd (1 : ℝ) ≠ 1 := fun heq ↦
    one_ne_zero (congrArg Multiplicative.toAdd heq)
  rcases hf f hbound with hbd | hsol
  · have h1 := hbd (Multiplicative.ofAdd (1 : ℝ))
    dsimp only [f] at h1
    rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hx1 heq), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    linarith
  · have h1 := hsol (Multiplicative.ofAdd (1 : ℝ))
    dsimp only [f] at h1
    rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hx1 heq), zero_mul] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    linarith

/-- **Quantifier-order counterexample for Székelyhidi's theorem**: even for the repaired equation
`f (x * y) = g x * f y` on `S = Multiplicative ℝ` with `g _ = 1` and `M₁ _ = M₂ _ = 1`, no single
`δ > 0` works uniformly for all `f` satisfying the inequality, as witnessed by
`f_C x = C + (1 / 2) * Real.sin (Multiplicative.toAdd x)`. -/
theorem szekelyhidi_quantifier_counterexample :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ f : Multiplicative ℝ → ℂ,
        (∀ x y : Multiplicative ℝ, ‖f (x * y) - (1 : ℂ) * f y‖ ≤ min (1 : ℝ) (1 : ℝ)) →
        (∀ x : Multiplicative ℝ, ‖f x‖ ≤ δ) ∨
          (∀ x y : Multiplicative ℝ, f (x * y) = (1 : ℂ) * f y) := by
  rintro ⟨δ, hδ, hf⟩
  let C : ℝ := δ + 1
  let f : Multiplicative ℝ → ℂ :=
    fun x ↦ ((C + (1 / 2 : ℝ) * Real.sin (Multiplicative.toAdd x) : ℝ) : ℂ)
  have hbound : ∀ x y : Multiplicative ℝ, ‖f (x * y) - (1 : ℂ) * f y‖ ≤ min (1 : ℝ) (1 : ℝ) := by
    intro x y
    rw [one_mul, min_self]
    have hsub : f (x * y) - f y =
        (((1 / 2 : ℝ) * (Real.sin (Multiplicative.toAdd x + Multiplicative.toAdd y) -
          Real.sin (Multiplicative.toAdd y)) : ℝ) : ℂ) := by
      dsimp only [f]
      rw [toAdd_mul, ← Complex.ofReal_sub]
      congr 1
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsin : |Real.sin (Multiplicative.toAdd x + Multiplicative.toAdd y) -
        Real.sin (Multiplicative.toAdd y)| ≤ 2 := by
      calc
        |Real.sin (Multiplicative.toAdd x + Multiplicative.toAdd y) -
            Real.sin (Multiplicative.toAdd y)|
            ≤ |Real.sin (Multiplicative.toAdd x + Multiplicative.toAdd y)| +
              |Real.sin (Multiplicative.toAdd y)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    linarith
  rcases hf f hbound with hbd | hsol
  · have h1 := hbd 1
    dsimp only [f] at h1
    rw [toAdd_one, Real.sin_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by dsimp [C]; linarith)] at h1
    dsimp [C] at h1
    linarith
  · have hpi := hsol (Multiplicative.ofAdd (Real.pi / 2)) 1
    rw [mul_one, one_mul] at hpi
    dsimp only [f] at hpi
    have hre := congrArg Complex.re hpi
    simp only [toAdd_ofAdd, toAdd_one, Real.sin_pi_div_two, Real.sin_zero,
      Complex.ofReal_re] at hre
    linarith

/-- **Székelyhidi's exponential superstability theorem** (monoid generalization of repaired
`\label{sze}`): on a monoid `S`, if `f, g : S → ℂ` satisfy
`‖f (x * y) - g x * f y‖ ≤ min (M₁ x) (M₂ y)`, then either `f` is bounded on `S` or
`f (x * y) = g x * f y` for all `x, y : S` (and hence `f x = g x * f 1`). -/
theorem szekelyhidi_exponential_superstability_monoid {S : Type*} [Monoid S]
    (f g : S → ℂ) (M₁ M₂ : S → ℝ)
    (hfg : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ min (M₁ x) (M₂ y)) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : S, ‖f x‖ ≤ δ) ∨
      (∀ x y : S, f (x * y) = g x * f y ∧ f x = g x * f 1) := by
  by_cases hbd : ∃ δ : ℝ, 0 < δ ∧ ∀ x : S, ‖f x‖ ≤ δ
  · exact Or.inl hbd
  · push Not at hbd
    have hunb_f : ∀ R : ℝ, ∃ u : S, R < ‖f u‖ := fun R ↦ (hbd (max R 1) (by positivity)).imp
      fun u hu ↦ (le_max_left R 1).trans_lt hu
    have hg_mul : ∀ x y : S, g (x * y) = g x * g y := by
      intro x y
      by_contra hne
      let η : ℝ := ‖g (x * y) - g x * g y‖
      have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let C : ℝ := M₁ (x * y) + M₁ x + ‖g x‖ * M₁ y
      obtain ⟨u, hu⟩ := hunb_f (C / η)
      have h1 : ‖g (x * y) * f u - f ((x * y) * u)‖ ≤ M₁ (x * y) := by
        rw [norm_sub_rev]
        exact (hfg (x * y) u).trans (min_le_left _ _)
      have h2 : ‖f (x * (y * u)) - g x * f (y * u)‖ ≤ M₁ x :=
        (hfg x (y * u)).trans (min_le_left _ _)
      have h3 : ‖g x * f (y * u) - g x * (g y * f u)‖ ≤ ‖g x‖ * M₁ y := by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hfg y u).trans (min_le_left _ _)) (norm_nonneg _)
      have hid : (g (x * y) - g x * g y) * f u =
          (g (x * y) * f u - f ((x * y) * u)) + (f (x * (y * u)) - g x * f (y * u)) +
            (g x * f (y * u) - g x * (g y * f u)) := by
        rw [mul_assoc x y u]
        ring
      have hle : η * ‖f u‖ ≤ C := by
        calc
          η * ‖f u‖ = ‖(g (x * y) - g x * g y) * f u‖ := (norm_mul _ _).symm
          _ ≤ ‖(g (x * y) * f u - f ((x * y) * u)) + (f (x * (y * u)) - g x * f (y * u))‖ +
              ‖g x * f (y * u) - g x * (g y * f u)‖ := by
            rw [hid]; exact norm_add_le _ _
          _ ≤ (‖g (x * y) * f u - f ((x * y) * u)‖ + ‖f (x * (y * u)) - g x * f (y * u)‖) +
              ‖g x * f (y * u) - g x * (g y * f u)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ C := by dsimp [C]; linarith
      have hlt : C < η * ‖f u‖ := by
        rw [mul_comm]
        exact (div_lt_iff₀ hη).mp hu
      linarith
    have hf1_ne : f 1 ≠ 0 := by
      intro hf1
      have hbd1 : ∀ u : S, ‖f u‖ ≤ M₂ 1 := fun u ↦ by
        have h := (hfg u 1).trans (min_le_right _ _)
        simpa only [mul_one, hf1, mul_zero, sub_zero] using h
      obtain ⟨u, hu⟩ := hbd (max (M₂ 1) 1) (by positivity)
      linarith [hbd1 u, le_max_left (M₂ 1) 1]
    have hunb_g : ∀ R : ℝ, ∃ u : S, R < ‖g u‖ := by
      intro R
      obtain ⟨u, hu⟩ := hunb_f (R * ‖f 1‖ + M₂ 1)
      refine ⟨u, ?_⟩
      have h1 : ‖f u‖ - ‖g u‖ * ‖f 1‖ ≤ M₂ 1 := by
        have h := (hfg u 1).trans (min_le_right _ _)
        rw [mul_one] at h
        have htri := norm_sub_norm_le (f u) (g u * f 1)
        rw [norm_mul] at htri
        exact htri.trans h
      have hf1_pos : 0 < ‖f 1‖ := norm_pos_iff.mpr hf1_ne
      nlinarith
    have hsol : ∀ x y : S, f (x * y) = g x * f y := by
      intro x y
      by_contra hne
      let η : ℝ := ‖f (x * y) - g x * f y‖
      have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let C : ℝ := M₂ (x * y) + M₂ y
      obtain ⟨u, hu⟩ := hunb_g (C / η)
      have h1 : ‖g u * f (x * y) - f (u * (x * y))‖ ≤ M₂ (x * y) := by
        rw [norm_sub_rev]
        exact (hfg u (x * y)).trans (min_le_right _ _)
      have h2 : ‖f ((u * x) * y) - g (u * x) * f y‖ ≤ M₂ y :=
        (hfg (u * x) y).trans (min_le_right _ _)
      have hid : g u * (f (x * y) - g x * f y) =
          (g u * f (x * y) - f (u * (x * y))) + (f ((u * x) * y) - g (u * x) * f y) := by
        rw [mul_assoc u x y, hg_mul u x]
        ring
      have hle : ‖g u‖ * η ≤ C := by
        calc
          ‖g u‖ * η = ‖g u * (f (x * y) - g x * f y)‖ := (norm_mul _ _).symm
          _ ≤ ‖g u * f (x * y) - f (u * (x * y))‖ + ‖f ((u * x) * y) - g (u * x) * f y‖ := by
            rw [hid]; exact norm_add_le _ _
          _ ≤ C := by dsimp [C]; linarith
      have hlt : C < ‖g u‖ * η := (div_lt_iff₀ hη).mp hu
      linarith
    refine Or.inr fun x y ↦ ⟨hsol x y, ?_⟩
    simpa only [mul_one] using hsol x 1

/-- **Székelyhidi's exponential superstability theorem** (repaired `\label{sze}`, `main.tex`
L374-384): on an abelian group `S`, if `f, g : S → ℂ` satisfy
`‖f (x * y) - g x * f y‖ ≤ min (M₁ x) (M₂ y)` for all `x, y : S`, then either `f` is bounded on
`S` (`∃ δ > 0, ∀ x, ‖f x‖ ≤ δ`, with `δ` depending on `f`) or `f (x * y) = g x * f y` for all
`x, y : S` and `f x = g x * f 1` for all `x : S`. -/
theorem szekelyhidi_exponential_superstability {S : Type*} [CommGroup S]
    (f g : S → ℂ) (M₁ M₂ : S → ℝ)
    (hfg : ∀ x y : S, ‖f (x * y) - g x * f y‖ ≤ min (M₁ x) (M₂ y)) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : S, ‖f x‖ ≤ δ) ∨
      (∀ x y : S, f (x * y) = g x * f y ∧ f x = g x * f 1) :=
  szekelyhidi_exponential_superstability_monoid f g M₁ M₂ hfg

private lemma rpow_norm_add_le {S : Type*} [SeminormedAddCommGroup S] {p : ℝ} (hp : 0 ≤ p)
    (y z : S) : ‖y + z‖ ^ p ≤ (2 : ℝ) ^ p * (‖y‖ ^ p + ‖z‖ ^ p) := by
  have hle : ‖y + z‖ ≤ 2 * max ‖y‖ ‖z‖ := by
    calc
      ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
      _ ≤ max ‖y‖ ‖z‖ + max ‖y‖ ‖z‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖y‖ ‖z‖ := by ring
  have hmax : (max ‖y‖ ‖z‖) ^ p ≤ ‖y‖ ^ p + ‖z‖ ^ p := by
    rcases le_total ‖y‖ ‖z‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg y) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg z) _)
  calc
    ‖y + z‖ ^ p ≤ (2 * max ‖y‖ ‖z‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hle hp
    _ = (2 : ℝ) ^ p * (max ‖y‖ ‖z‖) ^ p :=
      Real.mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg y))
    _ ≤ (2 : ℝ) ^ p * (‖y‖ ^ p + ‖z‖ ^ p) :=
      mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)

/-- **Găvruta's mixed superstability theorem** (`main.tex` L400-408, `\label{gavr}`): let `S` be a
real normed space and `B` a normed ring with multiplicative norm (generalizing normed algebra `B`
in `main.tex`). For every `θ > 0` and `p > 0`, any `f : S → B` satisfying
`‖f (x + y) - f x * f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p)` is either multiplicative
(`f (x + y) = f x * f y`) or satisfies
`‖f x‖ ≤ (1 / 2) * (2 ^ p + Real.sqrt (4 ^ p + 8 * θ)) * ‖x‖ ^ p` for all `1 ≤ ‖x‖`. -/
theorem gavruta_mixed_superstability {S B : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedRing B] [NormMulClass B] {θ p : ℝ} (hθ : 0 < θ) (hp : 0 < p)
    {f : S → B} (hf : ∀ x y : S, ‖f (x + y) - f x * f y‖ ≤ θ * (‖x‖ ^ p + ‖y‖ ^ p)) :
    (∀ x y : S, f (x + y) = f x * f y) ∨
      ∀ x : S, 1 ≤ ‖x‖ →
        ‖f x‖ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ p + Real.sqrt ((4 : ℝ) ^ p + 8 * θ)) * ‖x‖ ^ p := by
  let a : ℝ := (2 : ℝ) ^ p
  have ha_pos : 0 < a := Real.rpow_pos_of_pos two_pos p
  have h4p : (4 : ℝ) ^ p = a ^ 2 := by
    calc
      (4 : ℝ) ^ p = ((2 : ℝ) ^ (2 : ℝ)) ^ p := by norm_num
      _ = (2 : ℝ) ^ (2 * p) := (Real.rpow_mul two_pos.le 2 p).symm
      _ = (2 : ℝ) ^ (p * 2) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ p) ^ (2 : ℝ) := Real.rpow_mul two_pos.le p 2
      _ = a ^ 2 := Real.rpow_two a
  let C : ℝ := (1 / 2 : ℝ) * (a + Real.sqrt ((4 : ℝ) ^ p + 8 * θ))
  have hC_gt : a < C := by
    have hsqrt_gt : a < Real.sqrt (a ^ 2 + 8 * θ) := by
      calc
        a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_pos.le).symm
        _ < Real.sqrt (a ^ 2 + 8 * θ) := Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    dsimp [C]
    rw [h4p]
    linarith
  have hC_sq : C ^ 2 - 2 * θ = a * C := by
    have hsq : (2 * C - a) ^ 2 = a ^ 2 + 8 * θ := by
      rw [show 2 * C - a = Real.sqrt ((4 : ℝ) ^ p + 8 * θ) by dsimp [C]; ring,
        Real.sq_sqrt (by positivity), h4p]
    linarith
  by_cases hbd : ∀ x : S, 1 ≤ ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ p
  · exact Or.inr hbd
  · push Not at hbd
    obtain ⟨x₀, hx₀_ge, hx₀_lt⟩ := hbd
    let xSeq : ℕ → S := fun n ↦ ((2 : ℝ) ^ n) • x₀
    have hxSeq_norm : ∀ n : ℕ, 1 ≤ ‖xSeq n‖ := fun n ↦ by
      dsimp only [xSeq]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hxSeq_rpow : ∀ n : ℕ, 1 ≤ ‖xSeq n‖ ^ p := fun n ↦
      Real.one_le_rpow (hxSeq_norm n) hp.le
    have hxSeq_add : ∀ n : ℕ, xSeq n + xSeq n = xSeq (n + 1) := fun n ↦ by
      dsimp only [xSeq]
      rw [← add_smul, pow_succ']
      congr 1
      ring
    have hxSeq_rpow_succ : ∀ n : ℕ, ‖xSeq (n + 1)‖ ^ p = a * ‖xSeq n‖ ^ p := fun n ↦ by
      rw [← hxSeq_add n, ← two_smul ℝ (xSeq n), norm_smul, Real.norm_ofNat,
        Real.mul_rpow zero_le_two (norm_nonneg _)]
    let u : ℕ → ℝ := fun n ↦ ‖f (xSeq n)‖ / ‖xSeq n‖ ^ p
    let δ₀ : ℝ := u 0 - C
    have hδ₀ : 0 < δ₀ := by
      dsimp only [δ₀, u, xSeq]
      simp only [pow_zero, one_smul]
      exact sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < ‖x₀‖ ^ p)).mpr hx₀_lt)
    have hgrow : ∀ n : ℕ, C + (2 : ℝ) ^ n * δ₀ ≤ u n := by
      intro n
      induction n with
      | zero => simp [δ₀]
      | succ n ih =>
        let d : ℝ := u n - C
        have hd : (2 : ℝ) ^ n * δ₀ ≤ d := by dsimp [d]; linarith
        have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
        have hfn : ‖f (xSeq n)‖ = u n * ‖xSeq n‖ ^ p := by
          dsimp only [u]
          rw [div_mul_cancel₀ _ (by linarith [hxSeq_rpow n])]
        have hstep : ‖f (xSeq n)‖ ^ 2 - 2 * θ * ‖xSeq n‖ ^ p ≤ ‖f (xSeq (n + 1))‖ := by
          have htri := norm_sub_norm_le (f (xSeq n) * f (xSeq n)) (f (xSeq n + xSeq n))
          rw [norm_mul, ← sq, norm_sub_rev, hxSeq_add n] at htri
          have hfn2 := hf (xSeq n) (xSeq n)
          rw [hxSeq_add n] at hfn2
          linarith
        have hpow_ge : ‖xSeq n‖ ^ p ≤ (‖xSeq n‖ ^ p) ^ 2 := by nlinarith [hxSeq_rpow n]
        have hu_sq : (u n ^ 2 - 2 * θ) * ‖xSeq n‖ ^ p ≤
            ‖f (xSeq n)‖ ^ 2 - 2 * θ * ‖xSeq n‖ ^ p := by
          rw [hfn, mul_pow]
          have h1 : 0 ≤ u n ^ 2 := sq_nonneg _
          nlinarith
        have hu_succ : (u n ^ 2 - 2 * θ) / a ≤ u (n + 1) := by
          dsimp only [u]
          rw [hxSeq_rpow_succ n,
            div_le_div_iff₀ ha_pos (mul_pos ha_pos (by linarith [hxSeq_rpow n]))]
          have hmain : (u n ^ 2 - 2 * θ) * ‖xSeq n‖ ^ p ≤ ‖f (xSeq (n + 1))‖ :=
            hu_sq.trans hstep
          have := mul_le_mul_of_nonneg_left hmain ha_pos.le
          linarith
        have hpol : a * (C + 2 * d) ≤ u n ^ 2 - 2 * θ := by
          have hun_eq : u n = C + d := by dsimp [d]; ring
          rw [hun_eq]
          have hlin : a * (C + 2 * d) ≤ (C + d) ^ 2 - 2 * θ ↔
              0 ≤ 2 * (C - a) * d + d ^ 2 := by
            constructor <;> intro h <;> linarith [hC_sq]
          exact hlin.mpr (by nlinarith [hC_gt, hd_pos])
        have hdiv : C + 2 * d ≤ (u n ^ 2 - 2 * θ) / a := (le_div_iff₀ ha_pos).mpr (by linarith)
        have h2d : C + (2 : ℝ) ^ (n + 1) * δ₀ ≤ C + 2 * d := by rw [pow_succ']; linarith
        exact h2d.trans (hdiv.trans hu_succ)
    refine Or.inl fun x y ↦ ?_
    by_contra hne
    let η : ℝ := ‖f (x + y) - f x * f y‖
    have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let K : ℝ := θ * (1 + a + ‖f x‖ + ‖x + y‖ ^ p + ‖x‖ ^ p + a * ‖y‖ ^ p + ‖f x‖ * ‖y‖ ^ p)
    obtain ⟨n, hn⟩ := exists_nat_gt (K / (η * δ₀))
    have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    let z : S := xSeq n
    have hz_rpow : 1 ≤ ‖z‖ ^ p := hxSeq_rpow n
    have h1 : ‖f (x + y) * f z - f ((x + y) + z)‖ ≤ θ * (‖x + y‖ ^ p + ‖z‖ ^ p) := by
      rw [norm_sub_rev]
      exact hf (x + y) z
    have h2 : ‖f (x + (y + z)) - f x * f (y + z)‖ ≤ θ * (‖x‖ ^ p + a * (‖y‖ ^ p + ‖z‖ ^ p)) := by
      refine (hf x (y + z)).trans (mul_le_mul_of_nonneg_left ?_ hθ.le)
      exact add_le_add le_rfl (rpow_norm_add_le hp.le y z)
    have h3 : ‖f x * f (y + z) - f x * (f y * f z)‖ ≤ ‖f x‖ * (θ * (‖y‖ ^ p + ‖z‖ ^ p)) := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hf y z) (norm_nonneg _)
    have hid : (f (x + y) - f x * f y) * f z =
        (f (x + y) * f z - f ((x + y) + z)) + (f (x + (y + z)) - f x * f (y + z)) +
          (f x * f (y + z) - f x * (f y * f z)) := by
      rw [add_assoc x y z]
      noncomm_ring
    have hle : η * ‖f z‖ ≤ K * ‖z‖ ^ p := by
      have hnorm : η * ‖f z‖ ≤ θ * (‖x + y‖ ^ p + ‖z‖ ^ p) +
          θ * (‖x‖ ^ p + a * (‖y‖ ^ p + ‖z‖ ^ p)) +
          ‖f x‖ * (θ * (‖y‖ ^ p + ‖z‖ ^ p)) := by
        calc
          η * ‖f z‖ = ‖(f (x + y) - f x * f y) * f z‖ := (norm_mul _ _).symm
          _ ≤ ‖(f (x + y) * f z - f ((x + y) + z)) + (f (x + (y + z)) - f x * f (y + z))‖ +
              ‖f x * f (y + z) - f x * (f y * f z)‖ := by
            rw [hid]; exact norm_add_le _ _
          _ ≤ (‖f (x + y) * f z - f ((x + y) + z)‖ + ‖f (x + (y + z)) - f x * f (y + z)‖) +
              ‖f x * f (y + z) - f x * (f y * f z)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add h1 h2) h3
      have hconst : θ * (‖x + y‖ ^ p + ‖x‖ ^ p + a * ‖y‖ ^ p + ‖f x‖ * ‖y‖ ^ p) ≤
          θ * (‖x + y‖ ^ p + ‖x‖ ^ p + a * ‖y‖ ^ p + ‖f x‖ * ‖y‖ ^ p) * ‖z‖ ^ p :=
        le_mul_of_one_le_right (mul_nonneg hθ.le (by positivity)) hz_rpow
      have hsum : θ * (‖x + y‖ ^ p + ‖z‖ ^ p) + θ * (‖x‖ ^ p + a * (‖y‖ ^ p + ‖z‖ ^ p)) +
          ‖f x‖ * (θ * (‖y‖ ^ p + ‖z‖ ^ p)) =
          θ * (‖x + y‖ ^ p + ‖x‖ ^ p + a * ‖y‖ ^ p + ‖f x‖ * ‖y‖ ^ p) +
            θ * (1 + a + ‖f x‖) * ‖z‖ ^ p := by ring
      have hK : K * ‖z‖ ^ p =
          θ * (‖x + y‖ ^ p + ‖x‖ ^ p + a * ‖y‖ ^ p + ‖f x‖ * ‖y‖ ^ p) * ‖z‖ ^ p +
            θ * (1 + a + ‖f x‖) * ‖z‖ ^ p := by dsimp [K]; ring
      linarith
    have hu_le : η * u n ≤ K := by
      have hz_pos : 0 < ‖z‖ ^ p := by linarith
      dsimp only [u]
      rw [show z = xSeq n from rfl] at hle
      have hdiv : η * (‖f (xSeq n)‖ / ‖xSeq n‖ ^ p) = (η * ‖f (xSeq n)‖) / ‖xSeq n‖ ^ p := by ring
      rw [hdiv]
      exact (div_le_iff₀ hz_pos).mpr hle
    have hgt : K < η * u n := by
      have h1 : K < (n : ℝ) * (η * δ₀) := (div_lt_iff₀ (mul_pos hη hδ₀)).mp hn
      have h2 : (n : ℝ) * (η * δ₀) < (2 : ℝ) ^ n * (η * δ₀) :=
        mul_lt_mul_of_pos_right hpow_gt (mul_pos hη hδ₀)
      have h3 : 0 ≤ η * C := mul_nonneg hη.le (by linarith [ha_pos, hC_gt])
      have h4 : η * (C + (2 : ℝ) ^ n * δ₀) ≤ η * u n := mul_le_mul_of_nonneg_left (hgrow n) hη.le
      linarith [show η * (C + (2 : ℝ) ^ n * δ₀) = η * C + (2 : ℝ) ^ n * (η * δ₀) by ring]
    linarith

end ExponentialSuperstability

section AsymptoticAndSkof

private lemma skof_restricted_three_delta {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [Nontrivial E₁] [NormedAddCommGroup E₂]
    {a δ : ℝ} (ha : 0 < a) {f : E₁ → E₂}
    (hf : ∀ x y : E₁, a < ‖x‖ + ‖y‖ → ‖f (x + y) - f x - f y‖ ≤ δ)
    (x y : E₁) : ‖f (x + y) - f x - f y‖ ≤ 3 * δ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E₁)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let R : ℝ := a + ‖x‖ + ‖y‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let z : E₁ := (R / ‖e‖) • e
  have hz_norm : ‖z‖ = R := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le he_pos.le),
      div_mul_cancel₀ R he_pos.ne']
  have h_xyz : a < ‖x + y‖ + ‖z‖ := by
    have : 0 ≤ ‖x + y‖ := norm_nonneg _
    have : 0 ≤ ‖x‖ := norm_nonneg _
    have : 0 ≤ ‖y‖ := norm_nonneg _
    linarith [hz_norm]
  have h_yz_norm : a + ‖x‖ + 1 ≤ ‖y + z‖ := by
    have htri : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (y + z) y
    linarith [hz_norm]
  have h_x_yz : a < ‖x‖ + ‖y + z‖ := by
    have : 0 ≤ ‖x‖ := norm_nonneg _
    linarith
  have h_yz : a < ‖y‖ + ‖z‖ := by
    have : 0 ≤ ‖x‖ := norm_nonneg _
    have : 0 ≤ ‖y‖ := norm_nonneg _
    linarith [hz_norm]
  have h1 : ‖-(f ((x + y) + z) - f (x + y) - f z)‖ ≤ δ := by
    rw [norm_neg]
    exact hf (x + y) z h_xyz
  have h2 : ‖f (x + (y + z)) - f x - f (y + z)‖ ≤ δ := hf x (y + z) h_x_yz
  have h3 : ‖f (y + z) - f y - f z‖ ≤ δ := hf y z h_yz
  have hid : f (x + y) - f x - f y =
      -(f ((x + y) + z) - f (x + y) - f z) + (f (x + (y + z)) - f x - f (y + z)) +
        (f (y + z) - f y - f z) := by
    rw [add_assoc x y z]
    abel
  calc
    ‖f (x + y) - f x - f y‖
        ≤ ‖-(f ((x + y) + z) - f (x + y) - f z) + (f (x + (y + z)) - f x - f (y + z))‖ +
          ‖f (y + z) - f y - f z‖ := by
      rw [hid]; exact norm_add_le _ _
    _ ≤ (‖-(f ((x + y) + z) - f (x + y) - f z)‖ + ‖f (x + (y + z)) - f x - f (y + z)‖) +
        ‖f (y + z) - f y - f z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (δ + δ) + δ := add_le_add (add_le_add h1 h2) h3
    _ = 3 * δ := by ring

/-- **Skof's restricted-domain stability theorem** (sharp `3δ` bound, `main.tex` L472-482). -/
theorem skof_restricted_additive_sharp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [Nontrivial E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {f : E₁ → E₂}
    (hf : ∀ x y : E₁, a < ‖x‖ + ‖y‖ → ‖f (x + y) - f x - f y‖ ≤ δ) :
    ∃! A : E₁ →+ E₂, ∀ x : E₁, ‖f x - A x‖ ≤ 3 * δ := by
  have hf3 : ∀ x y : E₁, ‖f (x + y) - (f x + f y)‖ ≤ 3 * δ := fun x y ↦ by
    simpa only [sub_add_eq_sub_sub] using skof_restricted_three_delta ha hf x y
  obtain ⟨A, -, hbd, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers (by linarith) hf3
  exact ⟨A, hbd, fun A' hbd' ↦ huniq A' ⟨3 * δ, hbd'⟩⟩

/-- **Skof's restricted-domain stability theorem** (`main.tex` L472-482): if
`‖f (x + y) - f x - f y‖ ≤ δ` whenever `‖x‖ + ‖y‖ > a`, there exists a unique additive map
`A : E₁ →+ E₂` such that `‖f x - A x‖ ≤ 9 * δ` for all `x : E₁`. -/
theorem skof_restricted_additive {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [Nontrivial E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {f : E₁ → E₂}
    (hf : ∀ x y : E₁, a < ‖x‖ + ‖y‖ → ‖f (x + y) - f x - f y‖ ≤ δ) :
    ∃! A : E₁ →+ E₂, ∀ x : E₁, ‖f x - A x‖ ≤ 9 * δ := by
  have hf3 : ∀ x y : E₁, ‖f (x + y) - (f x + f y)‖ ≤ 3 * δ := fun x y ↦ by
    simpa only [sub_add_eq_sub_sub] using skof_restricted_three_delta ha hf x y
  obtain ⟨A, -, hbd, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers (by linarith) hf3
  refine ⟨A, fun x ↦ (hbd x).trans (by linarith), fun A' hbd' ↦ huniq A' ⟨9 * δ, hbd'⟩⟩

/-- **Skof's asymptotic characterization of additive maps** (`main.tex` L487-496, `\label{11}`):
on a nontrivial real normed space `E₁` and a real Banach space `E₂`, `f : E₁ → E₂` satisfies
`‖f (x + y) - f x - f y‖ → 0` as `‖x‖ + ‖y‖ → ∞` if and only if `f` is additive everywhere. -/
theorem skof_asymptotic_additive {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [Nontrivial E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (f : E₁ → E₂) :
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖)
        (comap (fun p : E₁ × E₁ ↦ ‖p.1‖ + ‖p.2‖) atTop) (𝓝 0) ↔
      ∀ x y : E₁, f (x + y) - f x - f y = 0 := by
  constructor
  · intro htend
    rw [Metric.tendsto_nhds] at htend
    have hforall : ∀ ε : ℝ, 0 < ε → ∃ A : E₁ →+ E₂, ∀ x : E₁, ‖f x - A x‖ ≤ ε := by
      intro ε hε
      have hev := htend (ε / 9) (by linarith)
      rw [Filter.eventually_comap, Filter.eventually_atTop] at hev
      obtain ⟨a₀, ha₀⟩ := hev
      let a : ℝ := max a₀ 1
      have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right a₀ 1)
      have hres : ∀ x y : E₁, a < ‖x‖ + ‖y‖ → ‖f (x + y) - f x - f y‖ ≤ ε / 9 := by
        intro x y hxy
        have hlt := ha₀ (‖x‖ + ‖y‖) (le_trans (le_max_left a₀ 1) hxy.le) (x, y) rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact hlt.le
      obtain ⟨A, hA, -⟩ := skof_restricted_additive ha (by linarith : 0 < ε / 9) hres
      exact ⟨A, fun x ↦ (hA x).trans (by linarith)⟩
    obtain ⟨A₁, hA₁⟩ := hforall 1 zero_lt_one
    have hfA₁ : f = ⇑A₁ := by
      ext x
      have hzero : ∀ ε : ℝ, 0 < ε → ‖f x - A₁ x‖ ≤ ε := by
        intro ε hε
        obtain ⟨Aε, hAε⟩ := hforall ε hε
        have hadd1 : ∀ u v : E₁, ‖f (u + v) - (f u + f v)‖ ≤ 3 * (1 : ℝ) := fun u v ↦ by
          calc
            ‖f (u + v) - (f u + f v)‖
                = ‖(f (u + v) - A₁ (u + v)) - (f u - A₁ u) - (f v - A₁ v)‖ := by
                  rw [map_add]; congr 1; abel
            _ ≤ ‖f (u + v) - A₁ (u + v)‖ + ‖f u - A₁ u‖ + ‖f v - A₁ v‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
            _ ≤ 1 + 1 + 1 := add_le_add (add_le_add (hA₁ _) (hA₁ _)) (hA₁ _)
            _ = 3 * 1 := by ring
        obtain ⟨A, -, -, huniq⟩ :=
          WeightedFunctionSpace.exists_addMonoidHom_hyers (by norm_num) hadd1
        have h1 : A₁ = A := huniq A₁ ⟨1, hA₁⟩
        have h2 : Aε = A := huniq Aε ⟨ε, hAε⟩
        rw [h1, ← h2]
        exact hAε x
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
        simpa only [zero_add] using hzero ε hε))
    intro x y
    rw [hfA₁, map_add]
    abel
  · intro hadd
    have hconst : (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖) = fun _ ↦ 0 := by
      ext p
      rw [hadd p.1 p.2, norm_zero]
    rw [hconst]
    exact tendsto_const_nhds

/-- **Counterexample showing nontriviality is required in Skof's theorems**: on `E₁ = Fin 0 → ℝ`
and `E₂ = ℝ`, the constant map `f _ = 1` satisfies both `a < ‖x‖ + ‖y‖ → ...` (with `a = 1`,
`δ = 1 / 20`) and the asymptotic filter condition vacuously, yet fails both `∃ A, ‖f x - A x‖ ≤ 9δ`
and additivity. -/
theorem skof_trivial_domain_counterexample :
    let E₁ := Fin 0 → ℝ
    let f : E₁ → ℝ := fun _ ↦ 1
    (∀ x y : E₁, 1 < ‖x‖ + ‖y‖ → ‖f (x + y) - f x - f y‖ ≤ (1 / 20 : ℝ)) ∧
    (¬ ∃ A : E₁ →+ ℝ, ∀ x : E₁, ‖f x - A x‖ ≤ 9 * (1 / 20 : ℝ)) ∧
    Tendsto (fun p : E₁ × E₁ ↦ ‖f (p.1 + p.2) - f p.1 - f p.2‖)
      (comap (fun p : E₁ × E₁ ↦ ‖p.1‖ + ‖p.2‖) atTop) (𝓝 0) ∧
    ¬ (∀ x y : E₁, f (x + y) - f x - f y = 0) := by
  intro E₁ f
  have hnorm0 : ∀ x : E₁, ‖x‖ = 0 := fun x ↦ by
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, norm_zero]
  refine ⟨fun x y hxy ↦ ?_, ?_, ?_, fun hadd ↦ ?_⟩
  · exfalso
    rw [hnorm0 x, hnorm0 y, add_zero] at hxy
    linarith
  · rintro ⟨A, hA⟩
    have h0 := hA 0
    rw [map_zero, sub_zero, Real.norm_eq_abs, abs_one] at h0
    norm_num at h0
  · have hbot : comap (fun p : E₁ × E₁ ↦ ‖p.1‖ + ‖p.2‖) atTop = ⊥ := by
      rw [Filter.comap_eq_bot_iff_compl_range]
      refine Filter.mem_of_superset (Filter.Ici_mem_atTop 1) ?_
      rintro x hx ⟨p, rfl⟩
      change 1 ≤ ‖p.1‖ + ‖p.2‖ at hx
      rw [hnorm0 p.1, hnorm0 p.2, add_zero] at hx
      linarith
    rw [hbot]
    exact tendsto_bot
  · have h0 := hadd 0 0
    dsimp only [f] at h0
    norm_num at h0

end AsymptoticAndSkof

section FixedPointPrinciples

/-- **Diaz–Margolis fixed-point alternative** (`main.tex` L622-636, `\label{3.1}`): on a generalized
complete metric space `(X, d)`, for every contraction `J : X → X` with constant `L < 1` and every
`x : X`, either `edist (J^[n] x) (J^[n + 1] x) = ⊤` for all `n : ℕ`, or there exists `n₀ > 0`
such that `(1)` all steps from `n₀` onward are finite, `(2)` `J^[n] x` converges to a fixed
point `yStar`, `(3)` `yStar` is the unique fixed point in `{y | edist (J^[n₀] x) y < ⊤}`, and
`(4)` `edist y yStar ≤ (1 / (1 - L)) * edist (J y) y` on that component. -/
theorem diaz_margolis_alternative_paper {X : Type*} [EMetricSpace X] [CompleteSpace X]
    {L : ℝ≥0} {J : X → X} (hJ : ContractingWith L J) (x : X) :
    (∀ n : ℕ, edist (J^[n] x) (J^[n + 1] x) = ⊤) ∨
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ yStar : X,
        (∀ n ≥ n₀, edist (J^[n] x) (J^[n + 1] x) < ⊤) ∧
        IsFixedPt J yStar ∧
        Tendsto (fun n ↦ J^[n] x) atTop (𝓝 yStar) ∧
        edist (J^[n₀] x) yStar < ⊤ ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ → IsFixedPt J y → y = yStar) ∧
        (∀ y : X, edist (J^[n₀] x) y < ⊤ →
          edist y yStar ≤ (1 / (1 - (L : ℝ≥0∞))) * edist (J y) y) := by
  rcases hJ.diaz_margolis_alternative x with hall | ⟨n₀, hn₀, yStar, hfin, hfix, htend, hcomp,
      huniq, hbound⟩
  · exact Or.inl hall
  · refine Or.inr ⟨n₀, hn₀, yStar, hfin, hfix, htend, hcomp, huniq, fun y hy ↦ ?_⟩
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hbound y hy

/-- **Banach's contraction principle** (`main.tex` L637-651, `\label{3.1.1}`): on a nonempty
complete metric space `(X, d)`, every contraction `J : X → X` with constant `L < 1` has a unique
fixed point `xStar` which is globally attractive and satisfies all three a priori and a posteriori
error estimates. -/
theorem banach_contraction_principle_paper {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {L : ℝ≥0} {J : X → X} (hJ : ContractingWith L J) :
    ∃ xStar : X,
      IsFixedPt J xStar ∧
      (∀ y : X, IsFixedPt J y → y = xStar) ∧
      (∀ x : X, Tendsto (fun n ↦ J^[n] x) atTop (𝓝 xStar)) ∧
      ∀ (n : ℕ) (x : X),
        dist (J^[n] x) xStar ≤ (L : ℝ) ^ n * dist x xStar ∧
        dist (J^[n] x) xStar ≤ (1 / (1 - (L : ℝ))) * dist (J^[n] x) (J^[n + 1] x) ∧
        dist x xStar ≤ (1 / (1 - (L : ℝ))) * dist (J x) x := by
  let xStar := hJ.fixedPoint J
  have hfix : IsFixedPt J xStar := hJ.fixedPoint_isFixedPt
  refine ⟨xStar, hfix, fun y hy ↦ hJ.fixedPoint_unique hy, fun x ↦ hJ.tendsto_iterate_fixedPoint x,
    fun n x ↦ ⟨?_, ?_, ?_⟩⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      calc
        dist (J (J^[n] x)) xStar = dist (J (J^[n] x)) (J xStar) := by rw [hfix.eq]
        _ ≤ (L : ℝ) * dist (J^[n] x) xStar := hJ.dist_le_mul (J^[n] x) xStar
        _ ≤ (L : ℝ) * ((L : ℝ) ^ n * dist x xStar) :=
          mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg L)
  · rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact hJ.aposteriori_dist_iterate_fixedPoint_le x n
  · rw [one_div, mul_comm, ← div_eq_mul_inv, dist_comm (J x) x]
    exact hJ.dist_fixedPoint_le x

end FixedPointPrinciples

end Papers.arxiv_1406_1979
