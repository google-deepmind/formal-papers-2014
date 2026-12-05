module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import CslibFrontier.Foundations.Analysis.LpNorm
public import Papers.toc_v010a002.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Background Bounds and Random-Restriction Identities

Formalizes Theorems 2.1, 2.2, and 2.3 (Section 2.1) together with Fact 3.4 and Lemma 3.3
(Section 3) of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`), strictly under standard Lean axioms.

## Main results

* `Papers.toc_v010a002.theorem_2_1`: Bonami hypercontractivity (`‖p‖_q ≤ (q - 1)^{d/2} ‖p‖_2`).
* `Papers.toc_v010a002.theorem_2_2`: low-degree tail concentration bound for `t > e^d`.
* `Papers.toc_v010a002.theorem_2_3`: weak anti-concentration bound with `C₀ = 120`.
* `Papers.toc_v010a002.fact_3_4_coeff`, `Papers.toc_v010a002.fact_3_4_expect_sq`: Fourier
  coefficients of restricted polynomials and their second moments.
* `Papers.toc_v010a002.lemma_3_3`: expected influence preservation under random restrictions.
* `Papers.toc_v010a002.lpNorm_two_sum_le`: triangle inequality for `lpNorm 2` on finite sums.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section BackgroundBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2.1** (`paper.md:136`, Bonami hypercontractivity): for any degree-`d` polynomial `p`
on the Boolean cube and `q > 2`, `‖p‖_q ≤ (q - 1)^{d / 2} ‖p‖_2`. -/
theorem theorem_2_1 {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    {q : ℝ} (hq : 2 < q) :
    lpNorm q p ≤ (q - 1) ^ ((d : ℝ) / 2) * lpNorm 2 p := by
  have hq1 : 0 ≤ q - 1 := by linarith
  have h := lpNorm_le_sqrt_pow_mul_lpNorm_two hq.le hp
  have hrpow : √(q - 1) ^ d = (q - 1) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq1]
    ring_nf
  rwa [hrpow] at h

/-- **Theorem 2.2** (`paper.md:146`, concentration for low-degree polynomials): for any degree-`d`
polynomial `p` (`d ≥ 1`, `‖p‖_2 > 0`) and `t > e^d`,
`Pr_x[|p x| ≥ t ‖p‖_2] ≤ exp(-(d / (2 e)) * t^{2/d})`. -/
theorem theorem_2_2 {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hp0 : 0 < lpNorm 2 p) {t : ℝ} (ht : Real.exp d < t) :
    (dens ({x : ι → Bool | t * lpNorm 2 p ≤ |p x|} : Finset (ι → Bool)) : ℝ) ≤
      Real.exp (-((d : ℝ) / (2 * Real.exp 1) * t ^ (2 / (d : ℝ)))) := by
  have h2e : √(2 * Real.exp 1) ≤ Real.exp 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos 1).le, ?_⟩
    have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith [Real.exp_pos 1]
  have hpow : √(2 * Real.exp 1) ^ d ≤ t := by
    calc √(2 * Real.exp 1) ^ d ≤ (Real.exp 1) ^ d := by
          gcongr
      _ = Real.exp d := by
          rw [← Real.exp_nat_mul, mul_one]
      _ ≤ t := ht.le
  exact dens_le_exp_neg_mul_rpow hp hp0 hpow

/-- Auxiliary tail bound matching Theorem 2.2 directly from the sharper threshold `√(2 e)^d ≤ t`. -/
theorem lowDegree_tail_bound {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hp0 : 0 < lpNorm 2 p) {t : ℝ} (ht : √(2 * Real.exp 1) ^ d ≤ t) :
    (dens ({x : ι → Bool | t * lpNorm 2 p ≤ |p x|} : Finset (ι → Bool)) : ℝ) ≤
      Real.exp (-((d : ℝ) / (2 * Real.exp 1) * t ^ (2 / (d : ℝ)))) :=
  dens_le_exp_neg_mul_rpow hp hp0 ht

/-- **Theorem 2.3** (`paper.md:154`, weak anti-concentration on the Boolean cube): for any nonzero
degree-`d` polynomial `p` with `𝔼[p] = 0`,
`Pr_x[p x > C₀^{-d} ‖p‖_2] > C₀^{-d}`, where `C₀ = constC0 = 120`. -/
theorem theorem_2_3 {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hp0 : p ≠ 0) (hmean : 𝔼 x, p x = 0) :
    constC0⁻¹ ^ d <
      (dens ({x : ι → Bool | constC0⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
  classical
  -- A nonzero mean-zero polynomial must have degree `d ≥ 1`.
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    have hvar : variance p = 0 := by
      rw [variance_eq_sum_fourierCoeff_sq]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : S ≠ ∅ := (Finset.mem_filter.1 hS).2
      have hpos : 0 < #S := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hp hpos, zero_pow two_ne_zero]
    have hconst := (variance_eq_zero_iff p).1 hvar
    exact hp0 (funext fun x ↦ (hconst x).trans hmean)
  -- Define the positive part `Z x = max (p x) 0`.
  let Z : (ι → Bool) → ℝ := fun x ↦ max (p x) 0
  have hZ_nonneg : ∀ x, 0 ≤ Z x := fun x ↦ le_max_right _ _
  have hZ_eq : ∀ x, Z x = (|p x| + p x) / 2 := fun x ↦ by
    by_cases hx : 0 ≤ p x
    · simp only [Z, max_eq_left hx, abs_of_nonneg hx]; ring
    · simp only [Z, max_eq_right (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hx)]; ring
  have hEZ : 𝔼 x, Z x = lpNorm 1 p / 2 := by
    rw [expect_congr rfl fun x _ ↦ hZ_eq x, ← expect_div, expect_add_distrib, hmean, add_zero,
      lpNorm_one]
  have hL2_pos : 0 < lpNorm 2 p := by
    rw [lpNorm_two]
    exact Real.sqrt_pos.2 (Fintype.expect_sq_pos hp0)
  have hL1 : lpNorm 2 p ≤ Real.exp d * lpNorm 1 p := lpNorm_two_le_exp_mul_lpNorm_one hp
  have hEZ_lb : lpNorm 2 p ≤ 2 * Real.exp d * 𝔼 x, Z x := by
    rw [hEZ]; linarith
  have hEZ_pos : 0 < 𝔼 x, Z x := by
    have : 0 < 2 * Real.exp d * 𝔼 x, Z x := lt_of_lt_of_le hL2_pos hEZ_lb
    have hexp : 0 < 2 * Real.exp d := by positivity
    nlinarith
  have hZ_sq : 𝔼 x, Z x ^ 2 ≤ lpNorm 2 p ^ 2 := by
    rw [lpNorm_two_sq]
    refine expect_le_expect fun x _ ↦ ?_
    have hle : Z x ≤ |p x| := by
      rw [hZ_eq]; linarith [le_abs_self (p x)]
    nlinarith [hZ_nonneg x, sq_abs (p x)]
  -- Paley–Zygmund on `Z` at threshold `(𝔼 Z) / 2`.
  let A : Finset (ι → Bool) := Finset.univ.filter fun x ↦ (𝔼 y, Z y) / 2 < Z x
  let E : (ι → Bool) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hpt : ∀ x, Z x ≤ (𝔼 y, Z y) / 2 + E x * Z x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [E, hx, ↓reduceIte, one_mul]; linarith
    · have hle : Z x ≤ (𝔼 y, Z y) / 2 := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact hx
      simp only [E, hx, ↓reduceIte, zero_mul, add_zero]
      exact hle
  have hEZ_half : (𝔼 y, Z y) / 2 ≤ 𝔼 x, E x * Z x := by
    have h1 := expect_le_expect (s := Finset.univ) fun x _ ↦ hpt x
    rw [expect_add_distrib, Fintype.expect_const] at h1
    linarith
  have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ E Z
  have hE2 : 𝔼 x, E x ^ 2 = (dens A : ℝ) := Fintype.expect_boole_mem_sq A
  have hdensA_lb : ((𝔼 y, Z y) / 2) ^ 2 ≤ (dens A : ℝ) * lpNorm 2 p ^ 2 := by
    have hsq : ((𝔼 y, Z y) / 2) ^ 2 ≤ (𝔼 x, E x * Z x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEZ_half 2
    have hcs_sq : (𝔼 x, E x * Z x) ^ 2 ≤ (𝔼 x, E x ^ 2) * (𝔼 x, Z x ^ 2) := by
      have h0 : 0 ≤ 𝔼 x, E x * Z x := by linarith
      have h1 := pow_le_pow_left₀ h0 hcs 2
      rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact h1
    rw [hE2] at hcs_sq
    calc ((𝔼 y, Z y) / 2) ^ 2 ≤ (dens A : ℝ) * (𝔼 x, Z x ^ 2) := hsq.trans hcs_sq
      _ ≤ (dens A : ℝ) * lpNorm 2 p ^ 2 := by
          gcongr
  have hdensA_exp : 1 / (16 * Real.exp (2 * (d : ℝ))) ≤ (dens A : ℝ) := by
    have hsq_lb : lpNorm 2 p ^ 2 ≤ (2 * Real.exp d) ^ 2 * (𝔼 x, Z x) ^ 2 := by
      have h := pow_le_pow_left₀ hL2_pos.le hEZ_lb 2
      rwa [mul_pow] at h
    have hexp2 : Real.exp (d : ℝ) ^ 2 = Real.exp (2 * (d : ℝ)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h16 : lpNorm 2 p ^ 2 ≤ 16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) * lpNorm 2 p ^ 2 := by
      have h4 : (𝔼 y, Z y) ^ 2 ≤ 4 * ((dens A : ℝ) * lpNorm 2 p ^ 2) := by linarith
      have hnn : 0 ≤ (2 * Real.exp d) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 hnn
      have h6 : (2 * Real.exp d) ^ 2 * (4 * ((dens A : ℝ) * lpNorm 2 p ^ 2)) =
          16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) * lpNorm 2 p ^ 2 := by
        rw [mul_pow, hexp2]; ring
      linarith
    have hdiv : 1 ≤ 16 * Real.exp (2 * (d : ℝ)) * (dens A : ℝ) := by
      nlinarith [sq_pos_of_pos hL2_pos]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Compare `16 * exp(2 d)` and `4 * exp d` with `constC0 ^ d = 120 ^ d`.
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hC0_gt_exp2 : 16 * Real.exp 2 < constC0 := by
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [he2, constC0_eq]
    nlinarith [Real.exp_pos 1]
  have hpow_16 : 16 * Real.exp (2 * (d : ℝ)) < constC0 ^ d := by
    have hexp_d : Real.exp (2 * (d : ℝ)) = (Real.exp 2) ^ d := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp_d]
    have h16d : (16 : ℝ) ≤ 16 ^ d := by
      calc (16 : ℝ) = 16 ^ 1 := (pow_one 16).symm
        _ ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hd
    calc 16 * Real.exp 2 ^ d ≤ 16 ^ d * Real.exp 2 ^ d := by
          gcongr
      _ = (16 * Real.exp 2) ^ d := (mul_pow _ _ _).symm
      _ < constC0 ^ d := pow_lt_pow_left₀ hC0_gt_exp2 (by positivity) (by omega)
  have hpow_4 : 4 * Real.exp d < constC0 ^ d := by
    have h1 : 4 * Real.exp d ≤ 16 * Real.exp (2 * (d : ℝ)) := by
      have hle : Real.exp (d : ℝ) ≤ Real.exp (2 * (d : ℝ)) :=
        Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      linarith [Real.exp_pos (d : ℝ)]
    exact lt_of_le_of_lt h1 hpow_16
  have hsub : A ⊆ Finset.univ.filter fun x : ι → Bool ↦ constC0⁻¹ ^ d * lpNorm 2 p < p x := by
    intro x hx
    have hxA : (𝔼 y, Z y) / 2 < Z x := (Finset.mem_filter.1 hx).2
    have hpx_pos : 0 < p x := by
      by_contra hnp
      have hZ0 : Z x = 0 := max_eq_right (le_of_not_gt hnp)
      linarith
    have hpx_eq : p x = Z x := (max_eq_left hpx_pos.le).symm
    have hinv : constC0⁻¹ ^ d < (4 * Real.exp d)⁻¹ := by
      rw [inv_pow]
      exact inv_strictAnti₀ (by positivity) hpow_4
    have hmid : (4 * Real.exp d)⁻¹ * lpNorm 2 p ≤ (𝔼 y, Z y) / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    calc constC0⁻¹ ^ d * lpNorm 2 p < (4 * Real.exp d)⁻¹ * lpNorm 2 p := by
          gcongr
      _ ≤ (𝔼 y, Z y) / 2 := hmid
      _ < p x := by rwa [hpx_eq]
  have hstrict : constC0⁻¹ ^ d < 1 / (16 * Real.exp (2 * (d : ℝ))) := by
    rw [inv_pow, one_div]
    exact inv_strictAnti₀ (by positivity) hpow_16
  have hmono : (dens A : ℝ) ≤
      (dens ({x : ι → Bool | constC0⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  exact lt_of_lt_of_le (lt_of_lt_of_le hstrict hdensA_exp) hmono

/-- Corollary of Theorem 2.3 using `C = C₀^2` (`constC > constC0`). -/
theorem theorem_2_3_constC {d : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι d)
    (hp0 : p ≠ 0) (hmean : 𝔼 x, p x = 0) :
    constC⁻¹ ^ d <
      (dens ({x : ι → Bool | constC⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
  have hle : constC⁻¹ ^ d ≤ constC0⁻¹ ^ d := by
    rw [inv_pow, inv_pow]
    exact inv_anti₀ (pow_pos (by positivity [one_lt_constC0]) d)
      (pow_le_pow_left₀ (by positivity [one_lt_constC0]) constC0_lt_constC.le d)
  have h23 := theorem_2_3 hp hp0 hmean
  have hsub : (Finset.univ.filter fun x : ι → Bool ↦ constC0⁻¹ ^ d * lpNorm 2 p < p x) ⊆
      (Finset.univ.filter fun x : ι → Bool ↦ constC⁻¹ ^ d * lpNorm 2 p < p x) := by
    intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    have hx' : constC0⁻¹ ^ d * lpNorm 2 p < p x := (Finset.mem_filter.1 hx).2
    have hmul : constC⁻¹ ^ d * lpNorm 2 p ≤ constC0⁻¹ ^ d * lpNorm 2 p :=
      mul_le_mul_of_nonneg_right hle (lpNorm_nonneg 2 p)
    linarith
  have hmono : (dens ({x : ι → Bool | constC0⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) ≤
      (dens ({x : ι → Bool | constC⁻¹ ^ d * lpNorm 2 p < p x} : Finset (ι → Bool)) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  exact lt_of_le_of_lt hle (lt_of_lt_of_le h23 hmono)

/-! ### Fact 3.4 and Lemma 3.3 (Fourier coefficients & influences under random restrictions) -/

/-- **Fact 3.4 (part 1)** (`paper.md:217`): for `S ⊆ Hᶜ`, the `S`-th Fourier coefficient of
`restrictPoly p H ρ` is `∑_{T ⊆ H} p̂(S ∪ T) χ_T(ρ)`. -/
theorem fact_3_4_coeff (p : (ι → Bool) → ℝ) (H : Finset ι) (ρ : ι → Bool)
    {S : Finset ι} (hS : S ⊆ Hᶜ) :
    fourierCoeff (restrictPoly p H ρ) S =
      ∑ T ∈ H.powerset, fourierCoeff p (S ∪ T) * chi ℝ T ρ := by
  rw [show restrictPoly p H ρ = fun x ↦ p (Hᶜ.piecewise x ρ) from
    funext (restrictPoly_apply p H ρ), fourierCoeff_piecewise]
  refine Finset.sum_bij (fun U _ ↦ U \ Hᶜ) (fun U _ ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
    (fun T hT ↦ ?_) (fun U hU ↦ ?_)
  · refine Finset.mem_powerset.2 fun x hx ↦ ?_
    have := (Finset.mem_sdiff.1 hx).2
    simpa using this
  · have h1 : U₁ ∩ Hᶜ = S := (Finset.mem_filter.1 hU₁).2
    have h2 : U₂ ∩ Hᶜ = S := (Finset.mem_filter.1 hU₂).2
    have hp1 : U₁ ∩ Hᶜ ∪ U₁ \ Hᶜ = U₁ := by ext x; simp; tauto
    have hp2 : U₂ ∩ Hᶜ ∪ U₂ \ Hᶜ = U₂ := by ext x; simp; tauto
    rw [← hp1, ← hp2, h1, h2, hEq]
  · refine ⟨S ∪ T, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact hx
        · exact absurd (Finset.mem_powerset.1 hT hx) hxH
      · intro hx
        exact ⟨Or.inl hx, Finset.mem_compl.1 (hS hx)⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl, not_not]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact absurd hxH (Finset.mem_compl.1 (hS hx))
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, Finset.mem_powerset.1 hT hx⟩
  · have hEq : U ∩ Hᶜ = S := (Finset.mem_filter.1 hU).2
    have hp : U ∩ Hᶜ ∪ U \ Hᶜ = U := by ext x; simp; tauto
    rw [← hEq, hp]

/-- **Fact 3.4 (part 2)** (`paper.md:217`): for `S ⊆ Hᶜ`,
`𝔼_ρ[(p_ρ)^∧(S)^2] = ∑_{T ⊆ H} p̂(S ∪ T)^2`. -/
theorem fact_3_4_expect_sq (p : (ι → Bool) → ℝ) (H : Finset ι)
    {S : Finset ι} (hS : S ⊆ Hᶜ) :
    𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 =
      ∑ T ∈ H.powerset, fourierCoeff p (S ∪ T) ^ 2 := by
  rw [show (fun ρ ↦ fourierCoeff (restrictPoly p H ρ) S ^ 2) =
      (fun ρ ↦ fourierCoeff (fun x ↦ p (Hᶜ.piecewise x ρ)) S ^ 2) from
    funext fun ρ ↦ by rw [show restrictPoly p H ρ = fun x ↦ p (Hᶜ.piecewise x ρ) from
      funext (restrictPoly_apply p H ρ)]]
  rw [expect_fourierCoeff_piecewise_sq]
  refine Finset.sum_bij (fun U _ ↦ U \ Hᶜ) (fun U _ ↦ ?_) (fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_)
    (fun T hT ↦ ?_) (fun U hU ↦ ?_)
  · refine Finset.mem_powerset.2 fun x hx ↦ ?_
    simpa using (Finset.mem_sdiff.1 hx).2
  · have h1 : U₁ ∩ Hᶜ = S := (Finset.mem_filter.1 hU₁).2
    have h2 : U₂ ∩ Hᶜ = S := (Finset.mem_filter.1 hU₂).2
    have hp1 : U₁ ∩ Hᶜ ∪ U₁ \ Hᶜ = U₁ := by ext x; simp; tauto
    have hp2 : U₂ ∩ Hᶜ ∪ U₂ \ Hᶜ = U₂ := by ext x; simp; tauto
    rw [← hp1, ← hp2, h1, h2, hEq]
  · refine ⟨S ∪ T, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact hx
        · exact absurd (Finset.mem_powerset.1 hT hx) hxH
      · intro hx
        exact ⟨Or.inl hx, Finset.mem_compl.1 (hS hx)⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl, not_not]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact absurd hxH (Finset.mem_compl.1 (hS hx))
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, Finset.mem_powerset.1 hT hx⟩
  · have hEq : U ∩ Hᶜ = S := (Finset.mem_filter.1 hU).2
    have hp : U ∩ Hᶜ ∪ U \ Hᶜ = U := by ext x; simp; tauto
    rw [← hEq, hp]

/-- **Lemma 3.3** (`paper.md:213`): for any coordinate `ℓ ∉ H`, the expected influence of `ℓ` in
the randomly restricted polynomial `p_ρ` equals `Inf_ℓ(p)`. -/
theorem lemma_3_3 (p : (ι → Bool) → ℝ) (H : Finset ι) {l : ι} (hl : l ∉ H) :
    𝔼 ρ : ι → Bool, influence l (restrictPoly p H ρ) = influence l p := by
  simp_rw [influence_eq_sum_fourierCoeff_sq]
  rw [expect_sum_comm]
  have hfilter : ∑ S with l ∈ S, 𝔼 ρ : ι → Bool, fourierCoeff (restrictPoly p H ρ) S ^ 2 =
      ∑ S with l ∈ S, ∑ U with U ∩ Hᶜ = S, fourierCoeff p U ^ 2 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    exact expect_fourierCoeff_piecewise_sq p Hᶜ S
  rw [hfilter]
  have hpart : ∑ S with l ∈ S, ∑ U with U ∩ Hᶜ = S, fourierCoeff p U ^ 2 =
      ∑ U with l ∈ U, fourierCoeff p U ^ 2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := fun U : Finset ι ↦ U ∩ Hᶜ)
      (t := Finset.univ.filter fun S : Finset ι ↦ l ∈ S)
      (s := Finset.univ.filter fun U : Finset ι ↦ l ∈ U)
      (f := fun U : Finset ι ↦ fourierCoeff p U ^ 2) fun U hU ↦ by
        have hlU : l ∈ U := (Finset.mem_filter.1 hU).2
        exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.mem_inter.2 ⟨hlU, Finset.mem_compl.2 hl⟩⟩
    rw [← hfib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlS : l ∈ S := (Finset.mem_filter.1 hS).2
    constructor
    · intro hEq
      refine ⟨?_, hEq⟩
      have : l ∈ U ∩ Hᶜ := hEq.symm ▸ hlS
      exact (Finset.mem_inter.1 this).1
    · rintro ⟨_, hEq⟩; exact hEq
  exact hpart

/-- As a function of `ρ`, `fourierCoeff (restrictPoly p H ρ) S` has degree at most `d` whenever
`p` has degree at most `d`. -/
theorem fourierCoeff_restrictPoly_mem_lowDegree {d : ℕ} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι d) (H S : Finset ι) :
    (fun ρ : ι → Bool ↦ fourierCoeff (restrictPoly p H ρ) S) ∈ lowDegree ℝ ι d := by
  by_cases hS : S ⊆ Hᶜ
  · have heq : (fun ρ : ι → Bool ↦ fourierCoeff (restrictPoly p H ρ) S) =
        fun ρ ↦ ∑ T ∈ H.powerset, fourierCoeff p (S ∪ T) * chi ℝ T ρ :=
      funext fun ρ ↦ fact_3_4_coeff p H ρ hS
    rw [heq]
    have hsum : (fun ρ : ι → Bool ↦ ∑ T ∈ H.powerset, fourierCoeff p (S ∪ T) * chi ℝ T ρ) =
        ∑ T ∈ H.powerset, fourierCoeff p (S ∪ T) • chi ℝ T := by
      funext ρ; simp [Finset.sum_apply]
    rw [hsum]
    refine sum_mem_lowDegree _ fun T _ ↦ ?_
    by_cases hTd : #T ≤ d
    · exact Submodule.smul_mem _ _ (lowDegree_mono hTd (chi_mem_lowDegree T))
    · have hST : d < #(S ∪ T) :=
        lt_of_lt_of_le (Nat.lt_of_not_le hTd) (Finset.card_le_card Finset.subset_union_right)
      rw [fourierCoeff_eq_zero_of_mem_lowDegree hp hST, zero_smul]
      exact Submodule.zero_mem _
  · have heq : (fun ρ : ι → Bool ↦ fourierCoeff (restrictPoly p H ρ) S) = 0 :=
      funext fun ρ ↦ fourierCoeff_restrictPoly_of_not_subset hS ρ
    rw [heq]
    exact Submodule.zero_mem _

/-! ### Triangle inequality for `lpNorm 2` -/

/-- Triangle inequality for `lpNorm 2` of two functions on a finite type. -/
theorem lpNorm_two_add_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    lpNorm 2 (fun x ↦ f x + g x) ≤ lpNorm 2 f + lpNorm 2 g := by
  have h1 : lpNorm 2 (fun x ↦ f x + g x) ^ 2 ≤ (lpNorm 2 f + lpNorm 2 g) ^ 2 := by
    rw [lpNorm_two_sq, add_sq, lpNorm_two_sq, lpNorm_two_sq]
    have hexp : 𝔼 x, (f x + g x) ^ 2 = (𝔼 x, f x ^ 2) + 2 * (𝔼 x, f x * g x) + 𝔼 x, g x ^ 2 := by
      calc 𝔼 x, (f x + g x) ^ 2
          = 𝔼 x, (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) :=
            expect_congr rfl fun x _ ↦ by ring
        _ = (𝔼 x, (f x ^ 2 + 2 * (f x * g x))) + 𝔼 x, g x ^ 2 := expect_add_distrib _ _ _
        _ = (𝔼 x, f x ^ 2) + 2 * (𝔼 x, f x * g x) + 𝔼 x, g x ^ 2 := by
            rw [expect_add_distrib, ← mul_expect]
    have hcs := Real.expect_mul_le_sqrt_mul_sqrt Finset.univ f g
    rw [← lpNorm_two, ← lpNorm_two] at hcs
    linarith
  have hnn : 0 ≤ lpNorm 2 f + lpNorm 2 g := add_nonneg (lpNorm_nonneg 2 f) (lpNorm_nonneg 2 g)
  nlinarith [lpNorm_nonneg 2 (fun x ↦ f x + g x)]

/-- Triangle inequality for `lpNorm 2` of a finite sum of functions. -/
theorem lpNorm_two_sum_le {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → α → ℝ) :
    lpNorm 2 (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lpNorm 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [lpNorm_two]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (lpNorm_two_add_le (f a) (fun x ↦ ∑ i ∈ t, f i x)).trans (add_le_add le_rfl ih)

end BackgroundBounds

end Papers.toc_v010a002
