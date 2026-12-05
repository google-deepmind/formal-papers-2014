module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_1402_0946.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_1402_0946.FiniteRankMatrix
import Papers.arxiv_1402_0946.IdempotentCollineation
import Papers.arxiv_1402_0946.IdempotentOrthogonality
import Papers.arxiv_1402_0946.RankOneJordanPow
import Papers.arxiv_1402_0946.RankOneSpectrum
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Zero-Exponent Generalized Jordan Preservers (`A B^s + B^s A`, `s > r = 0`)

This module formalizes Case 2 (`s > r = 0`, Claims 2.1–2.6) of Theorem 3.1 in
`arXiv:1402.0946v1`, proving that maps between standard operator algebras on complex Banach
spaces of dimension at least `3` whose range contains all operators of rank at most `3` and
which preserve the peripheral spectrum of `A * B ^ s + B ^ s * A` (`0 < s`) are `(s + 1)`-th
root-of-unity multiples of spatial similarities or reflexive Banach-transpose similarities,
proved under standard Lean axioms.

## Main declarations

* `exists_smul_rankOneIdempotent_of_zero_pow_jordan_preserver`:
  every rank-one idempotent `P ∈ ℐ₁(X₁)` maps to `μ • R` for some `R ∈ ℐ₁(X₂)` and
  `μ ^ (s + 1) = 1` (Claim 2.2).
* `exists_root_of_unity_maps_rankOneIdempotents_of_zero_pow_jordan_preserver`:
  existence of a uniform `(s + 1)`-th root of unity `c` such that `c⁻¹ • Φ` maps `ℐ₁(X₁)` into
  `ℐ₁(X₂)` (Claim 2.3).
* `mem_rankOneIdempotents_of_map_mem_rankOneIdempotents_of_zero_pow_jordan_preserver`:
  bidirectional preservation of rank-one idempotents after rescaling by `c⁻¹` (Claim 2.4).
* `exists_conj_or_dual_conj_of_zero_pow_jordan_preserver`:
  complete spatial-conjugation or reflexive Banach-transpose classification for maps preserving
  the peripheral spectrum of `A * B ^ s + B ^ s * A` (`0 < s`) (Claims 2.5–2.6).

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Proof of Theorem 3.1,
  Case 2 (`s > r = 0`), Claims 2.1–2.6 (lines 1075–1230):
  `exists_smul_rankOneIdempotent_of_zero_pow_jordan_preserver`,
  `exists_root_of_unity_maps_rankOneIdempotents_of_zero_pow_jordan_preserver`,
  `mem_rankOneIdempotents_of_map_mem_rankOneIdempotents_of_zero_pow_jordan_preserver`,
  `exists_conj_or_dual_conj_of_zero_pow_jordan_preserver`.
-/

@[expose] public section

namespace Papers.arxiv_1402_0946

/-! ### Helper lemmas for rank-one idempotents and `2 × 2` test operators -/

private theorem exists_strongDual_apply_eq_one_ze {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {x : X} (hx : x ≠ 0) :
    ∃ f : StrongDual ℂ X, f x = 1 := by
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ x) := linearIndependent_unique_iff.mpr hx
  obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1]
  exact ⟨f, hf 0⟩

private lemma peripheralSpectrum_rankOneIdempotent_self_pow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {s : ℕ} {P : X →L[ℂ] X} (hP : P ∈ rankOneIdempotents X) :
    peripheralSpectrum (P * P ^ s + P ^ s * P) = {2} := by
  obtain ⟨x, f, hf, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  have hidem : rankOneOp x f ^ s * rankOneOp x f = rankOneOp x f := by
    induction s with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, rankOneOp_mul_rankOneOp, hf, one_smul]
  have hidem' : rankOneOp x f * rankOneOp x f ^ s = rankOneOp x f := by
    clear hidem
    induction s with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, rankOneOp_mul_rankOneOp, hf, one_smul, ih]
  rw [hidem, hidem', ← rankOneOp_add_left, ← two_smul ℂ, peripheralSpectrum_rankOneOp, map_smul, hf,
    smul_eq_mul, mul_one]

/-- **Claim 2.2**: Under the hypotheses of Theorem 3.1 with `0 < s` and `r = 0`, every rank-one
idempotent `P ∈ ℐ₁(X₁)` maps under `Φ` to `μ • R` for some `R ∈ ℐ₁(X₂)` and `μ ^ (s + 1) = 1`. -/
theorem exists_smul_rankOneIdempotent_of_zero_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {s : ℕ} (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁)))
    {P : X₁ →L[ℂ] X₁} (hP : P ∈ rankOneIdempotents X₁) :
    ∃ (μ : ℂ) (R : X₂ →L[ℂ] X₂),
      μ ^ (s + 1) = 1 ∧ R ∈ rankOneIdempotents X₂ ∧
      (Φ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents hP⟩ : X₂ →L[ℂ] X₂) = μ • R := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  let A : 𝒜₁ := ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents hP⟩
  set Q : X₂ →L[ℂ] X₂ := (Φ A : X₂ →L[ℂ] X₂)
  have hself : peripheralSpectrum (Q * Q ^ s + Q ^ s * Q) = {2} :=
    (hpres A A).trans (peripheralSpectrum_rankOneIdempotent_self_pow hP)
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, add_zero, peripheralSpectrum_zero,
      Set.singleton_eq_singleton_iff] at hself
    norm_num at hself
  have hQ2 : Q ^ 2 ≠ 0 := by
    intro h2
    have hsp1 : Q ^ (s + 1) = 0 := by
      have hs2 : 2 ≤ s + 1 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs2
      rw [hk, pow_add, h2, zero_mul]
    have hmul1 : Q * Q ^ s = Q ^ (s + 1) := (pow_succ' Q s).symm
    have hmul2 : Q ^ s * Q = Q ^ (s + 1) := (pow_succ Q s).symm
    rw [hmul1, hmul2, hsp1, add_zero, peripheralSpectrum_zero,
      Set.singleton_eq_singleton_iff] at hself
    norm_num at hself
  have hcard : ∀ D : X₂ →L[ℂ] X₂, LinearMap.rank (D : X₂ →ₗ[ℂ] X₂) ≤ 3 →
      LinearMap.rank ((Q * D ^ s + D ^ s * Q : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 6 →
      (peripheralSpectrum (Q * D ^ s + D ^ s * Q)).ncard ≤ 2 := by
    intro D hD _
    let D' : 𝒜₂ := ⟨D, h𝒜₂.mem_of_rank_le hD⟩
    obtain ⟨C, hC⟩ := hrange D' hD
    have hCD : (Φ C : X₂ →L[ℂ] X₂) = D := congrArg Subtype.val hC
    have hAC := hpres A C
    rw [hCD] at hAC
    change peripheralSpectrum (Q * D ^ s + D ^ s * Q) =
      peripheralSpectrum (P * (C : X₁ →L[ℂ] X₁) ^ s + (C : X₁ →L[ℂ] X₁) ^ s * P) at hAC
    rw [hAC]
    simpa [pow_zero, one_mul, mul_one] using
      ncard_peripheralSpectrum_pow_jordan_le_two hP.2.le (C : X₁ →L[ℂ] X₁) 0 s
  have hQ_tfae := (tfae_rank_eq_one_or_two_sq_zero_jordan_pow hs hX₂ hQ0).out 3 1
  have hQ1 : LinearMap.rank (Q : X₂ →ₗ[ℂ] X₂) = 1 :=
    (hQ_tfae.mp hcard).resolve_right (fun h ↦ hQ2 h.2)
  obtain ⟨y, g, hy, hg, hQeq⟩ := exists_eq_rankOneOp_of_rank_eq_one hQ1
  have hself' : peripheralSpectrum
      (rankOneOp y g * rankOneOp y g ^ s + rankOneOp y g ^ s * rankOneOp y g) = {2} := by
    rwa [← hQeq]
  have hpow_g : rankOneOp y g ^ s = g y ^ (s - 1) • rankOneOp y g := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    simpa using rankOneOp_pow_succ y g k
  have hprod_g : rankOneOp y g * rankOneOp y g ^ s + rankOneOp y g ^ s * rankOneOp y g =
      rankOneOp ((2 * g y ^ s) • y) g := by
    have hexp : (s - 1) + 1 = s := by omega
    rw [hpow_g, mul_smul_comm, smul_mul_assoc, rankOneOp_mul_rankOneOp,
      rankOneOp_smul_left, smul_smul, ← pow_succ, hexp, ← two_smul ℂ, smul_smul,
      ← rankOneOp_smul_left]
  rw [hprod_g, peripheralSpectrum_rankOneOp, map_smul, smul_eq_mul,
    Set.singleton_eq_singleton_iff] at hself'
  have hgy_pow : g y ^ (s + 1) = 1 := by
    have h2 : 2 * g y ^ (s + 1) = 2 := by
      calc
        2 * g y ^ (s + 1) = 2 * (g y ^ s * g y) := by rw [pow_succ]
        _ = (2 * g y ^ s) * g y := by ring
        _ = 2 := hself'
    exact mul_left_cancel₀ two_ne_zero (h2.trans (mul_one 2).symm)
  have hgy0 : g y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hgy_pow
    exact zero_ne_one hgy_pow
  let μ : ℂ := g y
  let R : X₂ →L[ℂ] X₂ := rankOneOp y (μ⁻¹ • g)
  have hR_idem : R ∈ rankOneIdempotents X₂ := by
    rw [rankOneOp_mem_rankOneIdempotents_iff]
    simp [μ, hgy0]
  refine ⟨μ, R, hgy_pow, hR_idem, ?_⟩
  dsimp only [R]
  rw [hQeq, rankOneOp_smul_right, smul_smul, mul_inv_cancel₀ hgy0, one_smul]

private lemma smul_rankOneIdempotent_unique {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {μ₁ μ₂ : ℂ} (hμ₁ : μ₁ ≠ 0) {R₁ R₂ : X →L[ℂ] X}
    (hR₁ : R₁ ∈ rankOneIdempotents X) (hR₂ : R₂ ∈ rankOneIdempotents X)
    (heq : μ₁ • R₁ = μ₂ • R₂) :
    μ₁ = μ₂ ∧ R₁ = R₂ := by
  obtain ⟨x₁, f₁, hf₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hR₁
  obtain ⟨x₂, f₂, hf₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hR₂
  have hR₁_ne : rankOneOp x₁ f₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : X →L[ℂ] X ↦ f₁ (T x₁)) h0
    simp [rankOneOp_apply, hf₁] at h1
  have hsq : (μ₁ • rankOneOp x₁ f₁) ^ 2 = (μ₂ • rankOneOp x₂ f₂) ^ 2 := by rw [heq]
  have hidem₁ : rankOneOp x₁ f₁ ^ 2 = rankOneOp x₁ f₁ := by
    rw [sq, rankOneOp_mul_rankOneOp, hf₁, one_smul]
  have hidem₂ : rankOneOp x₂ f₂ ^ 2 = rankOneOp x₂ f₂ := by
    rw [sq, rankOneOp_mul_rankOneOp, hf₂, one_smul]
  rw [smul_pow, smul_pow, hidem₁, hidem₂] at hsq
  have hsq' : (μ₁ ^ 2) • rankOneOp x₁ f₁ = (μ₂ * μ₁) • rankOneOp x₁ f₁ := by
    calc
      (μ₁ ^ 2) • rankOneOp x₁ f₁ = (μ₂ ^ 2) • rankOneOp x₂ f₂ := hsq
      _ = μ₂ • (μ₂ • rankOneOp x₂ f₂) := by rw [sq, smul_smul]
      _ = μ₂ • (μ₁ • rankOneOp x₁ f₁) := by rw [← heq]
      _ = (μ₂ * μ₁) • rankOneOp x₁ f₁ := by rw [smul_smul]
  have hcoeff : μ₁ ^ 2 = μ₂ * μ₁ := smul_left_injective ℂ hR₁_ne hsq'
  have hμeq : μ₁ = μ₂ := mul_right_cancel₀ hμ₁ (by rw [sq] at hcoeff; exact hcoeff)
  subst hμeq
  exact ⟨rfl, smul_right_injective (X →L[ℂ] X) hμ₁ heq⟩

open scoped Pointwise in
private lemma root_of_unity_eq_of_jordan_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] {s : ℕ} (hs : 0 < s) {μ₁ μ₂ : ℂ} (hμ₁ : μ₁ ^ (s + 1) = 1)
    (hμ₂ : μ₂ ^ (s + 1) = 1)
    {R₁ R₂ : X →L[ℂ] X} (hR₁ : R₁ ∈ rankOneIdempotents X) (hR₂ : R₂ ∈ rankOneIdempotents X)
    (hspec₁ : peripheralSpectrum
        ((μ₁ • R₁) * (μ₂ • R₂) ^ s + (μ₂ • R₂) ^ s * (μ₁ • R₁)) = {2})
    (hspec₂ : peripheralSpectrum
        ((μ₂ • R₂) * (μ₁ • R₁) ^ s + (μ₁ • R₁) ^ s * (μ₂ • R₂)) = {2}) :
    μ₁ = μ₂ := by
  have hμ₁_ne : μ₁ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hμ₁; exact zero_ne_one hμ₁
  have hμ₂_ne : μ₂ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hμ₂; exact zero_ne_one hμ₂
  have hsimp : ∀ (a b : ℂ) (P Q : X →L[ℂ] X),
      (a • P) * (b • Q) ^ s + (b • Q) ^ s * (a • P) = (a * b ^ s) • (P * Q ^ s + Q ^ s * P) := by
    intro a b P Q
    rw [smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (b ^ s) a, ← smul_add]
  have hidem : ∀ {P : X →L[ℂ] X}, P ∈ rankOneIdempotents X → P ^ s = P := by
    intro P hP
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    exact hP.1.pow_succ_eq k
  rw [hsimp, hidem hR₂, peripheralSpectrum_smul] at hspec₁
  rw [hsimp, hidem hR₁, add_comm (R₂ * R₁), peripheralSpectrum_smul] at hspec₂
  have hex_z : ∃ z₀ : ℂ, z₀ ∈ peripheralSpectrum (R₁ * R₂ + R₂ * R₁) :=
    peripheralSpectrum_nonempty _
  obtain ⟨z₀, hz₀⟩ := hex_z
  have h1 : (μ₁ * μ₂ ^ s) * z₀ = 2 := by
    have hm : (μ₁ * μ₂ ^ s) * z₀ ∈ (μ₁ * μ₂ ^ s) • peripheralSpectrum (R₁ * R₂ + R₂ * R₁) :=
      ⟨z₀, hz₀, rfl⟩
    rw [hspec₁, Set.mem_singleton_iff] at hm
    exact hm
  have h2 : (μ₂ * μ₁ ^ s) * z₀ = 2 := by
    have hm : (μ₂ * μ₁ ^ s) * z₀ ∈ (μ₂ * μ₁ ^ s) • peripheralSpectrum (R₁ * R₂ + R₂ * R₁) :=
      ⟨z₀, hz₀, rfl⟩
    rw [hspec₂, Set.mem_singleton_iff] at hm
    exact hm
  have hz₀_ne : z₀ ≠ 0 := by rintro rfl; rw [mul_zero] at h1; norm_num at h1
  have hpow_eq : μ₁ * μ₂ ^ s = μ₂ * μ₁ ^ s := mul_right_cancel₀ hz₀_ne (h1.trans h2.symm)
  have hsq : μ₁ ^ 2 = μ₂ ^ 2 := by
    have hmul : (μ₁ * μ₂ ^ s) * (μ₁ * μ₂) = (μ₂ * μ₁ ^ s) * (μ₁ * μ₂) :=
      congrArg (· * (μ₁ * μ₂)) hpow_eq
    have hlhs : (μ₁ * μ₂ ^ s) * (μ₁ * μ₂) = μ₁ ^ 2 * μ₂ ^ (s + 1) := by
      rw [pow_succ]; ring
    have hrhs : (μ₂ * μ₁ ^ s) * (μ₁ * μ₂) = μ₂ ^ 2 * μ₁ ^ (s + 1) := by
      rw [pow_succ]; ring
    rw [hlhs, hrhs, hμ₁, hμ₂, mul_one, mul_one] at hmul
    exact hmul
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
  · rfl
  · exfalso
    have hcoeff_neg : μ₁ * μ₂ ^ s = -1 := by
      calc
        μ₁ * μ₂ ^ s = (-μ₂) * μ₂ ^ s := by rw [hneg]
        _ = -(μ₂ ^ (s + 1)) := by rw [pow_succ']; ring
        _ = -1 := by rw [hμ₂]
    rw [hcoeff_neg] at hspec₁
    have hcontra : peripheralSpectrum (R₁ * R₂ + R₂ * R₁) = {-2} := by
      ext z
      have hm := Set.ext_iff.mp hspec₁ (-z)
      simpa [Set.mem_smul_set, neg_eq_iff_eq_neg] using hm
    exact peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two hR₁ hR₂ hcontra

/-- **Claim 2.3**: Under the hypotheses of Theorem 3.1 with `0 < s` and `r = 0`, there exists a
uniform `(s + 1)`-th root of unity `c : ℂ` (`c ^ (s + 1) = 1`) such that `c⁻¹ • Φ` maps
`ℐ₁(X₁)` into `ℐ₁(X₂)`. -/
theorem exists_root_of_unity_maps_rankOneIdempotents_of_zero_pow_jordan_preserver
    {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {s : ℕ} (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁))) :
    ∃ c : ℂ, c ^ (s + 1) = 1 ∧
      ∀ (P : X₁ →L[ℂ] X₁) (hP : P ∈ rankOneIdempotents X₁),
        c⁻¹ • (Φ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents hP⟩ : X₂ →L[ℂ] X₂) ∈
          rankOneIdempotents X₂ := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  have hdecomp : ∀ (x : X₁) (f : StrongDual ℂ X₁) (hfx : f x = 1),
      ∃ (μ : ℂ) (R : X₂ →L[ℂ] X₂),
        μ ^ (s + 1) = 1 ∧ R ∈ rankOneIdempotents X₂ ∧
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = μ • R :=
    fun x f hfx ↦ exists_smul_rankOneIdempotent_of_zero_pow_jordan_preserver
      hX₁ hX₂ h𝒜₁ h𝒜₂ hs hrange hpres (rankOneOp_mem_rankOneIdempotents_iff.mpr hfx)
  choose μ_of R_of hμ_pow hR_idem hΦ_eq using hdecomp
  have hsame_f : ∀ (f : StrongDual ℂ X₁) (x₁ x₂ : X₁) (h₁ : f x₁ = 1) (h₂ : f x₂ = 1),
      μ_of x₁ f h₁ = μ_of x₂ f h₂ := by
    intro f x₁ x₂ h₁ h₂
    refine root_of_unity_eq_of_jordan_two hs (hμ_pow x₁ f h₁) (hμ_pow x₂ f h₂)
      (hR_idem x₁ f h₁) (hR_idem x₂ f h₂) ?_ ?_
    · rw [← hΦ_eq x₁ f h₁, ← hΦ_eq x₂ f h₂]
      have h := hpres ⟨rankOneOp x₁ f, h𝒜₁.rankOneOp_mem x₁ f⟩
        ⟨rankOneOp x₂ f, h𝒜₁.rankOneOp_mem x₂ f⟩
      rw [h]
      have hidem₂ : rankOneOp x₂ f ^ (s - 1 + 1) = rankOneOp x₂ f :=
        (rankOneOp_mem_rankOneIdempotents_iff.mpr h₂).1.pow_succ_eq (s - 1)
      have hhexp : (s - 1) + 1 = s := by omega
      rw [← hhexp, hidem₂, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, h₁, h₂, one_smul,
        one_smul, ← rankOneOp_add_left, peripheralSpectrum_rankOneOp, map_add, h₁, h₂]
      norm_num
    · rw [← hΦ_eq x₂ f h₂, ← hΦ_eq x₁ f h₁]
      have h := hpres ⟨rankOneOp x₂ f, h𝒜₁.rankOneOp_mem x₂ f⟩
        ⟨rankOneOp x₁ f, h𝒜₁.rankOneOp_mem x₁ f⟩
      rw [h]
      have hidem₁ : rankOneOp x₁ f ^ (s - 1 + 1) = rankOneOp x₁ f :=
        (rankOneOp_mem_rankOneIdempotents_iff.mpr h₁).1.pow_succ_eq (s - 1)
      have hhexp : (s - 1) + 1 = s := by omega
      rw [← hhexp, hidem₁, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, h₁, h₂, one_smul,
        one_smul, ← rankOneOp_add_left, peripheralSpectrum_rankOneOp, map_add, h₁, h₂]
      norm_num
  have hsame_x : ∀ (x : X₁) (f₁ f₂ : StrongDual ℂ X₁) (h₁ : f₁ x = 1) (h₂ : f₂ x = 1),
      μ_of x f₁ h₁ = μ_of x f₂ h₂ := by
    intro x f₁ f₂ h₁ h₂
    refine root_of_unity_eq_of_jordan_two hs (hμ_pow x f₁ h₁) (hμ_pow x f₂ h₂)
      (hR_idem x f₁ h₁) (hR_idem x f₂ h₂) ?_ ?_
    · rw [← hΦ_eq x f₁ h₁, ← hΦ_eq x f₂ h₂]
      have h := hpres ⟨rankOneOp x f₁, h𝒜₁.rankOneOp_mem x f₁⟩
        ⟨rankOneOp x f₂, h𝒜₁.rankOneOp_mem x f₂⟩
      rw [h]
      have hidem₂ : rankOneOp x f₂ ^ (s - 1 + 1) = rankOneOp x f₂ :=
        (rankOneOp_mem_rankOneIdempotents_iff.mpr h₂).1.pow_succ_eq (s - 1)
      have hhexp : (s - 1) + 1 = s := by omega
      rw [← hhexp, hidem₂, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, h₁, h₂, one_smul,
        one_smul, ← rankOneOp_add_right, peripheralSpectrum_rankOneOp, add_apply, h₁, h₂]
      norm_num
    · rw [← hΦ_eq x f₂ h₂, ← hΦ_eq x f₁ h₁]
      have h := hpres ⟨rankOneOp x f₂, h𝒜₁.rankOneOp_mem x f₂⟩
        ⟨rankOneOp x f₁, h𝒜₁.rankOneOp_mem x f₁⟩
      rw [h]
      have hidem₁ : rankOneOp x f₁ ^ (s - 1 + 1) = rankOneOp x f₁ :=
        (rankOneOp_mem_rankOneIdempotents_iff.mpr h₁).1.pow_succ_eq (s - 1)
      have hhexp : (s - 1) + 1 = s := by omega
      rw [← hhexp, hidem₁, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp, h₁, h₂, one_smul,
        one_smul, ← rankOneOp_add_right, peripheralSpectrum_rankOneOp, add_apply, h₁, h₂]
      norm_num
  have hsame_op : ∀ {x₁ x₂ : X₁} {f₁ f₂ : StrongDual ℂ X₁} (h₁ : f₁ x₁ = 1) (h₂ : f₂ x₂ = 1),
      rankOneOp x₁ f₁ = rankOneOp x₂ f₂ → μ_of x₁ f₁ h₁ = μ_of x₂ f₂ h₂ := by
    intro x₁ x₂ f₁ f₂ h₁ h₂ hop
    have hμ₁_ne : μ_of x₁ f₁ h₁ ≠ 0 := by
      have hp := hμ_pow x₁ f₁ h₁
      intro h0
      rw [h0, zero_pow (by omega)] at hp
      exact zero_ne_one hp
    have heq : μ_of x₁ f₁ h₁ • R_of x₁ f₁ h₁ = μ_of x₂ f₂ h₂ • R_of x₂ f₂ h₂ := by
      rw [← hΦ_eq x₁ f₁ h₁, ← hΦ_eq x₂ f₂ h₂]
      congr 2
      exact Subtype.ext hop
    exact (smul_rankOneIdempotent_unique hμ₁_ne (hR_idem x₁ f₁ h₁) (hR_idem x₂ f₂ h₂) heq).1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X₁)
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_apply_eq_one_ze hx₀
  let c : ℂ := μ_of x₀ f₀ hf₀
  have hc_pow : c ^ (s + 1) = 1 := hμ_pow x₀ f₀ hf₀
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by omega)] at hc_pow
    exact zero_ne_one hc_pow
  refine ⟨c, hc_pow, fun P hP ↦ ?_⟩
  obtain ⟨x, f, hfx, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP
  have hμ_eq_c : μ_of x f hfx = c := by
    by_cases hfx₀ : f x₀ ≠ 0
    · let α : ℂ := f x₀
      have h1 : f (α⁻¹ • x₀) = 1 := by simp [α, hfx₀]
      have h2 : (α⁻¹ • f) x₀ = 1 := by simp [α, hfx₀]
      have hop : rankOneOp (α⁻¹ • x₀) f = rankOneOp x₀ (α⁻¹ • f) := by
        rw [rankOneOp_smul_left, rankOneOp_smul_right]
      exact (hsame_f f x (α⁻¹ • x₀) hfx h1).trans
        ((hsame_op h1 h2 hop).trans (hsame_x x₀ (α⁻¹ • f) f₀ h2 hf₀))
    · push Not at hfx₀
      by_cases hf₀x : f₀ x ≠ 0
      · let α : ℂ := f₀ x
        have h1 : (α⁻¹ • f₀) x = 1 := by simp [α, hf₀x]
        have h2 : f₀ (α⁻¹ • x) = 1 := by simp [α, hf₀x]
        have hop : rankOneOp x (α⁻¹ • f₀) = rankOneOp (α⁻¹ • x) f₀ := by
          rw [rankOneOp_smul_left, rankOneOp_smul_right]
        exact (hsame_x x f (α⁻¹ • f₀) hfx h1).trans
          ((hsame_op h1 h2 hop).trans (hsame_f f₀ (α⁻¹ • x) x₀ h2 hf₀))
      · push Not at hf₀x
        have h1 : f (x + x₀) = 1 := by simp [hfx, hfx₀]
        have h2 : f₀ (x + x₀) = 1 := by simp [hf₀, hf₀x]
        exact (hsame_f f x (x + x₀) hfx h1).trans
          ((hsame_x (x + x₀) f f₀ h1 h2).trans (hsame_f f₀ (x + x₀) x₀ h2 hf₀))
  rw [hΦ_eq x f hfx, hμ_eq_c, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  exact hR_idem x f hfx

/-- **Claim 2.4**: If `Ψ : 𝒜₁ → 𝒜₂` satisfies the hypotheses of Theorem 3.1 with `0 < s` and
`r = 0` and maps `ℐ₁(X₁)` into `ℐ₁(X₂)`, then every operator `A ∈ 𝒜₁` whose image `Ψ A` lies in
`ℐ₁(X₂)` must itself lie in `ℐ₁(X₁)`. -/
theorem mem_rankOneIdempotents_of_map_mem_rankOneIdempotents_of_zero_pow_jordan_preserver
    {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (_ : IsStandardOperatorAlgebra 𝒜₂)
    {s : ℕ} (hs : 0 < s) {Ψ : 𝒜₁ → 𝒜₂}
    (hΨ_map : ∀ (P : X₁ →L[ℂ] X₁) (hP : P ∈ rankOneIdempotents X₁),
      (Ψ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents hP⟩ : X₂ →L[ℂ] X₂) ∈ rankOneIdempotents X₂)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Ψ A : X₂ →L[ℂ] X₂) * (Ψ B : X₂ →L[ℂ] X₂) ^ s +
            (Ψ B : X₂ →L[ℂ] X₂) ^ s * (Ψ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁)))
    {A : 𝒜₁} (hΨA : (Ψ A : X₂ →L[ℂ] X₂) ∈ rankOneIdempotents X₂) :
    (A : X₁ →L[ℂ] X₁) ∈ rankOneIdempotents X₁ := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  set A₀ : X₁ →L[ℂ] X₁ := (A : X₁ →L[ℂ] X₁)
  have hself : peripheralSpectrum (A₀ * A₀ ^ s + A₀ ^ s * A₀) = {2} :=
    (hpres A A).symm.trans (peripheralSpectrum_rankOneIdempotent_self_pow hΨA)
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero, add_zero, peripheralSpectrum_zero,
      Set.singleton_eq_singleton_iff] at hself
    norm_num at hself
  have hA₀_sq : A₀ ^ 2 ≠ 0 := by
    intro h2
    have hsp1 : A₀ ^ (s + 1) = 0 := by
      have hs2 : 2 ≤ s + 1 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs2
      rw [hk, pow_add, h2, zero_mul]
    have hmul1 : A₀ * A₀ ^ s = A₀ ^ (s + 1) := (pow_succ' A₀ s).symm
    have hmul2 : A₀ ^ s * A₀ = A₀ ^ (s + 1) := (pow_succ A₀ s).symm
    rw [hmul1, hmul2, hsp1, add_zero, peripheralSpectrum_zero,
      Set.singleton_eq_singleton_iff] at hself
    norm_num at hself
  have hcard : ∀ B₀ : X₁ →L[ℂ] X₁, LinearMap.rank (B₀ : X₁ →ₗ[ℂ] X₁) ≤ 3 →
      LinearMap.rank ((A₀ * B₀ ^ s + B₀ ^ s * A₀ : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) ≤ 3 →
      (peripheralSpectrum (A₀ * B₀ ^ s + B₀ ^ s * A₀)).ncard ≤ 2 := by
    intro B₀ hB₀ _
    let B : 𝒜₁ := ⟨B₀, h𝒜₁.mem_of_rank_le hB₀⟩
    have hAB := hpres A B
    change peripheralSpectrum ((Ψ A : X₂ →L[ℂ] X₂) * (Ψ B : X₂ →L[ℂ] X₂) ^ s +
        (Ψ B : X₂ →L[ℂ] X₂) ^ s * (Ψ A : X₂ →L[ℂ] X₂)) =
      peripheralSpectrum (A₀ * B₀ ^ s + B₀ ^ s * A₀) at hAB
    rw [← hAB]
    simpa [pow_zero, one_mul, mul_one] using
      ncard_peripheralSpectrum_pow_jordan_le_two hΨA.2.le (Ψ B : X₂ →L[ℂ] X₂) 0 s
  have hA₀_tfae := (tfae_rank_eq_one_jordan_pow hs hX₁ hA₀_sq).out 3 1
  have hA₀1 : LinearMap.rank (A₀ : X₁ →ₗ[ℂ] X₁) = 1 := hA₀_tfae.mp hcard
  obtain ⟨x, f, hx, hf, hA₀eq⟩ := exists_eq_rankOneOp_of_rank_eq_one hA₀1
  have hself' : peripheralSpectrum
      (rankOneOp x f * rankOneOp x f ^ s + rankOneOp x f ^ s * rankOneOp x f) = {2} := by
    rwa [← hA₀eq]
  have hpow_f : rankOneOp x f ^ s = f x ^ (s - 1) • rankOneOp x f := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    simpa using rankOneOp_pow_succ x f k
  have hprod_f : rankOneOp x f * rankOneOp x f ^ s + rankOneOp x f ^ s * rankOneOp x f =
      rankOneOp ((2 * f x ^ s) • x) f := by
    have hexp : (s - 1) + 1 = s := by omega
    rw [hpow_f, mul_smul_comm, smul_mul_assoc, rankOneOp_mul_rankOneOp,
      rankOneOp_smul_left, smul_smul, ← pow_succ, hexp, ← two_smul ℂ, smul_smul]
  rw [hprod_f, peripheralSpectrum_rankOneOp, map_smul, smul_eq_mul,
    Set.singleton_eq_singleton_iff] at hself'
  have hfx_pow : f x ^ (s + 1) = 1 := by
    have h2 : 2 * f x ^ (s + 1) = 2 := by
      calc
        2 * f x ^ (s + 1) = 2 * (f x ^ s * f x) := by rw [pow_succ]
        _ = 2 * f x ^ s * f x := (mul_assoc 2 (f x ^ s) (f x)).symm
        _ = 2 := hself'
    exact mul_left_cancel₀ two_ne_zero (h2.trans (mul_one 2).symm)
  let c : ℂ := f x
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hfx0 : f x = 0 := hc0
    rw [hfx0, zero_pow (by omega)] at hfx_pow
    exact zero_ne_one hfx_pow
  have hc_eq_one : c = 1 := by
    let P₁ : X₁ →L[ℂ] X₁ := rankOneOp x (c⁻¹ • f)
    have hP₁_idem : P₁ ∈ rankOneIdempotents X₁ :=
      rankOneOp_mem_rankOneIdempotents_iff.mpr (by simp [c, hc_ne])
    let P₁' : 𝒜₁ := ⟨P₁, h𝒜₁.mem_of_mem_rankOneIdempotents hP₁_idem⟩
    set R₁ : X₂ →L[ℂ] X₂ := (Ψ P₁' : X₂ →L[ℂ] X₂)
    set R₂ : X₂ →L[ℂ] X₂ := (Ψ A : X₂ →L[ℂ] X₂)
    have hR₁_idem : R₁ ∈ rankOneIdempotents X₂ := hΨ_map P₁ hP₁_idem
    have hidem_P₁ : P₁ ^ (s - 1 + 1) = P₁ := hP₁_idem.1.pow_succ_eq (s - 1)
    have hidem_R₁ : R₁ ^ (s - 1 + 1) = R₁ := hR₁_idem.1.pow_succ_eq (s - 1)
    have hidem_R₂ : R₂ ^ (s - 1 + 1) = R₂ := hΨA.1.pow_succ_eq (s - 1)
    have hhexp : (s - 1) + 1 = s := by omega
    have h1 : peripheralSpectrum (R₂ * R₁ + R₁ * R₂) = {2 * c} := by
      have hspec := hpres A P₁'
      change peripheralSpectrum (R₂ * R₁ ^ s + R₁ ^ s * R₂) =
        peripheralSpectrum (A₀ * P₁ ^ s + P₁ ^ s * A₀) at hspec
      rw [← hhexp, hidem_R₁, hidem_P₁] at hspec
      rw [hspec]
      dsimp only [P₁]
      have hterm1 : f x • rankOneOp x (c⁻¹ • f) = rankOneOp ((c⁻¹ * f x) • x) f := by
        rw [rankOneOp_smul_right, rankOneOp_smul_left, smul_smul, mul_comm]
      rw [hA₀eq, rankOneOp_mul_rankOneOp, rankOneOp_mul_rankOneOp,
        smul_apply, smul_eq_mul, inv_mul_cancel₀ hc_ne, one_smul,
        hterm1, ← rankOneOp_add_left,
        peripheralSpectrum_rankOneOp, map_add, map_smul, smul_eq_mul]
      congr 1
      dsimp only [c]
      rw [inv_mul_cancel₀ hc_ne, one_mul, two_mul]
    have h2 : peripheralSpectrum (R₁ * R₂ + R₂ * R₁) = {2 * c ^ s} := by
      have hspec := hpres P₁' A
      change peripheralSpectrum (R₁ * R₂ ^ s + R₂ ^ s * R₁) =
        peripheralSpectrum (P₁ * A₀ ^ s + A₀ ^ s * P₁) at hspec
      rw [← hhexp, hidem_R₂] at hspec
      rw [hspec]
      have hA₀_pow : A₀ ^ (s - 1 + 1) = c ^ (s - 1) • rankOneOp x f := by
        rw [hhexp, hA₀eq]; exact hpow_f
      dsimp only [P₁]
      have hterm1 : rankOneOp x (c⁻¹ • f) * (c ^ (s - 1) • rankOneOp x f) =
          rankOneOp (c ^ (s - 1) • x) f := by
        rw [mul_smul_comm, rankOneOp_mul_rankOneOp, smul_apply, smul_eq_mul,
          inv_mul_cancel₀ hc_ne, one_smul, ← rankOneOp_smul_left]
      have hterm2 : (c ^ (s - 1) • rankOneOp x f) * rankOneOp x (c⁻¹ • f) =
          rankOneOp ((c ^ (s - 1) * f x * c⁻¹) • x) f := by
        rw [smul_mul_assoc, rankOneOp_mul_rankOneOp, rankOneOp_smul_right,
          smul_smul, rankOneOp_smul_left, smul_smul, ← rankOneOp_smul_left]
      rw [hA₀_pow, hterm1, hterm2, ← rankOneOp_add_left, peripheralSpectrum_rankOneOp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      rw [mul_assoc (c ^ (s - 1)) (f x) c⁻¹, mul_inv_cancel₀ hc_ne, mul_one]
      dsimp only [c]
      have hcs : f x ^ (s - 1) * f x = f x ^ s := by
        calc
          f x ^ (s - 1) * f x = f x ^ ((s - 1) + 1) := (pow_succ (f x) (s - 1)).symm
          _ = f x ^ s := by rw [hhexp]
      rw [hcs, two_mul]
    have hcs_eq : c ^ s = c := by
      have heq : ({2 * c ^ s} : Set ℂ) = {2 * c} := h2.symm.trans (by rw [add_comm]; exact h1)
      rw [Set.singleton_eq_singleton_iff] at heq
      exact mul_left_cancel₀ two_ne_zero heq
    have hc_sq : c ^ 2 = 1 := by
      calc
        c ^ 2 = c ^ s * c := by rw [hcs_eq, sq]
        _ = c ^ (s + 1) := (pow_succ c s).symm
        _ = 1 := hfx_pow
    rcases sq_eq_one_iff.mp hc_sq with hc1 | hneg
    · exact hc1
    · exfalso
      rw [hneg] at h1
      norm_num at h1
      exact peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two hΨA hR₁_idem h1
  rw [hA₀eq, rankOneOp_mem_rankOneIdempotents_iff]
  exact hc_eq_one

/-! ### Spectral rigidity of field automorphisms and Claims 2.5–2.6 -/

private lemma spectrum_subset_eigenvalues_of_range_le_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (C : X →L[ℂ] X) (V : Submodule ℂ X) [Module.Finite ℂ V]
    (hV : ∀ z : X, C z ∈ V) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ C) :
    ∃ y : X, y ≠ 0 ∧ C y = μ • y := by
  by_contra! hall
  let fV : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ ⟨μ • (v : X) - C (v : X), V.sub_mem (V.smul_mem μ v.2) (hV v.1)⟩
      map_add' := fun u v ↦ by ext; simp [smul_add, sub_add_sub_comm]
      map_smul' := fun a v ↦ by ext; simp [smul_sub, smul_comm a μ] }
  have hfV_inj : Function.Injective fV := by
    intro u v huv
    have hsub : μ • ((u : X) - (v : X)) = C ((u : X) - (v : X)) := by
      have h1 : μ • (u : X) - C (u : X) = μ • (v : X) - C (v : X) := congrArg Subtype.val huv
      rw [smul_sub, map_sub, ← sub_eq_zero]
      calc
        (μ • (u : X) - μ • (v : X)) - (C (u : X) - C (v : X)) =
            (μ • (u : X) - C (u : X)) - (μ • (v : X) - C (v : X)) := by abel
        _ = 0 := sub_eq_zero.mpr h1
    by_contra hne
    exact hall ((u : X) - (v : X)) (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)) hsub.symm
  have hfV_bij : Function.Bijective fV :=
    ⟨hfV_inj, LinearMap.injective_iff_surjective.mp hfV_inj⟩
  let eV : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective fV hfV_bij
  let gV : V →L[ℂ] X := (V.subtype.comp eV.symm.toLinearMap).toContinuousLinearMap
  let invC : X →L[ℂ] X :=
    μ⁻¹ • (ContinuousLinearMap.id ℂ X + gV.comp (C.codRestrict V hV))
  let A : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) μ - C
  have hg_spec : ∀ z : X, μ • gV (C.codRestrict V hV z) - C (gV (C.codRestrict V hV z)) = C z :=
    fun z ↦ congrArg Subtype.val (eV.apply_symm_apply ⟨C z, hV z⟩)
  have hright : A * invC = 1 := by
    ext z
    simp only [A, invC, mul_apply_eq_comp, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    rw [map_smul, map_add, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
    have hsum : C z + C (gV (C.codRestrict V hV z)) = μ • gV (C.codRestrict V hV z) := by
      have hg := hg_spec z
      calc
        C z + C (gV (C.codRestrict V hV z)) =
            (μ • gV (C.codRestrict V hV z) - C (gV (C.codRestrict V hV z))) +
              C (gV (C.codRestrict V hV z)) := by rw [hg]
        _ = μ • gV (C.codRestrict V hV z) := sub_add_cancel _ _
    rw [hsum, smul_smul, smul_smul, mul_inv_cancel₀ hμ0, inv_mul_cancel₀ hμ0,
      one_smul, add_sub_cancel_right]
  have hleft : invC * A = 1 := by
    ext z
    have hAz : A z = μ • z - C z := rfl
    have hg_Az : gV (C.codRestrict V hV (A z)) = C z := by
      have heq : eV.symm (C.codRestrict V hV (A z)) = ⟨C z, hV z⟩ := by
        apply eV.injective
        ext
        change μ • gV (C.codRestrict V hV (A z)) - C (gV (C.codRestrict V hV (A z))) =
          μ • (C z) - C (C z)
        rw [hg_spec (A z), hAz, map_sub, map_smul]
      exact congrArg Subtype.val heq
    simp only [invC, mul_apply_eq_comp, smul_apply,
      add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self]
    rw [hg_Az, hAz, sub_add_cancel, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  exact (spectrum.mem_iff.mp hμ) ⟨⟨A, invC, hright, hleft⟩, rfl⟩

private lemma ringEquiv_complex_eq_refl_of_quad_test {τ : ℂ ≃+* ℂ}
    (h_test : ∀ α w : ℂ, w ^ 2 = α → ‖α - w‖ < ‖α + w‖ →
      α + w ∈ ({τ (α + w), τ (α - w)} : Set ℂ)) :
    τ = RingEquiv.refl ℂ := by
  have hτ_I : τ Complex.I = Complex.I := by
    let w₀ : ℂ := 1 / 2 + (3 / 2 : ℂ) * Complex.I
    let α₀ : ℂ := w₀ ^ 2
    have hsum : α₀ + w₀ = -3 / 2 + 3 * Complex.I := by
      dsimp only [α₀, w₀]
      linear_combination (9 / 4 : ℂ) * Complex.I_sq
    have hdiff : α₀ - w₀ = -5 / 2 := by
      dsimp only [α₀, w₀]
      linear_combination (9 / 4 : ℂ) * Complex.I_sq
    have hlt : ‖α₀ - w₀‖ < ‖α₀ + w₀‖ := by
      have hsq1 : ‖α₀ - w₀‖ ^ 2 = 25 / 4 := by
        rw [hdiff, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.re_ofNat, Complex.im_ofNat]
        norm_num
      have hsq2 : ‖α₀ + w₀‖ ^ 2 = 45 / 4 := by
        rw [hsum, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        norm_num
      nlinarith [norm_nonneg (α₀ - w₀), norm_nonneg (α₀ + w₀)]
    have hmem := h_test α₀ w₀ rfl hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · rw [hsum, map_add, map_mul] at h1
      have hrat1 : τ (-3 / 2 : ℂ) = -3 / 2 := by
        simpa using map_ratCast τ (-3 / 2 : ℚ)
      have hrat2 : τ (3 : ℂ) = 3 := by
        simpa using map_ratCast τ (3 : ℚ)
      rw [hrat1, hrat2] at h1
      have h3 : (3 : ℂ) * (τ Complex.I - Complex.I) = 0 := by linear_combination -h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    · exfalso
      rw [hsum, hdiff] at h2
      have hrat : τ (-5 / 2 : ℂ) = -5 / 2 := by
        simpa using map_ratCast τ (-5 / 2 : ℚ)
      rw [hrat] at h2
      have him := congrArg Complex.im h2
      simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im] at him
      norm_num at him
  have hτ_symm_I : τ.symm Complex.I = Complex.I := by
    have h := congrArg τ.symm hτ_I
    rw [τ.symm_apply_apply] at h
    exact h.symm
  have hτ_symm_gt1_im : ∀ t : ℝ, 1 < t → (τ.symm (t : ℂ)).im = 0 := by
    intro t ht
    let w : ℂ := (t : ℂ)
    let α : ℂ := w ^ 2
    have hlt : ‖α - w‖ < ‖α + w‖ := by
      have h1 : α - w = ((t ^ 2 - t : ℝ) : ℂ) := by
        dsimp only [α, w]; push_cast; ring
      have h2 : α + w = ((t ^ 2 + t : ℝ) : ℂ) := by
        dsimp only [α, w]; push_cast; ring
      rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by nlinarith), abs_of_pos (by nlinarith)]
      linarith
    have hmem := h_test α w rfl hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    set u : ℂ := τ.symm (t : ℂ)
    have hsymm_lhs : τ.symm (α + w) = u ^ 2 + u := by
      dsimp only [α, w, u]; rw [map_add, map_pow]
    rcases hmem with h1 | h2
    · have h1' := congrArg τ.symm h1
      rw [τ.symm_apply_apply, hsymm_lhs] at h1'
      have hfac : (u - (t : ℂ)) * (u + (t : ℂ) + 1) = 0 := by
        dsimp only [α, w] at h1'; linear_combination h1'
      rcases mul_eq_zero.mp hfac with ha | hb
      · have hu : u = (t : ℂ) := sub_eq_zero.mp ha
        rw [hu, Complex.ofReal_im]
      · have hu : u = ((-t - 1 : ℝ) : ℂ) := by
          push_cast; linear_combination hb
        rw [hu, Complex.ofReal_im]
    · have h2' := congrArg τ.symm h2
      rw [τ.symm_apply_apply, hsymm_lhs] at h2'
      have hfac : (u + (t : ℂ)) * (u - (t : ℂ) + 1) = 0 := by
        dsimp only [α, w] at h2'; linear_combination h2'
      rcases mul_eq_zero.mp hfac with ha | hb
      · have hu : u = ((-t : ℝ) : ℂ) := by
          push_cast; linear_combination ha
        rw [hu, Complex.ofReal_im]
      · have hu : u = ((t - 1 : ℝ) : ℂ) := by
          push_cast; linear_combination hb
        rw [hu, Complex.ofReal_im]
  have hτ_symm_real_im : ∀ r : ℝ, (τ.symm (r : ℂ)).im = 0 := by
    intro r
    have hdecomp : (r : ℂ) = ((r + |r| + 2 : ℝ) : ℂ) - ((|r| + 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdecomp, map_sub, Complex.sub_im,
      hτ_symm_gt1_im (r + |r| + 2) (by linarith [neg_abs_le r]),
      hτ_symm_gt1_im (|r| + 2) (by linarith [abs_nonneg r]), sub_self]
  let φ : ℝ →+* ℝ :=
    { toFun := fun r ↦ (τ.symm (r : ℂ)).re
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have h : ((a * b : ℝ) : ℂ) = (a : ℂ) * (b : ℂ) := Complex.ofReal_mul a b
        rw [h, map_mul, Complex.mul_re, hτ_symm_real_im a, hτ_symm_real_im b]
        ring
      map_zero' := by simp
      map_add' := fun a b ↦ by
        have h : ((a + b : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) := Complex.ofReal_add a b
        rw [h, map_add, Complex.add_re] }
  have hφ_ofReal : ∀ r : ℝ, ((φ r : ℝ) : ℂ) = τ.symm (r : ℂ) := fun r ↦
    Complex.ext rfl (hτ_symm_real_im r).symm
  have hφ_mono : Monotone φ := by
    intro a b hab
    have hsq : b - a = (Real.sqrt (b - a)) ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hab)).symm
    have hnonneg : 0 ≤ φ (b - a) := by
      rw [hsq, map_pow]
      exact sq_nonneg (φ (Real.sqrt (b - a)))
    rw [map_sub] at hnonneg
    linarith
  have hφ_id : ∀ r : ℝ, φ r = r := by
    intro r
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq_eq : φ (q : ℝ) = (q : ℝ) := by
        apply Complex.ofReal_injective
        rw [hφ_ofReal]
        simp [map_ratCast]
      have hle : φ (q : ℝ) ≤ φ r := hφ_mono hq2.le
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hq_eq : φ (q : ℝ) = (q : ℝ) := by
        apply Complex.ofReal_injective
        rw [hφ_ofReal]
        simp [map_ratCast]
      have hle : φ r ≤ φ (q : ℝ) := hφ_mono hq1.le
      linarith
  have hτ_symm_id : ∀ z : ℂ, τ.symm z = z := by
    intro z
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    rw [map_add, map_mul, ← hφ_ofReal z.re, ← hφ_ofReal z.im, hφ_id, hφ_id, hτ_symm_I, ← hz]
  ext z
  have h := congrArg τ (hτ_symm_id z)
  rw [τ.apply_symm_apply] at h
  exact h.symm

private lemma ringEquiv_complex_eq_refl_of_semilinear_jordan {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁)
    {s : ℕ} (hs : 0 < s) {Ψ : 𝒜₁ → 𝒜₂}
    (hΨ_map : ∀ (P : X₁ →L[ℂ] X₁) (hP : P ∈ rankOneIdempotents X₁),
      (Ψ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents hP⟩ : X₂ →L[ℂ] X₂) ∈ rankOneIdempotents X₂)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Ψ A : X₂ →L[ℂ] X₂) * (Ψ B : X₂ →L[ℂ] X₂) ^ s +
            (Ψ B : X₂ →L[ℂ] X₂) ^ s * (Ψ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁)))
    {τ : ℂ ≃+* ℂ} [RingHomInvPair τ.toRingHom τ.symm.toRingHom]
      [RingHomInvPair τ.symm.toRingHom τ.toRingHom]
    (hconj : (∃ T : X₁ ≃ₛₗ[τ.toRingHom] X₂,
        ∀ (P : rankOneIdempotents X₁) (z : X₂),
          (Ψ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents P.2⟩ : X₂ →L[ℂ] X₂) z =
            T ((P : X₁ →L[ℂ] X₁) (T.symm z))) ∨
      (∃ T : StrongDual ℂ X₁ ≃ₛₗ[τ.toRingHom] X₂,
        ∀ (P : rankOneIdempotents X₁) (z : X₂),
          (Ψ ⟨P, h𝒜₁.mem_of_mem_rankOneIdempotents P.2⟩ : X₂ →L[ℂ] X₂) z =
            T (ContinuousLinearMap.precomp ℂ (P : X₁ →L[ℂ] X₁) (T.symm z)))) :
    τ = RingEquiv.refl ℂ := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  obtain ⟨x₁, hx₁0⟩ := exists_ne (0 : X₁)
  have hx₂_ex : ∃ x₂ : X₁, x₂ ∉ Submodule.span ℂ ({x₁} : Set X₁) := by
    by_contra! hall
    have htop : Submodule.span ℂ ({x₁} : Set X₁) = ⊤ :=
      eq_top_iff.mpr fun z _ ↦ hall z
    have hrk : Module.rank ℂ X₁ ≤ 1 := by
      rw [← rank_top ℂ X₁, ← htop]
      exact (rank_span_le ({x₁} : Set X₁)).trans (by simp)
    have h13 : (1 : Cardinal) < 3 := by norm_num
    exact not_lt_of_ge (hX₁.trans hrk) h13
  obtain ⟨x₂, hx₂⟩ := hx₂_ex
  have hx_li : LinearIndependent ℂ ![x₁, x₂] :=
    (LinearIndependent.pair_iff' hx₁0).mpr fun a ha ↦ hx₂ (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  obtain ⟨f, hfx⟩ := exists_biorthogonal_strongDual hx_li
  let f₁ : StrongDual ℂ X₁ := f 0
  let f₂ : StrongDual ℂ X₁ := f 1
  have hf1x1 : f₁ x₁ = 1 := by simpa [f₁] using hfx 0 0
  have hf1x2 : f₁ x₂ = 0 := by simpa [f₁] using hfx 0 1
  have hf2x1 : f₂ x₁ = 0 := by simpa [f₂] using hfx 1 0
  have hf2x2 : f₂ x₂ = 1 := by simpa [f₂] using hfx 1 1
  refine ringEquiv_complex_eq_refl_of_quad_test fun α w hw hlt ↦ ?_
  let A₀ : X₁ →L[ℂ] X₁ := rankOneOp x₁ (f₁ + (α - 1) • f₂)
  let B₀ : X₁ →L[ℂ] X₁ := rankOneOp (x₁ + x₂) f₁
  have hA₀_idem : A₀ ∈ rankOneIdempotents X₁ :=
    rankOneOp_mem_rankOneIdempotents_iff.mpr (by simp [hf1x1, hf2x1])
  have hB₀_idem : B₀ ∈ rankOneIdempotents X₁ :=
    rankOneOp_mem_rankOneIdempotents_iff.mpr (by simp [hf1x1, hf1x2])
  let A : 𝒜₁ := ⟨A₀, h𝒜₁.mem_of_mem_rankOneIdempotents hA₀_idem⟩
  let B : 𝒜₁ := ⟨B₀, h𝒜₁.mem_of_mem_rankOneIdempotents hB₀_idem⟩
  have hA₀_apply : ∀ z : X₁, A₀ z = (f₁ z + (α - 1) * f₂ z) • x₁ := fun _ ↦ rfl
  have hB₀_apply : ∀ z : X₁, B₀ z = f₁ z • (x₁ + x₂) := fun _ ↦ rfl
  have hM_apply : ∀ z : X₁, (A₀ * B₀ + B₀ * A₀) z =
      (α * f₁ z) • x₁ + (f₁ z + (α - 1) * f₂ z) • (x₁ + x₂) := by
    intro z
    change A₀ (B₀ z) + B₀ (A₀ z) = _
    rw [hB₀_apply, hA₀_apply, hA₀_apply, hB₀_apply, map_smul, map_smul, map_smul,
      map_add, map_add, hf1x1, hf1x2, hf2x1, hf2x2, smul_eq_mul, smul_eq_mul]
    module
  have hM_jordan : A₀ * B₀ + B₀ * A₀ =
      rankOneOp (A₀ (x₁ + x₂)) f₁ + rankOneOp (x₁ + x₂) (f₁.comp A₀) := by
    ext z
    simp only [add_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, rankOneOp_apply, hA₀_apply, hB₀_apply,
      map_add, map_smul, smul_eq_mul, hf1x1, hf1x2, hf2x1, hf2x2]
    module
  have hper_M : peripheralSpectrum (A₀ * B₀ + B₀ * A₀) = {α + w} := by
    have hA₀_sq : A₀ ^ 2 = A₀ := hA₀_idem.1
    have hw' : w ^ 2 = f₁ ((A₀ ^ 2) (x₁ + x₂)) * f₁ (x₁ + x₂) := by
      simp only [hA₀_sq, hA₀_apply, map_add, map_smul, hf1x1, hf1x2, hf2x1, hf2x2, smul_eq_mul]
      calc
        w ^ 2 = α := hw
        _ = (1 + 0 + (α - 1) * (0 + 1)) * 1 * (1 + 0) := by ring
    have hb : f₁ (A₀ (x₁ + x₂)) = α := by
      simp only [hA₀_apply, map_add, map_smul, hf1x1, hf1x2, hf2x1, hf2x2, smul_eq_mul]
      ring
    rw [hM_jordan, peripheralSpectrum_rankOneOp_jordan (x₁ + x₂) f₁ A₀ hw', hb,
      max_eq_left hlt.le]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (by rintro rfl; exact hlt.ne h2), ?_⟩
    rintro rfl
    exact ⟨Or.inl rfl, rfl⟩
  set R_A : X₂ →L[ℂ] X₂ := (Ψ A : X₂ →L[ℂ] X₂)
  set R_B : X₂ →L[ℂ] X₂ := (Ψ B : X₂ →L[ℂ] X₂)
  have hR_A_idem : R_A ∈ rankOneIdempotents X₂ := hΨ_map A₀ hA₀_idem
  have hR_B_idem : R_B ∈ rankOneIdempotents X₂ := hΨ_map B₀ hB₀_idem
  have hidem_B₀ : B₀ ^ (s - 1 + 1) = B₀ := hB₀_idem.1.pow_succ_eq (s - 1)
  have hidem_R_B : R_B ^ (s - 1 + 1) = R_B := hR_B_idem.1.pow_succ_eq (s - 1)
  have hhexp : (s - 1) + 1 = s := by omega
  have hper_C : peripheralSpectrum (R_A * R_B + R_B * R_A) = {α + w} := by
    have hspec := hpres A B
    change peripheralSpectrum (R_A * R_B ^ s + R_B ^ s * R_A) =
      peripheralSpectrum (A₀ * B₀ ^ s + B₀ ^ s * A₀) at hspec
    rw [← hhexp, hidem_R_B, hidem_B₀] at hspec
    exact hspec.trans hper_M
  obtain ⟨y_A, g_A, _, hRA_eq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hR_A_idem
  obtain ⟨y_B, g_B, _, hRB_eq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hR_B_idem
  let V : Submodule ℂ X₂ := Submodule.span ℂ ({y_A, y_B} : Set X₂)
  have hV_fin : Module.Finite ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Set.Finite.insert y_A (Set.finite_singleton y_B))
  have hV_mem : ∀ z : X₂, (R_A * R_B + R_B * R_A) z ∈ V := by
    intro z
    have h1 : R_A (R_B z) ∈ V := by
      rw [hRA_eq]; exact V.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    have h2 : R_B (R_A z) ∈ V := by
      rw [hRB_eq]
      exact V.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    exact V.add_mem h1 h2
  have hαw_ne : α + w ≠ 0 := by
    rintro h0; rw [h0, norm_zero] at hlt; linarith [norm_nonneg (α - w)]
  have hαw_mem : α + w ∈ spectrum ℂ (R_A * R_B + R_B * R_A) := by
    have hm : α + w ∈ peripheralSpectrum (R_A * R_B + R_B * R_A) := by
      rw [hper_C]; exact Set.mem_singleton _
    rw [peripheralSpectrum_def] at hm
    exact hm.1
  obtain ⟨y, hy0, hy_eig⟩ :=
    spectrum_subset_eigenvalues_of_range_le_finite (R_A * R_B + R_B * R_A) V hV_mem hαw_ne hαw_mem
  have hsymm_eig : τ.symm (α + w) = α + w ∨ τ.symm (α + w) = α - w := by
    rcases hconj with ⟨T, hT⟩ | ⟨T, hT⟩
    · let u : X₁ := T.symm y
      have hu0 : u ≠ 0 := fun h0 ↦ hy0 (T.symm.injective (h0.trans (map_zero T.symm).symm))
      have hconj_M : ∀ z : X₂, (R_A * R_B + R_B * R_A) z = T ((A₀ * B₀ + B₀ * A₀) (T.symm z)) := by
        intro z
        change R_A (R_B z) + R_B (R_A z) = T (A₀ (B₀ (T.symm z)) + B₀ (A₀ (T.symm z)))
        rw [hT ⟨A₀, hA₀_idem⟩ (R_B z), hT ⟨B₀, hB₀_idem⟩ z, T.symm_apply_apply,
          hT ⟨B₀, hB₀_idem⟩ (R_A z), hT ⟨A₀, hA₀_idem⟩ z, T.symm_apply_apply, map_add]
      have hu_eig : (A₀ * B₀ + B₀ * A₀) u = τ.symm (α + w) • u := by
        apply T.injective
        change T ((A₀ * B₀ + B₀ * A₀) (T.symm y)) = T (τ.symm (α + w) • T.symm y)
        rw [← hconj_M y, hy_eig, map_smulₛₗ, T.apply_symm_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, τ.apply_symm_apply]
      set μ : ℂ := τ.symm (α + w)
      have hev1 := congrArg f₁ hu_eig
      have hev2 := congrArg f₂ hu_eig
      rw [hM_apply, map_add, map_smul, map_smul, map_add, hf1x1, hf1x2, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hev1
      rw [hM_apply, map_add, map_smul, map_smul, map_add, hf2x1, hf2x2, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hev2
      by_cases hf2u : f₂ u = 0
      · exfalso
        have hf1u : f₁ u = 0 := by linear_combination hev2 + (μ - (α - 1)) * hf2u
        have hMu : (A₀ * B₀ + B₀ * A₀) u = 0 := by rw [hM_apply, hf1u, hf2u]; simp
        rw [hu_eig] at hMu
        have hμ0 : μ = 0 := (smul_eq_zero.mp hMu).resolve_right hu0
        have h0' := congrArg τ hμ0
        rw [τ.apply_symm_apply, map_zero] at h0'
        exact hαw_ne h0'
      · have hquad : (μ - α) ^ 2 = w ^ 2 := by
          rw [hw]
          have hpoly : ((μ - α) ^ 2 - α) * f₂ u = 0 := by
            linear_combination -(μ - (α + 1)) * hev2 - hev1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hf2u)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h1 | h2
        · exact Or.inl (sub_eq_iff_eq_add'.mp h1)
        · exact Or.inr (by linear_combination h2)
    · let g : StrongDual ℂ X₁ := T.symm y
      have hg0 : g ≠ 0 := fun h0 ↦ hy0 (T.symm.injective (h0.trans (map_zero T.symm).symm))
      have hconj_M : ∀ z : X₂, (R_A * R_B + R_B * R_A) z =
          T (ContinuousLinearMap.precomp ℂ (A₀ * B₀ + B₀ * A₀) (T.symm z)) := by
        intro z
        change R_A (R_B z) + R_B (R_A z) =
          T (ContinuousLinearMap.precomp ℂ (A₀ * B₀ + B₀ * A₀) (T.symm z))
        rw [hT ⟨A₀, hA₀_idem⟩ (R_B z), hT ⟨B₀, hB₀_idem⟩ z, T.symm_apply_apply,
          hT ⟨B₀, hB₀_idem⟩ (R_A z), hT ⟨A₀, hA₀_idem⟩ z, T.symm_apply_apply, ← map_add]
        congr 1
        ext v
        simp [ContinuousLinearMap.mul_def, add_comm]
      have hg_eig : ContinuousLinearMap.precomp ℂ (A₀ * B₀ + B₀ * A₀) g = τ.symm (α + w) • g := by
        apply T.injective
        change T (ContinuousLinearMap.precomp ℂ (A₀ * B₀ + B₀ * A₀) (T.symm y)) =
          T (τ.symm (α + w) • T.symm y)
        rw [← hconj_M y, hy_eig, map_smulₛₗ, T.apply_symm_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, τ.apply_symm_apply]
      set μ : ℂ := τ.symm (α + w)
      have hev1 : g ((A₀ * B₀ + B₀ * A₀) x₁) = μ * g x₁ :=
        congrArg (fun h : StrongDual ℂ X₁ ↦ h x₁) hg_eig
      have hev2 : g ((A₀ * B₀ + B₀ * A₀) x₂) = μ * g x₂ :=
        congrArg (fun h : StrongDual ℂ X₁ ↦ h x₂) hg_eig
      rw [hM_apply, hf1x1, hf2x1, map_add, map_smul, map_smul, map_add,
        smul_eq_mul, smul_eq_mul] at hev1
      rw [hM_apply, hf1x2, hf2x2, map_add, map_smul, map_smul, map_add,
        smul_eq_mul, smul_eq_mul] at hev2
      by_cases hgx1 : g x₁ = 0
      · exfalso
        have hgx2 : g x₂ = 0 := by linear_combination hev1 + (μ - (α + 1)) * hgx1
        have hpre0 : ContinuousLinearMap.precomp ℂ (A₀ * B₀ + B₀ * A₀) g = 0 := by
          ext v
          change g ((A₀ * B₀ + B₀ * A₀) v) = 0
          rw [hM_apply, map_add, map_smul, map_smul, map_add, hgx1, hgx2]
          simp
        rw [hg_eig] at hpre0
        have hμ0 : μ = 0 := (smul_eq_zero.mp hpre0).resolve_right hg0
        have h0' := congrArg τ hμ0
        rw [τ.apply_symm_apply, map_zero] at h0'
        exact hαw_ne h0'
      · have hquad : (μ - α) ^ 2 = w ^ 2 := by
          rw [hw]
          have hpoly : ((μ - α) ^ 2 - α) * g x₁ = 0 := by
            linear_combination -(μ - (α - 1)) * hev1 - hev2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_right hgx1)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with h1 | h2
        · exact Or.inl (sub_eq_iff_eq_add'.mp h1)
        · exact Or.inr (by linear_combination h2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hsymm_eig with h1 | h2
  · left
    have h1' := congrArg τ h1
    rwa [τ.apply_symm_apply] at h1'
  · right
    have h2' := congrArg τ h2
    rwa [τ.apply_symm_apply] at h2'

/-- **Theorem 3.1 (Case 2: `s > r = 0`, Claims 2.1–2.6)**: Complete classification of maps
`Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex Banach spaces of dimension at least
`3` whose range contains all operators of rank at most `3` and which preserve the peripheral
spectrum of `A * B ^ s + B ^ s * A` (`0 < s`): either `Φ` is an `(s + 1)`-th root-of-unity multiple
of spatial conjugation by `e : X₁ ≃L[ℂ] X₂`, or `X₁` and `X₂` are reflexive and `Φ` is an
`(s + 1)`-th root-of-unity multiple of Banach-transpose conjugation by
`e : StrongDual ℂ X₁ ≃L[ℂ] X₂`. -/
theorem exists_conj_or_dual_conj_of_zero_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {s : ℕ} (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁))) :
    (∃ (c : ℂ) (e : X₁ ≃L[ℂ] X₂), c ^ (s + 1) = 1 ∧
      ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
        c • ((e : X₁ →L[ℂ] X₂) ∘L (A : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) ∧
      ∃ (c : ℂ) (e : StrongDual ℂ X₁ ≃L[ℂ] X₂), c ^ (s + 1) = 1 ∧
        ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
          c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))) := by
  have : Nontrivial X₁ := nontrivial_of_three_le_rank hX₁
  have : Nontrivial X₂ := nontrivial_of_three_le_rank hX₂
  obtain ⟨c, hc_pow, hΨ_map⟩ :=
    exists_root_of_unity_maps_rankOneIdempotents_of_zero_pow_jordan_preserver
      hX₁ hX₂ h𝒜₁ h𝒜₂ hs hrange hpres
  have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hc_pow; exact zero_ne_one hc_pow
  let Ψ : 𝒜₁ → 𝒜₂ :=
    fun A ↦ ⟨c⁻¹ • (Φ A : X₂ →L[ℂ] X₂), Submodule.smul_mem 𝒜₂.toSubmodule c⁻¹ (Φ A).2⟩
  have hΨ_range : ∀ C : 𝒜₂,
      LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Ψ := by
    intro C hC
    let cC : 𝒜₂ := ⟨c • (C : X₂ →L[ℂ] X₂), Submodule.smul_mem 𝒜₂.toSubmodule c C.2⟩
    have hcC_rk : LinearMap.rank ((cC : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 := by
      have hrng : LinearMap.range ((cC : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤
          LinearMap.range ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) := by
        rintro _ ⟨z, rfl⟩
        exact ⟨c • z, by simp [cC, map_smul]⟩
      exact (Submodule.rank_mono hrng).trans hC
    obtain ⟨A, hA⟩ := hrange cC hcC_rk
    refine ⟨A, Subtype.ext ?_⟩
    change c⁻¹ • (Φ A : X₂ →L[ℂ] X₂) = (C : X₂ →L[ℂ] X₂)
    rw [congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hA]
    change c⁻¹ • (c • (C : X₂ →L[ℂ] X₂)) = (C : X₂ →L[ℂ] X₂)
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hΨ_pres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Ψ A : X₂ →L[ℂ] X₂) * (Ψ B : X₂ →L[ℂ] X₂) ^ s +
            (Ψ B : X₂ →L[ℂ] X₂) ^ s * (Ψ A : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum
          ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁)) := by
    intro A B
    have hsimp : ((Ψ A : X₂ →L[ℂ] X₂) * (Ψ B : X₂ →L[ℂ] X₂) ^ s +
        (Ψ B : X₂ →L[ℂ] X₂) ^ s * (Ψ A : X₂ →L[ℂ] X₂)) =
        (c⁻¹) ^ (s + 1) • ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
          (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂)) := by
      change (c⁻¹ • (Φ A : X₂ →L[ℂ] X₂)) * (c⁻¹ • (Φ B : X₂ →L[ℂ] X₂)) ^ s +
          (c⁻¹ • (Φ B : X₂ →L[ℂ] X₂)) ^ s * (c⁻¹ • (Φ A : X₂ →L[ℂ] X₂)) = _
      rw [smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_succ', ← pow_succ, ← smul_add]
    have hcinv_pow : (c⁻¹) ^ (s + 1) = 1 := by
      rw [inv_pow, hc_pow, inv_one]
    rw [hsimp, hcinv_pow, one_smul]
    exact hpres A B
  have hΨ_inj : Function.Injective Ψ := by
    refine (injective_and_map_zero_of_pow_jordan_preserver (r := 0) (s := s)
      h𝒜₁ h𝒜₂ (Or.inr hs.ne') hΨ_range ?_).1
    intro A B
    simpa [pow_zero, one_mul, mul_one] using hΨ_pres A B
  let f_idem : rankOneIdempotents X₁ → rankOneIdempotents X₂ :=
    fun P ↦ ⟨(Ψ ⟨P.1, h𝒜₁.mem_of_mem_rankOneIdempotents P.2⟩ : X₂ →L[ℂ] X₂), hΨ_map P.1 P.2⟩
  have hf_inj : Function.Injective f_idem := by
    intro P Q hPQ
    have h1 : Ψ ⟨P.1, h𝒜₁.mem_of_mem_rankOneIdempotents P.2⟩ =
        Ψ ⟨Q.1, h𝒜₁.mem_of_mem_rankOneIdempotents Q.2⟩ :=
      Subtype.ext (congrArg (Subtype.val : rankOneIdempotents X₂ → X₂ →L[ℂ] X₂) hPQ)
    exact Subtype.ext (congrArg (Subtype.val : 𝒜₁ → X₁ →L[ℂ] X₁) (hΨ_inj h1))
  have hf_surj : Function.Surjective f_idem := by
    intro Q
    let Q' : 𝒜₂ := ⟨Q.1, h𝒜₂.mem_of_mem_rankOneIdempotents Q.2⟩
    have hQ_rk : LinearMap.rank ((Q' : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 := by
      change LinearMap.rank (Q.1 : X₂ →ₗ[ℂ] X₂) ≤ 3
      rw [Q.2.2]; norm_num
    obtain ⟨A, hA⟩ := hΨ_range Q' hQ_rk
    have hA_val : (A : X₁ →L[ℂ] X₁) ∈ rankOneIdempotents X₁ :=
      mem_rankOneIdempotents_of_map_mem_rankOneIdempotents_of_zero_pow_jordan_preserver
        hX₁ hX₂ h𝒜₁ h𝒜₂ hs hΨ_map hΨ_pres
        (by rw [congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hA]; exact Q.2)
    refine ⟨⟨A.1, hA_val⟩, Subtype.ext ?_⟩
    exact congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hA
  let Φ_idem : rankOneIdempotents X₁ ≃ rankOneIdempotents X₂ :=
    Equiv.ofBijective f_idem ⟨hf_inj, hf_surj⟩
  have hortho : ∀ P Q : rankOneIdempotents X₁,
      (P : X₁ →L[ℂ] X₁) * (Q : X₁ →L[ℂ] X₁) = 0 ∧ (Q : X₁ →L[ℂ] X₁) * (P : X₁ →L[ℂ] X₁) = 0 ↔
        (Φ_idem P : X₂ →L[ℂ] X₂) * (Φ_idem Q : X₂ →L[ℂ] X₂) = 0 ∧
          (Φ_idem Q : X₂ →L[ℂ] X₂) * (Φ_idem P : X₂ →L[ℂ] X₂) = 0 := by
    intro P Q
    have hhexp : (s - 1) + 1 = s := by omega
    have htransfer : ∀ (B : 𝒜₁) (R : X₁ →L[ℂ] X₁) (hR : R ∈ rankOneIdempotents X₁),
        peripheralSpectrum ((Ψ ⟨R, h𝒜₁.mem_of_mem_rankOneIdempotents hR⟩ : X₂ →L[ℂ] X₂) *
          (Ψ B : X₂ →L[ℂ] X₂) +
          (Ψ B : X₂ →L[ℂ] X₂) *
            (Ψ ⟨R, h𝒜₁.mem_of_mem_rankOneIdempotents hR⟩ : X₂ →L[ℂ] X₂)) =
        peripheralSpectrum (R * (B : X₁ →L[ℂ] X₁) + (B : X₁ →L[ℂ] X₁) * R) := by
      intro B R hR
      have hidR : R ^ (s - 1 + 1) = R := hR.1.pow_succ_eq (s - 1)
      have hidΨR : (Ψ ⟨R, h𝒜₁.mem_of_mem_rankOneIdempotents hR⟩ : X₂ →L[ℂ] X₂) ^ (s - 1 + 1) =
          (Ψ ⟨R, h𝒜₁.mem_of_mem_rankOneIdempotents hR⟩ : X₂ →L[ℂ] X₂) :=
        (hΨ_map R hR).1.pow_succ_eq (s - 1)
      have hspec := hΨ_pres B ⟨R, h𝒜₁.mem_of_mem_rankOneIdempotents hR⟩
      rw [← hhexp, hidΨR, hidR, add_comm ((Ψ B : X₂ →L[ℂ] X₂) * _),
        add_comm ((B : X₁ →L[ℂ] X₁) * _)] at hspec
      exact hspec
    constructor
    · intro hortho₁
      obtain ⟨B, hBrk, hPB, hQB, hRB⟩ :=
        (rankOneIdempotent_ortho_iff_exists_rank_two hX₁ P.2 Q.2).mp hortho₁
      have hB𝒜₁ : B ∈ 𝒜₁ := h𝒜₁.mem_of_rank_le (hBrk.le.trans (by norm_num : (2 : Cardinal) ≤ 3))
      refine (rankOneIdempotent_ortho_iff hX₂ (Φ_idem P).2 (Φ_idem Q).2).mpr
        ⟨(Ψ ⟨B, hB𝒜₁⟩ : X₂ →L[ℂ] X₂), ?_, ?_, ?_⟩
      · exact (htransfer ⟨B, hB𝒜₁⟩ P.1 P.2).trans hPB
      · exact (htransfer ⟨B, hB𝒜₁⟩ Q.1 Q.2).trans hQB
      · intro R₂ hR₂ hPR₂ hQR₂
        let R₂' : 𝒜₂ := ⟨R₂, h𝒜₂.mem_of_mem_rankOneIdempotents hR₂⟩
        have hR₂_rk : LinearMap.rank ((R₂' : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 := by
          change LinearMap.rank (R₂ : X₂ →ₗ[ℂ] X₂) ≤ 3; rw [hR₂.2]; norm_num
        obtain ⟨R₁_alg, hR₁_eq⟩ := hΨ_range R₂' hR₂_rk
        have hR₁_idem : (R₁_alg : X₁ →L[ℂ] X₁) ∈ rankOneIdempotents X₁ :=
          mem_rankOneIdempotents_of_map_mem_rankOneIdempotents_of_zero_pow_jordan_preserver
            hX₁ hX₂ h𝒜₁ h𝒜₂ hs hΨ_map hΨ_pres
            (by rw [congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hR₁_eq]; exact hR₂)
        have hR₁_sub : (⟨(R₁_alg : X₁ →L[ℂ] X₁),
            h𝒜₁.mem_of_mem_rankOneIdempotents hR₁_idem⟩ : 𝒜₁) = R₁_alg := Subtype.ext rfl
        have hPR₁ : peripheralSpectrum ((P : X₁ →L[ℂ] X₁) * (R₁_alg : X₁ →L[ℂ] X₁) +
            (R₁_alg : X₁ →L[ℂ] X₁) * (P : X₁ →L[ℂ] X₁)) = {0} := by
          have ht := htransfer R₁_alg P.1 P.2
          rw [congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hR₁_eq] at ht
          exact ht.symm.trans hPR₂
        have hQR₁ : peripheralSpectrum ((Q : X₁ →L[ℂ] X₁) * (R₁_alg : X₁ →L[ℂ] X₁) +
            (R₁_alg : X₁ →L[ℂ] X₁) * (Q : X₁ →L[ℂ] X₁)) = {0} := by
          have ht := htransfer R₁_alg Q.1 Q.2
          rw [congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hR₁_eq] at ht
          exact ht.symm.trans hQR₂
        have htBR := htransfer ⟨B, hB𝒜₁⟩ (R₁_alg : X₁ →L[ℂ] X₁) hR₁_idem
        rw [hR₁_sub, congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hR₁_eq] at htBR
        have hRB' : peripheralSpectrum
            ((R₁_alg : X₁ →L[ℂ] X₁) * B + B * (R₁_alg : X₁ →L[ℂ] X₁)) = {0} := by
          rw [add_comm]
          exact hRB (R₁_alg : X₁ →L[ℂ] X₁) hR₁_idem hPR₁ hQR₁
        rw [add_comm]
        exact htBR.trans hRB'
    · intro hortho₂
      obtain ⟨B₂, hB₂rk, hΦPB, hΦQB, hΦRB⟩ :=
        (rankOneIdempotent_ortho_iff_exists_rank_two hX₂ (Φ_idem P).2 (Φ_idem Q).2).mp hortho₂
      have hB₂𝒜₂ : B₂ ∈ 𝒜₂ :=
        h𝒜₂.mem_of_rank_le (hB₂rk.le.trans (by norm_num : (2 : Cardinal) ≤ 3))
      obtain ⟨B₁_alg, hB₁_eq⟩ :=
        hΨ_range ⟨B₂, hB₂𝒜₂⟩ (by change LinearMap.rank (B₂ : X₂ →ₗ[ℂ] X₂) ≤ 3; rw [hB₂rk]; norm_num)
      have hB₁_val : (Ψ B₁_alg : X₂ →L[ℂ] X₂) = B₂ :=
        congrArg (Subtype.val : 𝒜₂ → X₂ →L[ℂ] X₂) hB₁_eq
      refine (rankOneIdempotent_ortho_iff hX₁ P.2 Q.2).mpr
        ⟨(B₁_alg : X₁ →L[ℂ] X₁), ?_, ?_, ?_⟩
      · have ht := htransfer B₁_alg P.1 P.2
        rw [hB₁_val] at ht
        exact ht.symm.trans hΦPB
      · have ht := htransfer B₁_alg Q.1 Q.2
        rw [hB₁_val] at ht
        exact ht.symm.trans hΦQB
      · intro R₁ hR₁ hPR₁ hQR₁
        have hPR₂ : peripheralSpectrum ((Φ_idem P : X₂ →L[ℂ] X₂) *
            (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂) +
            (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂) *
              (Φ_idem P : X₂ →L[ℂ] X₂)) = {0} :=
          (htransfer ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ P.1 P.2).trans hPR₁
        have hQR₂ : peripheralSpectrum ((Φ_idem Q : X₂ →L[ℂ] X₂) *
            (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂) +
            (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂) *
              (Φ_idem Q : X₂ →L[ℂ] X₂)) = {0} :=
          (htransfer ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ Q.1 Q.2).trans hQR₁
        have htBR := htransfer B₁_alg R₁ hR₁
        rw [hB₁_val] at htBR
        have hΦRB' : peripheralSpectrum
            ((Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂) * B₂ +
              B₂ * (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂)) = {0} := by
          rw [add_comm]
          exact hΦRB (Ψ ⟨R₁, h𝒜₁.mem_of_mem_rankOneIdempotents hR₁⟩ : X₂ →L[ℂ] X₂)
            (hΨ_map R₁ hR₁) hPR₂ hQR₂
        rw [add_comm]
        exact htBR.symm.trans hΦRB'
  rcases exists_semilinearEquiv_of_rankOneIdempotent_ortho_bijection
      hX₁ hX₂ Φ_idem hortho with
    ⟨τ, T, hconj⟩ | ⟨τ, T, hconj⟩
  · have hinv₁ : RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
      ⟨RingHom.ext τ.left_inv, RingHom.ext τ.right_inv⟩
    have hinv₂ : RingHomInvPair τ.symm.toRingHom τ.toRingHom :=
      ⟨RingHom.ext τ.right_inv, RingHom.ext τ.left_inv⟩
    have hτ_refl : τ = RingEquiv.refl ℂ :=
      ringEquiv_complex_eq_refl_of_semilinear_jordan hX₁ h𝒜₁ hs hΨ_map hΨ_pres (Or.inl ⟨T, hconj⟩)
    subst hτ_refl
    have hiso₁ : RingHomIsometric (RingEquiv.refl ℂ).toRingHom := ⟨by intro x; rfl⟩
    have hiso₂ : RingHomIsometric (RingEquiv.refl ℂ).symm.toRingHom := ⟨by intro x; rfl⟩
    have hT_cont : Continuous T ∧ Continuous T.symm :=
      continuous_of_semilinearEquiv_rankOneIdempotents hX₁ hX₂ Φ_idem continuous_id T hconj
    let T_lin : X₁ ≃ₗ[ℂ] X₂ :=
      { toFun := T, invFun := T.symm, map_add' := T.map_add,
        map_smul' := fun r x ↦ T.map_smul r x,
        left_inv := T.left_inv, right_inv := T.right_inv }
    let e : X₁ ≃L[ℂ] X₂ :=
      { toLinearEquiv := T_lin
        continuous_toFun := hT_cont.1
        continuous_invFun := hT_cont.2 }
    have he_apply : ∀ z : X₁, e z = T z := fun _ ↦ rfl
    have he_symm : ∀ z : X₂, e.symm z = T.symm z := fun _ ↦ rfl
    refine Or.inl ⟨c, e, hc_pow, fun A ↦ ?_⟩
    let ψA : X₁ →L[ℂ] X₁ := (e.symm : X₂ →L[ℂ] X₁) ∘L (Ψ A : X₂ →L[ℂ] X₂) ∘L (e : X₁ →L[ℂ] X₂)
    have hψA_eq : ψA = (A : X₁ →L[ℂ] X₁) := by
      refine eq_of_peripheralSpectrum_pow_jordan_eq (r := 0) (s := s) (Or.inr hs.ne') fun Q hQ ↦ ?_
      let Q' : rankOneIdempotents X₁ := ⟨Q, hQ⟩
      have hΨQ : (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) =
          (e : X₁ →L[ℂ] X₂) ∘L Q ∘L (e.symm : X₂ →L[ℂ] X₁) := by
        ext z
        change (Φ_idem Q' : X₂ →L[ℂ] X₂) z = e (Q (e.symm z))
        rw [hconj Q' z, he_apply, he_symm]
      have hidQ : Q ^ (s - 1 + 1) = Q := hQ.1.pow_succ_eq (s - 1)
      have hidΨQ : (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) ^ (s - 1 + 1) =
          (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) :=
        (hΨ_map Q hQ).1.pow_succ_eq (s - 1)
      have hhexp' : (s - 1) + 1 = s := by omega
      have hconj_op :
          ((e : X₁ →L[ℂ] X₂) ∘L (Q ^ 0 * ψA * Q ^ s + Q ^ s * ψA * Q ^ 0) ∘L
            (e.symm : X₂ →L[ℂ] X₁)) =
          (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) ^ 0 *
            (Ψ A : X₂ →L[ℂ] X₂) *
            (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) ^ s +
          (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) ^ s *
            (Ψ A : X₂ →L[ℂ] X₂) *
            (Ψ ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩ : X₂ →L[ℂ] X₂) ^ 0 := by
        rw [← hhexp', hidQ, hidΨQ, hΨQ]
        ext z
        simp only [pow_zero, one_mul, mul_one, add_apply, map_add,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ψA, e.apply_symm_apply]
      rw [← peripheralSpectrum_conj e, hconj_op]
      simpa [pow_zero, one_mul, mul_one] using
        hΨ_pres A ⟨Q, h𝒜₁.mem_of_mem_rankOneIdempotents hQ⟩
    have hΨA : (Ψ A : X₂ →L[ℂ] X₂) =
        (e : X₁ →L[ℂ] X₂) ∘L (A : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁) := by
      rw [← hψA_eq]
      ext z
      simp [ψA]
    have hΦA : (Φ A : X₂ →L[ℂ] X₂) = c • (Ψ A : X₂ →L[ℂ] X₂) := by
      change (Φ A : X₂ →L[ℂ] X₂) = c • (c⁻¹ • (Φ A : X₂ →L[ℂ] X₂))
      rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hΦA, hΨA]
  · have hinv₁ : RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
      ⟨RingHom.ext τ.left_inv, RingHom.ext τ.right_inv⟩
    have hinv₂ : RingHomInvPair τ.symm.toRingHom τ.toRingHom :=
      ⟨RingHom.ext τ.right_inv, RingHom.ext τ.left_inv⟩
    have hτ_refl : τ = RingEquiv.refl ℂ :=
      ringEquiv_complex_eq_refl_of_semilinear_jordan hX₁ h𝒜₁ hs hΨ_map hΨ_pres (Or.inr ⟨T, hconj⟩)
    subst hτ_refl
    have hiso₁ : RingHomIsometric (RingEquiv.refl ℂ).toRingHom := ⟨by intro x; rfl⟩
    have hiso₂ : RingHomIsometric (RingEquiv.refl ℂ).symm.toRingHom := ⟨by intro x; rfl⟩
    have hT_cont : Continuous T ∧ Continuous T.symm :=
      continuous_of_dual_semilinearEquiv_rankOneIdempotents hX₁ hX₂ Φ_idem continuous_id T hconj
    let T_lin : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂ :=
      { toFun := T, invFun := T.symm, map_add' := T.map_add,
        map_smul' := fun r x ↦ T.map_smul r x,
        left_inv := T.left_inv, right_inv := T.right_inv }
    let e : StrongDual ℂ X₁ ≃L[ℂ] X₂ :=
      { toLinearEquiv := T_lin
        continuous_toFun := hT_cont.1
        continuous_invFun := hT_cont.2 }
    have he_apply : ∀ f : StrongDual ℂ X₁, e f = T f := fun _ ↦ rfl
    have he_symm : ∀ w : X₂, e.symm w = T.symm w := fun w ↦
      T.injective (by
        change e (e.symm w) = T (T.symm w)
        rw [e.apply_symm_apply, T.apply_symm_apply])
    have hrefl₁ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) := by
      intro Θ
      let g : StrongDual ℂ X₂ := Θ.comp (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)
      by_cases hg : g = 0
      · refine ⟨0, ContinuousLinearMap.ext fun f ↦ ?_⟩
        have h1 : Θ f = g (e f) := by
          simp [g]
        rw [h1, hg]
        simp
      · have hex : ∃ y : X₂, g y = 1 := by
          have hne : ∃ z : X₂, g z ≠ 0 := by
            by_contra! hall; exact hg (ContinuousLinearMap.ext hall)
          obtain ⟨z, hz⟩ := hne
          exact ⟨(g z)⁻¹ • z, by simp [hz]⟩
        obtain ⟨y, hy⟩ := hex
        let Q : rankOneIdempotents X₂ :=
          ⟨rankOneOp y g, rankOneOp_mem_rankOneIdempotents_iff.mpr hy⟩
        let P : rankOneIdempotents X₁ := Φ_idem.symm Q
        have hΦP : Φ_idem P = Q := Φ_idem.apply_symm_apply Q
        obtain ⟨x, f₀, hf₀, hPeq⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp P.2
        have hPy : (Q : X₂ →L[ℂ] X₂) y = y := by
          simp [Q, rankOneOp_apply, hy]
        have hconj_y : (Q : X₂ →L[ℂ] X₂) y = (e.symm y x) • e f₀ := by
          rw [← hΦP, hconj P y, hPeq]
          have hpre : ContinuousLinearMap.precomp ℂ (rankOneOp x f₀) (T.symm y) =
              (T.symm y x) • f₀ := by
            ext u; simp [mul_comm]
          rw [hpre, map_smul]
          change (T.symm y x) • T f₀ = _
          rw [he_symm, he_apply]
        have hy0 : y ≠ 0 := by rintro rfl; simp at hy
        have hc₀ : e.symm y x ≠ 0 := by
          intro h0
          rw [h0, zero_smul] at hconj_y
          exact hy0 (hPy.symm.trans hconj_y)
        have hef₀ : e f₀ = (e.symm y x)⁻¹ • y := by
          rw [hPy] at hconj_y
          calc
            e f₀ = (e.symm y x)⁻¹ • ((e.symm y x) • e f₀) := by
              rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul]
            _ = (e.symm y x)⁻¹ • y := by rw [← hconj_y]
        have hg_eq : ∀ z : X₂, g z = (e.symm z x) * (e.symm y x)⁻¹ := by
          intro z
          have h1 : (Q : X₂ →L[ℂ] X₂) z = g z • y := rfl
          have h2 : (Q : X₂ →L[ℂ] X₂) z = ((e.symm z x) * (e.symm y x)⁻¹) • y := by
            rw [← hΦP, hconj P z, hPeq]
            have hpre : ContinuousLinearMap.precomp ℂ (rankOneOp x f₀) (T.symm z) =
                (T.symm z x) • f₀ := by
              ext u; simp [mul_comm]
            rw [hpre, map_smul]
            change (e.symm z x) • e f₀ = _
            rw [hef₀, smul_smul]
          exact smul_left_injective ℂ hy0 (h1.symm.trans h2)
        refine ⟨(e.symm y x)⁻¹ • x, ContinuousLinearMap.ext fun f ↦ ?_⟩
        have h1 : Θ f = g (e f) := by
          simp [g]
        rw [h1, hg_eq (e f), e.symm_apply_apply]
        simp [mul_comm]
    have hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) :=
      (e.surjective_inclusionInDoubleDual_iff).mp
        (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl₁)
    refine Or.inr ⟨hrefl₁, hrefl₂, c, e, hc_pow, fun A ↦ ?_⟩
    let ψA : StrongDual ℂ X₁ →L[ℂ] StrongDual ℂ X₁ :=
      (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁) ∘L (Ψ A : X₂ →L[ℂ] X₂) ∘L (e : StrongDual ℂ X₁ →L[ℂ] X₂)
    have hψA_eq : ψA = ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) := by
      refine eq_of_peripheralSpectrum_pow_jordan_eq (r := 0) (s := s) (Or.inr hs.ne') fun Q hQ ↦ ?_
      obtain ⟨f₀, Θ, hΘf₀, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
      obtain ⟨x, rfl⟩ := hrefl₁ Θ
      have hfx : f₀ x = 1 := by simpa using hΘf₀
      have hP_idem : rankOneOp x f₀ ∈ rankOneIdempotents X₁ :=
        rankOneOp_mem_rankOneIdempotents_iff.mpr hfx
      have hpre_rk : ContinuousLinearMap.precomp ℂ (rankOneOp x f₀) =
          rankOneOp f₀ (NormedSpace.inclusionInDoubleDual ℂ X₁ x) := by
        ext h u; simp [mul_comm]
      let P' : rankOneIdempotents X₁ := ⟨rankOneOp x f₀, hP_idem⟩
      have hΨP : (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) =
          (e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (rankOneOp x f₀) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁) := by
        ext z; exact hconj P' z
      set P_dual : StrongDual ℂ X₁ →L[ℂ] StrongDual ℂ X₁ :=
        ContinuousLinearMap.precomp ℂ (rankOneOp x f₀)
      have hidP_orig : rankOneOp x f₀ ^ (s - 1 + 1) = rankOneOp x f₀ :=
        hP_idem.1.pow_succ_eq (s - 1)
      have hidP_dual : P_dual ^ (s - 1 + 1) = P_dual := by
        rw [show P_dual = rankOneOp f₀ (NormedSpace.inclusionInDoubleDual ℂ X₁ x) from hpre_rk]
        exact hQ.1.pow_succ_eq (s - 1)
      have hidΨP :
          (Ψ ⟨rankOneOp x f₀,
              h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) ^ (s - 1 + 1) =
          (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) :=
        (hΨ_map (rankOneOp x f₀) hP_idem).1.pow_succ_eq (s - 1)
      have hhexp' : (s - 1) + 1 = s := by omega
      have hconj_op :
          ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            (P_dual ^ 0 * ψA * P_dual ^ s + P_dual ^ s * ψA * P_dual ^ 0) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)) =
          (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) ^ 0 *
            (Ψ A : X₂ →L[ℂ] X₂) *
            (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) ^ s +
          (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) ^ s *
            (Ψ A : X₂ →L[ℂ] X₂) *
            (Ψ ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩ : X₂ →L[ℂ] X₂) ^ 0 := by
        rw [← hhexp', hidP_dual, hidΨP, hΨP]
        ext z
        simp only [pow_zero, one_mul, mul_one, add_apply, map_add,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ψA, e.apply_symm_apply]
      have hpre_comm :
          ContinuousLinearMap.precomp ℂ
            (rankOneOp x f₀ ^ 0 * (A : X₁ →L[ℂ] X₁) * rankOneOp x f₀ ^ s +
              rankOneOp x f₀ ^ s * (A : X₁ →L[ℂ] X₁) * rankOneOp x f₀ ^ 0) =
          P_dual ^ 0 * ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) * P_dual ^ s +
            P_dual ^ s * ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) * P_dual ^ 0 := by
        rw [← hhexp', hidP_orig, hidP_dual]
        ext h u
        simp [P_dual, add_comm]
      rw [← hpre_rk, ← peripheralSpectrum_conj e, hconj_op, ← hpre_comm, peripheralSpectrum_precomp]
      simpa [pow_zero, one_mul, mul_one] using
        hΨ_pres A ⟨rankOneOp x f₀, h𝒜₁.mem_of_mem_rankOneIdempotents hP_idem⟩
    have hΨA : (Ψ A : X₂ →L[ℂ] X₂) =
        (e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
          ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) ∘L
          (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁) := by
      rw [← hψA_eq]
      ext z
      simp [ψA]
    have hΦA : (Φ A : X₂ →L[ℂ] X₂) = c • (Ψ A : X₂ →L[ℂ] X₂) := by
      change (Φ A : X₂ →L[ℂ] X₂) = c • (c⁻¹ • (Φ A : X₂ →L[ℂ] X₂))
      rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hΦA, hΨA]

end Papers.arxiv_1402_0946
