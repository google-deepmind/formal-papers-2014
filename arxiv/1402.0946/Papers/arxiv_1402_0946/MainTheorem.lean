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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_1402_0946.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_1402_0946.PosExponentPreserver
import Papers.arxiv_1402_0946.ZeroExponentCase

/-!
# Main Classification Theorems for Generalized Jordan Product Peripheral-Spectrum Preservers

This module combines the positive-exponent case (`PosExponentPreserver`) and the zero-exponent
case (`ZeroExponentCase`) to establish Theorems 3.1 and 1.2 of `arXiv:1402.0946v1`, together with
sharpness counterexamples for the boundary hypotheses (`2 ≤ k`, `(r, s) ≠ (0, 0)`) and non-vacuity
instantiations on infinite-dimensional sequence Banach spaces `lp (fun _ : ℕ ↦ ℂ) 2` and
`lp (fun _ : ℕ ↦ ℂ) 1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».exists_conj_or_dual_conj_of_pow_jordan_preserver`: **Theorem 3.1**,
  classifying all maps `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex Banach spaces
  of dimension at least `3` whose range contains all operators of rank at most `3` and which
  preserve the peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` for any
  `(r, s) ≠ (0, 0)`.
* `Papers.«arxiv-1402.0946».peripheralSpectrum_genJordanProd_preserver_iff`: **Theorem 1.2**, the
  complete if-and-only-if classification of maps preserving the peripheral spectrum of an
  arbitrary generalized Jordan product `genJordanProd idx` (`2 ≤ k`, `IsGenProductWord idx`) as
  roots-of-unity multiples of spatial similarities or (in the reflexive case) Banach-transpose
  similarities.
* `Papers.«arxiv-1402.0946».counterexample_theorem_1_2_arity_one`,
  `Papers.«arxiv-1402.0946».counterexample_theorem_3_1_zero_zero`: sharpness counterexamples on
  `EuclideanSpace ℂ (Fin 3)` showing that Theorem 1.2 fails for `k = 1` and Theorem 3.1 fails
  for `(r, s) = (0, 0)`.
* `Papers.«arxiv-1402.0946».three_le_rank_lp_two`,
  `Papers.«arxiv-1402.0946».three_le_rank_lp_one`,
  `Papers.«arxiv-1402.0946».theorem_1_2_nonvacuous_lp_two_to_lp_one`: infinite-dimensional
  non-vacuity checks on `lp (fun _ : ℕ ↦ ℂ) 2` and `lp (fun _ : ℕ ↦ ℂ) 1`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 1, Theorem 1.2
  (lines 163–184): `peripheralSpectrum_genJordanProd_preserver_iff`.
* Section 3, Theorem 3.1 (lines 660–672): `exists_conj_or_dual_conj_of_pow_jordan_preserver`.

## Formalization notes

See `Papers/arxiv-1402.0946/README.md` (`## Formalization Notes`) for the standing boundary
hypotheses (`2 ≤ k` in Theorem 1.2, `(r, s) ≠ (0, 0)` in Theorem 3.1) and the Section 2
discrepancies (`counterexample_lemma_2_4_singleton` in `RankOneSpectrum` and
`counterexample_corollary_2_3_pos_r` in `RankOneJordanPow`).
-/

@[expose] public section

namespace Papers.arxiv_1402_0946

/-! ### Theorem 3.1 and Theorem 1.2 -/

/-- **Theorem 3.1**: Let `𝒜₁` and `𝒜₂` be standard operator algebras on complex Banach spaces `X₁`
and `X₂` with `3 ≤ Module.rank ℂ X₁` and `3 ≤ Module.rank ℂ X₂`, and let `r, s : ℕ` satisfy
`(r, s) ≠ (0, 0)`. If `Φ : 𝒜₁ → 𝒜₂` has range containing all operators of rank at most `3` and
preserves the peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` for all `A, B ∈ 𝒜₁`,
then either:
1. There exist `c : ℂ` with `c ^ (r + s + 1) = 1` and `e : X₁ ≃L[ℂ] X₂` such that
   `Φ(A) = c • (e ∘L A ∘L e.symm)` for all `A ∈ 𝒜₁`; or
2. Both `X₁` and `X₂` are reflexive (`inclusionInDoubleDual` is surjective), and there exist
   `c : ℂ` with `c ^ (r + s + 1) = 1` and `e : StrongDual ℂ X₁ ≃L[ℂ] X₂` such that
   `Φ(A) = c • (e ∘L precomp ℂ A ∘L e.symm)` for all `A ∈ 𝒜₁`. -/
theorem exists_conj_or_dual_conj_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hrs : r ≠ 0 ∨ s ≠ 0) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)) :
    (∃ (c : ℂ) (e : X₁ ≃L[ℂ] X₂), c ^ (r + s + 1) = 1 ∧
      ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
        c • ((e : X₁ →L[ℂ] X₂) ∘L (A : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) ∧
      ∃ (c : ℂ) (e : StrongDual ℂ X₁ ≃L[ℂ] X₂), c ^ (r + s + 1) = 1 ∧
        ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
          c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hs : 0 < s := Nat.pos_of_ne_zero (hrs.resolve_left (by simp))
    have hpres0 : ∀ A B : 𝒜₁,
        peripheralSpectrum
            ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
              (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂)) =
          peripheralSpectrum
            ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
              (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁)) := by
      intro A B
      simpa [pow_zero, one_mul, mul_one] using hpres A B
    simpa only [zero_add] using
      exists_conj_or_dual_conj_of_zero_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hs hrange hpres0
  · rcases eq_or_ne s 0 with rfl | hs0
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hpres0 : ∀ A B : 𝒜₁,
          peripheralSpectrum
              ((Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r +
                (Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂)) =
            peripheralSpectrum
              ((A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r +
                (B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁)) := by
        intro A B
        have h := hpres A B
        simp only [pow_zero, one_mul, mul_one] at h
        rwa [add_comm ((Φ B : X₂ →L[ℂ] X₂) ^ r * _),
          add_comm ((B : X₁ →L[ℂ] X₁) ^ r * _)] at h
      simpa only [add_zero] using
        exists_conj_or_dual_conj_of_zero_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hrange hpres0
    · exact exists_conj_or_dual_conj_of_pos_pow_jordan_preserver
        hX₁ hX₂ h𝒜₁ h𝒜₂ (Nat.pos_of_ne_zero hr0) (Nat.pos_of_ne_zero hs0) hrange hpres

/-- **Theorem 1.2**: Let `𝒜₁` and `𝒜₂` be standard operator algebras on complex Banach spaces `X₁`
and `X₂` with `3 ≤ Module.rank ℂ X₁` and `3 ≤ Module.rank ℂ X₂`, and consider any generalized
Jordan product `genJordanProd idx` of `k ≥ 2` operators along a word `idx : Fin m → Fin k`
satisfying `IsGenProductWord idx`. For any map `Φ : 𝒜₁ → 𝒜₂` whose range contains all operators
in `𝒜₂` of rank at most `3`, `Φ` satisfies
`peripheralSpectrum (genJordanProd idx (fun i ↦ Φ (T i))) =`
`peripheralSpectrum (genJordanProd idx T)`
for all `T : Fin k → 𝒜₁` if and only if either:
1. There exist `c : ℂ` with `c ^ m = 1` and an invertible bounded linear operator `e : X₁ ≃L[ℂ] X₂`
   such that `Φ(A) = c • (e ∘L A ∘L e.symm)` for all `A ∈ 𝒜₁`; or
2. Both `X₁` and `X₂` are reflexive (`inclusionInDoubleDual` is surjective), and there exist
   `c : ℂ` with `c ^ m = 1` and an invertible bounded linear operator `e : StrongDual ℂ X₁ ≃L[ℂ] X₂`
   such that `Φ(A) = c • (e ∘L precomp ℂ A ∘L e.symm)` for all `A ∈ 𝒜₁`. -/
theorem peripheralSpectrum_genJordanProd_preserver_iff {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {k m : ℕ} (hk : 2 ≤ k) {idx : Fin m → Fin k} (hidx : IsGenProductWord idx)
    {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ) :
    (∀ T : Fin k → 𝒜₁,
      peripheralSpectrum (genJordanProd idx (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂))) =
        peripheralSpectrum (genJordanProd idx (fun i ↦ (T i : X₁ →L[ℂ] X₁)))) ↔
    ((∃ (c : ℂ) (e : X₁ ≃L[ℂ] X₂), c ^ m = 1 ∧
      ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
        c • ((e : X₁ →L[ℂ] X₂) ∘L (A : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) ∧
      ∃ (c : ℂ) (e : StrongDual ℂ X₁ ≃L[ℂ] X₂), c ^ m = 1 ∧
        ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
          c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)))) := by
  constructor
  · intro hpres
    have hm_ge : 2 ≤ m := hk.trans hidx.le
    obtain ⟨_, p, hp_unique⟩ := hidx
    have hp_lt : (p : ℕ) < m := p.isLt
    have hrs : (p : ℕ) ≠ 0 ∨ m - 1 - (p : ℕ) ≠ 0 := by omega
    have hm_eq : (p : ℕ) + (m - 1 - (p : ℕ)) + 1 = m := add_sub_add_one_of_fin p
    have hpow_pres : ∀ A B : 𝒜₁,
        peripheralSpectrum
            ((Φ B : X₂ →L[ℂ] X₂) ^ (p : ℕ) * (Φ A : X₂ →L[ℂ] X₂) *
                (Φ B : X₂ →L[ℂ] X₂) ^ (m - 1 - (p : ℕ)) +
              (Φ B : X₂ →L[ℂ] X₂) ^ (m - 1 - (p : ℕ)) * (Φ A : X₂ →L[ℂ] X₂) *
                (Φ B : X₂ →L[ℂ] X₂) ^ (p : ℕ)) =
          peripheralSpectrum
            ((B : X₁ →L[ℂ] X₁) ^ (p : ℕ) * (A : X₁ →L[ℂ] X₁) *
                (B : X₁ →L[ℂ] X₁) ^ (m - 1 - (p : ℕ)) +
              (B : X₁ →L[ℂ] X₁) ^ (m - 1 - (p : ℕ)) * (A : X₁ →L[ℂ] X₁) *
                (B : X₁ →L[ℂ] X₁) ^ (p : ℕ)) := by
      intro A B
      let T : Fin k → 𝒜₁ := fun i ↦ if i = idx p then A else B
      have hT₁ : (fun i ↦ (T i : X₁ →L[ℂ] X₁)) =
          fun i ↦ if i = idx p then (A : X₁ →L[ℂ] X₁) else (B : X₁ →L[ℂ] X₁) := by
        ext i x; by_cases hi : i = idx p <;> simp [T, hi]
      have hT₂ : (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂)) =
          fun i ↦ if i = idx p then (Φ A : X₂ →L[ℂ] X₂) else (Φ B : X₂ →L[ℂ] X₂) := by
        ext i x; by_cases hi : i = idx p <;> simp [T, hi]
      have h := hpres T
      rwa [hT₁, hT₂, genJordanProd_subst_unique idx p hp_unique,
        genJordanProd_subst_unique idx p hp_unique] at h
    have hres := exists_conj_or_dual_conj_of_pow_jordan_preserver
      hX₁ hX₂ h𝒜₁ h𝒜₂ hrs hrange hpow_pres
    rwa [hm_eq] at hres
  · rintro (⟨c, e, hc, hΦ⟩ | ⟨_, _, c, e, hc, hΦ⟩) T
    · have hT : (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂)) =
          fun i ↦ c • ((e : X₁ →L[ℂ] X₂) ∘L (T i : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁)) := by
        ext i x; exact congr($(hΦ (T i)) x)
      rw [hT, peripheralSpectrum_genJordanProd_smul_conj idx e hc]
    · have hT : (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂)) =
          fun i ↦ c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (T i : X₁ →L[ℂ] X₁) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)) := by
        ext i x; exact congr($(hΦ (T i)) x)
      rw [hT, peripheralSpectrum_genJordanProd_smul_conj_precomp idx e hc]

/-! ### Sharpness boundary counterexamples (`k = 1` and `(r, s) = (0, 0)`) -/

private noncomputable def c3BasisVec (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i 1

private noncomputable def c3DualVec (i : Fin 3) : StrongDual ℂ (EuclideanSpace ℂ (Fin 3)) :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℂ) i

private lemma c3DualVec_apply_c3BasisVec (i j : Fin 3) :
    c3DualVec i (c3BasisVec j) = if i = j then 1 else 0 := by
  simp [c3DualVec, c3BasisVec, PiLp.proj_apply, PiLp.single_apply]

private lemma peripheralSpectrum_two_smul_nilpotent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] {E : X →L[ℂ] X} (hE : E ^ 2 = 0) :
    peripheralSpectrum ((2 : ℂ) • E) = {0} := by
  have hnot_mem : ∀ z : ℂ, z ≠ 0 → z ∉ peripheralSpectrum E := by
    intro z hz0 hz
    let U : X →L[ℂ] X := z⁻¹ • (1 : X →L[ℂ] X) + (z ^ 2)⁻¹ • E
    have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz0
    have h2 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have h3 : (z ^ 2)⁻¹ * z - z⁻¹ = 0 := by
      rw [sq, mul_inv, mul_assoc, h1, mul_one, sub_self]
    have h4 : z * (z ^ 2)⁻¹ - z⁻¹ = 0 := by
      rw [sq, mul_inv, ← mul_assoc, h2, one_mul, sub_self]
    have hleft : U * (algebraMap ℂ (X →L[ℂ] X) z - E) = 1 := by
      ext x
      have hEx : E (E x) = 0 := by
        have h0 := congr($hE x)
        simpa [sq, mul_apply_eq_comp] using h0
      simp only [U, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, add_apply, sub_apply,
        smul_apply, one_apply_eq_self, map_sub, map_smul, hEx, smul_zero, add_zero,
        smul_add, smul_smul]
      rw [h2, one_smul, add_sub_assoc, ← sub_smul, h4, zero_smul, add_zero]
    have hright : (algebraMap ℂ (X →L[ℂ] X) z - E) * U = 1 := by
      ext x
      have hEx : E (E x) = 0 := by
        have h0 := congr($hE x)
        simpa [sq, mul_apply_eq_comp] using h0
      simp only [U, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, add_apply, sub_apply,
        smul_apply, one_apply_eq_self, map_add, map_smul, hEx, sub_zero,
        smul_sub, smul_smul]
      rw [h1, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, h3, zero_smul, add_zero]
    exact hz.1 ⟨⟨algebraMap ℂ (X →L[ℂ] X) z - E, U, hright, hleft⟩, rfl⟩
  have h0 : peripheralSpectrum E = {0} := by
    ext z
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hz ↦ by_contra fun hz0 ↦ hnot_mem z hz0 hz, ?_⟩
    rintro rfl
    obtain ⟨w, hw⟩ := peripheralSpectrum_nonempty E
    by_cases hw0 : w = 0
    · rwa [hw0] at hw
    · exact absurd hw (hnot_mem w hw0)
  rw [peripheralSpectrum_smul, h0, Set.smul_set_singleton, smul_eq_mul, mul_zero]

/-- **Sharpness counterexample for `2 ≤ k` in Theorem 1.2**: when `k = 1` and `m = 1`
(`idx = ![0]`, so `genJordanProd ![0] ![A] = 2 • A`), swapping two nilpotent rank-one matrix units
on `EuclideanSpace ℂ (Fin 3)` yields a bijection `Φ` on `ℬ(ℂ³)` preserving `σ_π(2 • A)` for all
`A`, yet `Φ` is nonlinear and hence cannot be a scalar multiple of a spatial similarity or a
transpose similarity. -/
theorem counterexample_theorem_1_2_arity_one :
    let X := EuclideanSpace ℂ (Fin 3)
    let 𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X) := ⊤
    ∃ Φ : 𝒜 → 𝒜,
      (∀ C : 𝒜, LinearMap.rank ((C : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 → C ∈ Set.range Φ) ∧
      (∀ T : Fin 1 → 𝒜,
        peripheralSpectrum (genJordanProd (![0] : Fin 1 → Fin 1) (fun i ↦ (Φ (T i) : X →L[ℂ] X))) =
          peripheralSpectrum (genJordanProd (![0] : Fin 1 → Fin 1) (fun i ↦ (T i : X →L[ℂ] X)))) ∧
      ¬ ((∃ (c : ℂ) (e : X ≃L[ℂ] X), c ^ 1 = 1 ∧
          ∀ A : 𝒜, (Φ A : X →L[ℂ] X) =
            c • ((e : X →L[ℂ] X) ∘L (A : X →L[ℂ] X) ∘L (e.symm : X →L[ℂ] X))) ∨
        (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
          ∃ (c : ℂ) (e : StrongDual ℂ X ≃L[ℂ] X), c ^ 1 = 1 ∧
            ∀ A : 𝒜, (Φ A : X →L[ℂ] X) =
              c • ((e : StrongDual ℂ X →L[ℂ] X) ∘L
                ContinuousLinearMap.precomp ℂ (A : X →L[ℂ] X) ∘L
                (e.symm : X →L[ℂ] StrongDual ℂ X)))) := by
  classical
  intro X 𝒜
  let E01 : X →L[ℂ] X := rankOneOp (c3BasisVec 0) (c3DualVec 1)
  let E10 : X →L[ℂ] X := rankOneOp (c3BasisVec 1) (c3DualVec 0)
  have hE01_sq : E01 ^ 2 = 0 := by
    rw [sq, rankOneOp_mul_rankOneOp, c3DualVec_apply_c3BasisVec]
    simp
  have hE10_sq : E10 ^ 2 = 0 := by
    rw [sq, rankOneOp_mul_rankOneOp, c3DualVec_apply_c3BasisVec]
    simp
  have hE01_ne : E01 ≠ 0 := by
    intro h0
    have hv : E01 (c3BasisVec 1) = 0 := congr($h0 (c3BasisVec 1))
    dsimp only [E01] at hv
    rw [rankOneOp_apply, c3DualVec_apply_c3BasisVec] at hv
    simp only [↓reduceIte, one_smul] at hv
    have hc0 := congr($hv 0)
    simp [c3BasisVec] at hc0
  have hE10_ne : E10 ≠ 0 := by
    intro h0
    have hv : E10 (c3BasisVec 0) = 0 := congr($h0 (c3BasisVec 0))
    dsimp only [E10] at hv
    rw [rankOneOp_apply, c3DualVec_apply_c3BasisVec] at hv
    simp only [↓reduceIte, one_smul] at hv
    have hc1 := congr($hv 1)
    simp [c3BasisVec] at hc1
  have hE01_ne_E10 : E01 ≠ E10 := by
    intro heq
    have hv : E01 (c3BasisVec 1) = E10 (c3BasisVec 1) := congr($heq (c3BasisVec 1))
    dsimp only [E01, E10] at hv
    rw [rankOneOp_apply, rankOneOp_apply, c3DualVec_apply_c3BasisVec,
      c3DualVec_apply_c3BasisVec] at hv
    simp only [↓reduceIte, one_smul] at hv
    have hc0 := congr($hv 0)
    simp [c3BasisVec] at hc0
  let φ : (X →L[ℂ] X) → (X →L[ℂ] X) := fun A ↦
    if A = E01 then E10 else if A = E10 then E01 else A
  have hφ_invol : ∀ A, φ (φ A) = A := by
    intro A
    dsimp only [φ]
    by_cases h1 : A = E01
    · simp [h1, hE01_ne_E10.symm]
    · by_cases h2 : A = E10
      · simp [h2]
      · simp [h1, h2]
  let Φ : 𝒜 → 𝒜 := fun A ↦ ⟨φ A.1, trivial⟩
  refine ⟨Φ, fun C _ ↦ ⟨Φ C, Subtype.ext (hφ_invol C.1)⟩, fun T ↦ ?_, ?_⟩
  · have hgp : ∀ A : X →L[ℂ] X,
        genJordanProd (![0] : Fin 1 → Fin 1) (fun _ ↦ A) = (2 : ℂ) • A := by
      intro A
      simp [genJordanProd_def, genProd_def, two_smul]
    change peripheralSpectrum (genJordanProd (![0] : Fin 1 → Fin 1) (fun _ ↦ φ (T 0).1)) =
      peripheralSpectrum (genJordanProd (![0] : Fin 1 → Fin 1) (fun _ ↦ (T 0).1))
    rw [hgp, hgp]
    dsimp only [φ]
    split_ifs with h1 h2
    · rw [h1, peripheralSpectrum_two_smul_nilpotent hE10_sq,
        peripheralSpectrum_two_smul_nilpotent hE01_sq]
    · rw [h2, peripheralSpectrum_two_smul_nilpotent hE01_sq,
        peripheralSpectrum_two_smul_nilpotent hE10_sq]
    · rfl
  · have hlin_false : φ (E01 + (2 : ℂ) • E10) ≠ φ E01 + (2 : ℂ) • φ E10 := by
      have hsum_ne1 : E01 + (2 : ℂ) • E10 ≠ E01 := by
        intro h0
        have h2e : (2 : ℂ) • E10 = 0 := add_eq_left.mp h0
        exact hE10_ne ((smul_eq_zero.mp h2e).resolve_left two_ne_zero)
      have hsum_ne2 : E01 + (2 : ℂ) • E10 ≠ E10 := by
        intro h0
        have hv : (E01 + (2 : ℂ) • E10) (c3BasisVec 1) = E10 (c3BasisVec 1) :=
          congr($h0 (c3BasisVec 1))
        simp only [add_apply, smul_apply] at hv
        dsimp only [E01, E10] at hv
        rw [rankOneOp_apply, rankOneOp_apply, c3DualVec_apply_c3BasisVec,
          c3DualVec_apply_c3BasisVec] at hv
        simp only [↓reduceIte, one_smul] at hv
        have hc0 := congr($hv 0)
        simp [c3BasisVec] at hc0
      have hφ_sum : φ (E01 + (2 : ℂ) • E10) = E01 + (2 : ℂ) • E10 := by
        simp [φ, hsum_ne1, hsum_ne2]
      have hφ_E01 : φ E01 = E10 := by simp [φ]
      have hφ_E10 : φ E10 = E01 := by simp [φ, hE01_ne_E10.symm]
      rw [hφ_sum, hφ_E01, hφ_E10]
      intro heq
      have hv : (E01 + (2 : ℂ) • E10) (c3BasisVec 1) = (E10 + (2 : ℂ) • E01) (c3BasisVec 1) :=
        congr($heq (c3BasisVec 1))
      simp only [add_apply, smul_apply] at hv
      dsimp only [E01, E10] at hv
      rw [rankOneOp_apply, rankOneOp_apply, c3DualVec_apply_c3BasisVec,
        c3DualVec_apply_c3BasisVec] at hv
      simp only [↓reduceIte, one_smul] at hv
      have hc0 := congrArg (c3DualVec 0) hv
      simp [map_smul, c3DualVec_apply_c3BasisVec] at hc0
    rintro (⟨c, e, _, hΦ⟩ | ⟨_, _, c, e, _, hΦ⟩)
    · apply hlin_false
      have h1 := hΦ ⟨E01 + (2 : ℂ) • E10, trivial⟩
      have h2 := hΦ ⟨E01, trivial⟩
      have h3 := hΦ ⟨E10, trivial⟩
      change φ (E01 + (2 : ℂ) • E10) = _ at h1
      change φ E01 = _ at h2
      change φ E10 = _ at h3
      rw [h1, h2, h3]
      ext z
      simp [smul_add, smul_smul, mul_comm]
    · apply hlin_false
      have h1 := hΦ ⟨E01 + (2 : ℂ) • E10, trivial⟩
      have h2 := hΦ ⟨E01, trivial⟩
      have h3 := hΦ ⟨E10, trivial⟩
      change φ (E01 + (2 : ℂ) • E10) = _ at h1
      change φ E01 = _ at h2
      change φ E10 = _ at h3
      rw [h1, h2, h3]
      ext z
      have hpre : ContinuousLinearMap.precomp ℂ (E01 + (2 : ℂ) • E10) (e.symm z) =
          ContinuousLinearMap.precomp ℂ E01 (e.symm z) +
            (2 : ℂ) • ContinuousLinearMap.precomp ℂ E10 (e.symm z) := by
        ext u; simp
      simp [hpre, map_add, map_smul, smul_add, smul_smul, mul_comm]

/-- **Sharpness counterexample for `(r, s) ≠ (0, 0)` in Theorem 3.1**: when `(r, s) = (0, 0)`,
`B ^ 0 * A * B ^ 0 + B ^ 0 * A * B ^ 0 = 2 • A`, so the same nonlinear bijection `Φ` on `ℬ(ℂ³)`
from `counterexample_theorem_1_2_arity_one` satisfies equation (3.1) for all `A, B` without being
a scalar multiple of a spatial similarity or a transpose similarity. -/
theorem counterexample_theorem_3_1_zero_zero :
    let X := EuclideanSpace ℂ (Fin 3)
    let 𝒜 : NonUnitalSubalgebra ℂ (X →L[ℂ] X) := ⊤
    ∃ Φ : 𝒜 → 𝒜,
      (∀ C : 𝒜, LinearMap.rank ((C : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 3 → C ∈ Set.range Φ) ∧
      (∀ A B : 𝒜,
        peripheralSpectrum
            ((Φ B : X →L[ℂ] X) ^ 0 * (Φ A : X →L[ℂ] X) * (Φ B : X →L[ℂ] X) ^ 0 +
              (Φ B : X →L[ℂ] X) ^ 0 * (Φ A : X →L[ℂ] X) * (Φ B : X →L[ℂ] X) ^ 0) =
          peripheralSpectrum
            ((B : X →L[ℂ] X) ^ 0 * (A : X →L[ℂ] X) * (B : X →L[ℂ] X) ^ 0 +
              (B : X →L[ℂ] X) ^ 0 * (A : X →L[ℂ] X) * (B : X →L[ℂ] X) ^ 0)) ∧
      ¬ ((∃ (c : ℂ) (e : X ≃L[ℂ] X), c ^ 1 = 1 ∧
          ∀ A : 𝒜, (Φ A : X →L[ℂ] X) =
            c • ((e : X →L[ℂ] X) ∘L (A : X →L[ℂ] X) ∘L (e.symm : X →L[ℂ] X))) ∨
        (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) ∧
          ∃ (c : ℂ) (e : StrongDual ℂ X ≃L[ℂ] X), c ^ 1 = 1 ∧
            ∀ A : 𝒜, (Φ A : X →L[ℂ] X) =
              c • ((e : StrongDual ℂ X →L[ℂ] X) ∘L
                ContinuousLinearMap.precomp ℂ (A : X →L[ℂ] X) ∘L
                (e.symm : X →L[ℂ] StrongDual ℂ X)))) := by
  intro X 𝒜
  obtain ⟨Φ, hrange, hpres1, hnot⟩ := counterexample_theorem_1_2_arity_one
  refine ⟨Φ, hrange, fun A B ↦ ?_, hnot⟩
  have h := hpres1 (fun _ ↦ A)
  simpa [genJordanProd_def, genProd_def, pow_zero, one_mul, mul_one, two_smul] using h

/-! ### Infinite-dimensional non-vacuity checks (`ℓ²(ℕ; ℂ)` and `ℓ¹(ℕ; ℂ)`) -/

private lemma three_le_rank_lp (p : ENNReal) :
    3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) p) := by
  let v : Fin 3 → lp (fun _ : ℕ ↦ ℂ) p := fun i ↦ lp.single p (i : ℕ) 1
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ f (i : ℕ)) hg
    simp only [v, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, lp.single_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, Fin.val_two] at hcoord
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hcoord <;>
      norm_num [Pi.single_apply] at hcoord <;>
      exact hcoord
  simpa using hv.cardinal_le_rank

/-- The complex Hilbert sequence space `ℓ²(ℕ; ℂ)` satisfies `3 ≤ Module.rank ℂ`. -/
theorem three_le_rank_lp_two : 3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  three_le_rank_lp 2

/-- The non-reflexive complex Banach sequence space `ℓ¹(ℕ; ℂ)` satisfies `3 ≤ Module.rank ℂ`. -/
theorem three_le_rank_lp_one : 3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
  three_le_rank_lp 1

/-- Non-vacuity instantiation of Theorem 1.2 for the minimal standard operator algebra
`finiteRankSubalgebra` on `ℓ²(ℕ; ℂ)` and the full bounded operator algebra `⊤` on `ℓ¹(ℕ; ℂ)`. -/
theorem theorem_1_2_nonvacuous_lp_two_to_lp_one
    {k m : ℕ} (hk : 2 ≤ k) {idx : Fin m → Fin k} (hidx : IsGenProductWord idx)
    {Φ : finiteRankSubalgebra (lp (fun _ : ℕ ↦ ℂ) 2) →
      (⊤ : NonUnitalSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1))}
    (hrange : ∀ C : (⊤ : NonUnitalSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1)),
      LinearMap.rank ((C : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) :
        lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) ≤ 3 → C ∈ Set.range Φ) :
    (∀ T : Fin k → finiteRankSubalgebra (lp (fun _ : ℕ ↦ ℂ) 2),
      peripheralSpectrum (genJordanProd idx (fun i ↦ (Φ (T i) :
          lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1))) =
        peripheralSpectrum (genJordanProd idx (fun i ↦ (T i :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)))) ↔
    ((∃ (c : ℂ) (e : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1), c ^ m = 1 ∧
      ∀ A : finiteRankSubalgebra (lp (fun _ : ℕ ↦ ℂ) 2),
        (Φ A : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) =
          c • ((e : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) ∘L
            (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L
            (e.symm : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) ∧
      ∃ (c : ℂ) (e : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1),
        c ^ m = 1 ∧
        ∀ A : finiteRankSubalgebra (lp (fun _ : ℕ ↦ ℂ) 2),
          (Φ A : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) =
            c • ((e : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1) ∘L
              ContinuousLinearMap.precomp ℂ
                (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L
              (e.symm : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))))) :=
  peripheralSpectrum_genJordanProd_preserver_iff
    three_le_rank_lp_two three_le_rank_lp_one
    (isStandardOperatorAlgebra_finiteRankSubalgebra _) isStandardOperatorAlgebra_top
    hk hidx hrange

end Papers.arxiv_1402_0946
