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
import Papers.arxiv_1402_0946.RankOnePowJordan
import Papers.arxiv_1402_0946.RankOneSpectrum
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Papers.arxiv_1402_0946.RankOneLinearPreserver

/-!
# Uniform Root-of-Unity Compatibility and Positive-Exponent Generalized Jordan Preservers

This module formalizes Claims 1.5–1.7 of `arXiv:1402.0946v1`, proving uniform `(r + s + 1)`-th
root-of-unity duality compatibility and the complete spatial-similarity or reflexive Banach-
transpose classification for positive-exponent and interior generalized Jordan product
preservers, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».exists_root_of_unity_of_pow_eq`,
  `Papers.«arxiv-1402.0946».exists_root_of_unity_pairing`: existence of a uniform scalar `c` with
  `c ^ (r + s + 1) = 1` such that `S f (T x) = c * f x` (or `S x (T f) = c * f x`).
* `Papers.«arxiv-1402.0946».exists_conj_or_dual_conj_of_pos_pow_jordan_preserver`,
  `Papers.«arxiv-1402.0946».exists_conj_or_dual_conj_of_interior_genJordanProd_preserver`:
  complete spatial-conjugation or reflexive Banach-transpose classification of `Φ` for all
  positive exponents `0 < r` and `0 < s`, and for generalized Jordan products with an interior
  unique-occurrence position.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Proof of Theorem 3.1,
  Claim 1.5, Eq. (3.2), and Assertions 1–3 (lines 907–1014): `exists_root_of_unity_of_pow_eq`,
  `exists_root_of_unity_pairing`.
* Section 3, Claims 1.6 and 1.7 (lines 1016–1073):
  `exists_conj_or_dual_conj_of_pos_pow_jordan_preserver`,
  `exists_conj_or_dual_conj_of_interior_genJordanProd_preserver`.
-/

@[expose] public section

namespace Papers.arxiv_1402_0946

/-! ### Uniform root-of-unity pairing compatibility -/

private theorem exists_strongDual_apply_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {x : X} (hx : x ≠ 0) :
    ∃ f : StrongDual ℂ X, f x = 1 := by
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ x) := linearIndependent_unique_iff.mpr hx
  obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1]
  exact ⟨f, hf 0⟩

private theorem linear_eq_smul_of_ker_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ₁ φ₂ : V →ₗ[ℂ] ℂ} (hker : ∀ v : V, φ₂ v = 0 → φ₁ v = 0)
    {v₀ : V} (hv₀ : φ₂ v₀ ≠ 0) (v : V) :
    φ₁ v = (φ₁ v₀ / φ₂ v₀) * φ₂ v := by
  have hmem : φ₂ (φ₂ v₀ • v - φ₂ v • v₀) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have h0 := hker _ hmem
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  calc
    φ₁ v = (φ₁ v * φ₂ v₀) / φ₂ v₀ := (mul_div_cancel_right₀ _ hv₀).symm
    _ = (φ₁ v₀ * φ₂ v) / φ₂ v₀ := by rw [mul_comm (φ₁ v), h0, mul_comm (φ₂ v)]
    _ = (φ₁ v₀ / φ₂ v₀) * φ₂ v := (div_mul_eq_mul_div _ _ _).symm

/-- If a `ℂ`-bilinear pairing `B : X →ₗ[ℂ] StrongDual ℂ X →ₗ[ℂ] ℂ` on a nontrivial complex normed
space satisfies `(B x f) ^ m = (f x) ^ m` for all `x` and `f` with `0 < m`, then there exists an
`m`-th root of unity `c : ℂ` (`c ^ m = 1`) such that `B x f = c * f x` for all `x` and `f`. -/
theorem exists_root_of_unity_of_pow_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {m : ℕ} (hm : 0 < m) (B : X →ₗ[ℂ] StrongDual ℂ X →ₗ[ℂ] ℂ)
    (hpow : ∀ (x : X) (f : StrongDual ℂ X), (B x f) ^ m = (f x) ^ m) :
    ∃ c : ℂ, c ^ m = 1 ∧ ∀ (x : X) (f : StrongDual ℂ X), B x f = c * f x := by
  have hker : ∀ (x : X) (f : StrongDual ℂ X), f x = 0 → B x f = 0 := by
    intro x f hfx
    have h0 : (B x f) ^ m = 0 := by rw [hpow x f, hfx, zero_pow hm.ne']
    exact eq_zero_of_pow_eq_zero h0
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_apply_eq_one hx₀
  let c : ℂ := B x₀ f₀
  have hc_pow : c ^ m = 1 := by
    change (B x₀ f₀) ^ m = 1
    rw [hpow x₀ f₀, hf₀, one_pow]
  have hBf₀ : ∀ x : X, B x f₀ = c * f₀ x := by
    intro x
    have h := linear_eq_smul_of_ker_le (φ₁ := B.flip f₀) (φ₂ := f₀.toLinearMap)
      (fun z hz ↦ hker z f₀ hz) (v₀ := x₀) (by simp [hf₀]) x
    simpa [c, hf₀] using h
  have hBx_of_ne : ∀ {x : X}, f₀ x ≠ 0 → ∀ f : StrongDual ℂ X, B x f = c * f x := by
    intro x hfx f
    let ev_x : StrongDual ℂ X →ₗ[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ x
    have h := linear_eq_smul_of_ker_le (φ₁ := B x) (φ₂ := ev_x)
      (fun g hg ↦ hker x g hg) (v₀ := f₀) hfx f
    change B x f = (B x f₀ / f₀ x) * f x at h
    rw [hBf₀ x, mul_div_cancel_right₀ c hfx] at h
    exact h
  refine ⟨c, hc_pow, fun x f ↦ ?_⟩
  by_cases hfx : f₀ x = 0
  · have hsum_ne : f₀ (x + x₀) ≠ 0 := by rw [map_add, hfx, hf₀, zero_add]; exact one_ne_zero
    have hx0_ne : f₀ x₀ ≠ 0 := by rw [hf₀]; exact one_ne_zero
    have h1 := hBx_of_ne hsum_ne f
    have h2 := hBx_of_ne hx0_ne f
    have hadd : B (x + x₀) f = B x f + B x₀ f := by simp
    rw [hadd, h2, map_add, mul_add] at h1
    linear_combination h1
  · exact hBx_of_ne hfx f

/-- Under the hypotheses of `exists_linearEquiv_rankOneOp_of_pow_jordan_preserver`, there exists a
uniform `(r + s + 1)`-th root of unity `c : ℂ` (`c ^ (r + s + 1) = 1`) governing the duality
pairing `S f (T x) = c * f x` (or `S x (T f) = c * f x`) across all `x : X₁` and
`f : StrongDual ℂ X₁`. -/
theorem exists_root_of_unity_pairing {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)) :
    (∃ (c : ℂ) (T : X₁ ≃ₗ[ℂ] X₂) (S : StrongDual ℂ X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      c ^ (r + s + 1) = 1 ∧
      (∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = rankOneOp (T x) (S f)) ∧
      (∀ (x : X₁) (f : StrongDual ℂ X₁), S f (T x) = c * f x)) ∨
    (∃ (c : ℂ) (T : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂) (S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      c ^ (r + s + 1) = 1 ∧
      (∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = rankOneOp (T f) (S x)) ∧
      (∀ (x : X₁) (f : StrongDual ℂ X₁), S x (T f) = c * f x)) := by
  have : Nontrivial X₁ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₁)
  have : Nontrivial X₂ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₂)
  have hm : 0 < r + s + 1 := by omega
  rcases exists_linearEquiv_rankOneOp_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres
    with ⟨T, S, hTS⟩ | ⟨T, S, hTS⟩
  · let B : X₁ →ₗ[ℂ] StrongDual ℂ X₁ →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦
          { toFun := fun f ↦ S f (T x)
            map_add' := fun f₁ f₂ ↦ by simp
            map_smul' := fun a f ↦ by simp }
        map_add' := fun x₁ x₂ ↦ by ext f; simp
        map_smul' := fun a x ↦ by ext f; simp }
    have hpow : ∀ (x : X₁) (f : StrongDual ℂ X₁), (B x f) ^ (r + s + 1) = (f x) ^ (r + s + 1) := by
      intro x f
      let P : 𝒜₁ := ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩
      have hspec := hpres P P
      change peripheralSpectrum
          ((Φ P : X₂ →L[ℂ] X₂) ^ r * (Φ P : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ s +
            (Φ P : X₂ →L[ℂ] X₂) ^ s * (Φ P : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          (rankOneOp x f ^ r * rankOneOp x f * rankOneOp x f ^ s +
            rankOneOp x f ^ s * rankOneOp x f * rankOneOp x f ^ r) at hspec
      rw [hTS x f, peripheralSpectrum_rankOneOp_pow_self_jordan hr hs (T x) (S f),
        peripheralSpectrum_rankOneOp_pow_self_jordan hr hs x f,
        Set.singleton_eq_singleton_iff] at hspec
      exact mul_left_cancel₀ two_ne_zero hspec
    obtain ⟨c, hc, hB⟩ := exists_root_of_unity_of_pow_eq hm B hpow
    exact Or.inl ⟨c, T, S, hc, hTS, hB⟩
  · let B : X₁ →ₗ[ℂ] StrongDual ℂ X₁ →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦
          { toFun := fun f ↦ S x (T f)
            map_add' := fun f₁ f₂ ↦ by simp
            map_smul' := fun a f ↦ by simp }
        map_add' := fun x₁ x₂ ↦ by ext f; simp
        map_smul' := fun a x ↦ by ext f; simp }
    have hpow : ∀ (x : X₁) (f : StrongDual ℂ X₁), (B x f) ^ (r + s + 1) = (f x) ^ (r + s + 1) := by
      intro x f
      let P : 𝒜₁ := ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩
      have hspec := hpres P P
      change peripheralSpectrum
          ((Φ P : X₂ →L[ℂ] X₂) ^ r * (Φ P : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ s +
            (Φ P : X₂ →L[ℂ] X₂) ^ s * (Φ P : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          (rankOneOp x f ^ r * rankOneOp x f * rankOneOp x f ^ s +
            rankOneOp x f ^ s * rankOneOp x f * rankOneOp x f ^ r) at hspec
      rw [hTS x f, peripheralSpectrum_rankOneOp_pow_self_jordan hr hs (T f) (S x),
        peripheralSpectrum_rankOneOp_pow_self_jordan hr hs x f,
        Set.singleton_eq_singleton_iff] at hspec
      exact mul_left_cancel₀ two_ne_zero hspec
    obtain ⟨c, hc, hB⟩ := exists_root_of_unity_of_pow_eq hm B hpow
    exact Or.inr ⟨c, T, S, hc, hTS, hB⟩

/-! ### Automatic continuity, reflexivity, and spatial/transpose characterization -/

private theorem eq_of_forall_strongDual_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x y : X} (h : ∀ g : StrongDual ℂ X, g x = g y) :
    x = y := by
  by_contra hne
  obtain ⟨g, hg⟩ := exists_strongDual_apply_eq_one (sub_ne_zero.mpr hne)
  rw [map_sub, h g, sub_self] at hg
  exact zero_ne_one hg

private noncomputable def continuousLinearEquivOfPairingRight {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (T : X₁ ≃ₗ[ℂ] X₂) (S : StrongDual ℂ X₁ ≃ₗ[ℂ] StrongDual ℂ X₂) {c : ℂ}
    (hpair : ∀ (x : X₁) (f : StrongDual ℂ X₁), S f (T x) = c * f x) :
    X₁ ≃L[ℂ] X₂ :=
  T.toContinuousLinearEquivOfContinuous <|
    T.toLinearMap.continuous_of_seq_closed_graph fun u x y hu hTu ↦ by
      refine eq_of_forall_strongDual_eq fun g ↦ ?_
      let f : StrongDual ℂ X₁ := S.symm g
      have hSf : S f = g := S.apply_symm_apply g
      have hlim1 : Filter.Tendsto (fun n ↦ (S f) (T (u n))) Filter.atTop (nhds ((S f) y)) :=
        ((S f).continuous.tendsto y).comp hTu
      have hlim2 : Filter.Tendsto (fun n ↦ (S f) (T (u n))) Filter.atTop (nhds ((S f) (T x))) := by
        have heq : (fun n ↦ (S f) (T (u n))) = fun n ↦ c * f (u n) :=
          funext fun n ↦ hpair (u n) f
        rw [heq, hpair x f]
        exact Filter.Tendsto.const_mul c ((f.continuous.tendsto x).comp hu)
      rw [← hSf]
      exact tendsto_nhds_unique hlim1 hlim2

private noncomputable def continuousLinearEquivOfPairingLeft {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (T : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂) (S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂) {c : ℂ}
    (hpair : ∀ (x : X₁) (f : StrongDual ℂ X₁), S x (T f) = c * f x) :
    StrongDual ℂ X₁ ≃L[ℂ] X₂ :=
  T.toContinuousLinearEquivOfContinuous <|
    T.toLinearMap.continuous_of_seq_closed_graph fun u f y hu hTu ↦ by
      refine eq_of_forall_strongDual_eq fun g ↦ ?_
      let x : X₁ := S.symm g
      have hSx : S x = g := S.apply_symm_apply g
      have hlim1 : Filter.Tendsto (fun n ↦ (S x) (T (u n))) Filter.atTop (nhds ((S x) y)) :=
        ((S x).continuous.tendsto y).comp hTu
      have hlim2 : Filter.Tendsto (fun n ↦ (S x) (T (u n))) Filter.atTop (nhds ((S x) (T f))) := by
        have heq : (fun n ↦ (S x) (T (u n))) = fun n ↦ c * (u n) x :=
          funext fun n ↦ hpair x (u n)
        rw [heq, hpair x f]
        let evx : StrongDual ℂ X₁ →L[ℂ] ℂ := NormedSpace.inclusionInDoubleDual ℂ X₁ x
        exact Filter.Tendsto.const_mul c ((evx.continuous.tendsto f).comp hu)
      rw [← hSx]
      exact tendsto_nhds_unique hlim1 hlim2

private theorem surjective_inclusionInDoubleDual_of_dual_pairing {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (e : StrongDual ℂ X₁ ≃L[ℂ] X₂) (S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂) {c : ℂ} (hc : c ≠ 0)
    (hpair : ∀ (x : X₁) (f : StrongDual ℂ X₁), S x (e f) = c * f x) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) := by
  have hrefl₁ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) := by
    intro Ψ
    let g : StrongDual ℂ X₂ := c • (Ψ.comp (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))
    let x : X₁ := S.symm g
    have hSx : S x = g := S.apply_symm_apply g
    refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
    have h1 := hpair x f
    rw [hSx] at h1
    change c * Ψ (e.symm (e f)) = c * f x at h1
    rw [e.symm_apply_apply] at h1
    exact (mul_left_cancel₀ hc h1).symm
  have hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) :=
    (e.surjective_inclusionInDoubleDual_iff).mp
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl₁)
  exact ⟨hrefl₁, hrefl₂⟩

private theorem peripheralSpectrum_pow_jordan_smul_conj {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {r s : ℕ} (e : X₁ ≃L[ℂ] X₂) {c : ℂ} (hc : c ^ (r + s + 1) = 1)
    (A B : X₁ →L[ℂ] X₁) :
    let ψ : (X₁ →L[ℂ] X₁) → (X₂ →L[ℂ] X₂) :=
      fun M ↦ c • ((e : X₁ →L[ℂ] X₂) ∘L M ∘L (e.symm : X₂ →L[ℂ] X₁))
    peripheralSpectrum (ψ B ^ r * ψ A * ψ B ^ s + ψ B ^ s * ψ A * ψ B ^ r) =
      peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r) := by
  intro ψ
  let φ : (X₁ →L[ℂ] X₁) →ₐ[ℂ] (X₂ →L[ℂ] X₂) := e.conjContinuousAlgEquiv.toAlgHom
  have hψ : ∀ M : X₁ →L[ℂ] X₁, ψ M = c • φ M := fun _ ↦ rfl
  have hterm : ∀ (a b : ℕ),
      (c • φ B) ^ a * (c • φ A) * (c • φ B) ^ b =
        c ^ (a + b + 1) • φ (B ^ a * A * B ^ b) := by
    intro a b
    rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, ← map_pow, ← map_pow,
      ← map_mul, ← map_mul]
    congr 1
    ring
  rw [hψ, hψ, hterm r s, hterm s r, add_comm s r, hc, one_smul, one_smul, ← map_add]
  exact peripheralSpectrum_conj e (B ^ r * A * B ^ s + B ^ s * A * B ^ r)

private theorem psi_pow_precomp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (e : StrongDual ℂ X₁ ≃L[ℂ] X₂) (c : ℂ) (B : X₁ →L[ℂ] X₁) (k : ℕ) :
    (c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
        ContinuousLinearMap.precomp ℂ B ∘L (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))) ^ k =
      c ^ k • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
        ContinuousLinearMap.precomp ℂ (B ^ k) ∘L (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)) := by
  induction k with
  | zero =>
    ext z
    simp only [pow_zero, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    have h1 : (ContinuousLinearMap.precomp ℂ (1 : X₁ →L[ℂ] X₁) :
        StrongDual ℂ X₁ →L[ℂ] StrongDual ℂ X₁) (e.symm z) = e.symm z := by
      ext x; simp
    rw [h1, e.apply_symm_apply]
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ]
    congr 1
    ext z
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    apply congrArg e
    ext x
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, pow_succ',
      ContinuousLinearMap.mul_def]

private theorem peripheralSpectrum_pow_jordan_smul_conj_precomp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    {r s : ℕ} (e : StrongDual ℂ X₁ ≃L[ℂ] X₂) {c : ℂ} (hc : c ^ (r + s + 1) = 1)
    (A B : X₁ →L[ℂ] X₁) :
    let ψ : (X₁ →L[ℂ] X₁) → (X₂ →L[ℂ] X₂) :=
      fun M ↦ c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
        ContinuousLinearMap.precomp ℂ M ∘L (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))
    peripheralSpectrum (ψ B ^ r * ψ A * ψ B ^ s + ψ B ^ s * ψ A * ψ B ^ r) =
      peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r) := by
  intro ψ
  have hterm : ∀ (a b : ℕ),
      ψ B ^ a * ψ A * ψ B ^ b =
        c ^ (a + b + 1) • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
          ContinuousLinearMap.precomp ℂ (B ^ b * A * B ^ a) ∘L
          (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)) := by
    intro a b
    dsimp only [ψ]
    rw [psi_pow_precomp, psi_pow_precomp, smul_mul_smul_comm, smul_mul_smul_comm]
    have hcexp : c ^ a * c * c ^ b = c ^ (a + b + 1) := by ring
    rw [hcexp]
    congr 1
    ext z
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    apply congrArg e
    ext x
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  have hsum :
      ψ B ^ r * ψ A * ψ B ^ s + ψ B ^ s * ψ A * ψ B ^ r =
        (e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
          ContinuousLinearMap.precomp ℂ (B ^ r * A * B ^ s + B ^ s * A * B ^ r) ∘L
          (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁) := by
    rw [hterm r s, hterm s r, add_comm s r, hc, one_smul, one_smul]
    ext z
    simp [add_comm]
  rw [hsum, peripheralSpectrum_conj, peripheralSpectrum_precomp]

private theorem eq_on_all_of_eq_on_rankOneOp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    {ψ : (X₁ →L[ℂ] X₁) → (X₂ →L[ℂ] X₂)}
    (hψ_pres : ∀ A B : X₁ →L[ℂ] X₁,
      peripheralSpectrum (ψ B ^ r * ψ A * ψ B ^ s + ψ B ^ s * ψ A * ψ B ^ r) =
        peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r))
    (hψ_rank1 : ∀ (x : X₁) (f : StrongDual ℂ X₁),
      (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = ψ (rankOneOp x f))
    (A : 𝒜₁) :
    (Φ A : X₂ →L[ℂ] X₂) = ψ (A : X₁ →L[ℂ] X₁) := by
  refine eq_of_peripheralSpectrum_pow_jordan_eq (s := s) (Or.inl hr.ne') fun Q hQ ↦ ?_
  obtain ⟨y, g, hgy, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hQ
  have hy : y ≠ 0 := by rintro rfl; simp at hgy
  have hg : g ≠ 0 := by rintro rfl; simp at hgy
  obtain ⟨x, f, _, _, hΦB⟩ :=
    exists_rankOneOp_map_eq_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres hy hg
  let B : 𝒜₁ := ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩
  have hψB : ψ (B : X₁ →L[ℂ] X₁) = rankOneOp y g := (hψ_rank1 x f).symm.trans hΦB
  calc
    peripheralSpectrum
        (rankOneOp y g ^ r * (Φ A : X₂ →L[ℂ] X₂) * rankOneOp y g ^ s +
          rankOneOp y g ^ s * (Φ A : X₂ →L[ℂ] X₂) * rankOneOp y g ^ r)
        = peripheralSpectrum
            ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
              (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) := by
            rw [hΦB]
    _ = peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r) := hpres A B
    _ = peripheralSpectrum
          (ψ (B : X₁ →L[ℂ] X₁) ^ r * ψ (A : X₁ →L[ℂ] X₁) * ψ (B : X₁ →L[ℂ] X₁) ^ s +
            ψ (B : X₁ →L[ℂ] X₁) ^ s * ψ (A : X₁ →L[ℂ] X₁) * ψ (B : X₁ →L[ℂ] X₁) ^ r) :=
          (hψ_pres (A : X₁ →L[ℂ] X₁) (B : X₁ →L[ℂ] X₁)).symm
    _ = peripheralSpectrum
          (rankOneOp y g ^ r * ψ (A : X₁ →L[ℂ] X₁) * rankOneOp y g ^ s +
            rankOneOp y g ^ s * ψ (A : X₁ →L[ℂ] X₁) * rankOneOp y g ^ r) := by
          rw [hψB]

/-- Complete classification of maps `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex
Banach spaces of dimension at least `3` whose range contains all operators of rank at most `3` and
which preserve the peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` for arbitrary
positive exponents `0 < r` and `0 < s`: either `Φ` is an `(r + s + 1)`-th root-of-unity multiple of
spatial conjugation by `e : X₁ ≃L[ℂ] X₂`, or `X₁` and `X₂` are reflexive and `Φ` is an
`(r + s + 1)`-th root-of-unity multiple of Banach-transpose conjugation by
`e : StrongDual ℂ X₁ ≃L[ℂ] X₂`. -/
theorem exists_conj_or_dual_conj_of_pos_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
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
  rcases exists_root_of_unity_pairing hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres with
    ⟨c, T, S, hc, hTS, hpair⟩ | ⟨c, T, S, hc, hTS, hpair⟩
  · let e : X₁ ≃L[ℂ] X₂ := continuousLinearEquivOfPairingRight T S hpair
    have he_apply : ∀ x : X₁, e x = T x := fun _ ↦ rfl
    have hψ_rank1 : ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          c • ((e : X₁ →L[ℂ] X₂) ∘L rankOneOp x f ∘L (e.symm : X₂ →L[ℂ] X₁)) := by
      intro x f
      rw [hTS x f]
      ext y
      have hy : T (e.symm y) = y := e.apply_symm_apply y
      have hSfy : (S f) y = c * f (e.symm y) := by
        conv_lhs => rw [← hy]
        exact hpair (e.symm y) f
      simp only [rankOneOp_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, map_smul, he_apply, hSfy, mul_smul]
    exact Or.inl ⟨c, e, hc, eq_on_all_of_eq_on_rankOneOp hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres
      (peripheralSpectrum_pow_jordan_smul_conj e hc) hψ_rank1⟩
  · have hc_ne : c ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hc; exact zero_ne_one hc
    let e : StrongDual ℂ X₁ ≃L[ℂ] X₂ := continuousLinearEquivOfPairingLeft T S hpair
    have he_apply : ∀ f : StrongDual ℂ X₁, e f = T f := fun _ ↦ rfl
    obtain ⟨hrefl₁, hrefl₂⟩ := surjective_inclusionInDoubleDual_of_dual_pairing e S hc_ne hpair
    have hψ_rank1 : ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (rankOneOp x f) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁)) := by
      intro x f
      rw [hTS x f]
      have hpre_rf : ∀ h : StrongDual ℂ X₁,
          (ContinuousLinearMap.precomp ℂ (rankOneOp x f) :
            StrongDual ℂ X₁ →L[ℂ] StrongDual ℂ X₁) h = h x • f := by
        intro h
        ext z
        simp [mul_comm]
      ext y
      have hy : T (e.symm y) = y := e.apply_symm_apply y
      have hSxy : (S x) y = c * (e.symm y) x := by
        conv_lhs => rw [← hy]
        exact hpair x (e.symm y)
      simp only [rankOneOp_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hpre_rf, map_smul, he_apply, hSxy, mul_smul]
    exact Or.inr ⟨hrefl₁, hrefl₂, c, e, hc,
      eq_on_all_of_eq_on_rankOneOp hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres
        (peripheralSpectrum_pow_jordan_smul_conj_precomp e hc) hψ_rank1⟩

/-- Consequence of `exists_conj_or_dual_conj_of_pos_pow_jordan_preserver` for maps preserving the
peripheral spectrum of a generalized Jordan product `genJordanProd idx` whenever `idx` has a
symbol appearing uniquely at an interior position `p : Fin m` (`0 < p` and `p + 1 < m`). -/
theorem exists_conj_or_dual_conj_of_interior_genJordanProd_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {k m : ℕ} {idx : Fin m → Fin k} (p : Fin m)
    (hp_unique : ∀ q : Fin m, q ≠ p → idx q ≠ idx p)
    (hp_pos : 0 < (p : ℕ)) (hp_lt : (p : ℕ) + 1 < m)
    {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ T : Fin k → 𝒜₁,
      peripheralSpectrum (genJordanProd idx (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂))) =
        peripheralSpectrum (genJordanProd idx (fun i ↦ (T i : X₁ →L[ℂ] X₁)))) :
    (∃ (c : ℂ) (e : X₁ ≃L[ℂ] X₂), c ^ m = 1 ∧
      ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
        c • ((e : X₁ →L[ℂ] X₂) ∘L (A : X₁ →L[ℂ] X₁) ∘L (e.symm : X₂ →L[ℂ] X₁))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₁) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X₂) ∧
      ∃ (c : ℂ) (e : StrongDual ℂ X₁ ≃L[ℂ] X₂), c ^ m = 1 ∧
        ∀ A : 𝒜₁, (Φ A : X₂ →L[ℂ] X₂) =
          c • ((e : StrongDual ℂ X₁ →L[ℂ] X₂) ∘L
            ContinuousLinearMap.precomp ℂ (A : X₁ →L[ℂ] X₁) ∘L
            (e.symm : X₂ →L[ℂ] StrongDual ℂ X₁))) := by
  have hs_pos : 0 < m - 1 - (p : ℕ) := by omega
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
  have hres := exists_conj_or_dual_conj_of_pos_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hp_pos hs_pos
    hrange hpow_pres
  rwa [hm_eq] at hres

end Papers.arxiv_1402_0946
