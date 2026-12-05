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

public import Papers.arxiv_1402_0946.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectra of Rank-One Jordan Products and Injectivity on Standard Operator Algebras

This module establishes Weinstein–Aronszajn nonzero spectrum symmetry for factored bounded linear
operators, the exact peripheral spectra of rank-one operators and sums/Jordan products of rank-one
operators, and the injectivity and zero-preservation theorems for maps between standard operator
algebras preserving the peripheral spectrum of generalized Jordan products, proved in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».isUnit_one_sub_comp_iff`,
  `Papers.«arxiv-1402.0946».mem_spectrum_comp_of_ne_zero`,
  `Papers.«arxiv-1402.0946».spectrum_comp_eq_insert_zero`: Weinstein–Aronszajn nonzero spectrum
  commutativity for factored operators `U ∘L G` and finite-rank characteristic polynomial
  reduction.
* `Papers.«arxiv-1402.0946».peripheralSpectrum_rankOneOp`,
  `Papers.«arxiv-1402.0946».ncard_peripheralSpectrum_add_rankOneOp_le_two`,
  `Papers.«arxiv-1402.0946».ncard_peripheralSpectrum_pow_jordan_le_two`: peripheral spectrum of
  `x ⊗ f` and cardinality bound `≤ 2` for sums of two rank-one operators and rank-one generalized
  Jordan products `B ^ r A B ^ s + B ^ s A B ^ r`.
* `Papers.«arxiv-1402.0946».peripheralSpectrum_rankOneOp_jordan`,
  `Papers.«arxiv-1402.0946».counterexample_lemma_2_4_singleton`,
  `Papers.«arxiv-1402.0946».peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two`:
  exact peripheral spectrum of `B x ⊗ f + x ⊗ (f ∘ B)`, explicit counterexample to the singleton
  claim in the third branch on `ℂ³`, and proof that `σ_π(P₁ P₂ + P₂ P₁) ≠ {-2}` for rank-one
  idempotents.
* `Papers.«arxiv-1402.0946».exists_smul_eq_of_rankOneIdempotents_zero_iff`,
  `Papers.«arxiv-1402.0946».eq_of_peripheralSpectrum_pow_jordan_eq`,
  `Papers.«arxiv-1402.0946».injective_and_map_zero_of_pow_jordan_preserver`,
  `Papers.«arxiv-1402.0946».injective_and_map_zero_of_genJordanProd_preserver`: scalar
  proportionality from vanishing of `f(A x)` on rank-one idempotents, operator equality from
  coincidence of `σ_π(B ^ r A B ^ s + B ^ s A B ^ r)` on `ℐ₁(X)`, and injectivity together with
  `Φ(0) = 0`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 2, Lemma 2.4
  (lines 642–652): `peripheralSpectrum_rankOneOp_jordan` (adjusted) and
  `counterexample_lemma_2_4_singleton`.
* Section 3, Proof of Theorem 3.1, Claim 2.3 application of Lemma 2.4 (lines 1102–1135):
  `peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two`.
* Section 3, Lemmas 3.2–3.3 and Corollary 3.4 (lines 685–719):
  `exists_smul_eq_of_rankOneIdempotents_zero_iff`,
  `eq_of_peripheralSpectrum_pow_jordan_eq`,
  `injective_and_map_zero_of_pow_jordan_preserver`,
  `injective_and_map_zero_of_genJordanProd_preserver`.

## Formalization notes

* In Lemma 2.4 (`arXiv:1402.0946v1`, `main.tex` lines 642–652, cited from Cui and Li), the third
  branch states that whenever `f(x) ≠ 0`, `f(B x) ≠ 0`, and `f(B² x) ≠ 0`, the peripheral spectrum
  `σ_π(B x ⊗ f + x ⊗ f B)` is a singleton `{α}` with
  `|α| = max{|f(B x) + √(f(B² x) f(x))|, |f(B x) - √(f(B² x) f(x))|}`. When the nonzero complex
  numbers `f(B x)` and `w = √(f(B² x) f(x))` satisfy `|f(B x) + w| = |f(B x) - w|` (equivalently,
  `f(B² x) f(x) / f(B x)²` is a negative real number), both `f(B x) + w` and `f(B x) - w` attain
  the spectral radius and are distinct, so the peripheral spectrum contains two elements rather
  than one. On `EuclideanSpace ℂ (Fin 3)` with `x = e₀`, `f = proj₀`, and
  `B(z₀, z₁, z₂) = (z₀ - 2 z₁, z₀ - z₁, 0)` (`counterexample_lemma_2_4_singleton`), `f(x) = 1`,
  `f(B x) = 1`, `f(B² x) = -1`, and `σ_π(B x ⊗ f + x ⊗ f B) = {1 + i, 1 - i}`.
  The general formula valid in all cases is proved in `peripheralSpectrum_rankOneOp_jordan`, and
  the downstream application in Claim 2.3 (`σ_π(P₁ P₂ + P₂ P₁) ≠ {-2}`) holds unconditionally via
  `peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two`. See
  `Papers/arxiv-1402.0946/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1402_0946

/-! ### Finite-rank factorization and spectra of rank-one and rank-two operators -/

private theorem isUnit_one_sub_comp_of_isUnit {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Y →L[ℂ] X) (G : X →L[ℂ] Y) (h : IsUnit (1 - G ∘L U)) :
    IsUnit (1 - U ∘L G) := by
  let V : Y →L[ℂ] Y := ↑h.unit⁻¹
  have hmul₁ : (1 - G ∘L U) * V = 1 := h.mul_val_inv
  have hmul₂ : V * (1 - G ∘L U) = 1 := h.val_inv_mul
  refine ⟨⟨1 - U ∘L G, 1 + U ∘L V ∘L G, ?_, ?_⟩, rfl⟩
  · ext x
    have hvx : (1 - G ∘L U) (V (G x)) = G x := by simpa using DFunLike.congr_fun hmul₁ (G x)
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply] at hvx ⊢
    rw [map_add, map_add]
    have hvx' : V (G x) - G (U (V (G x))) = G x := hvx
    calc
      x + U (V (G x)) - (U (G x) + U (G (U (V (G x)))))
          = x + U (V (G x) - G (U (V (G x))) - G x) := by
            rw [map_sub, map_sub]; abel
      _ = x + U (G x - G x) := by rw [hvx']
      _ = x := by simp
  · ext x
    have hvx : V ((1 - G ∘L U) (G x)) = G x := by simpa using DFunLike.congr_fun hmul₂ (G x)
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply] at hvx ⊢
    have hvx' : V (G x) - V (G (U (G x))) = G x := by rwa [← map_sub]
    calc
      x - U (G x) + U (V (G (x - U (G x))))
          = x - U (G x) + U (V (G x) - V (G (U (G x)))) := by rw [map_sub, map_sub]
      _ = x := by rw [hvx', sub_add_cancel]

/-- Weinstein–Aronszajn invertibility symmetry: `1 - U ∘L G` is invertible if and only if
`1 - G ∘L U` is invertible. -/
theorem isUnit_one_sub_comp_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Y →L[ℂ] X) (G : X →L[ℂ] Y) :
    IsUnit (1 - U ∘L G) ↔ IsUnit (1 - G ∘L U) :=
  ⟨isUnit_one_sub_comp_of_isUnit G U, isUnit_one_sub_comp_of_isUnit U G⟩

/-- Nonzero spectral values of a factored operator `U ∘L G` coincide with those of `G ∘L U`. -/
theorem mem_spectrum_comp_of_ne_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Y →L[ℂ] X) (G : X →L[ℂ] Y) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (U ∘L G) ↔ z ∈ spectrum ℂ (G ∘L U) := by
  let u : ℂˣ := Units.mk0 z hz
  have h₁ : algebraMap ℂ (X →L[ℂ] X) z - U ∘L G = u • (1 - (z⁻¹ • U) ∘L G) := by
    ext x
    simp only [u, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, Units.smul_def, Units.val_mk0, smul_sub, smul_smul,
      mul_inv_cancel₀ hz, one_smul]
  have h₂ : algebraMap ℂ (Y →L[ℂ] Y) z - G ∘L U = u • (1 - G ∘L (z⁻¹ • U)) := by
    ext y
    simp only [u, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, Units.smul_def, Units.val_mk0, smul_sub, map_smul, smul_smul,
      mul_inv_cancel₀ hz, one_smul]
  rw [spectrum.mem_iff, spectrum.mem_iff, h₁, h₂, isUnit_smul_iff, isUnit_smul_iff]
  exact not_congr (isUnit_one_sub_comp_iff (z⁻¹ • U) G)

/-- For an endomorphism `L` of `Fin n → ℂ`, its complex spectrum is the root set of the
characteristic polynomial of its standard matrix. -/
theorem spectrum_pi_clm_eq_charpoly_roots {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    spectrum ℂ L = {z : ℂ | (LinearMap.toMatrix' L.toLinearMap).charpoly.IsRoot z} := by
  let e : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Module.End.toContinuousLinearMap (Fin n → ℂ)).symm.trans LinearMap.toMatrixAlgEquiv'
  have he : spectrum ℂ L = spectrum ℂ (LinearMap.toMatrix' L.toLinearMap) :=
    (AlgEquiv.spectrum_eq e L).symm
  rw [he]
  ext z
  exact Matrix.mem_spectrum_iff_isRoot_charpoly

/-- When `(n : Cardinal) < Module.rank ℂ X`, any operator `U ∘L G` factoring through `Fin n → ℂ`
is non-invertible and has spectrum `insert 0 (spectrum ℂ (G ∘L U))`. -/
theorem spectrum_comp_eq_insert_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (hn : (n : Cardinal) < Module.rank ℂ X)
    (U : (Fin n → ℂ) →L[ℂ] X) (G : X →L[ℂ] (Fin n → ℂ)) :
    spectrum ℂ (U ∘L G) = insert 0 (spectrum ℂ (G ∘L U)) := by
  have h0 : (0 : ℂ) ∈ spectrum ℂ (U ∘L G) := by
    rw [spectrum.zero_mem_iff]
    intro hu
    have hsurj : Function.Surjective U := by
      intro x
      exact ⟨G ((↑hu.unit⁻¹ : X →L[ℂ] X) x), DFunLike.congr_fun hu.mul_val_inv x⟩
    have hle : Module.rank ℂ X ≤ n := by
      calc
        Module.rank ℂ X ≤ Cardinal.lift.{_, 0} (Module.rank ℂ (Fin n → ℂ)) := by
          simpa using U.toLinearMap.lift_rank_le_of_surjective hsurj
        _ = n := by simp
    exact not_lt_of_ge hle hn
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp [h0]
  · simp [hz, mem_spectrum_comp_of_ne_zero U G hz]

/-- Nonzero spectral values of a rank-one operator `x ⊗ f` equal `f x`. -/
theorem mem_spectrum_rankOneOp_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (rankOneOp x f) ↔ z = f x := by
  let U : (Fin 1 → ℂ) →L[ℂ] X := (ContinuousLinearMap.proj (0 : Fin 1)).smulRight x
  let G : X →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ f
  have hUG : U ∘L G = rankOneOp x f := by ext w; simp [U, G]
  rw [← hUG, mem_spectrum_comp_of_ne_zero U G hz, spectrum_pi_clm_eq_charpoly_roots]
  have hmat : LinearMap.toMatrix' (G ∘L U).toLinearMap = Matrix.of ![![f x]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, G, LinearMap.toMatrix'_apply]
  rw [hmat, Matrix.charpoly, Matrix.det_unique]
  simp [Polynomial.IsRoot, sub_eq_zero]

/-- When `2 ≤ Module.rank ℂ X`, the spectrum of `rankOneOp x f` is `{0, f x}`. -/
theorem spectrum_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 2 ≤ Module.rank ℂ X) (x : X) (f : StrongDual ℂ X) :
    spectrum ℂ (rankOneOp x f) = {0, f x} := by
  let U : (Fin 1 → ℂ) →L[ℂ] X := (ContinuousLinearMap.proj (0 : Fin 1)).smulRight x
  let G : X →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ f
  have hUG : U ∘L G = rankOneOp x f := by ext w; simp [U, G]
  have hlt : ((1 : ℕ) : Cardinal) < Module.rank ℂ X :=
    lt_of_lt_of_le (by norm_num) hX
  rw [← hUG, spectrum_comp_eq_insert_zero hlt U G, spectrum_pi_clm_eq_charpoly_roots]
  have hmat : LinearMap.toMatrix' (G ∘L U).toLinearMap = Matrix.of ![![f x]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, G, LinearMap.toMatrix'_apply]
  rw [hmat, Matrix.charpoly, Matrix.det_unique]
  ext z
  simp [Polynomial.IsRoot, sub_eq_zero]

/-- On any nontrivial complex normed space, the peripheral spectrum of `rankOneOp x f` is
`{f x}`. -/
@[simp]
theorem peripheralSpectrum_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (x : X) (f : StrongDual ℂ X) :
    peripheralSpectrum (rankOneOp x f) = {f x} := by
  by_cases hspan : ∀ y : X, y ∈ Submodule.span ℂ {x}
  · have hscalar : rankOneOp x f = f x • (1 : X →L[ℂ] X) := by
      ext y
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan y)
      simp [smul_smul]
    rw [hscalar, peripheralSpectrum_smul_one]
  · push Not at hspan
    obtain ⟨y, hy⟩ := hspan
    have h0 : (0 : ℂ) ∈ spectrum ℂ (rankOneOp x f) := by
      rw [spectrum.zero_mem_iff]
      intro hu
      apply hy
      have hsurj : rankOneOp x f ((↑hu.unit⁻¹ : X →L[ℂ] X) y) = y :=
        DFunLike.congr_fun hu.mul_val_inv y
      rw [← hsurj]
      exact Submodule.mem_span_singleton.mpr ⟨f ((↑hu.unit⁻¹ : X →L[ℂ] X) y), rfl⟩
    have hspec : spectrum ℂ (rankOneOp x f) = {0, f x} := by
      ext z
      rcases eq_or_ne z 0 with rfl | hz
      · simp [h0]
      · simp [hz, mem_spectrum_rankOneOp_of_ne_zero x f hz]
    ext z
    simp only [mem_peripheralSpectrum_iff_forall_norm_le, hspec, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases eq_or_ne (f x) 0 with hfx | hfx
    · simp [hfx]
    · constructor
      · rintro ⟨rfl | rfl, hmax⟩
        · have := hmax (f x) (Or.inr rfl)
          simp [hfx] at this
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun w hw ↦ by rcases hw with rfl | rfl <;> simp⟩

/-- Nonzero spectral values of a sum of two rank-one operators `u₁ ⊗ g₁ + u₂ ⊗ g₂` are the
nonzero roots of `(z - g₁ u₁)(z - g₂ u₂) - g₁ u₂ g₂ u₁ = 0`. -/
theorem mem_spectrum_add_rankOneOp_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u₁ : X) (g₁ : StrongDual ℂ X) (u₂ : X) (g₂ : StrongDual ℂ X) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (rankOneOp u₁ g₁ + rankOneOp u₂ g₂) ↔
      (z - g₁ u₁) * (z - g₂ u₂) - g₁ u₂ * g₂ u₁ = 0 := by
  let U : (Fin 2 → ℂ) →L[ℂ] X :=
    (ContinuousLinearMap.proj (0 : Fin 2)).smulRight u₁ +
      (ContinuousLinearMap.proj (1 : Fin 2)).smulRight u₂
  let G : X →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![g₁, g₂]
  have hUG : U ∘L G = rankOneOp u₁ g₁ + rankOneOp u₂ g₂ := by
    ext w
    simp [U, G]
  rw [← hUG, mem_spectrum_comp_of_ne_zero U G hz, spectrum_pi_clm_eq_charpoly_roots]
  have hmat : LinearMap.toMatrix' (G ∘L U).toLinearMap =
      Matrix.of ![![g₁ u₁, g₁ u₂], ![g₂ u₁, g₂ u₂]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, G, LinearMap.toMatrix'_apply]
  rw [hmat, Matrix.charpoly_fin_two]
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Matrix.trace_fin_two_of, Matrix.det_fin_two_of,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  constructor <;> intro h <;> linear_combination h

/-- When `3 ≤ Module.rank ℂ X`, the spectrum of `u₁ ⊗ g₁ + u₂ ⊗ g₂` equals `0` together with the
roots of `(z - g₁ u₁)(z - g₂ u₂) - g₁ u₂ g₂ u₁ = 0`. -/
theorem spectrum_add_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : 3 ≤ Module.rank ℂ X) (u₁ : X) (g₁ : StrongDual ℂ X) (u₂ : X) (g₂ : StrongDual ℂ X) :
    spectrum ℂ (rankOneOp u₁ g₁ + rankOneOp u₂ g₂) =
      insert 0 {z : ℂ | (z - g₁ u₁) * (z - g₂ u₂) - g₁ u₂ * g₂ u₁ = 0} := by
  let U : (Fin 2 → ℂ) →L[ℂ] X :=
    (ContinuousLinearMap.proj (0 : Fin 2)).smulRight u₁ +
      (ContinuousLinearMap.proj (1 : Fin 2)).smulRight u₂
  let G : X →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.pi ![g₁, g₂]
  have hUG : U ∘L G = rankOneOp u₁ g₁ + rankOneOp u₂ g₂ := by
    ext w
    simp [U, G]
  have hlt : ((2 : ℕ) : Cardinal) < Module.rank ℂ X :=
    lt_of_lt_of_le (by norm_num) hX
  rw [← hUG, spectrum_comp_eq_insert_zero hlt U G, spectrum_pi_clm_eq_charpoly_roots]
  have hmat : LinearMap.toMatrix' (G ∘L U).toLinearMap =
      Matrix.of ![![g₁ u₁, g₁ u₂], ![g₂ u₁, g₂ u₂]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, G, LinearMap.toMatrix'_apply]
  rw [hmat, Matrix.charpoly_fin_two]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Polynomial.IsRoot, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  refine or_congr_right ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- The peripheral spectrum of a sum of two rank-one operators contains at most two elements. -/
theorem ncard_peripheralSpectrum_add_rankOneOp_le_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (u₁ : X) (g₁ : StrongDual ℂ X) (u₂ : X) (g₂ : StrongDual ℂ X) :
    (peripheralSpectrum (rankOneOp u₁ g₁ + rankOneOp u₂ g₂)).ncard ≤ 2 := by
  let b : ℂ := (g₁ u₁ + g₂ u₂) / 2
  let d : ℂ := b ^ 2 - (g₁ u₁ * g₂ u₂ - g₁ u₂ * g₂ u₁)
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare d
  have hquad : ∀ z : ℂ, (z - g₁ u₁) * (z - g₂ u₂) - g₁ u₂ * g₂ u₁ = 0 ↔
      z = b + w ∨ z = b - w := by
    intro z
    have hid : (z - g₁ u₁) * (z - g₂ u₂) - g₁ u₂ * g₂ u₁ =
        (z - (b + w)) * (z - (b - w)) := by
      simp only [b]
      linear_combination -hw
    rw [hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hsub : peripheralSpectrum (rankOneOp u₁ g₁ + rankOneOp u₂ g₂) ⊆ {b + w, b - w} := by
    by_cases h00 : b + w = 0 ∧ b - w = 0
    · intro z hz
      by_cases hz0 : z = 0
      · simp [hz0, h00.1]
      · have hmem := (hquad z).mp ((mem_spectrum_add_rankOneOp_of_ne_zero u₁ g₁ u₂ g₂ hz0).mp hz.1)
        rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr h
    · push Not at h00
      intro z hz
      rw [mem_peripheralSpectrum_iff_forall_norm_le] at hz
      have hz0 : z ≠ 0 := by
        by_cases hbw : b + w = 0
        · have hbw' : b - w ≠ 0 := h00 hbw
          have hmem : b - w ∈ spectrum ℂ (rankOneOp u₁ g₁ + rankOneOp u₂ g₂) :=
            (mem_spectrum_add_rankOneOp_of_ne_zero u₁ g₁ u₂ g₂ hbw').mpr
              ((hquad _).mpr (Or.inr rfl))
          have hle := hz.2 (b - w) hmem
          intro hz0
          rw [hz0, norm_zero] at hle
          exact hbw' (norm_le_zero_iff.mp hle)
        · have hmem : b + w ∈ spectrum ℂ (rankOneOp u₁ g₁ + rankOneOp u₂ g₂) :=
            (mem_spectrum_add_rankOneOp_of_ne_zero u₁ g₁ u₂ g₂ hbw).mpr
              ((hquad _).mpr (Or.inl rfl))
          have hle := hz.2 (b + w) hmem
          intro hz0
          rw [hz0, norm_zero] at hle
          exact hbw (norm_le_zero_iff.mp hle)
      exact (hquad z).mp ((mem_spectrum_add_rankOneOp_of_ne_zero u₁ g₁ u₂ g₂ hz0).mp hz.1)
  have hfin : ({b + w, b - w} : Set ℂ).Finite := Set.toFinite _
  exact (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_insert_le _ _).trans (by simp))

/-- Whenever `A` has rank at most `1`, the peripheral spectrum of `B ^ r * A * B ^ s +
B ^ s * A * B ^ r` has at most two elements for every operator `B` and exponents `r, s : ℕ`. -/
theorem ncard_peripheralSpectrum_pow_jordan_le_two {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (hA : LinearMap.rank (A : X →ₗ[ℂ] X) ≤ 1)
    (B : X →L[ℂ] X) (r s : ℕ) :
    (peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r)).ncard ≤ 2 := by
  obtain ⟨x, f, rfl⟩ := exists_eq_rankOneOp_of_rank_le_one hA
  have hform : B ^ r * rankOneOp x f * B ^ s + B ^ s * rankOneOp x f * B ^ r =
      rankOneOp ((B ^ r) x) (f.comp (B ^ s)) + rankOneOp ((B ^ s) x) (f.comp (B ^ r)) := by
    rw [mul_rankOneOp, rankOneOp_mul, mul_rankOneOp, rankOneOp_mul]
  rw [hform]
  exact ncard_peripheralSpectrum_add_rankOneOp_le_two _ _ _ _

/-- Exact peripheral spectrum of `B x ⊗ f + x ⊗ (f ∘ B)` on any nontrivial complex normed space:
for any square root `w` of `f(B² x) * f(x)`, `σ_π(B x ⊗ f + x ⊗ (f ∘ B))` consists of the
elements of `{f(B x) + w, f(B x) - w}` attaining `max ‖f(B x) + w‖ ‖f(B x) - w‖`. -/
theorem peripheralSpectrum_rankOneOp_jordan {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (x : X) (f : StrongDual ℂ X) (B : X →L[ℂ] X) {w : ℂ}
    (hw : w ^ 2 = f ((B ^ 2) x) * f x) :
    peripheralSpectrum (rankOneOp (B x) f + rankOneOp x (f.comp B)) =
      {z ∈ ({f (B x) + w, f (B x) - w} : Set ℂ) |
        ‖z‖ = max ‖f (B x) + w‖ ‖f (B x) - w‖} := by
  set T := rankOneOp (B x) f + rankOneOp x (f.comp B)
  set b := f (B x)
  have hB2 : (f.comp B) (B x) = f ((B ^ 2) x) := by simp [sq]
  have hquad : ∀ z : ℂ, (z - f (B x)) * (z - (f.comp B) x) - f x * (f.comp B) (B x) = 0 ↔
      z = b + w ∨ z = b - w := by
    intro z
    have hid : (z - f (B x)) * (z - (f.comp B) x) - f x * (f.comp B) (B x) =
        (z - (b + w)) * (z - (b - w)) := by
      rw [hB2]
      change (z - b) * (z - b) - f x * f ((B ^ 2) x) = (z - (b + w)) * (z - (b - w))
      linear_combination hw
    rw [hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  by_cases hbw0 : b = 0 ∧ w = 0
  · obtain ⟨hb0, hw0⟩ := hbw0
    have hspec_no_nz : ∀ z ∈ spectrum ℂ T, z = 0 := by
      intro z hz
      by_contra hz0
      have := (hquad z).mp ((mem_spectrum_add_rankOneOp_of_ne_zero (B x) f x (f.comp B) hz0).mp hz)
      rcases this with rfl | rfl
      · exact hz0 (by rw [hb0, hw0, add_zero])
      · exact hz0 (by rw [hb0, hw0, sub_zero])
    have h0mem : (0 : ℂ) ∈ spectrum ℂ T := by
      rw [spectrum.zero_mem_iff]
      intro hu
      have hsurj : Function.Surjective T := fun y ↦
        ⟨(↑hu.unit⁻¹ : X →L[ℂ] X) y, DFunLike.congr_fun hu.mul_val_inv y⟩
      have htop : (⊤ : Submodule ℂ X) ≤ Submodule.span ℂ ({B x, x} : Set X) := by
        intro y _
        obtain ⟨z, rfl⟩ := hsurj y
        change f z • B x + f (B z) • x ∈ Submodule.span ℂ ({B x, x} : Set X)
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have htopfin : Module.Finite ℂ (⊤ : Submodule ℂ X) :=
        Module.Finite.iff_fg.mpr ((Submodule.fg_span (Set.toFinite ({B x, x} : Set X))).of_le htop)
      have hmodfin : Module.Finite ℂ X :=
        Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule ℂ X) rfl)
      have hne : (spectrum ℂ T.toLinearMap).Nonempty :=
        spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ T.toLinearMap
      have hspec_eq : spectrum ℂ T.toLinearMap = spectrum ℂ T :=
        AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap X).symm T
      have hne' : (spectrum ℂ T).Nonempty := hspec_eq ▸ hne
      obtain ⟨z, hz⟩ := hne'
      rw [hspec_no_nz z hz] at hz
      exact (spectrum.zero_notMem ℂ hu) hz
    ext z
    simp only [mem_peripheralSpectrum_iff_forall_norm_le, hb0, hw0, add_zero, sub_zero]
    constructor
    · rintro ⟨hz, _⟩
      have hz0 := hspec_no_nz z hz
      simp [hz0]
    · intro hz
      have hz0 : z = 0 := by simpa using hz.1
      subst hz0
      exact ⟨h0mem, fun u hu ↦ by rw [hspec_no_nz u hu]⟩
  · have hmax_pos : 0 < max ‖b + w‖ ‖b - w‖ := by
      by_contra! hle
      have h1 : b + w = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
      have h2 : b - w = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
      have hb0 : b = 0 := by linear_combination (h1 + h2) / 2
      have hw0 : w = 0 := by linear_combination (h1 - h2) / 2
      exact hbw0 ⟨hb0, hw0⟩
    ext z
    simp only [mem_peripheralSpectrum_iff_forall_norm_le, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hdom⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hdom
        rcases le_total ‖b + w‖ ‖b - w‖ with hle | hle
        · have hne : b - w ≠ 0 := by
            intro h0; rw [max_eq_right hle, h0, norm_zero] at hmax_pos; exact lt_irrefl 0 hmax_pos
          have hm : b - w ∈ spectrum ℂ T :=
            (mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ hne).mpr ((hquad _).mpr (Or.inr rfl))
          linarith [hdom (b - w) hm, norm_pos_iff.mpr hne]
        · have hne : b + w ≠ 0 := by
            intro h0; rw [max_eq_left hle, h0, norm_zero] at hmax_pos; exact lt_irrefl 0 hmax_pos
          have hm : b + w ∈ spectrum ℂ T :=
            (mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ hne).mpr ((hquad _).mpr (Or.inl rfl))
          linarith [hdom (b + w) hm, norm_pos_iff.mpr hne]
      have hmem : z = b + w ∨ z = b - w :=
        (hquad z).mp ((mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ hz0).mp hz)
      refine ⟨hmem, le_antisymm ?_ (max_le ?_ ?_)⟩
      · rcases hmem with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · by_cases h1 : b + w = 0
        · simp [h1]
        · exact hdom (b + w)
            ((mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ h1).mpr ((hquad _).mpr (Or.inl rfl)))
      · by_cases h2 : b - w = 0
        · simp [h2]
        · exact hdom (b - w)
            ((mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ h2).mpr ((hquad _).mpr (Or.inr rfl)))
    · rintro ⟨hmem, hnorm⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hnorm
        linarith
      refine ⟨(mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ hz0).mpr ((hquad z).mpr hmem), ?_⟩
      intro u hu
      rw [hnorm]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [le_of_lt hmax_pos]
      · rcases (hquad u).mp ((mem_spectrum_add_rankOneOp_of_ne_zero _ _ _ _ hu0).mp hu) with
          rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _

/-- First branch of `peripheralSpectrum_rankOneOp_jordan`: if `f x = 0` or `f ((B ^ 2) x) = 0`,
then `σ_π(B x ⊗ f + x ⊗ (f ∘ B)) = {f(B x)}`. -/
theorem peripheralSpectrum_rankOneOp_jordan_of_mul_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (x : X) (f : StrongDual ℂ X) (B : X →L[ℂ] X)
    (h : f x = 0 ∨ f ((B ^ 2) x) = 0) :
    peripheralSpectrum (rankOneOp (B x) f + rankOneOp x (f.comp B)) = {f (B x)} := by
  have hw : (0 : ℂ) ^ 2 = f ((B ^ 2) x) * f x := by
    rcases h with hfx | hfb2
    · simp [hfx]
    · simp [hfb2]
  rw [peripheralSpectrum_rankOneOp_jordan x f B hw]
  ext z
  simp only [add_zero, sub_zero, max_self, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_self]
  exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, by rw [hz]⟩⟩

/-- Second branch of `peripheralSpectrum_rankOneOp_jordan`: if `f(B x) = 0`, then for any square
root `w` of `f(B² x) * f(x)`, `σ_π(B x ⊗ f + x ⊗ (f ∘ B)) = {w, -w}`. -/
theorem peripheralSpectrum_rankOneOp_jordan_of_mid_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (x : X) (f : StrongDual ℂ X) (B : X →L[ℂ] X)
    (hb : f (B x) = 0) {w : ℂ} (hw : w ^ 2 = f ((B ^ 2) x) * f x) :
    peripheralSpectrum (rankOneOp (B x) f + rankOneOp x (f.comp B)) = {w, -w} := by
  rw [peripheralSpectrum_rankOneOp_jordan x f B hw, hb]
  ext z
  simp only [zero_add, zero_sub, norm_neg, max_self, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩

/-- Concrete counterexample on the 3-dimensional complex Banach space `EuclideanSpace ℂ (Fin 3)`
demonstrating that when `f(x) ≠ 0`, `f(B x) ≠ 0`, and `f(B² x) ≠ 0`, the peripheral spectrum of
`B x ⊗ f + x ⊗ (f ∘ B)` can have two distinct elements (`{1 + i, 1 - i}`) rather than being a
singleton. -/
theorem counterexample_lemma_2_4_singleton :
    ∃ (x : EuclideanSpace ℂ (Fin 3)) (f : StrongDual ℂ (EuclideanSpace ℂ (Fin 3)))
      (B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      (∀ 𝒜 : NonUnitalSubalgebra ℂ (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
        IsStandardOperatorAlgebra 𝒜 → B ∈ 𝒜) ∧
      f x ≠ 0 ∧ f (B x) ≠ 0 ∧ f ((B ^ 2) x) ≠ 0 ∧
      peripheralSpectrum (rankOneOp (B x) f + rankOneOp x (f.comp B)) =
        {1 + Complex.I, 1 - Complex.I} ∧
      ¬ ∃ α : ℂ, peripheralSpectrum (rankOneOp (B x) f + rankOneOp x (f.comp B)) = {α} := by
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let f0 : StrongDual ℂ (EuclideanSpace ℂ (Fin 3)) := EuclideanSpace.proj 0
  let f1 : StrongDual ℂ (EuclideanSpace ℂ (Fin 3)) := EuclideanSpace.proj 1
  let B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    rankOneOp (e0 + e1) f0 + rankOneOp ((-2 : ℂ) • e0 - e1) f1
  have hf0_e0 : f0 e0 = 1 := by simp [f0, e0]
  have hf0_e1 : f0 e1 = 0 := by simp [f0, e1]
  have hf1_e0 : f1 e0 = 0 := by simp [f1, e0]
  have hf1_e1 : f1 e1 = 1 := by simp [f1, e1]
  have hBx : B e0 = e0 + e1 := by simp [B, hf0_e0, hf1_e0]
  have hBe1 : B e1 = (-2 : ℂ) • e0 - e1 := by simp [B, hf0_e1, hf1_e1]
  have hB2x : (B ^ 2) e0 = -e0 := by
    change B (B e0) = -e0
    rw [hBx, map_add, hBx, hBe1]; module
  have hfx : f0 e0 = 1 := hf0_e0
  have hfBx : f0 (B e0) = 1 := by simp [hBx, hf0_e0, hf0_e1]
  have hfB2x : f0 ((B ^ 2) e0) = -1 := by simp [hB2x, hf0_e0]
  have hw : Complex.I ^ 2 = f0 ((B ^ 2) e0) * f0 e0 := by rw [Complex.I_sq, hfB2x, hfx, mul_one]
  have hnorm_eq : ‖(1 : ℂ) + Complex.I‖ = ‖(1 : ℂ) - Complex.I‖ := by
    have hconj : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by simp; ring
    rw [← hconj, RCLike.norm_conj]
  have hperiph : peripheralSpectrum (rankOneOp (B e0) f0 + rankOneOp e0 (f0.comp B)) =
      {1 + Complex.I, 1 - Complex.I} := by
    rw [peripheralSpectrum_rankOneOp_jordan e0 f0 B hw, hfBx, hnorm_eq, max_self]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact hnorm_eq
    · rfl
  refine ⟨e0, f0, B, fun 𝒜 h𝒜 ↦ 𝒜.add_mem (h𝒜.rankOneOp_mem _ _) (h𝒜.rankOneOp_mem _ _),
    by simp [hfx], by simp [hfBx], by simp [hfB2x], hperiph, ?_⟩
  rintro ⟨α, hα⟩
  rw [hperiph] at hα
  have h1 : 1 + Complex.I = α := Set.mem_singleton_iff.mp (hα ▸ Set.mem_insert _ _)
  have h2 : 1 - Complex.I = α := Set.mem_singleton_iff.mp (hα ▸ Set.mem_insert_of_mem _ rfl)
  have him := congrArg Complex.im (show (2 : ℂ) * Complex.I = 0 by linear_combination h1 - h2)
  norm_num at him

/-- For any two rank-one idempotents `P₁, P₂` on a nontrivial complex normed space, the peripheral
spectrum of their Jordan product `P₁ P₂ + P₂ P₁` is never equal to `{-2}`. -/
theorem peripheralSpectrum_mul_add_swap_rankOneIdempotents_ne_neg_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {P₁ P₂ : X →L[ℂ] X} (hP₁ : P₁ ∈ rankOneIdempotents X) (hP₂ : P₂ ∈ rankOneIdempotents X) :
    peripheralSpectrum (P₁ * P₂ + P₂ * P₁) ≠ {(-2 : ℂ)} := by
  obtain ⟨y₁, g₁, hg₁, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP₁
  obtain ⟨y₂, g₂, hg₂, rfl⟩ := mem_rankOneIdempotents_iff_exists_rankOneOp.mp hP₂
  set B := rankOneOp y₁ g₁
  have hB_idem : B ^ 2 = B := by
    rw [sq, rankOneOp_mul_rankOneOp, hg₁, one_smul]
  have hprod : B * rankOneOp y₂ g₂ + rankOneOp y₂ g₂ * B =
      rankOneOp (B y₂) g₂ + rankOneOp y₂ (g₂.comp B) := by
    rw [mul_rankOneOp, rankOneOp_mul]
  set c := g₂ (B y₂)
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare c
  have hw' : w ^ 2 = g₂ ((B ^ 2) y₂) * g₂ y₂ := by
    rw [hB_idem, hg₂, mul_one, sq, ← hw]
  intro heq
  rw [hprod, peripheralSpectrum_rankOneOp_jordan y₂ g₂ B hw'] at heq
  have hmem : (-2 : ℂ) ∈ {z ∈ ({c + w, c - w} : Set ℂ) |
      ‖z‖ = max ‖c + w‖ ‖c - w‖} := by
    rw [heq]; exact Set.mem_singleton _
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  obtain ⟨hroot, hmax⟩ := hmem
  have hnorm_neg_two : ‖(-2 : ℂ)‖ = 2 := by norm_num
  suffices hcontra : ∀ u : ℂ, u ^ 2 = c → c + u = -2 → ‖c - u‖ ≤ 2 → False by
    rcases hroot with h1 | h2
    · refine hcontra w (by rw [sq, ← hw]) h1.symm ?_
      have := le_max_right ‖c + w‖ ‖c - w‖
      linarith [hmax]
    · refine hcontra (-w) (by rw [neg_sq, sq, ← hw]) (by linear_combination -h2) ?_
      have := le_max_left ‖c + w‖ ‖c - w‖
      simpa [sub_neg_eq_add] using this.trans (by linarith [hmax])
  intro u hu hcu hle
  have hquad : u ^ 2 + u + 2 = 0 := by linear_combination hu + hcu
  have hre_im := Complex.ext_iff.mp hquad
  simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at hre_im
  obtain ⟨hre, him⟩ := hre_im
  have him_zero_or : u.im = 0 ∨ u.re = -1 / 2 := by
    have hfac : u.im * (2 * u.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases him_zero_or with him0 | hre_val
  · rw [him0] at hre
    nlinarith [sq_nonneg (u.re + 1 / 2)]
  · have him_sq : u.im ^ 2 = 7 / 4 := by
      rw [hre_val] at hre
      nlinarith
    have hdiff : c - u = -2 - 2 * u := by linear_combination hcu
    have hnorm_sq : ‖c - u‖ ^ 2 = 8 := by
      rw [hdiff, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      rw [hre_val]
      nlinarith [him_sq]
    have hle_sq : ‖c - u‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (c - u)]
    linarith

/-! ### Injectivity and zero preservation on standard operator algebras -/

/-- If `f(A x) = 0 ↔ f(A' x) = 0` for all `x` and `f` with `f x = 1`, then `A'` is a scalar
multiple of `A`. -/
theorem exists_smul_eq_of_rankOneIdempotents_zero_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A A' : X →L[ℂ] X}
    (h : ∀ P ∈ rankOneIdempotents X,
      (∀ (x : X) (f : StrongDual ℂ X), f x = 1 → P = rankOneOp x f →
        (f (A x) = 0 ↔ f (A' x) = 0))) :
    ∃ c : ℂ, A' = c • A := by
  have hpair : ∀ (x : X) (f : StrongDual ℂ X), f x = 1 → (f (A x) = 0 ↔ f (A' x) = 0) :=
    fun x f hfx ↦ h (rankOneOp x f) (rankOneOp_mem_rankOneIdempotents_iff.mpr hfx) x f hfx rfl
  have hker : ∀ x : X, A x = 0 ↔ A' x = 0 := by
    have haux : ∀ (B B' : X →L[ℂ] X),
        (∀ (x : X) (f : StrongDual ℂ X), f x = 1 → (f (B x) = 0 ↔ f (B' x) = 0)) →
        ∀ x : X, B x = 0 → B' x = 0 := by
      intro B B' hBB' x hBx
      by_contra hB'x
      have hx0 : x ≠ 0 := by rintro rfl; simp at hB'x
      by_cases hspan : B' x ∈ Submodule.span ℂ {x}
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hB'x hc.symm
        have hli1 : LinearIndependent ℂ (fun _ : Fin 1 ↦ x) :=
          linearIndependent_unique_iff.mpr hx0
        obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli1 ![1]
        have hfx : f x = 1 := hf 0
        have hfB' : f (B' x) ≠ 0 := by rw [← hc, map_smul, hfx, smul_eq_mul, mul_one]; exact hc0
        exact hfB' ((hBB' x f hfx).mp (by simp [hBx]))
      · have hli : LinearIndependent ℂ ![x, B' x] := by
          rw [LinearIndependent.pair_iff' hx0]
          intro c hc
          exact hspan (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
        obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1, 1]
        have hfx : f x = 1 := hf 0
        have hfB' : f (B' x) = 1 := hf 1
        exact one_ne_zero (hfB' ▸ (hBB' x f hfx).mp (by simp [hBx]))
    exact fun x ↦ ⟨haux A A' hpair x, haux A' A (fun y f hf ↦ (hpair y f hf).symm) x⟩
  have hcollinear : ∀ x : X, ∃ c : ℂ, A' x = c • A x := by
    intro x
    by_cases hAx : A x = 0
    · exact ⟨0, by rw [(hker x).mp hAx, zero_smul]⟩
    · by_contra! hnot
      have hli2 : LinearIndependent ℂ ![A x, A' x] := by
        rw [LinearIndependent.pair_iff' hAx]
        intro c hc
        exact hnot c hc.symm
      by_cases hxspan : x ∈ Submodule.span ℂ ({A x, A' x} : Set X)
      · rw [Submodule.mem_span_pair] at hxspan
        obtain ⟨α, β, hxαβ⟩ := hxspan
        have hx0 : x ≠ 0 := by rintro rfl; simp at hAx
        by_cases hα : α = 0
        · have hβ : β ≠ 0 := by
            rintro rfl; simp [hα] at hxαβ; exact hx0 hxαβ.symm
          obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli2 ![0, β⁻¹]
          have hf0 : f (A x) = 0 := hf 0
          have hf1 : f (A' x) = β⁻¹ := hf 1
          have hfx : f x = 1 := by
            rw [← hxαβ, hα, zero_smul, zero_add, map_smul, hf1, smul_eq_mul, mul_inv_cancel₀ hβ]
          have hfA' : f (A' x) ≠ 0 := by rw [hf1]; exact inv_ne_zero hβ
          exact hfA' ((hpair x f hfx).mp hf0)
        · obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli2 ![α⁻¹, 0]
          have hf0 : f (A x) = α⁻¹ := hf 0
          have hf1 : f (A' x) = 0 := hf 1
          have hfx : f x = 1 := by
            rw [← hxαβ, map_add, map_smul, map_smul, hf0, hf1, smul_eq_mul, smul_eq_mul,
              mul_inv_cancel₀ hα, mul_zero, add_zero]
          have hfA : f (A x) ≠ 0 := by rw [hf0]; exact inv_ne_zero hα
          exact hfA ((hpair x f hfx).mpr hf1)
      · have hli3 : LinearIndependent ℂ ![x, A x, A' x] := by
          have hrange : Set.range ![A x, A' x] = ({A x, A' x} : Set X) := by
            ext y
            simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          have hcons : LinearIndependent ℂ (Fin.cons x ![A x, A' x]) :=
            linearIndependent_finCons.mpr ⟨hli2, by rwa [hrange]⟩
          convert hcons using 1
          ext i
          fin_cases i <;> rfl
        obtain ⟨f, hf⟩ := exists_strongDual_apply_eq_of_linearIndependent hli3 ![1, 0, 1]
        exact one_ne_zero ((hf 2) ▸ (hpair x f (hf 0)).mp (hf 1))
  by_cases hrank2 : ∃ x₁ x₂ : X, LinearIndependent ℂ ![A x₁, A x₂]
  · obtain ⟨x₁, x₂, hli⟩ := hrank2
    obtain ⟨c₁, hc₁⟩ := hcollinear x₁
    obtain ⟨c₂, hc₂⟩ := hcollinear x₂
    have hc12 : c₁ = c₂ := by
      obtain ⟨c₁₂, hc₁₂⟩ := hcollinear (x₁ + x₂)
      rw [map_add, map_add, hc₁, hc₂, smul_add] at hc₁₂
      have hrel : (c₁ - c₁₂) • A x₁ + (c₂ - c₁₂) • A x₂ = 0 := by
        calc
          (c₁ - c₁₂) • A x₁ + (c₂ - c₁₂) • A x₂
              = (c₁ • A x₁ + c₂ • A x₂) - (c₁₂ • A x₁ + c₁₂ • A x₂) := by
                simp [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hc₁₂
      have h0 := (LinearIndependent.pair_iff.mp hli) (c₁ - c₁₂) (c₂ - c₁₂) hrel
      linear_combination h0.1 - h0.2
    refine ⟨c₁, ContinuousLinearMap.ext fun y ↦ ?_⟩
    simp only [smul_apply]
    by_cases hAy : A y = 0
    · rw [(hker y).mp hAy, hAy, smul_zero]
    · obtain ⟨cy, hcy⟩ := hcollinear y
      by_cases hli_y1 : LinearIndependent ℂ ![A x₁, A y]
      · obtain ⟨d, hd⟩ := hcollinear (x₁ + y)
        rw [map_add, map_add, hc₁, hcy, smul_add] at hd
        have hrel : (c₁ - d) • A x₁ + (cy - d) • A y = 0 := by
          calc
            (c₁ - d) • A x₁ + (cy - d) • A y
                = (c₁ • A x₁ + cy • A y) - (d • A x₁ + d • A y) := by
                  simp [sub_smul]; abel
            _ = 0 := sub_eq_zero.mpr hd
        have h0 := (LinearIndependent.pair_iff.mp hli_y1) (c₁ - d) (cy - d) hrel
        have hcy_eq : cy = c₁ := by linear_combination h0.2 - h0.1
        rw [hcy, hcy_eq]
      · have hAx1_ne : A x₁ ≠ 0 := hli.ne_zero 0
        have hprop : ∃ a : ℂ, a • A x₁ = A y := by
          by_contra! hall
          exact hli_y1 ((LinearIndependent.pair_iff' hAx1_ne).mpr hall)
        obtain ⟨a, ha⟩ := hprop
        have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hAy ha.symm
        have hAx2_ne : A x₂ ≠ 0 := hli.ne_zero 1
        have hli_y2 : LinearIndependent ℂ ![A x₂, A y] := by
          rw [LinearIndependent.pair_iff' hAx2_ne]
          intro t ht
          have h0 := (LinearIndependent.pair_iff.mp hli) a (-t)
            (by rw [ha, neg_smul, ht, add_neg_cancel])
          exact ha0 h0.1
        obtain ⟨d, hd⟩ := hcollinear (x₂ + y)
        rw [map_add, map_add, hc₂, hcy, smul_add] at hd
        have hrel : (c₂ - d) • A x₂ + (cy - d) • A y = 0 := by
          calc
            (c₂ - d) • A x₂ + (cy - d) • A y
                = (c₂ • A x₂ + cy • A y) - (d • A x₂ + d • A y) := by
                  simp [sub_smul]; abel
            _ = 0 := sub_eq_zero.mpr hd
        have h0 := (LinearIndependent.pair_iff.mp hli_y2) (c₂ - d) (cy - d) hrel
        have hcy_eq : cy = c₁ := by linear_combination h0.2 - h0.1 - hc12
        rw [hcy, hcy_eq]
  · by_cases hA0 : A = 0
    · refine ⟨0, ContinuousLinearMap.ext fun y ↦ ?_⟩
      simp [(hker y).mp (by simp [hA0])]
    · have hne : ∃ x₀ : X, A x₀ ≠ 0 := by
        by_contra! hall
        exact hA0 (ContinuousLinearMap.ext hall)
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨c₀, hc₀⟩ := hcollinear x₀
      refine ⟨c₀, ContinuousLinearMap.ext fun y ↦ ?_⟩
      simp only [smul_apply]
      have hprop : ∃ a : ℂ, a • A x₀ = A y := by
        by_contra! hall
        exact hrank2 ⟨x₀, y, (LinearIndependent.pair_iff' hx₀).mpr hall⟩
      obtain ⟨a, ha⟩ := hprop
      have hker_sub : A (y - a • x₀) = 0 := by simp [map_sub, map_smul, ha]
      have hA'_sub : A' (y - a • x₀) = 0 := (hker _).mp hker_sub
      rw [map_sub, map_smul, sub_eq_zero] at hA'_sub
      rw [hA'_sub, hc₀, ← ha, smul_comm]

/-- Variant of `exists_smul_eq_of_rankOneIdempotents_zero_iff` phrased directly in terms of pairs
`(x, f)` satisfying `f x = 1`. -/
theorem exists_smul_eq_of_apply_eq_zero_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A A' : X →L[ℂ] X}
    (h : ∀ (x : X) (f : StrongDual ℂ X), f x = 1 → (f (A x) = 0 ↔ f (A' x) = 0)) :
    ∃ c : ℂ, A' = c • A := by
  refine exists_smul_eq_of_rankOneIdempotents_zero_iff fun P _ x f hfx _ ↦ h x f hfx

private theorem apply_eq_zero_iff_peripheralSpectrum_jordan_symm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (A : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) :
    f (A x) = 0 ↔
      peripheralSpectrum (A * rankOneOp x f + rankOneOp x f * A) = {0} ∨
        ∃ β : ℂ, β ≠ 0 ∧
          peripheralSpectrum (A * rankOneOp x f + rankOneOp x f * A) = {β, -β} := by
  have hform : A * rankOneOp x f + rankOneOp x f * A =
      rankOneOp (A x) f + rankOneOp x (f.comp A) := by
    rw [mul_rankOneOp, rankOneOp_mul]
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (f ((A ^ 2) x) * f x)
  have hw' : w ^ 2 = f ((A ^ 2) x) * f x := by rw [sq, ← hw]
  rw [hform]
  constructor
  · intro hb0
    rw [peripheralSpectrum_rankOneOp_jordan_of_mid_eq_zero x f A hb0 hw']
    rcases eq_or_ne w 0 with rfl | hw0
    · left; simp
    · right; exact ⟨w, hw0, rfl⟩
  · intro hdisj
    rw [peripheralSpectrum_rankOneOp_jordan x f A hw'] at hdisj
    set b := f (A x)
    rcases hdisj with h0 | ⟨β, hβ, hpair⟩
    · rcases le_total ‖b + w‖ ‖b - w‖ with hle | hle
      · have hm : b - w ∈ ({0} : Set ℂ) := by
          rw [← h0]; exact ⟨Or.inr rfl, (max_eq_right hle).symm⟩
        have hbw : b - w = 0 := Set.mem_singleton_iff.mp hm
        rw [hbw, norm_zero] at hle
        have hbw' : b + w = 0 := norm_le_zero_iff.mp hle
        linear_combination (hbw + hbw') / 2
      · have hm : b + w ∈ ({0} : Set ℂ) := by
          rw [← h0]; exact ⟨Or.inl rfl, (max_eq_left hle).symm⟩
        have hbw : b + w = 0 := Set.mem_singleton_iff.mp hm
        rw [hbw, norm_zero] at hle
        have hbw' : b - w = 0 := norm_le_zero_iff.mp hle
        linear_combination (hbw + hbw') / 2
    · have h1 : β ∈ ({b + w, b - w} : Set ℂ) := by
        have : β ∈ ({β, -β} : Set ℂ) := Set.mem_insert _ _
        rw [← hpair] at this
        exact this.1
      have h2 : -β ∈ ({b + w, b - w} : Set ℂ) := by
        have : -β ∈ ({β, -β} : Set ℂ) := Set.mem_insert_of_mem _ rfl
        rw [← hpair] at this
        exact this.1
      have hne_neg : β ≠ -β := fun heq ↦ hβ (by linear_combination heq / 2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne_neg (h1.trans h2.symm)).elim
      · linear_combination (-(h1 + h2)) / 2
      · linear_combination (-(h1 + h2)) / 2
      · exact (hne_neg (h1.trans h2.symm)).elim

/-- If `A, A' ∈ B(X)` on a complex normed space satisfy
`σ_π(B ^ r A B ^ s + B ^ s A B ^ r) = σ_π(B ^ r A' B ^ s + B ^ s A' B ^ r)` for every rank-one
idempotent `B ∈ ℐ₁(X)` where `(r, s) ≠ (0, 0)`, then `A = A'`. -/
theorem eq_of_peripheralSpectrum_pow_jordan_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {r s : ℕ} (hrs : r ≠ 0 ∨ s ≠ 0) {A A' : X →L[ℂ] X}
    (h : ∀ B ∈ rankOneIdempotents X,
      peripheralSpectrum (B ^ r * A * B ^ s + B ^ s * A * B ^ r) =
        peripheralSpectrum (B ^ r * A' * B ^ s + B ^ s * A' * B ^ r)) :
    A = A' := by
  by_cases hX : Nontrivial X
  · by_cases hr0 : r = 0
    · have hs0 : s ≠ 0 := by
        rcases hrs with h0 | h0
        · exact (h0 hr0).elim
        · exact h0
      subst hr0
      have hidem_pow : ∀ B ∈ rankOneIdempotents X, B ^ s = B := by
        intro B hB
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
        exact hB.1.pow_succ_eq k
      have h0s : ∀ B ∈ rankOneIdempotents X,
          peripheralSpectrum (A * B + B * A) = peripheralSpectrum (A' * B + B * A') := by
        intro B hB
        simpa [pow_zero, one_mul, mul_one, hidem_pow B hB] using h B hB
      have hzero_iff : ∀ (x : X) (f : StrongDual ℂ X), f x = 1 →
          (f (A x) = 0 ↔ f (A' x) = 0) := by
        intro x f hfx
        rw [apply_eq_zero_iff_peripheralSpectrum_jordan_symm A x f,
          apply_eq_zero_iff_peripheralSpectrum_jordan_symm A' x f,
          h0s (rankOneOp x f) (rankOneOp_mem_rankOneIdempotents_iff.mpr hfx)]
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_apply_eq_zero_iff hzero_iff
      by_cases hA0 : A = 0
      · simp [hA0]
      · have hex : ∃ (x : X) (f : StrongDual ℂ X), f x = 1 ∧ f (A x) ≠ 0 := by
          by_contra! hall
          obtain ⟨d, hd⟩ := exists_smul_eq_of_apply_eq_zero_iff (A := (0 : X →L[ℂ] X)) (A' := A)
            fun x f hfx ↦ by simp [hall x f hfx]
          exact hA0 (by simpa using hd)
        obtain ⟨x, f, hfx, hb_ne⟩ := hex
        set B := rankOneOp x f
        have hB : B ∈ rankOneIdempotents X := rankOneOp_mem_rankOneIdempotents_iff.mpr hfx
        have hc0 : c ≠ 0 := by
          rintro rfl
          have hper0 : peripheralSpectrum (A * B + B * A) = {0} := by
            simpa using h0s B hB
          exact hb_ne ((apply_eq_zero_iff_peripheralSpectrum_jordan_symm A x f).mpr (Or.inl hper0))
        obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (f ((A ^ 2) x) * f x)
        have hw' : w ^ 2 = f ((A ^ 2) x) * f x := by rw [sq, ← hw]
        have hcw' : (c * w) ^ 2 = f (((c • A) ^ 2) x) * f x := by
          rw [mul_pow, hw', sq (c • A), smul_mul_smul_comm, ← sq A, smul_apply, map_smul,
            smul_eq_mul]
          ring
        have heq_per := h0s B hB
        have hform1 : A * B + B * A = rankOneOp (A x) f + rankOneOp x (f.comp A) := by
          rw [mul_rankOneOp, rankOneOp_mul]
        have hform2 : (c • A) * B + B * (c • A) =
            rankOneOp ((c • A) x) f + rankOneOp x (f.comp (c • A)) := by
          rw [mul_rankOneOp, rankOneOp_mul]
        rw [hform1, hform2, peripheralSpectrum_rankOneOp_jordan x f A hw',
          peripheralSpectrum_rankOneOp_jordan x f (c • A) hcw'] at heq_per
        set b := f (A x)
        have hcb : f ((c • A) x) = c * b := by simp [b]
        rw [hcb] at heq_per
        have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        have hc_eq_one : c = 1 := by
          rcases lt_trichotomy ‖b + w‖ ‖b - w‖ with hlt | heqn | hgt
          · have hlt' : ‖c * b + c * w‖ < ‖c * b - c * w‖ := by
              rw [← mul_add, ← mul_sub, norm_mul, norm_mul]
              exact mul_lt_mul_of_pos_left hlt hnorm_pos
            have hS1 : {z ∈ ({b + w, b - w} : Set ℂ) | ‖z‖ = max ‖b + w‖ ‖b - w‖} =
                {b - w} := by
              ext z; simp only [max_eq_right hlt.le, Set.mem_ofPred_eq, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (by rintro rfl; exact hlt.ne h2),
                by rintro rfl; exact ⟨Or.inr rfl, rfl⟩⟩
            have hS2 : {z ∈ ({c * b + c * w, c * b - c * w} : Set ℂ) |
                ‖z‖ = max ‖c * b + c * w‖ ‖c * b - c * w‖} = {c * (b - w)} := by
              ext z
              rw [max_eq_right hlt'.le]
              simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← mul_sub]
              refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (by
                  rintro rfl
                  rw [mul_sub] at h2
                  exact hlt'.ne h2),
                by rintro rfl; exact ⟨Or.inr rfl, rfl⟩⟩
            rw [hS1, hS2, Set.singleton_eq_singleton_iff] at heq_per
            have hne : b - w ≠ 0 := by
              intro h0; rw [h0, norm_zero] at hlt; linarith [norm_nonneg (b + w)]
            exact mul_right_cancel₀ hne (heq_per.symm.trans (one_mul _).symm)
          · have heqn' : ‖c * b + c * w‖ = ‖c * b - c * w‖ := by
              rw [← mul_add, ← mul_sub, norm_mul, norm_mul, heqn]
            have hS1 : {z ∈ ({b + w, b - w} : Set ℂ) | ‖z‖ = max ‖b + w‖ ‖b - w‖} =
                {b + w, b - w} := by
              ext z; simp only [heqn, max_self, Set.mem_ofPred_eq, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
                rcases h with rfl | rfl
                · exact heqn
                · rfl⟩⟩
            have hS2 : {z ∈ ({c * b + c * w, c * b - c * w} : Set ℂ) |
                ‖z‖ = max ‖c * b + c * w‖ ‖c * b - c * w‖} = {c * (b + w), c * (b - w)} := by
              ext z
              rw [heqn', max_self]
              simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← mul_add,
                ← mul_sub]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
                rcases h with rfl | rfl
                · rw [mul_add, mul_sub]; exact heqn'
                · rfl⟩⟩
            rw [hS1, hS2] at heq_per
            by_cases hw0 : w = 0
            · subst hw0
              simp only [add_zero, sub_zero, Set.pair_eq_singleton,
                Set.singleton_eq_singleton_iff] at heq_per
              exact mul_right_cancel₀ hb_ne (heq_per.symm.trans (one_mul _).symm)
            · have hdist : c * (b + w) ≠ c * (b - w) := fun heq ↦
                hw0 (by linear_combination (mul_left_cancel₀ hc0 heq) / 2)
              have hm1 : c * (b + w) ∈ ({b + w, b - w} : Set ℂ) := heq_per ▸ Set.mem_insert _ _
              have hm2 : c * (b - w) ∈ ({b + w, b - w} : Set ℂ) :=
                heq_per ▸ Set.mem_insert_of_mem _ rfl
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
              have hsum : c * (2 * b) = 2 * b := by
                rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
                · exact (hdist (h1.trans h2.symm)).elim
                · linear_combination h1 + h2
                · linear_combination h1 + h2
                · exact (hdist (h1.trans h2.symm)).elim
              exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hb_ne)
                (hsum.trans (one_mul _).symm)
          · have hgt' : ‖c * b - c * w‖ < ‖c * b + c * w‖ := by
              rw [← mul_add, ← mul_sub, norm_mul, norm_mul]
              exact mul_lt_mul_of_pos_left hgt hnorm_pos
            have hS1 : {z ∈ ({b + w, b - w} : Set ℂ) | ‖z‖ = max ‖b + w‖ ‖b - w‖} = {b + w} := by
              ext z; simp only [max_eq_left hgt.le, Set.mem_ofPred_eq, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (by rintro rfl; exact hgt.ne h2),
                by rintro rfl; exact ⟨Or.inl rfl, rfl⟩⟩
            have hS2 : {z ∈ ({c * b + c * w, c * b - c * w} : Set ℂ) |
                ‖z‖ = max ‖c * b + c * w‖ ‖c * b - c * w‖} = {c * (b + w)} := by
              ext z; rw [max_eq_left hgt'.le]
              simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← mul_add]
              refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (by
                  rintro rfl; rw [mul_add] at h2; exact hgt'.ne h2),
                by rintro rfl; exact ⟨Or.inl rfl, rfl⟩⟩
            rw [hS1, hS2, Set.singleton_eq_singleton_iff] at heq_per
            have hne : b + w ≠ 0 := fun h0 ↦ by
              rw [h0, norm_zero] at hgt; linarith [norm_nonneg (b - w)]
            exact mul_right_cancel₀ hne (heq_per.symm.trans (one_mul _).symm)
        rw [hc_eq_one, one_smul]
    · by_cases hs0 : s = 0
      · subst hs0
        exact eq_of_peripheralSpectrum_pow_jordan_eq (r := 0) (s := r) (Or.inr hr0)
          fun B hB ↦ by simpa [add_comm] using h B hB
      · have hidem : ∀ {m : ℕ}, m ≠ 0 → ∀ B ∈ rankOneIdempotents X, B ^ m = B := by
          intro m hm B hB
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
          exact hB.1.pow_succ_eq k
        have hdiff0 : ∀ (x : X) (f : StrongDual ℂ X), f x = 1 → f ((A - A') x) = 0 := by
          intro x f hfx
          set B := rankOneOp x f
          have hB : B ∈ rankOneIdempotents X := rankOneOp_mem_rankOneIdempotents_iff.mpr hfx
          have heval : ∀ C : X →L[ℂ] X,
              peripheralSpectrum (B ^ r * C * B ^ s + B ^ s * C * B ^ r) = {2 * f (C x)} := by
            intro C
            rw [hidem hr0 B hB, hidem hs0 B hB]
            have hBAB : B * C * B = rankOneOp (f (C x) • x) f := by
              rw [mul_assoc, mul_rankOneOp, rankOneOp_mul_rankOneOp, rankOneOp_smul_left]
            rw [hBAB, ← rankOneOp_add_left, ← two_smul ℂ, smul_smul, peripheralSpectrum_rankOneOp]
            simp [hfx]
          have heq := h B hB
          rw [heval A, heval A', Set.singleton_eq_singleton_iff] at heq
          simp [mul_left_cancel₀ two_ne_zero heq]
        obtain ⟨c, hc⟩ := exists_smul_eq_of_apply_eq_zero_iff (A := (0 : X →L[ℂ] X))
          (A' := A - A') fun x f hfx ↦ by simpa using hdiff0 x f hfx
        exact sub_eq_zero.mp (by simpa using hc)
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    exact Subsingleton.elim A A'

/-- If `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on nontrivial complex normed spaces has
range containing all rank-`≤ 3` operators of `𝒜₂` and preserves the peripheral spectrum of
`B ^ r A B ^ s + B ^ s A B ^ r` with `(r, s) ≠ (0, 0)`, then `Φ` is injective and `Φ 0 = 0`. -/
theorem injective_and_map_zero_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [Nontrivial X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [Nontrivial X₂]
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
    Function.Injective Φ ∧ Φ 0 = 0 := by
  refine ⟨fun A₁ A₂ hΦ ↦ Subtype.ext ?_, Subtype.ext ?_⟩
  · refine eq_of_peripheralSpectrum_pow_jordan_eq hrs fun B hB ↦ ?_
    let B' : 𝒜₁ := ⟨B, h𝒜₁.mem_of_mem_rankOneIdempotents hB⟩
    have h₁ := (hpres A₁ B').symm
    rw [hΦ] at h₁
    exact h₁.trans (hpres A₂ B')
  · refine eq_of_peripheralSpectrum_pow_jordan_eq hrs fun C hC ↦ ?_
    let C' : 𝒜₂ := ⟨C, h𝒜₂.mem_of_mem_rankOneIdempotents hC⟩
    have hCrank : LinearMap.rank ((C' : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 := by
      change LinearMap.rank (C : X₂ →ₗ[ℂ] X₂) ≤ 3; rw [hC.2]; norm_num
    obtain ⟨B, hB⟩ := hrange C' hCrank
    have h1 := hpres 0 B
    rw [congrArg Subtype.val hB] at h1
    simpa only [ZeroMemClass.coe_zero, mul_zero, zero_mul, add_zero, peripheralSpectrum_zero]
      using h1

/-- If `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on nontrivial complex normed spaces has
range containing all rank-`≤ 3` operators of `𝒜₂` and preserves the peripheral spectrum of a
generalized Jordan product of length `m ≥ 2` associated to `idx`, then `Φ` is injective and
`Φ 0 = 0`. -/
theorem injective_and_map_zero_of_genJordanProd_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [Nontrivial X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [Nontrivial X₂]
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {k m : ℕ} (hm : 2 ≤ m) {idx : Fin m → Fin k} (hidx : IsGenProductWord idx)
    {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ T : Fin k → 𝒜₁,
      peripheralSpectrum (genJordanProd idx (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂))) =
        peripheralSpectrum (genJordanProd idx (fun i ↦ (T i : X₁ →L[ℂ] X₁)))) :
    Function.Injective Φ ∧ Φ 0 = 0 := by
  obtain ⟨_, p, hp⟩ := hidx
  have hrs : (p : ℕ) ≠ 0 ∨ m - 1 - (p : ℕ) ≠ 0 := by
    have := add_sub_add_one_of_fin p; omega
  refine injective_and_map_zero_of_pow_jordan_preserver h𝒜₁ h𝒜₂ hrs hrange fun A B ↦ ?_
  let T : Fin k → 𝒜₁ := fun i ↦ if i = idx p then A else B
  have hT₁ : (fun i ↦ (T i : X₁ →L[ℂ] X₁)) =
      fun i ↦ if i = idx p then (A : X₁ →L[ℂ] X₁) else (B : X₁ →L[ℂ] X₁) := by
    ext i x; by_cases hi : i = idx p <;> simp [T, hi]
  have hT₂ : (fun i ↦ (Φ (T i) : X₂ →L[ℂ] X₂)) =
      fun i ↦ if i = idx p then (Φ A : X₂ →L[ℂ] X₂) else (Φ B : X₂ →L[ℂ] X₂) := by
    ext i x; by_cases hi : i = idx p <;> simp [T, hi]
  have h := hpres T
  rwa [hT₁, hT₂, genJordanProd_subst_unique idx p hp, genJordanProd_subst_unique idx p hp] at h

end Papers.arxiv_1402_0946
