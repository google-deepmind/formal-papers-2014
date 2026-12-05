module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v1,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Weak Symmetry of Types I–III and Weakly `Z`-Symmetric Tensors (`arXiv:1405.2181v1`)

Formalizes the algebraic polarization lemmas, general `(0, k)` weak-symmetry hierarchy (Types I,
II, III), index-symmetry reductions, and `(0, 2)` weak `Z`-symmetry theorems of Section 3
(`main.tex`, lines 325–438) of `arXiv:1405.2181v1` under standard Lean axioms:

- **Source correspondence**:
  - Lemma 3.1 (`main.tex:328-334`):
    `bilinForm_eq_zero_or_covector_eq_zero_of_add`,
    `bilinForm_eq_zero_or_covector_eq_zero_of_cyclic`,
    `finrank_range_bilinForm_le_one_or_covector_eq_zero_of_sub`,
    `covForm02_eq_zero_or_oneForm_eq_zero_of_add`,
    `covForm02_eq_zero_or_oneForm_eq_zero_of_cyclic`,
    `finrank_range_covForm02_le_one_or_oneForm_eq_zero_of_sub`.
  - Definitions 3.1–3.3 & Type I/II/III bridges (`main.tex:370-420`):
    `isWeaklyTSymmetricIIIAt_iff_typeII`, `isTRecurrentAt_iff_covDeriv0k`,
    `exists_isWeaklyTSymmetricIAt_of_typeII`, `exists_isWeaklyTSymmetricIWith_of_typeII`,
    `isWeaklyTSymmetricIIAt_three_iff`, `isWeaklyTSymmetric04At_same_iff_typeIII`,
    `isChakiPseudosymmetricAt_three_iff`, `isWeaklyTSymmetricIIAt_one_iff`,
    `isChakiPseudoZSymmetricAt_iff_chaki`.
  - Theorems 3.4 & 3.5 (`main.tex:421-438`):
    `evalOneForm_eq_of_isWeaklyTSymmetricIIAt_of_skew`,
    `isWeaklyTSymmetricIIAt_pairAvg_of_symm`.
  - Theorem 3.1, Remark 3.1 & Mantica–Suh `(B4)` (`main.tex:343-367`):
    `smoothCovForm_paperRicciCovForm`, `isWeaklyZSymmetricAt_avg_of_symm`,
    `isWeaklyZSymmetricAt_paperRicci_avg`,
    `evalOneForm_eq_of_isWeaklyZSymmetricAt_symm_of_one_lt_rank`,
    `evalOneForm_eq_of_isWeaklyZSymmetricAt_skew`,
    `evalOneForm_eq_of_isWeaklyZSymmetricAt_codazzi`,
    `sum_eq_zero_and_reduced_of_isWeaklyZSymmetricAt_cyclicParallel`,
    `condB4_of_isWeaklyZSymmetricAt_symm`,
    `condB4_paperRicciCovForm_of_weaklyRicciSymmetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Papers.arxiv_1405_2181

/-! ### 1. Bilinear Polarization Lemmas -/

section BilinearPolarization

/-- If a bilinear form `Z` and a linear form `θ` on a real module satisfy
`θ(X₁) Z(X₂, X₃) + θ(X₂) Z(X₁, X₃) = 0` for all `X₁, X₂, X₃`, then `Z = 0` or `θ = 0`. -/
theorem bilinForm_eq_zero_or_covector_eq_zero_of_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Z : BilinForm ℝ V} {θ : V →ₗ[ℝ] ℝ}
    (h : ∀ X₁ X₂ X₃ : V, θ X₁ * Z X₂ X₃ + θ X₂ * Z X₁ X₃ = 0) :
    Z = 0 ∨ θ = 0 := by
  rw [or_iff_not_imp_right]
  intro hθ
  have ⟨u, hu⟩ : ∃ u : V, θ u ≠ 0 := by
    by_contra! hall; exact hθ (LinearMap.ext hall)
  have huZ (X₃ : V) : Z u X₃ = 0 := by
    have h2 : (2 * θ u) * Z u X₃ = 0 := by have := h u u X₃; linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hu)
  ext X₂ X₃
  have h1 := h u X₂ X₃
  rw [huZ X₃, mul_zero, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hu

/-- If a symmetric bilinear form `Z` and a linear form `θ` on a real module satisfy
`θ(X₁) Z(X₂, X₃) + θ(X₂) Z(X₃, X₁) + θ(X₃) Z(X₁, X₂) = 0` for all `X₁, X₂, X₃`, then
`Z = 0` or `θ = 0`. -/
theorem bilinForm_eq_zero_or_covector_eq_zero_of_cyclic {V : Type*} [AddCommGroup V]
    [Module ℝ V] {Z : BilinForm ℝ V} (hZ : Z.IsSymm) {θ : V →ₗ[ℝ] ℝ}
    (h : ∀ X₁ X₂ X₃ : V, θ X₁ * Z X₂ X₃ + θ X₂ * Z X₃ X₁ + θ X₃ * Z X₁ X₂ = 0) :
    Z = 0 ∨ θ = 0 := by
  rw [or_iff_not_imp_right]
  intro hθ
  have ⟨u, hu⟩ : ∃ u : V, θ u ≠ 0 := by
    by_contra! hall; exact hθ (LinearMap.ext hall)
  have huu : Z u u = 0 := by
    have h3 : (3 * θ u) * Z u u = 0 := by have := h u u u; linarith
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hu)
  have huw (w : V) : Z u w = 0 := by
    have h1 := h u u w
    rw [hZ.eq w u, huu, mul_zero, add_zero] at h1
    have h2 : (2 * θ u) * Z u w = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hu)
  ext X₂ X₃
  have h1 := h u X₂ X₃
  rw [hZ.eq X₃ u, huw X₃, huw X₂, mul_zero, mul_zero, add_zero, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hu

/-- If a symmetric bilinear form `Z` and a linear form `θ` on a real vector space satisfy
`θ(X₁) Z(X₂, X₃) - θ(X₂) Z(X₁, X₃) = 0` for all `X₁, X₂, X₃`, then the rank of `Z` is at most `1`
or `θ = 0`. -/
theorem finrank_range_bilinForm_le_one_or_covector_eq_zero_of_sub {V : Type*} [AddCommGroup V]
    [Module ℝ V] {Z : BilinForm ℝ V} (hZ : Z.IsSymm) {θ : V →ₗ[ℝ] ℝ}
    (h : ∀ X₁ X₂ X₃ : V, θ X₁ * Z X₂ X₃ - θ X₂ * Z X₁ X₃ = 0) :
    Module.finrank ℝ (LinearMap.range Z) ≤ 1 ∨ θ = 0 := by
  classical
  rw [or_iff_not_imp_right]
  intro hθ
  have ⟨u, hu⟩ : ∃ u : V, θ u ≠ 0 := by
    by_contra! hall; exact hθ (LinearMap.ext hall)
  have hspan : LinearMap.range Z ≤ Submodule.span ℝ {θ} := by
    rintro _ ⟨X₂, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(Z u u / (θ u * θ u)) * θ X₂, ?_⟩
    ext X₃
    have h1 : θ u * Z X₂ X₃ = θ X₂ * Z u X₃ := sub_eq_zero.mp (h u X₂ X₃)
    have h2 : θ u * Z X₃ u = θ X₃ * Z u u := sub_eq_zero.mp (h u X₃ u)
    rw [hZ.eq X₃ u] at h2
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hu2 : θ u * θ u ≠ 0 := mul_ne_zero hu hu
    have hcalc : (θ u * θ u) * ((Z u u / (θ u * θ u) * θ X₂) * θ X₃) = (θ u * θ u) * Z X₂ X₃ := by
      calc (θ u * θ u) * ((Z u u / (θ u * θ u) * θ X₂) * θ X₃)
          = ((θ u * θ u) * (Z u u / (θ u * θ u))) * (θ X₂ * θ X₃) := by ring
        _ = Z u u * (θ X₂ * θ X₃) := by rw [mul_div_cancel₀ _ hu2]
        _ = θ X₂ * (θ X₃ * Z u u) := by ring
        _ = θ X₂ * (θ u * Z u X₃) := by rw [← h2]
        _ = θ u * (θ X₂ * Z u X₃) := by ring
        _ = θ u * (θ u * Z X₂ X₃) := by rw [← h1]
        _ = (θ u * θ u) * Z X₂ X₃ := by ring
    exact (mul_right_inj' hu2).mp hcalc
  exact (Submodule.finrank_mono hspan).trans
    ((finrank_span_le_card ({θ} : Set (V →ₗ[ℝ] ℝ))).trans (by simp))

section ManifoldPolarization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem covForm02_eq_zero_iff_mlToBilin_eq_zero {x : M} (Z : CovForm I M 1 x) :
    Z = 0 ↔ mlToBilin (toMultilinear I M 1 Z) = 0 := by
  constructor
  · rintro rfl; ext u v; simp [mlToBilin_apply, toMultilinear_apply, evalCov_zero_tensor]
  · intro h0
    refine covForm_ext I M 1 fun w ↦ ?_
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, evalCov_zero_tensor, ← toMultilinear_apply, ← mlToBilin_apply, h0]; rfl

private theorem toLinearMap_oneFormToCovForm_apply (θ : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    (oneFormToCovForm θ x).toLinearMap u = evalOneForm θ x u := by
  rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def]

private theorem evalOneForm_eq_zero_iff_toLinearMap_eq_zero (θ : SmoothForm I M ℝ 1) (x : M) :
    evalOneForm θ x = 0 ↔ (oneFormToCovForm θ x).toLinearMap = 0 :=
  ⟨fun h ↦ LinearMap.ext fun u ↦ by
    rw [toLinearMap_oneFormToCovForm_apply, LinearMap.zero_apply]; exact congrFun h u,
   fun h ↦ funext fun u ↦ by
    rw [← toLinearMap_oneFormToCovForm_apply, Pi.zero_apply]; exact LinearMap.congr_fun h u⟩

/-- Pointwise manifold form of the skew-additive polarization identity for a `(0, 2)`-tensor
`Z` and smooth `1`-form `θ`. -/
theorem covForm02_eq_zero_or_oneForm_eq_zero_of_add
    (Z : Π x : M, CovForm I M 1 x) (θ : SmoothForm I M ℝ 1) (x : M)
    (h : ∀ X₁ X₂ X₃ : TangentSpace I x,
      evalOneForm θ x X₁ * evalCov I M 1 (Z x) ![X₂, X₃] +
        evalOneForm θ x X₂ * evalCov I M 1 (Z x) ![X₁, X₃] = 0) :
    Z x = 0 ∨ evalOneForm θ x = 0 := by
  rw [covForm02_eq_zero_iff_mlToBilin_eq_zero, evalOneForm_eq_zero_iff_toLinearMap_eq_zero]
  refine bilinForm_eq_zero_or_covector_eq_zero_of_add fun X₁ X₂ X₃ ↦ ?_
  simpa only [toLinearMap_oneFormToCovForm_apply, mlToBilin_apply, toMultilinear_apply]
    using h X₁ X₂ X₃

/-- Pointwise manifold form of the cyclic polarization identity for a symmetric `(0, 2)`-tensor
`Z` and smooth `1`-form `θ`. -/
theorem covForm02_eq_zero_or_oneForm_eq_zero_of_cyclic
    (Z : Π x : M, CovForm I M 1 x) (θ : SmoothForm I M ℝ 1) (x : M)
    (hZ : ∀ u v : TangentSpace I x, evalCov I M 1 (Z x) ![u, v] = evalCov I M 1 (Z x) ![v, u])
    (h : ∀ X₁ X₂ X₃ : TangentSpace I x,
      evalOneForm θ x X₁ * evalCov I M 1 (Z x) ![X₂, X₃] +
        evalOneForm θ x X₂ * evalCov I M 1 (Z x) ![X₃, X₁] +
        evalOneForm θ x X₃ * evalCov I M 1 (Z x) ![X₁, X₂] = 0) :
    Z x = 0 ∨ evalOneForm θ x = 0 := by
  rw [covForm02_eq_zero_iff_mlToBilin_eq_zero, evalOneForm_eq_zero_iff_toLinearMap_eq_zero]
  have hsym : (mlToBilin (toMultilinear I M 1 (Z x))).IsSymm :=
    ⟨fun u v ↦ by simpa only [mlToBilin_apply, toMultilinear_apply] using hZ u v⟩
  refine bilinForm_eq_zero_or_covector_eq_zero_of_cyclic hsym fun X₁ X₂ X₃ ↦ ?_
  simpa only [toLinearMap_oneFormToCovForm_apply, mlToBilin_apply, toMultilinear_apply]
    using h X₁ X₂ X₃

/-- Pointwise manifold form of the rank-one dichotomy for a symmetric `(0, 2)`-tensor `Z` and
smooth `1`-form `θ` satisfying `θ(X₁) Z(X₂, X₃) - θ(X₂) Z(X₁, X₃) = 0`. -/
theorem finrank_range_covForm02_le_one_or_oneForm_eq_zero_of_sub
    (Z : Π x : M, CovForm I M 1 x) (θ : SmoothForm I M ℝ 1) (x : M)
    (hZ : ∀ u v : TangentSpace I x, evalCov I M 1 (Z x) ![u, v] = evalCov I M 1 (Z x) ![v, u])
    (h : ∀ X₁ X₂ X₃ : TangentSpace I x,
      evalOneForm θ x X₁ * evalCov I M 1 (Z x) ![X₂, X₃] -
        evalOneForm θ x X₂ * evalCov I M 1 (Z x) ![X₁, X₃] = 0) :
    Module.finrank ℝ (LinearMap.range (mlToBilin (toMultilinear I M 1 (Z x)))) ≤ 1 ∨
      evalOneForm θ x = 0 := by
  rw [evalOneForm_eq_zero_iff_toLinearMap_eq_zero]
  have hsym : (mlToBilin (toMultilinear I M 1 (Z x))).IsSymm :=
    ⟨fun u v ↦ by simpa only [mlToBilin_apply, toMultilinear_apply] using hZ u v⟩
  refine finrank_range_bilinForm_le_one_or_covector_eq_zero_of_sub hsym fun X₁ X₂ X₃ ↦ ?_
  simpa only [toLinearMap_oneFormToCovForm_apply, mlToBilin_apply, toMultilinear_apply]
    using h X₁ X₂ X₃

end ManifoldPolarization

end BilinearPolarization

/-! ### 2. Covariant Derivative Index-Symmetry Helpers -/

section CovDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem update_comp_perm {α : Type*} {n : ℕ} (w : Fin n → α)
    (σ : Equiv.Perm (Fin n)) (s : Fin n) (u : α) :
    Function.update (w ∘ σ) s u = Function.update w (σ s) u ∘ σ := by
  ext j
  by_cases hj : j = s
  · subst hj; simp only [Function.comp_apply, Function.update_self]
  · simp only [Function.comp_apply, Function.update_of_ne hj,
      Function.update_of_ne (fun h ↦ hj (σ.injective h))]

/-- Permuting the slots of a smooth covariant tensor by a symmetry `σ` commutes with
`covDeriv0k`. -/
theorem covDeriv0k_comp_perm_symm [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : ℕ) {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    (σ : Equiv.Perm (Fin (p + 1)))
    (hsym : ∀ (y : M) (v : Fin (p + 1) → TangentSpace I y),
      evalCov I M p (T y) (v ∘ σ) = evalCov I M p (T y) v)
    (x : M) (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    covDeriv0k cov p T x X (w ∘ σ) = covDeriv0k cov p T x X w := by
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w i)
  have hT_md := ((smoothCovForm_def p T).mp hT x).mdifferentiableAt (by simp)
  have hW_md (i : Fin (p + 1)) := (hW i x).mdifferentiableAt (by simp)
  have hW_eq : (fun i ↦ W i x) = w := funext hWx
  have hWσ_eq : (fun i ↦ W (σ i) x) = w ∘ σ := funext fun i ↦ hWx (σ i)
  rw [covDeriv0k_def, covDeriv0k_def, ← hWσ_eq, ← hW_eq,
    evalCov_covFormConnOfCov I M cov p hT_md (fun i ↦ hW_md (σ i)) X,
    evalCov_covFormConnOfCov I M cov p hT_md hW_md X]
  rw [show (fun y ↦ evalCov I M p (T y) (fun i ↦ W (σ i) y)) =
    fun y ↦ evalCov I M p (T y) (fun i ↦ W i y) from funext fun y ↦ hsym y (fun i ↦ W i y)]
  congr 1
  rw [hWσ_eq, hW_eq, show (∑ s : Fin (p + 1),
      evalCov I M p (T x) (Function.update (w ∘ σ) s (cov (W (σ s)) x X))) =
    ∑ s : Fin (p + 1), evalCov I M p (T x) (Function.update w (σ s) (cov (W (σ s)) x X)) from
      Finset.sum_congr rfl fun s _ ↦ by rw [update_comp_perm, hsym]]
  exact Equiv.sum_comp σ fun r ↦ evalCov I M p (T x) (Function.update w r (cov (W r) x X))

private theorem covDeriv0k_comp_perm_skew [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : ℕ) {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    (σ : Equiv.Perm (Fin (p + 1)))
    (hskew : ∀ (y : M) (v : Fin (p + 1) → TangentSpace I y),
      evalCov I M p (T y) (v ∘ σ) = -evalCov I M p (T y) v)
    (x : M) (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    covDeriv0k cov p T x X (w ∘ σ) = -covDeriv0k cov p T x X w := by
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w i)
  have hT_md := ((smoothCovForm_def p T).mp hT x).mdifferentiableAt (by simp)
  have hW_md (i : Fin (p + 1)) := (hW i x).mdifferentiableAt (by simp)
  have hW_eq : (fun i ↦ W i x) = w := funext hWx
  have hWσ_eq : (fun i ↦ W (σ i) x) = w ∘ σ := funext fun i ↦ hWx (σ i)
  rw [covDeriv0k_def, covDeriv0k_def, ← hWσ_eq, ← hW_eq,
    evalCov_covFormConnOfCov I M cov p hT_md (fun i ↦ hW_md (σ i)) X,
    evalCov_covFormConnOfCov I M cov p hT_md hW_md X]
  have hf_md := (((smoothCovForm_iff p T).mp hT W hW) x).mdifferentiableAt (by simp)
  have hmderiv : mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W (σ i) y)) x X =
      -mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x X := by
    rw [show (fun y ↦ evalCov I M p (T y) (fun i ↦ W (σ i) y)) =
        -(fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) from
          funext fun y ↦ hskew y (fun i ↦ W i y),
      mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      hf_md.hasMFDerivAt.neg.mfderiv]; rfl
  have hsum : ∑ s : Fin (p + 1),
        evalCov I M p (T x) (Function.update (w ∘ σ) s (cov (W (σ s)) x X)) =
      -∑ r : Fin (p + 1),
        evalCov I M p (T x) (Function.update w r (cov (W r) x X)) := by
    calc ∑ s : Fin (p + 1), evalCov I M p (T x) (Function.update (w ∘ σ) s (cov (W (σ s)) x X))
        = ∑ s : Fin (p + 1), (-evalCov I M p (T x) (Function.update w (σ s) (cov (W (σ s)) x X))) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [update_comp_perm, hskew]
      _ = -∑ s : Fin (p + 1), evalCov I M p (T x) (Function.update w (σ s) (cov (W (σ s)) x X)) :=
            by simp only [Finset.sum_neg_distrib]
      _ = -∑ r : Fin (p + 1), evalCov I M p (T x) (Function.update w r (cov (W r) x X)) := by
            rw [Equiv.sum_comp σ fun r ↦
              evalCov I M p (T x) (Function.update w r (cov (W r) x X))]
  rw [hmderiv, hWσ_eq, hW_eq, hsum]; ring

end CovDerivHelpers

/-! ### 3. Weak Symmetry of Types I, II, III and Index-Symmetry Reductions -/

section TypesI_II_III

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Weak `T`-symmetry of Type III at `x` with `1`-forms `(α, π)` is equivalent to weak
`T`-symmetry of Type II at `x` with `α` and constant slot `1`-form `π`. -/
theorem isWeaklyTSymmetricIIIAt_iff_typeII (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α piForm : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIIIAt cov p T α piForm x ↔
      IsWeaklyTSymmetricIIAt cov p T α (fun _ ↦ piForm) x := by
  rw [isWeaklyTSymmetricIIIAt_iff, isWeaklyTSymmetricIIAt_iff]
  refine forall_congr' fun X ↦ forall_congr' fun w ↦ ?_
  simp only [covectorActML_apply, toLinearMap_oneFormToCovForm_apply, toMultilinear_apply,
    sub_neg_eq_add]

/-- Component characterization of `T`-recurrence at `x` (`π = 0` in Type-III weak symmetry):
`(∇_X T)(X₁, …, X_{p+1}) = α(X) T(X₁, …, X_{p+1})`. -/
theorem isTRecurrentAt_iff_covDeriv0k (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (x : M) :
    IsTRecurrentAt cov p T α x ↔
      ∀ (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
        covDeriv0k cov p T x X w = evalOneForm α x X * evalCov I M p (T x) w := by
  rw [isTRecurrentAt_iff, isWeaklyTSymmetricIIIAt_iff_typeII, isWeaklyTSymmetricIIAt_iff]
  refine forall_congr' fun X ↦ forall_congr' fun w ↦ ?_
  simp only [evalOneForm_zero, zero_mul, Finset.sum_const_zero, add_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private def typeIIToTypeIForms (p : ℕ) (α : SmoothForm I M ℝ 1)
    (piForms : Fin (p + 1) → SmoothForm I M ℝ 1) :
    Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1 := by
  classical
  exact fun σ ↦
    if σ = 1 then α
    else if hσ : ∃ i : Fin (p + 1), σ = Equiv.swap 0 i.succ then piForms hσ.choose
    else 0

private theorem isWeaklyTSymmetricIAt_typeIIToTypeIForms (p : ℕ) (T : Π x : M, CovForm I M p x)
    {α : SmoothForm I M ℝ 1} {piForms : Fin (p + 1) → SmoothForm I M ℝ 1} {x : M}
    (h : IsWeaklyTSymmetricIIAt cov p T α piForms x) :
    IsWeaklyTSymmetricIAt cov p T (typeIIToTypeIForms p α piForms) x := by
  classical
  rw [isWeaklyTSymmetricIIAt_iff] at h
  rw [isWeaklyTSymmetricIAt_iff]
  intro X
  rw [h (X 0) (Fin.tail X)]
  let emb : Fin (p + 1) ↪ Equiv.Perm (Fin (p + 2)) :=
    ⟨fun i ↦ Equiv.swap 0 i.succ, fun i j hij ↦
      Fin.succ_inj.mp (by simpa using Equiv.Perm.ext_iff.mp hij 0)⟩
  have h_emb_apply (i : Fin (p + 1)) : emb i = Equiv.swap 0 i.succ := rfl
  have h1_not_mem : (1 : Equiv.Perm (Fin (p + 2))) ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := Equiv.Perm.ext_iff.mp hi 0
    rw [h_emb_apply, Equiv.swap_apply_left, Equiv.Perm.one_apply] at h0
    exact Fin.succ_ne_zero i h0
  let S : Finset (Equiv.Perm (Fin (p + 2))) := insert 1 (Finset.univ.map emb)
  have hzero (σ : Equiv.Perm (Fin (p + 2))) (hσ : σ ∉ S) :
      evalOneForm (typeIIToTypeIForms p α piForms σ) x (X (σ 0)) *
        evalCov I M p (T x) (fun j ↦ X (σ j.succ)) = 0 := by
    have hne1 : σ ≠ 1 := fun e ↦ hσ (e ▸ Finset.mem_insert_self 1 _)
    have hne_sw : ¬∃ i : Fin (p + 1), σ = Equiv.swap 0 i.succ := fun ⟨i, e⟩ ↦
      hσ (e ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    simp [typeIIToTypeIForms, hne1, hne_sw]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ ↦ hzero σ hσ),
    Finset.sum_insert h1_not_mem, Finset.sum_map]
  have hhead :
      evalOneForm (typeIIToTypeIForms p α piForms 1) x
          (X ((1 : Equiv.Perm (Fin (p + 2))) 0)) *
        evalCov I M p (T x) (fun j ↦ X ((1 : Equiv.Perm (Fin (p + 2))) j.succ)) =
      evalOneForm α x (X 0) * evalCov I M p (T x) (Fin.tail X) := by
    have h1 : typeIIToTypeIForms p α piForms 1 = α := by simp [typeIIToTypeIForms]
    rw [h1]; rfl
  rw [hhead]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne1 : emb i ≠ 1 := fun e ↦ h1_not_mem (e ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hex : ∃ j : Fin (p + 1), emb i = Equiv.swap 0 j.succ := ⟨i, rfl⟩
  have hαI : typeIIToTypeIForms p α piForms (emb i) = piForms i := by
    simp only [typeIIToTypeIForms, hne1, ↓reduceIte, hex, ↓reduceDIte,
      show hex.choose = i from emb.injective hex.choose_spec.symm]
  have harg_tail : (fun j : Fin (p + 1) ↦ X (emb i j.succ)) =
      Function.update (Fin.tail X) i (X 0) := by
    ext j
    rw [h_emb_apply]
    by_cases hj : j = i
    · subst hj
      rw [Equiv.swap_apply_right, Function.update_self]
    · rw [Function.update_of_ne hj, Fin.tail,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (fun e ↦ hj (Fin.succ_inj.mp e))]
  rw [hαI, harg_tail, h_emb_apply, Equiv.swap_apply_left]
  rfl

/-- Every `(0, p + 1)`-tensor field that is weakly `T`-symmetric of Type II at `x` is also
weakly `T`-symmetric of Type I at `x`. -/
theorem exists_isWeaklyTSymmetricIAt_of_typeII (p : ℕ) (T : Π x : M, CovForm I M p x)
    {α : SmoothForm I M ℝ 1} {piForms : Fin (p + 1) → SmoothForm I M ℝ 1} {x : M}
    (h : IsWeaklyTSymmetricIIAt cov p T α piForms x) :
    ∃ αI : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1,
      IsWeaklyTSymmetricIAt cov p T αI x :=
  ⟨typeIIToTypeIForms p α piForms, isWeaklyTSymmetricIAt_typeIIToTypeIForms cov p T h⟩

/-- Global version: if `T` is weakly `T`-symmetric of Type II on `M`, then `T` is globally
weakly `T`-symmetric of Type I on `M`. -/
theorem exists_isWeaklyTSymmetricIWith_of_typeII (p : ℕ) (T : Π x : M, CovForm I M p x)
    {α : SmoothForm I M ℝ 1} {piForms : Fin (p + 1) → SmoothForm I M ℝ 1}
    (h : IsWeaklyTSymmetricIIWith cov p T α piForms) :
    ∃ αI : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1,
      IsWeaklyTSymmetricIWith cov p T αI := by
  rw [isWeaklyTSymmetricIIWith_iff] at h
  exact ⟨typeIIToTypeIForms p α piForms,
    (isWeaklyTSymmetricIWith_iff cov p T _).mpr fun x ↦
      isWeaklyTSymmetricIAt_typeIIToTypeIForms cov p T (h x)⟩

/-- Equivalence between Type-II weak symmetry at rank `p = 3` (`(0, 4)`-tensors) and the
Tamássy–Binh five-form equation `IsWeaklyTSymmetric04At`. -/
theorem isWeaklyTSymmetricIIAt_three_iff (T : Π x : M, CovForm I M 3 x)
    (α β bβ γ bγ : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIIAt cov 3 T α ![β, bβ, γ, bγ] x ↔
      IsWeaklyTSymmetric04At cov T α β bβ γ bγ x := by
  rw [isWeaklyTSymmetricIIAt_iff, isWeaklyTSymmetric04At_iff]
  constructor
  · intro h X X₁ X₂ X₃ X₄
    have hw := h X ![X₁, X₂, X₃, X₄]
    rw [Fin.sum_univ_four] at hw
    have hu0 : Function.update ![X₁, X₂, X₃, X₄] 0 X = ![X, X₂, X₃, X₄] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![X₁, X₂, X₃, X₄] 1 X = ![X₁, X, X₃, X₄] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![X₁, X₂, X₃, X₄] 2 X = ![X₁, X₂, X, X₄] := by
      ext i; fin_cases i <;> rfl
    have hu3 : Function.update ![X₁, X₂, X₃, X₄] 3 X = ![X₁, X₂, X₃, X] := by
      ext i; fin_cases i <;> rfl
    rw [hu0, hu1, hu2, hu3] at hw
    simpa [add_assoc] using hw
  · intro h X w
    have hw : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
    have hcov : covDeriv0k cov 3 T x X w = covDeriv0k cov 3 T x X ![w 0, w 1, w 2, w 3] :=
      congrArg _ hw
    have hev : evalCov I M 3 (T x) w = evalCov I M 3 (T x) ![w 0, w 1, w 2, w 3] :=
      congrArg _ hw
    have hu0 : Function.update w 0 X = ![X, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
    have hu1 : Function.update w 1 X = ![w 0, X, w 2, w 3] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update w 2 X = ![w 0, w 1, X, w 3] := by ext i; fin_cases i <;> rfl
    have hu3 : Function.update w 3 X = ![w 0, w 1, w 2, X] := by ext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_four, hcov, hev, hu0, hu1, hu2, hu3]
    simpa [add_assoc] using h X (w 0) (w 1) (w 2) (w 3)

/-- Equivalence between `IsWeaklyTSymmetric04At` with equal slot forms `(α, σ, σ, σ, σ)` and
Type-III weak symmetry `IsWeaklyTSymmetricIIIAt cov 3 T α σ x`. -/
theorem isWeaklyTSymmetric04At_same_iff_typeIII (T : Π x : M, CovForm I M 3 x)
    (α σ : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetric04At cov T α σ σ σ σ x ↔
      IsWeaklyTSymmetricIIIAt cov 3 T α σ x := by
  have hfun : (fun _ : Fin 4 ↦ σ) = ![σ, σ, σ, σ] := by ext i; fin_cases i <;> rfl
  rw [isWeaklyTSymmetricIIIAt_iff_typeII, hfun, isWeaklyTSymmetricIIAt_three_iff]

/-- Equivalence between `IsChakiPseudosymmetricAt` at rank `p = 3` and the `(0, 4)` Chaki
equation `IsWeaklyTSymmetric04At cov T ((2 : ℝ) • φ) φ φ φ φ x`. -/
theorem isChakiPseudosymmetricAt_three_iff (T : Π x : M, CovForm I M 3 x)
    (φ : SmoothForm I M ℝ 1) (x : M) :
    IsChakiPseudosymmetricAt cov 3 T φ x ↔
      IsWeaklyTSymmetric04At cov T ((2 : ℝ) • φ) φ φ φ φ x := by
  rw [isChakiPseudosymmetricAt_iff, isWeaklyTSymmetric04At_same_iff_typeIII]

/-- Equivalence between Type-II weak symmetry at rank `p = 1` (`(0, 2)`-tensors) and
`IsWeaklyZSymmetricAt`. -/
theorem isWeaklyTSymmetricIIAt_one_iff (Z : Π x : M, CovForm I M 1 x)
    (δ η lmd : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIIAt cov 1 Z δ ![η, lmd] x ↔
      IsWeaklyZSymmetricAt cov Z δ η lmd x := by
  rw [isWeaklyTSymmetricIIAt_iff, isWeaklyZSymmetricAt_iff]
  constructor
  · intro h X X₁ X₂
    have hw := h X ![X₁, X₂]
    rw [Fin.sum_univ_two] at hw
    have hu0 : Function.update ![X₁, X₂] 0 X = ![X, X₂] := by ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![X₁, X₂] 1 X = ![X₁, X] := by ext i; fin_cases i <;> rfl
    rw [hu0, hu1] at hw
    simpa [add_assoc] using hw
  · intro h X w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    have hcov : covDeriv0k cov 1 Z x X w = covDeriv0k cov 1 Z x X ![w 0, w 1] := congrArg _ hw
    have hev : evalCov I M 1 (Z x) w = evalCov I M 1 (Z x) ![w 0, w 1] := congrArg _ hw
    have hu0 : Function.update w 0 X = ![X, w 1] := by ext i; fin_cases i <;> rfl
    have hu1 : Function.update w 1 X = ![w 0, X] := by ext i; fin_cases i <;> rfl
    rw [Fin.sum_univ_two, hcov, hev, hu0, hu1]
    simpa [add_assoc] using h X (w 0) (w 1)

/-- Equivalence between `IsChakiPseudoZSymmetricAt` and `IsChakiPseudosymmetricAt cov 1`. -/
theorem isChakiPseudoZSymmetricAt_iff_chaki (Z : Π x : M, CovForm I M 1 x)
    (ψ : SmoothForm I M ℝ 1) (x : M) :
    IsChakiPseudoZSymmetricAt cov Z ψ x ↔ IsChakiPseudosymmetricAt cov 1 Z ψ x := by
  have hfun : (fun _ : Fin 2 ↦ ψ) = ![ψ, ψ] := by ext i; fin_cases i <;> rfl
  rw [isChakiPseudosymmetricAt_iff, isWeaklyTSymmetricIIIAt_iff_typeII, hfun,
    isWeaklyTSymmetricIIAt_one_iff, isChakiPseudoZSymmetricAt_iff]

/-- If a smooth `(0, p + 1)`-tensor `T` is skew-symmetric in distinct indices `i ≠ j` and
weakly `T`-symmetric of Type II at a point `x` where `T x ≠ 0`, then the `i`-th and `j`-th
associated `1`-forms agree at `x`. -/
theorem evalOneForm_eq_of_isWeaklyTSymmetricIIAt_of_skew [T2Space M]
    (p : ℕ) {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {i j : Fin (p + 1)} (hij : i ≠ j)
    (hskew : ∀ (y : M) (v : Fin (p + 1) → TangentSpace I y),
      evalCov I M p (T y) (v ∘ Equiv.swap i j) = -evalCov I M p (T y) v)
    {α : SmoothForm I M ℝ 1} {piForms : Fin (p + 1) → SmoothForm I M ℝ 1} {x : M}
    (hTx : T x ≠ 0) (hw : IsWeaklyTSymmetricIIAt cov p T α piForms x) :
    evalOneForm (piForms i) x = evalOneForm (piForms j) x := by
  classical
  rw [isWeaklyTSymmetricIIAt_iff] at hw
  have ⟨w₀, hw₀⟩ : ∃ w₀ : Fin (p + 1) → TangentSpace I x, evalCov I M p (T x) w₀ ≠ 0 := by
    by_contra! hall
    exact hTx (covForm_ext I M p fun v ↦ (hall v).trans (evalCov_zero_tensor I M p v).symm)
  by_contra hne
  have ⟨u, hu⟩ : ∃ u : TangentSpace I x,
      evalOneForm (piForms i) x u - evalOneForm (piForms j) x u ≠ 0 := by
    by_contra! hall; exact hne (funext fun v ↦ sub_eq_zero.mp (hall v))
  have hpair (a b X : TangentSpace I x) :
      (evalOneForm (piForms i) x a - evalOneForm (piForms j) x a) *
          evalCov I M p (T x) (Function.update (Function.update w₀ i X) j b) +
        (evalOneForm (piForms i) x b - evalOneForm (piForms j) x b) *
          evalCov I M p (T x) (Function.update (Function.update w₀ i X) j a) = 0 := by
    let w := Function.update (Function.update w₀ i a) j b
    have hsum_deriv :
        covDeriv0k cov p T x X w + covDeriv0k cov p T x X (w ∘ Equiv.swap i j) = 0 := by
      rw [covDeriv0k_comp_perm_skew cov p hT (Equiv.swap i j) hskew x X w]; ring
    rw [hw X w, hw X (w ∘ Equiv.swap i j), hskew x w] at hsum_deriv
    let pairSet : Finset (Fin (p + 1)) := {i, j}
    have hsub : pairSet ⊆ Finset.univ := Finset.subset_univ _
    have hrest :
        ∑ s ∈ Finset.univ \ pairSet,
          (evalOneForm (piForms s) x (w s) * evalCov I M p (T x) (Function.update w s X) +
            evalOneForm (piForms s) x ((w ∘ Equiv.swap i j) s) *
              evalCov I M p (T x) (Function.update (w ∘ Equiv.swap i j) s X)) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hs
      have hsws : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hs.1 hs.2
      rw [Function.comp_apply, hsws, update_comp_perm, hsws, hskew x]; ring
    rw [(Finset.sum_sdiff hsub (f := fun s ↦ evalOneForm (piForms s) x (w s) *
          evalCov I M p (T x) (Function.update w s X))).symm,
        (Finset.sum_sdiff hsub (f := fun s ↦ evalOneForm (piForms s) x ((w ∘ Equiv.swap i j) s) *
          evalCov I M p (T x) (Function.update (w ∘ Equiv.swap i j) s X))).symm] at hsum_deriv
    have hpair_sum :
        (∑ s ∈ pairSet,
          evalOneForm (piForms s) x (w s) * evalCov I M p (T x) (Function.update w s X)) +
        (∑ s ∈ pairSet,
          evalOneForm (piForms s) x ((w ∘ Equiv.swap i j) s) *
            evalCov I M p (T x) (Function.update (w ∘ Equiv.swap i j) s X)) = 0 := by
      have hadd := Finset.sum_add_distrib (s := Finset.univ \ pairSet)
        (f := fun s ↦ evalOneForm (piForms s) x (w s) *
          evalCov I M p (T x) (Function.update w s X))
        (g := fun s ↦ evalOneForm (piForms s) x ((w ∘ Equiv.swap i j) s) *
          evalCov I M p (T x) (Function.update (w ∘ Equiv.swap i j) s X))
      linarith
    simp only [pairSet, Finset.sum_pair hij] at hpair_sum
    have hwi : w i = a := by simp [w, Function.update_of_ne hij]
    have hwj : w j = b := by simp [w]
    have hupd_wi : Function.update w i X = Function.update (Function.update w₀ i X) j b := by
      dsimp only [w]
      rw [Function.update_comm hij a b w₀, Function.update_idem]
      exact Function.update_comm hij.symm b X w₀
    have hswap_wj : Function.update (Function.update w₀ i a) j X =
        Function.update (Function.update w₀ i X) j a ∘ Equiv.swap i j := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Function.update_of_ne hij]
        · simp [Function.update_of_ne hki, Function.update_of_ne hkj,
            Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [hwi, hwj, show (w ∘ Equiv.swap i j) i = b by simp [hwj],
      show (w ∘ Equiv.swap i j) j = a by simp [hwi],
      show Function.update (w ∘ Equiv.swap i j) i X = Function.update w j X ∘ Equiv.swap i j by
        rw [update_comp_perm, Equiv.swap_apply_left],
      show Function.update (w ∘ Equiv.swap i j) j X = Function.update w i X ∘ Equiv.swap i j by
        rw [update_comp_perm, Equiv.swap_apply_right],
      hskew x, hskew x, hupd_wi, show Function.update w j X =
        Function.update (Function.update w₀ i a) j X by simp [w],
      hswap_wj, hskew x] at hpair_sum
    linarith
  have huu : evalCov I M p (T x) (Function.update (Function.update w₀ i (w₀ i)) j u) = 0 := by
    have h2 : (2 * (evalOneForm (piForms i) x u - evalOneForm (piForms j) x u)) *
        evalCov I M p (T x) (Function.update (Function.update w₀ i (w₀ i)) j u) = 0 := by
      have := hpair u u (w₀ i); linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hu)
  have huv := hpair u (w₀ j) (w₀ i)
  rw [huu, mul_zero, add_zero, show Function.update (Function.update w₀ i (w₀ i)) j (w₀ j) = w₀ by
    simp] at huv
  exact hw₀ ((mul_eq_zero.mp huv).resolve_left hu)

/-- If a smooth `(0, p + 1)`-tensor `T` is invariant under an involutive index permutation `τ`
(`τ * τ = 1`) and is weakly `T`-symmetric of Type II at `x` with forms `(α, piForms)`, then it is
also weakly `T`-symmetric of Type II at `x` with pairwise-averaged forms
`i ↦ (1 / 2) • (piForms i + piForms (τ i))`. -/
theorem isWeaklyTSymmetricIIAt_pairAvg_of_symm [T2Space M]
    (p : ℕ) {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    (τ : Equiv.Perm (Fin (p + 1))) (hτ : ∀ i, τ (τ i) = i)
    (hsym : ∀ (y : M) (v : Fin (p + 1) → TangentSpace I y),
      evalCov I M p (T y) (v ∘ τ) = evalCov I M p (T y) v)
    {α : SmoothForm I M ℝ 1} {piForms : Fin (p + 1) → SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetricIIAt cov p T α piForms x) :
    IsWeaklyTSymmetricIIAt cov p T α
      (fun i ↦ (1 / 2 : ℝ) • (piForms i + piForms (τ i))) x := by
  rw [isWeaklyTSymmetricIIAt_iff] at hw ⊢
  intro X w
  have h1 := hw X w
  have h2 := hw X (w ∘ τ)
  rw [covDeriv0k_comp_perm_symm cov p hT τ hsym x X w, hsym x w] at h2
  have hsum_τ :
      ∑ i : Fin (p + 1),
        evalOneForm (piForms i) x ((w ∘ τ) i) *
          evalCov I M p (T x) (Function.update (w ∘ τ) i X) =
      ∑ j : Fin (p + 1),
        evalOneForm (piForms (τ j)) x (w j) *
          evalCov I M p (T x) (Function.update w j X) := by
    calc ∑ i : Fin (p + 1),
          evalOneForm (piForms i) x ((w ∘ τ) i) * evalCov I M p (T x) (Function.update (w ∘ τ) i X)
        = ∑ i : Fin (p + 1),
            evalOneForm (piForms i) x (w (τ i)) * evalCov I M p (T x) (Function.update w (τ i) X) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Function.comp_apply, update_comp_perm, hsym x]
      _ = ∑ j : Fin (p + 1), evalOneForm (piForms (τ j)) x (w (τ (τ j))) *
            evalCov I M p (T x) (Function.update w (τ (τ j)) X) := (Equiv.sum_comp τ _).symm
      _ = ∑ j : Fin (p + 1),
            evalOneForm (piForms (τ j)) x (w j) * evalCov I M p (T x) (Function.update w j X) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hτ j]
  rw [hsum_τ] at h2
  have havg :
      ∑ j : Fin (p + 1),
        evalOneForm ((1 / 2 : ℝ) • (piForms j + piForms (τ j))) x (w j) *
          evalCov I M p (T x) (Function.update w j X) =
      (1 / 2 : ℝ) *
        ((∑ j : Fin (p + 1),
            evalOneForm (piForms j) x (w j) * evalCov I M p (T x) (Function.update w j X)) +
          (∑ j : Fin (p + 1),
            evalOneForm (piForms (τ j)) x (w j) *
              evalCov I M p (T x) (Function.update w j X))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [evalOneForm_smul, evalOneForm_add]; ring
  rw [havg]; linarith

end TypesI_II_III

/-! ### 4. Weakly `Z`-Symmetric `(0, 2)`-Tensors and `(B4)` Recurrence -/

section WeaklyZSymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The Ricci `(0, 2)` tensor `paperRicciCovForm` of a smooth connection is a smooth
`CovForm I M 1` section. -/
theorem smoothCovForm_paperRicciCovForm [ContMDiffCovariantDerivative cov ∞] :
    SmoothCovForm (I := I) 1 (paperRicciCovForm cov) := by
  rw [smoothCovForm_iff]
  intro W hW y
  have hsc := cov.contMDiffAt_ricciTensor_apply (hW 0 y) (hW 1 y)
  have hfun : (fun z ↦ evalCov I M 1 (paperRicciCovForm cov z) (fun i ↦ W i z)) =
      -(fun z ↦ cov.ricciTensor z (W 0 z) (W 1 z)) := by
    funext z; rw [evalCov_paperRicciCovForm, paperRicci_apply, Pi.neg_apply]
  rw [hfun]
  exact hsc.neg

/-- If `Z` is a smooth symmetric `(0, 2)`-tensor satisfying `IsWeaklyZSymmetricAt cov Z δ η lmd x`,
then `Z` also satisfies `IsWeaklyZSymmetricAt cov Z δ ν ν x` with `ν = (1 / 2) • (η + lmd)`. -/
theorem isWeaklyZSymmetricAt_avg_of_symm
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = evalCov I M 1 (Z y) ![v, u])
    {δ η lmd : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyZSymmetricAt cov Z δ η lmd x) :
    IsWeaklyZSymmetricAt cov Z δ ((1 / 2 : ℝ) • (η + lmd)) ((1 / 2 : ℝ) • (η + lmd)) x := by
  have hwII := (isWeaklyTSymmetricIIAt_one_iff cov Z δ η lmd x).mpr hw
  have hτ (i : Fin 2) : Equiv.swap (0 : Fin 2) 1 (Equiv.swap 0 1 i) = i := by
    fin_cases i <;> decide
  have hsym (y : M) (v : Fin 2 → TangentSpace I y) :
      evalCov I M 1 (Z y) (v ∘ Equiv.swap 0 1) = evalCov I M 1 (Z y) v := by
    have hv : v = ![v 0, v 1] := by ext s; fin_cases s <;> rfl
    have hv_sw : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by ext s; fin_cases s <;> rfl
    rw [hv_sw, hZ y (v 1) (v 0), ← hv]
  have havg := (isWeaklyTSymmetricIIAt_iff cov 1 Z δ _ x).mp
    (isWeaklyTSymmetricIIAt_pairAvg_of_symm cov 1 hZs (Equiv.swap 0 1) hτ hsym hwII)
  refine (isWeaklyTSymmetricIIAt_one_iff cov Z δ _ _ x).mp
    ((isWeaklyTSymmetricIIAt_iff cov 1 Z δ _ x).mpr fun X w ↦ ?_)
  rw [havg X w]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i
  · rfl
  · change evalOneForm ((1 / 2 : ℝ) • (lmd + η)) x (w 1) * _ = _
    rw [add_comm lmd η]; rfl

/-- Specialization to weakly Ricci-symmetric manifolds: any `(δ, η, lmd)` solution for
`paperRicciCovForm cov` under a Levi-Civita connection reduces to `(δ, ν, ν)` with
`ν = (1 / 2) • (η + lmd)`. -/
theorem isWeaklyZSymmetricAt_paperRicci_avg
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {δ η lmd : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyZSymmetricAt cov (paperRicciCovForm cov) δ η lmd x) :
    IsWeaklyZSymmetricAt cov (paperRicciCovForm cov) δ
      ((1 / 2 : ℝ) • (η + lmd)) ((1 / 2 : ℝ) • (η + lmd)) x := by
  refine isWeaklyZSymmetricAt_avg_of_symm cov (smoothCovForm_paperRicciCovForm cov) ?_ hw
  intro y u v
  simp only [evalCov_paperRicciCovForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    paperRicci_apply, neg_inj]
  exact hcov.ricciTensor_comm y u v

/-- If `Z` is a smooth symmetric `(0, 2)`-tensor satisfying `IsWeaklyZSymmetricAt cov Z δ η lmd x`
and `rank(Z x) > 1`, then `η = lmd` at `x`. -/
theorem evalOneForm_eq_of_isWeaklyZSymmetricAt_symm_of_one_lt_rank
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = evalCov I M 1 (Z y) ![v, u])
    {δ η lmd : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyZSymmetricAt cov Z δ η lmd x)
    (hrank : 1 < Module.finrank ℝ (LinearMap.range (mlToBilin (toMultilinear I M 1 (Z x))))) :
    evalOneForm η x = evalOneForm lmd x := by
  rw [isWeaklyZSymmetricAt_iff] at hw
  have hsym (y : M) (v : Fin 2 → TangentSpace I y) :
      evalCov I M 1 (Z y) (v ∘ Equiv.swap 0 1) = evalCov I M 1 (Z y) v := by
    have hv : v = ![v 0, v 1] := by ext s; fin_cases s <;> rfl
    have hv_sw : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by ext s; fin_cases s <;> rfl
    rw [hv_sw, hZ y (v 1) (v 0), ← hv]
  have hsub (X₁ X₂ X : TangentSpace I x) :
      evalOneForm (η - lmd) x X₁ * evalCov I M 1 (Z x) ![X₂, X] -
        evalOneForm (η - lmd) x X₂ * evalCov I M 1 (Z x) ![X₁, X] = 0 := by
    have hd : covDeriv0k cov 1 Z x X ![X₁, X₂] = covDeriv0k cov 1 Z x X ![X₂, X₁] := by
      have hsw : ![X₁, X₂] ∘ Equiv.swap 0 1 = ![X₂, X₁] := by ext s; fin_cases s <;> rfl
      rw [← hsw, covDeriv0k_comp_perm_symm cov 1 hZs (Equiv.swap 0 1) hsym x X ![X₁, X₂]]
    rw [hw X X₁ X₂, hw X X₂ X₁, hZ x X₂ X₁, hZ x X X₂, hZ x X X₁] at hd
    simp only [evalOneForm_sub]; linarith
  have h0 := (finrank_range_covForm02_le_one_or_oneForm_eq_zero_of_sub Z (η - lmd) x
    (hZ x) hsub).resolve_left (not_le.mpr hrank)
  funext u
  exact sub_eq_zero.mp (by simpa only [evalOneForm_sub, Pi.zero_apply] using congrFun h0 u)

/-- If `Z` is a smooth skew-symmetric `(0, 2)`-tensor satisfying
`IsWeaklyZSymmetricAt cov Z δ η lmd x` at a point `x` with `Z x ≠ 0`, then `η = lmd` at `x`. -/
theorem evalOneForm_eq_of_isWeaklyZSymmetricAt_skew
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = -evalCov I M 1 (Z y) ![v, u])
    {δ η lmd : SmoothForm I M ℝ 1} {x : M} (hZx : Z x ≠ 0)
    (hw : IsWeaklyZSymmetricAt cov Z δ η lmd x) :
    evalOneForm η x = evalOneForm lmd x := by
  have hwII := (isWeaklyTSymmetricIIAt_one_iff cov Z δ η lmd x).mpr hw
  have hskew (y : M) (v : Fin 2 → TangentSpace I y) :
      evalCov I M 1 (Z y) (v ∘ Equiv.swap 0 1) = -evalCov I M 1 (Z y) v := by
    have hv : v = ![v 0, v 1] := by ext s; fin_cases s <;> rfl
    have hv_sw : v ∘ Equiv.swap 0 1 = ![v 1, v 0] := by ext s; fin_cases s <;> rfl
    rw [hv_sw, hZ y (v 1) (v 0), ← hv]
  exact evalOneForm_eq_of_isWeaklyTSymmetricIIAt_of_skew cov 1 hZs (i := 0) (j := 1)
    (by decide) hskew hZx hwII

/-- If `Z` is a smooth symmetric Codazzi `(0, 2)`-tensor satisfying
`IsWeaklyZSymmetricAt cov Z δ η lmd x` and `rank(Z x) > 1`, then `δ = η` and `η = lmd` at `x`. -/
theorem evalOneForm_eq_of_isWeaklyZSymmetricAt_codazzi
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = evalCov I M 1 (Z y) ![v, u])
    (hcod : IsCodazzi02 cov Z) {δ η lmd : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyZSymmetricAt cov Z δ η lmd x)
    (hrank : 1 < Module.finrank ℝ (LinearMap.range (mlToBilin (toMultilinear I M 1 (Z x))))) :
    evalOneForm δ x = evalOneForm η x ∧ evalOneForm η x = evalOneForm lmd x := by
  have h_eta_lmd := evalOneForm_eq_of_isWeaklyZSymmetricAt_symm_of_one_lt_rank cov hZs hZ hw hrank
  rw [isWeaklyZSymmetricAt_iff] at hw
  rw [isCodazzi02_iff] at hcod
  refine ⟨?_, h_eta_lmd⟩
  have hsub (X X₁ X₂ : TangentSpace I x) :
      evalOneForm (δ - η) x X * evalCov I M 1 (Z x) ![X₁, X₂] -
        evalOneForm (δ - η) x X₁ * evalCov I M 1 (Z x) ![X, X₂] = 0 := by
    have hc := hcod x X X₁ X₂
    rw [hw X X₁ X₂, hw X₁ X X₂, ← h_eta_lmd, hZ x X₁ X] at hc
    simp only [evalOneForm_sub]; linarith
  have h0 := (finrank_range_covForm02_le_one_or_oneForm_eq_zero_of_sub Z (δ - η) x
    (hZ x) hsub).resolve_left (not_le.mpr hrank)
  funext u
  exact sub_eq_zero.mp (by simpa only [evalOneForm_sub, Pi.zero_apply] using congrFun h0 u)

/-- If `Z` is a smooth symmetric cyclic-parallel `(0, 2)`-tensor satisfying
`IsWeaklyZSymmetricAt cov Z δ η lmd x` at a point `x` with `Z x ≠ 0`, then `(δ + η + lmd) = 0`
at `x` and `(-(2 : ℝ) • ζ, ζ, ζ)` is a solution at `x` for `ζ = (1 / 2) • (η + lmd)` (equivalently
`IsChakiPseudoZSymmetricAt cov Z (-ζ) x`). -/
theorem sum_eq_zero_and_reduced_of_isWeaklyZSymmetricAt_cyclicParallel
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = evalCov I M 1 (Z y) ![v, u])
    (hcyc : IsCyclicParallel02 cov Z) {δ η lmd : SmoothForm I M ℝ 1} {x : M}
    (hZx : Z x ≠ 0) (hw : IsWeaklyZSymmetricAt cov Z δ η lmd x) :
    evalOneForm (δ + η + lmd) x = 0 ∧
      IsWeaklyZSymmetricAt cov Z (-(2 : ℝ) • ((1 / 2 : ℝ) • (η + lmd)))
        ((1 / 2 : ℝ) • (η + lmd)) ((1 / 2 : ℝ) • (η + lmd)) x := by
  have hw' := (isWeaklyZSymmetricAt_iff cov Z δ η lmd x).mp hw
  rw [isCyclicParallel02_iff] at hcyc
  have hsum0 : evalOneForm (δ + η + lmd) x = 0 := by
    have hpol (X X₁ X₂ : TangentSpace I x) :
        evalOneForm (δ + η + lmd) x X * evalCov I M 1 (Z x) ![X₁, X₂] +
          evalOneForm (δ + η + lmd) x X₁ * evalCov I M 1 (Z x) ![X₂, X] +
          evalOneForm (δ + η + lmd) x X₂ * evalCov I M 1 (Z x) ![X, X₁] = 0 := by
      have hc := hcyc x X X₁ X₂
      rw [hw' X X₁ X₂, hw' X₁ X₂ X, hw' X₂ X X₁, hZ x X X₂, hZ x X₁ X, hZ x X₂ X₁] at hc
      simp only [evalOneForm_add]; linarith
    exact (covForm02_eq_zero_or_oneForm_eq_zero_of_cyclic Z (δ + η + lmd) x (hZ x)
      hpol).resolve_left hZx
  refine ⟨hsum0, ?_⟩
  have havg := (isWeaklyZSymmetricAt_iff cov Z δ _ _ x).mp
    (isWeaklyZSymmetricAt_avg_of_symm cov hZs hZ hw)
  rw [isWeaklyZSymmetricAt_iff]
  intro X X₁ X₂
  rw [havg X X₁ X₂]
  have hδX : evalOneForm δ x X =
      evalOneForm (-(2 : ℝ) • ((1 / 2 : ℝ) • (η + lmd))) x X := by
    have h0 := congrFun hsum0 X
    simp only [evalOneForm_add, Pi.zero_apply] at h0
    simp only [evalOneForm_smul, evalOneForm_add]; linarith
  rw [hδX]

/-- Mantica–Suh theorem for a smooth symmetric `(0, 2)`-tensor `Z`: if `Z` satisfies
`IsWeaklyZSymmetricAt cov Z δ η lmd` on `M`, then `CondB4 cov Z (δ - (1 / 2) • (η + lmd))` holds. -/
theorem condB4_of_isWeaklyZSymmetricAt_symm
    {Z : Π x : M, CovForm I M 1 x} (hZs : SmoothCovForm (I := I) 1 Z)
    (hZ : ∀ (y : M) (u v : TangentSpace I y),
      evalCov I M 1 (Z y) ![u, v] = evalCov I M 1 (Z y) ![v, u])
    {δ η lmd : SmoothForm I M ℝ 1}
    (hw : ∀ x : M, IsWeaklyZSymmetricAt cov Z δ η lmd x) :
    CondB4 cov Z (δ - (1 / 2 : ℝ) • (η + lmd)) := by
  rw [condB4_iff]
  intro x i k l
  have havg := (isWeaklyZSymmetricAt_iff cov Z δ _ _ x).mp
    (isWeaklyZSymmetricAt_avg_of_symm cov hZs hZ (hw x))
  rw [havg i k l, havg k i l, hZ x k i]
  simp only [evalOneForm_sub, evalOneForm_smul, evalOneForm_add]
  ring

/-- Specialization of Mantica–Suh's `(0, 2)` recurrence condition `(B4)` to the Ricci tensor
`paperRicciCovForm cov` under a Levi-Civita connection. -/
theorem condB4_paperRicciCovForm_of_weaklyRicciSymmetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {δ η lmd : SmoothForm I M ℝ 1}
    (hw : ∀ x : M, IsWeaklyZSymmetricAt cov (paperRicciCovForm cov) δ η lmd x) :
    CondB4 cov (paperRicciCovForm cov) (δ - (1 / 2 : ℝ) • (η + lmd)) := by
  refine condB4_of_isWeaklyZSymmetricAt_symm cov (smoothCovForm_paperRicciCovForm cov) ?_ hw
  intro y u v
  simp only [evalCov_paperRicciCovForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    paperRicci_apply, neg_inj]
  exact hcov.ricciTensor_comm y u v

end WeaklyZSymmetric

end Papers.arxiv_1405_2181
