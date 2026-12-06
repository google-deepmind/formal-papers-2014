module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan, "Hom Gel'fand-Dorfman
   bialgebras and Hom-Lie conformal algebras", arXiv:1401.3610 (v1),
   https://arxiv.org/abs/1401.3610, DOI: https://doi.org/10.1063/1.4870870. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_1401_3610.Conformal

/-!
# Free `R[∂]`-Modules and Extension of `λ`-Brackets from Generators

Formalizes the unique extension of a `λ`-bracket and twisting endomorphism from generators of a
free `R[∂]`-module `R[∂] ⊗_R V` (Remark 4.12) from Section 4 of Lamei Yuan, *Hom Gel'fand-Dorfman
bialgebras and Hom-Lie conformal algebras* (`arXiv:1401.3610v1`).

## Main declarations

- `Papers.«arxiv-1401.3610».FreeDiffModule`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.partialOp`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.tensorEquiv`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.extendAlpha`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.extendAlpha_unique`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.extendBracket`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.extendBracket_unique`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.homLieConformalAlgebraOfGenerators`,
  `Papers.«arxiv-1401.3610».FreeDiffModule.homLieConformalAlgebraOfGenerators_unique`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.3610v1`):
- Sec. 4, Rem. 4.12 (`\label{remark}`): `FreeDiffModule`, `FreeDiffModule.tensorEquiv`,
  `FreeDiffModule.extendAlpha`, `FreeDiffModule.extendAlpha_unique`,
  `FreeDiffModule.extendBracket`, `FreeDiffModule.extendBracket_unique`,
  `FreeDiffModule.homLieConformalAlgebraOfGenerators`,
  `FreeDiffModule.homLieConformalAlgebraOfGenerators_unique`.
-/

@[expose] public section

namespace Papers.arxiv_1401_3610

open Finsupp Finset
open scoped TensorProduct

/-! ### Free `R[∂]`-Modules and Extension from Generators (Remark 4.12) -/

/-- The free `R[∂]`-module `R[∂] ⊗_R V` over an `R`-module `V`, realized as `ℕ →₀ V` where
`Finsupp.single k v` represents `∂^k ⊗ v`. -/
abbrev FreeDiffModule (_R V : Type*) [AddCommGroup V] := ℕ →₀ V

namespace FreeDiffModule

section Generators

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Translation operator `∂` on `FreeDiffModule R V`, sending `∂^k ⊗ v` to `∂^{k+1} ⊗ v`. -/
noncomputable def partialOp : FreeDiffModule R V →ₗ[R] FreeDiffModule R V :=
  mulLambda

theorem partialOp_def :
    (partialOp (R := R) : FreeDiffModule R V →ₗ[R] FreeDiffModule R V) = mulLambda := rfl

@[simp]
theorem partialOp_single (k : ℕ) (v : V) :
    partialOp (R := R) (Finsupp.single k v) = Finsupp.single (k + 1) v :=
  mulLambda_single k v

/-- Canonical `R`-linear isomorphism `Polynomial R ⊗[R] V ≃ₗ[R] FreeDiffModule R V` identifying
`X^k ⊗ₜ v` with `∂^k ⊗ v`. -/
noncomputable def tensorEquiv : (Polynomial R ⊗[R] V) ≃ₗ[R] FreeDiffModule R V :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.lift
      { toFun := fun f : Polynomial R ↦
          { toFun := fun v : V ↦ f.sum fun k r ↦ Finsupp.single k (r • v)
            map_add' := fun v₁ v₂ ↦ by
              simp only [smul_add, Finsupp.single_add, Polynomial.sum_add]
            map_smul' := fun c v ↦ by
              simp only [RingHom.id_apply, Polynomial.sum, Finset.smul_sum, Finsupp.smul_single]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_comm c] }
        map_add' := fun f g ↦ LinearMap.ext fun v ↦ by
          change (f + g).sum (fun k r ↦ Finsupp.single k (r • v)) =
            f.sum (fun k r ↦ Finsupp.single k (r • v)) + g.sum (fun k r ↦ Finsupp.single k (r • v))
          rw [Polynomial.sum_add_index] <;> simp [add_smul, Finsupp.single_add]
        map_smul' := fun c f ↦ LinearMap.ext fun v ↦ by
          change (c • f).sum (fun k r ↦ Finsupp.single k (r • v)) =
            c • f.sum (fun k r ↦ Finsupp.single k (r • v))
          rw [Polynomial.sum_smul_index]
          · simp only [Polynomial.sum, Finset.smul_sum, Finsupp.smul_single]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_smul, smul_comm c (f.coeff k) v]
          · intro i
            simp }) : (Polynomial R ⊗[R] V) →ₗ[R] FreeDiffModule R V)
    (Finsupp.lsum R fun k ↦ TensorProduct.mk R (Polynomial R) V (Polynomial.monomial k 1))
    (by
      apply Finsupp.lhom_ext'
      intro k
      ext v
      simp [Polynomial.sum_monomial_index])
    (by
      apply TensorProduct.ext'
      intro f v
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [TensorProduct.add_tmul, map_add] at hp hq ⊢
        rw [hp, hq]
      | monomial k r =>
        change (Finsupp.lsum R fun j ↦
            TensorProduct.mk R (Polynomial R) V (Polynomial.monomial j 1))
          ((TensorProduct.lift
            { toFun := fun p : Polynomial R ↦
                { toFun := fun w : V ↦ p.sum fun j c ↦ Finsupp.single j (c • w)
                  map_add' := fun _ _ ↦ by
                    simp only [smul_add, Finsupp.single_add, Polynomial.sum_add]
                  map_smul' := fun c w ↦ by
                    simp only [RingHom.id_apply, Polynomial.sum, Finset.smul_sum,
                      Finsupp.smul_single]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [smul_comm c] }
              map_add' := fun p q ↦ LinearMap.ext fun w ↦ by
                change (p + q).sum (fun j c ↦ Finsupp.single j (c • w)) =
                  p.sum (fun j c ↦ Finsupp.single j (c • w)) +
                    q.sum (fun j c ↦ Finsupp.single j (c • w))
                rw [Polynomial.sum_add_index] <;> simp [add_smul, Finsupp.single_add]
              map_smul' := fun c p ↦ LinearMap.ext fun w ↦ by
                change (c • p).sum (fun j c' ↦ Finsupp.single j (c' • w)) =
                  c • p.sum (fun j c' ↦ Finsupp.single j (c' • w))
                rw [Polynomial.sum_smul_index]
                · simp only [Polynomial.sum, Finset.smul_sum, Finsupp.smul_single]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [mul_smul, smul_comm c (p.coeff j) w]
                · intro i
                  simp }) (Polynomial.monomial k r ⊗ₜ[R] v)) =
          Polynomial.monomial k r ⊗ₜ[R] v
        rw [TensorProduct.lift.tmul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Polynomial.sum_monomial_index]
        · simp only [Finsupp.lsum_single, TensorProduct.mk_apply, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul', Polynomial.smul_monomial, smul_eq_mul, mul_one]
        · simp)

@[simp]
theorem tensorEquiv_symm_single (k : ℕ) (v : V) :
    tensorEquiv.symm (Finsupp.single k v) = Polynomial.monomial k (1 : R) ⊗ₜ[R] v := by
  simp [tensorEquiv]

/-- Extend an `R`-linear map `α₀ : V →ₗ[R] V` to `FreeDiffModule R V` via
`α(∂^k ⊗ v) = ∂^k ⊗ α₀(v)`. -/
noncomputable def extendAlpha (α₀ : V →ₗ[R] V) : FreeDiffModule R V →ₗ[R] FreeDiffModule R V :=
  mapCoeff α₀

@[simp]
theorem extendAlpha_single (α₀ : V →ₗ[R] V) (k : ℕ) (v : V) :
    extendAlpha α₀ (Finsupp.single k v) = Finsupp.single k (α₀ v) :=
  mapCoeff_single α₀ k v

theorem extendAlpha_comm_partial (α₀ : V →ₗ[R] V) :
    (extendAlpha α₀).comp (partialOp (R := R)) = (partialOp (R := R)).comp (extendAlpha α₀) :=
  mapCoeff_comm_mulLambda α₀

/-- Uniqueness of the `∂`-commuting extension `extendAlpha α₀` on `FreeDiffModule R V`:
any `R`-linear endomorphism `α` commuting with `partialOp` and sending `1 ⊗ u ↦ 1 ⊗ α₀(u)`
coincides with `extendAlpha α₀`. -/
theorem extendAlpha_unique (α₀ : V →ₗ[R] V)
    (α : FreeDiffModule R V →ₗ[R] FreeDiffModule R V)
    (hgen : ∀ u : V, α (Finsupp.single 0 u) = Finsupp.single 0 (α₀ u))
    (hcomm : α.comp (partialOp (R := R)) = (partialOp (R := R)).comp α) :
    α = extendAlpha α₀ := by
  refine LinearMap.ext fun p ↦ ?_
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | single m u =>
    induction m with
    | zero => simpa using hgen u
    | succ m ihm =>
      have hstep := LinearMap.congr_fun hcomm (Finsupp.single m u)
      simp only [LinearMap.comp_apply, partialOp_single] at hstep
      rw [hstep, ihm, extendAlpha_single, partialOp_single, extendAlpha_single]

/-- Extend a generator `λ`-bracket `br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)` to all of
`FreeDiffModule R V` via `[∂^m u_λ ∂^n v] = (-λ)^m (λ + ∂)^n [u_λ v]`. -/
noncomputable def extendBracket
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) :
    FreeDiffModule R V →ₗ[R] FreeDiffModule R V →ₗ[R] (ℕ →₀ FreeDiffModule R V) :=
  Finsupp.lsum R fun m ↦
    { toFun := fun u ↦
        Finsupp.lsum R fun n ↦
          { toFun := fun v ↦
              ((-1 : R) ^ m) •
                ((mulLambda (R := R) : Module.End R (ℕ →₀ FreeDiffModule R V)) ^ m)
                  (((lambdaAddPartial (partialOp (R := R))) ^ n) (br₀ u v))
            map_add' := fun v₁ v₂ ↦ by simp [smul_add]
            map_smul' := fun r v ↦ by simp [smul_comm r] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [LinearMap.add_apply, map_add] at hq₁ hq₂ ⊢
          rw [hq₁, hq₂]
        | single n v => simp [smul_add]
      map_smul' := fun r u ↦ LinearMap.ext fun q ↦ by
        induction q using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [LinearMap.smul_apply, map_add] at hq₁ hq₂ ⊢
          rw [hq₁, hq₂]
        | single n v => simp [smul_comm r] }

@[simp]
theorem extendBracket_single_single
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (m n : ℕ) (u v : V) :
    extendBracket br₀ (Finsupp.single m u) (Finsupp.single n v) =
      ((-1 : R) ^ m) •
        ((mulLambda (R := R) : Module.End R (ℕ →₀ FreeDiffModule R V)) ^ m)
          (((lambdaAddPartial (partialOp (R := R))) ^ n) (br₀ u v)) := by
  simp [extendBracket]

theorem extendBracket_zero_zero
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (u v : V) :
    extendBracket br₀ (Finsupp.single 0 u) (Finsupp.single 0 v) = br₀ u v := by
  simp

theorem extendBracket_partial_left
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (p q : FreeDiffModule R V) :
    extendBracket br₀ (partialOp p) q = -mulLambda (R := R) (extendBracket br₀ p q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
    abel
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, hq₁, hq₂]
      abel
    | single n v =>
      rw [partialOp_single, extendBracket_single_single, extendBracket_single_single,
        pow_succ', neg_one_mul, pow_succ', mul_apply_eq_comp, map_smul, neg_smul]

theorem extendBracket_partial_right
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (p q : FreeDiffModule R V) :
    extendBracket br₀ p (partialOp q) =
      lambdaAddPartial (partialOp (R := R)) (extendBracket br₀ p q) := by
  have hcomm : Commute (mulLambda (R := R) : Module.End R (ℕ →₀ FreeDiffModule R V))
      (lambdaAddPartial (partialOp (R := R))) :=
    (Commute.refl _).add_right (mulLambda_comm_mapCoeff (partialOp (R := R)))
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [map_add, hq₁, hq₂]
    | single n v =>
      rw [partialOp_single, extendBracket_single_single, extendBracket_single_single,
        pow_succ', mul_apply_eq_comp, map_smul]
      congr 1
      exact LinearMap.congr_fun (hcomm.pow_left m).eq _

/-- **Remark 4.12 (`\label{remark}`, uniqueness)**: Any `R`-bilinear `λ`-bracket `br` on
`FreeDiffModule R V` satisfying left and right conformal sesquilinearity (`\eqref{HL1}` and
`\eqref{HL4}`) and agreeing with `br₀` on generators `Finsupp.single 0 u`, `Finsupp.single 0 v`
equals `extendBracket br₀`. -/
theorem extendBracket_unique
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V))
    (br : FreeDiffModule R V →ₗ[R] FreeDiffModule R V →ₗ[R] (ℕ →₀ FreeDiffModule R V))
    (hgen : ∀ u v : V, br (Finsupp.single 0 u) (Finsupp.single 0 v) = br₀ u v)
    (hleft : ∀ p q : FreeDiffModule R V, br (partialOp p) q = -mulLambda (R := R) (br p q))
    (hright : ∀ p q : FreeDiffModule R V,
      br p (partialOp q) = lambdaAddPartial (partialOp (R := R)) (br p q)) :
    br = extendBracket br₀ := by
  refine LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ ?_
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | single m u =>
    induction m with
    | zero =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q₁ q₂ hq₁ hq₂ => simp only [map_add, hq₁, hq₂]
      | single n v =>
        induction n with
        | zero => rw [hgen, extendBracket_zero_zero]
        | succ n ihn =>
          rw [← partialOp_single (R := R), hright, extendBracket_partial_right, ihn]
    | succ m ihm =>
      rw [← partialOp_single (R := R), hleft, extendBracket_partial_left, ihm]

theorem extendBracket_skew
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V))
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (p q : FreeDiffModule R V) :
    extendBracket br₀ p q = -negLambdaSubPartial (partialOp (R := R)) (extendBracket br₀ q p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, LinearMap.add_apply, hp₁, hp₂, neg_add]
  | single m u =>
    induction m with
    | zero =>
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q₁ q₂ hq₁ hq₂ =>
        simp only [map_add, LinearMap.add_apply, hq₁, hq₂, neg_add]
      | single n v =>
        induction n with
        | zero => simpa using hskew u v
        | succ n ihn =>
          rw [← partialOp_single, extendBracket_partial_right, extendBracket_partial_left,
            map_neg, negLambdaSubPartial_mulLambda, neg_neg, ihn, map_neg]
    | succ m ihm =>
      rw [← partialOp_single, extendBracket_partial_left, extendBracket_partial_right,
        negLambdaSubPartial_add_partial, neg_neg, ihm, map_neg, neg_neg]

private noncomputable def biMulLambda :
    Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)) :=
  mapCoeff mulLambda

private noncomputable def biMulMu :
    Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)) :=
  mulLambda

private noncomputable def biActPartial :
    Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)) :=
  mapCoeff (mapCoeff (partialOp (R := R)))

private lemma mulLambda_apply_ite {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ →₀ M) (k : ℕ) :
    mulLambda (R := R) p k = if k = 0 then 0 else p (k - 1) := by
  cases k with
  | zero => simp [mulLambda_apply_zero]
  | succ k => simp [mulLambda_apply_succ]

private lemma mapCoeff_zero_fn {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : ℕ →₀ M) :
    mapCoeff (0 : M →ₗ[R] N) p = 0 := by
  ext n; simp

private lemma mapCoeff_add_fn {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f g : M →ₗ[R] N) (p : ℕ →₀ M) :
    mapCoeff (f + g) p = mapCoeff f p + mapCoeff g p := by
  ext n; simp

private theorem homJacobi_partial_left
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (p q r : FreeDiffModule R V) :
    homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) (partialOp p) q r =
      -biMulLambda (homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) (partialOp p) q r =
      -biMulLambda (homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) (partialOp p) q r =
      -biMulLambda (homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p q r) := by
  have hα : extendAlpha α₀ (partialOp p) = partialOp (extendAlpha α₀ p) :=
    LinearMap.congr_fun (extendAlpha_comm_partial α₀) p
  refine ⟨?_, ?_, ?_⟩
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    simp only [homJacobiTerm1_def, biMulLambda, mapCoeff_apply, Finsupp.neg_apply,
      mulLambda_apply_ite, hα, extendBracket_partial_left]
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    simp only [homJacobiTerm2_def, biMulLambda, Finsupp.neg_apply, mapCoeff_apply,
      mulLambda_apply_ite, substLambdaAddMu_apply, LinearMap.flip_apply,
      extendBracket_partial_left]
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        neg_zero, map_zero, LinearMap.zero_apply, Finsupp.zero_apply, smul_zero, add_zero]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : m + 1 + n - (i + 1) = m + n - i := by omega
      rw [hsub, map_neg, LinearMap.neg_apply, Finsupp.neg_apply, smul_neg]
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    simp only [homJacobiTerm3_def, biMulLambda, Finsupp.neg_apply, mapCoeff_apply,
      mulLambda_apply_ite, flipBiPoly_apply, extendBracket_partial_left]
    split_ifs <;> simp [map_neg]

private theorem homJacobi_partial_mid
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (p q r : FreeDiffModule R V) :
    homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p (partialOp q) r =
      -biMulMu (homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p (partialOp q) r =
      -biMulMu (homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p (partialOp q) r =
      -biMulMu (homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p q r) := by
  have hα : extendAlpha α₀ (partialOp q) = partialOp (extendAlpha α₀ q) :=
    LinearMap.congr_fun (extendAlpha_comm_partial α₀) q
  refine ⟨?_, ?_, ?_⟩
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    simp only [homJacobiTerm1_def, biMulMu, mapCoeff_apply, Finsupp.neg_apply,
      mulLambda_apply_ite, extendBracket_partial_left]
    split_ifs <;> simp [map_neg]
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    rw [homJacobiTerm2_def, homJacobiTerm2_def]
    unfold biMulMu
    simp only [Finsupp.neg_apply, mulLambda_apply_ite,
      apply_ite (fun g : ℕ →₀ FreeDiffModule R V ↦ g m), Finsupp.zero_apply]
    rw [substLambdaAddMu_apply, substLambdaAddMu_apply]
    simp only [mapCoeff_apply, LinearMap.flip_apply, extendBracket_partial_right,
      lambdaAddPartial_apply, Finsupp.add_apply, map_add, smul_add,
      Finset.sum_add_distrib, extendBracket_partial_left, Finsupp.neg_apply]
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.add_zero, neg_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
      rw [Finset.sum_range_succ' (fun i ↦
            extendBracket br₀ (mulLambda (R := R) (extendBracket br₀ p q) i)
              (extendAlpha α₀ r) (m - i)),
          Finset.sum_range_succ (fun i ↦
            -(mulLambda (R := R) (extendBracket br₀ (extendBracket br₀ p q i)
              (extendAlpha α₀ r)) (m - i)))]
      simp only [mulLambda_apply_ite, ↓reduceIte, map_zero, LinearMap.zero_apply,
        Finsupp.zero_apply, add_zero, Nat.sub_self, neg_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hne : m - i ≠ 0 := by omega
      have hsub : m - i - 1 = m - (i + 1) := by omega
      simp [hne, hsub]
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hB : (∑ i ∈ Finset.range (m + 1),
          (Nat.choose (m + (n + 1) - i) (n + 1) : R) •
            -(mulLambda (R := R) (extendBracket br₀ (extendBracket br₀ p q i)
              (extendAlpha α₀ r)) (m + (n + 1) - i))) =
          -∑ i ∈ Finset.range (m + 1),
            (Nat.choose (m + (n + 1) - i) (n + 1) : R) •
              extendBracket br₀ (extendBracket br₀ p q i) (extendAlpha α₀ r) (m + n - i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpos : m + (n + 1) - i = (m + n - i) + 1 := by omega
        rw [hpos]
        simp only [mulLambda_apply_ite, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, Nat.add_sub_cancel, smul_neg]
      rw [hB]
      cases m with
      | zero =>
        simp [mulLambda_apply_ite]
      | succ m =>
        rw [Finset.sum_range_succ' (fun i ↦
              (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) •
                extendBracket br₀ (mulLambda (R := R) (extendBracket br₀ p q) i)
                  (extendAlpha α₀ r) (m + 1 + (n + 1) - i)),
            Finset.sum_range_succ (fun i ↦
              (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) •
                extendBracket br₀ (extendBracket br₀ p q i) (extendAlpha α₀ r) (m + 1 + n - i)),
            Finset.sum_range_succ (fun i ↦
              (Nat.choose (m + 1 + n - i) n : R) •
                extendBracket br₀ (extendBracket br₀ p q i) (extendAlpha α₀ r) (m + 1 + n - i))]
        have htop1 : m + 1 + (n + 1) - (m + 1) = n + 1 := by omega
        have htop2 : m + 1 + n - (m + 1) = n := by omega
        simp only [mulLambda_apply_ite, ↓reduceIte, map_zero, LinearMap.zero_apply,
          Finsupp.zero_apply, smul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, htop1, htop2, Nat.choose_self, Nat.cast_one, one_smul]
        rw [← sub_eq_add_neg, neg_add, sub_add_eq_sub_sub,
          ← sub_eq_add_neg (-∑ _ ∈ Finset.range (m + 1), _)]
        congr 1
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub1 : m + 1 + (n + 1) - (i + 1) = m + n + 1 - i := by omega
        have hsub2 : m + 1 + (n + 1) - i = (m + n + 1 - i) + 1 := by omega
        have hsub3 : m + 1 + n - i = m + n + 1 - i := by omega
        have hnat : Nat.choose ((m + n + 1 - i) + 1) (n + 1) =
            Nat.choose (m + n + 1 - i) (n + 1) + Nat.choose (m + n + 1 - i) n := by
          simpa only [Nat.succ_eq_add_one, Nat.add_comm] using
            Nat.choose_succ_succ (m + n + 1 - i) n
        have hchoose : (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) =
            (Nat.choose (m + n + 1 - i) (n + 1) : R) +
              (Nat.choose (m + n + 1 - i) n : R) := by
          rw [hsub2]
          exact (congrArg (Nat.cast (R := R)) hnat).trans (Nat.cast_add _ _)
        rw [hsub1, hsub3, hchoose, add_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    simp only [homJacobiTerm3_def, biMulMu, Finsupp.neg_apply, mulLambda_apply_ite,
      flipBiPoly_apply, mapCoeff_apply, hα, extendBracket_partial_left]
    split_ifs <;> simp [flipBiPoly_apply]

private lemma choose_sum_shift (f : ℕ → ℕ → FreeDiffModule R V) (n m : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
      (Nat.choose (m + n - i) n : R) •
        (if m + n - i = 0 then 0 else f i (m + n - i - 1))) =
    (if m = 0 then 0
     else ∑ i ∈ Finset.range m, (Nat.choose (m - 1 + n - i) n : R) • f i (m - 1 + n - i)) +
    (if n = 0 then 0
     else ∑ i ∈ Finset.range (m + 1),
       (Nat.choose (m + (n - 1) - i) (n - 1) : R) • f i (m + (n - 1) - i)) := by
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ m =>
    cases n with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, add_zero,
        Finset.sum_range_succ, Nat.sub_self]
      have hmid : (∑ i ∈ Finset.range m,
          if m + 1 - i = 0 then (0 : FreeDiffModule R V) else f i (m + 1 - i - 1)) =
          ∑ i ∈ Finset.range m, f i (m - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hne : m + 1 - i ≠ 0 := by omega
        have hsub : m + 1 - i - 1 = m - i := by omega
        simp only [hne, ↓reduceIte, hsub]
      rw [hmid]
      simp
    | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun i ↦
            (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) •
              (if m + 1 + (n + 1) - i = 0 then 0
               else f i (m + 1 + (n + 1) - i - 1))),
          Finset.sum_range_succ (fun i ↦
            (Nat.choose (m + 1 + n - i) n : R) • f i (m + 1 + n - i))]
      have htop : (if m + 1 + (n + 1) - (m + 1) = 0 then (0 : FreeDiffModule R V)
          else f (m + 1) (m + 1 + (n + 1) - (m + 1) - 1)) = f (m + 1) n := by
        have h1 : m + 1 + (n + 1) - (m + 1) = n + 1 := by omega
        rw [h1]
        simp
      have htop1 : m + 1 + (n + 1) - (m + 1) = n + 1 := by omega
      have htop2 : m + 1 + n - (m + 1) = n := by omega
      rw [htop, htop1, htop2]
      simp only [Nat.choose_self, Nat.cast_one, one_smul]
      have hsplit : (∑ i ∈ Finset.range (m + 1),
          (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) •
            (if m + 1 + (n + 1) - i = 0 then 0
             else f i (m + 1 + (n + 1) - i - 1))) =
        (∑ i ∈ Finset.range (m + 1),
          (Nat.choose (m + (n + 1) - i) (n + 1) : R) • f i (m + (n + 1) - i)) +
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose (m + 1 + n - i) n : R) • f i (m + 1 + n - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hne : m + 1 + (n + 1) - i ≠ 0 := by omega
        have hsub1 : m + 1 + (n + 1) - i - 1 = m + (n + 1) - i := by omega
        have hsub2 : m + 1 + n - i = m + (n + 1) - i := by omega
        have hsucc : m + 1 + (n + 1) - i = (m + (n + 1) - i) + 1 := by omega
        have hnat : Nat.choose ((m + (n + 1) - i) + 1) (n + 1) =
            Nat.choose (m + (n + 1) - i) (n + 1) + Nat.choose (m + (n + 1) - i) n := by
          simpa only [Nat.succ_eq_add_one, Nat.add_comm] using
            Nat.choose_succ_succ (m + (n + 1) - i) n
        have hchoose : (Nat.choose (m + 1 + (n + 1) - i) (n + 1) : R) =
            (Nat.choose (m + (n + 1) - i) (n + 1) : R) +
              (Nat.choose (m + 1 + n - i) n : R) := by
          rw [hsucc, hsub2]
          exact (congrArg (Nat.cast (R := R)) hnat).trans (Nat.cast_add _ _)
        simp only [hne, ↓reduceIte, hsub1, hsub2, hchoose, add_smul]
      rw [hsplit, add_assoc]

private theorem homJacobi_partial_right
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (p q r : FreeDiffModule R V) :
    homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p q (partialOp r) =
      (biMulLambda + biMulMu + biActPartial : Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)))
        (homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p q (partialOp r) =
      (biMulLambda + biMulMu + biActPartial : Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)))
        (homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p q r) ∧
    homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p q (partialOp r) =
      (biMulLambda + biMulMu + biActPartial : Module.End R (ℕ →₀ (ℕ →₀ FreeDiffModule R V)))
        (homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p q r) := by
  have hα : extendAlpha α₀ (partialOp r) = partialOp (extendAlpha α₀ r) :=
    LinearMap.congr_fun (extendAlpha_comm_partial α₀) r
  refine ⟨?_, ?_, ?_⟩
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    cases n <;> cases m <;>
      simp [homJacobiTerm1_def, biMulLambda, biMulMu, biActPartial, mulLambda_apply_ite,
        extendBracket_partial_right, lambdaAddPartial_apply, map_add, add_assoc]; abel
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    rw [homJacobiTerm2_def, homJacobiTerm2_def]
    unfold biMulLambda biMulMu biActPartial
    simp only [LinearMap.add_apply, Finsupp.add_apply, mapCoeff_apply, mulLambda_apply_ite,
      apply_ite (fun g : ℕ →₀ FreeDiffModule R V ↦ g m), Finsupp.zero_apply]
    rw [substLambdaAddMu_apply, substLambdaAddMu_apply, substLambdaAddMu_apply,
      substLambdaAddMu_apply]
    simp only [mapCoeff_apply, LinearMap.flip_apply, hα, extendBracket_partial_right,
      lambdaAddPartial_apply, Finsupp.add_apply, mulLambda_apply_ite, smul_add,
      Finset.sum_add_distrib, map_sum, map_smul]
    rw [choose_sum_shift (fun i k ↦
      extendBracket br₀ (extendBracket br₀ p q i) (extendAlpha α₀ r) k) n m]
    cases n <;> cases m <;> simp [add_assoc]
  · refine Finsupp.ext fun n ↦ Finsupp.ext fun m ↦ ?_
    cases n <;> cases m <;>
      simp [homJacobiTerm3_def, biMulLambda, biMulMu, biActPartial, mulLambda_apply_ite,
        flipBiPoly_apply, extendBracket_partial_right, lambdaAddPartial_apply, map_add,
        add_assoc]

theorem extendBracket_hom_jacobi
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w))
    (p q r : FreeDiffModule R V) :
    homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀) p q r =
      homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀) p q r +
        homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀) p q r := by
  have hgen (m n k : ℕ) (u v w : V) :
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single m u) (Finsupp.single n v) (Finsupp.single k w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single m u) (Finsupp.single n v) (Finsupp.single k w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single m u) (Finsupp.single n v) (Finsupp.single k w) := by
    induction m with
    | zero =>
      induction n with
      | zero =>
        induction k with
        | zero => exact hjac u v w
        | succ k ihk =>
          rcases homJacobi_partial_right br₀ α₀
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single k w) with ⟨h1, h2, h3⟩
          rw [← partialOp_single, h1, h2, h3, ihk, map_add]
      | succ n ihn =>
        rcases homJacobi_partial_mid br₀ α₀
          (Finsupp.single 0 u) (Finsupp.single n v) (Finsupp.single k w) with ⟨h1, h2, h3⟩
        rw [← partialOp_single, h1, h2, h3, ihn, map_add, neg_add]
    | succ m ihm =>
      rcases homJacobi_partial_left br₀ α₀
        (Finsupp.single m u) (Finsupp.single n v) (Finsupp.single k w) with ⟨h1, h2, h3⟩
      rw [← partialOp_single, h1, h2, h3, ihm, map_add, neg_add]
  induction p using Finsupp.induction_linear with
  | zero => simp [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, mapCoeff_zero_fn]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, map_add,
      mapCoeff_add_fn, LinearMap.add_apply] at hp₁ hp₂ ⊢
    rw [hp₁, hp₂]
    abel
  | single m u =>
    induction q using Finsupp.induction_linear with
    | zero => simp [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, mapCoeff_zero_fn]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, map_add,
        mapCoeff_add_fn, LinearMap.add_apply] at hq₁ hq₂ ⊢
      rw [hq₁, hq₂]
      abel
    | single n v =>
      induction r using Finsupp.induction_linear with
      | zero => simp [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, mapCoeff_zero_fn]
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [homJacobiTerm1_def, homJacobiTerm2_def, homJacobiTerm3_def, map_add,
          mapCoeff_add_fn] at hr₁ hr₂ ⊢
        rw [hr₁, hr₂]
        abel
      | single k w => exact hgen m n k u v w

/-- **Remark 4.12 (`\label{remark}`)**: A generator `λ`-bracket on `V` satisfying conformal
skew-symmetry and the conformal Hom-Jacobi identity extends uniquely to a `HomLieConformalAlgebra`
structure on the free `R[∂]`-module `FreeDiffModule R V`. -/
noncomputable def homLieConformalAlgebraOfGenerators
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w)) :
    HomLieConformalAlgebra R (FreeDiffModule R V) where
  partialOp := partialOp
  α := extendAlpha α₀
  bracket := extendBracket br₀
  alpha_comm_partial := extendAlpha_comm_partial α₀
  partial_bracket := extendBracket_partial_left br₀
  skew := extendBracket_skew br₀ hskew
  hom_jacobi := extendBracket_hom_jacobi br₀ α₀ hjac

@[simp]
theorem homLieConformalAlgebraOfGenerators_partialOp
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w)) :
    (homLieConformalAlgebraOfGenerators br₀ α₀ hskew hjac).partialOp = partialOp := rfl

@[simp]
theorem homLieConformalAlgebraOfGenerators_α
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w)) :
    (homLieConformalAlgebraOfGenerators br₀ α₀ hskew hjac).α = extendAlpha α₀ := rfl

@[simp]
theorem homLieConformalAlgebraOfGenerators_bracket
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w)) :
    (homLieConformalAlgebraOfGenerators br₀ α₀ hskew hjac).bracket = extendBracket br₀ := rfl

/-- **Remark 4.12 (`\label{remark}`, bracket uniqueness for Hom-Lie conformal algebras)**:
Every `HomLieConformalAlgebra` structure `H` on `FreeDiffModule R V` with translation operator
`partialOp` whose `λ`-bracket agrees with `br₀` on generators has `H.bracket = extendBracket br₀`.
-/
theorem homLieConformalAlgebraOfGenerators_bracket_eq
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V))
    (H : HomLieConformalAlgebra R (FreeDiffModule R V))
    (hpartial : H.partialOp = partialOp)
    (hgen : ∀ u v : V, H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) = br₀ u v) :
    H.bracket = extendBracket br₀ :=
  extendBracket_unique br₀ H.bracket hgen
    (fun p q ↦ by rw [← hpartial]; exact H.partial_bracket p q)
    (fun p q ↦ by rw [← hpartial]; exact H.bracket_partial_right p q)

/-- **Remark 4.12 (`\label{remark}`, full structure uniqueness)**: Any `HomLieConformalAlgebra`
structure `H` on `FreeDiffModule R V` with translation operator `partialOp` agreeing with `br₀` and
`α₀` on generators coincides with `homLieConformalAlgebraOfGenerators br₀ α₀ hskew hjac`. -/
theorem homLieConformalAlgebraOfGenerators_unique
    (br₀ : V →ₗ[R] V →ₗ[R] (ℕ →₀ FreeDiffModule R V)) (α₀ : V →ₗ[R] V)
    (hskew : ∀ u v : V, br₀ u v = -negLambdaSubPartial (partialOp (R := R)) (br₀ v u))
    (hjac : ∀ u v w : V,
      homJacobiTerm1 (extendBracket br₀) (extendAlpha α₀)
          (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) =
        homJacobiTerm2 (extendBracket br₀) (extendAlpha α₀)
            (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w) +
          homJacobiTerm3 (extendBracket br₀) (extendAlpha α₀)
              (Finsupp.single 0 u) (Finsupp.single 0 v) (Finsupp.single 0 w))
    (H : HomLieConformalAlgebra R (FreeDiffModule R V))
    (hpartial : H.partialOp = partialOp)
    (hα : ∀ u : V, H.α (Finsupp.single 0 u) = Finsupp.single 0 (α₀ u))
    (hgen : ∀ u v : V, H.bracket (Finsupp.single 0 u) (Finsupp.single 0 v) = br₀ u v) :
    H = homLieConformalAlgebraOfGenerators br₀ α₀ hskew hjac :=
  HomLieConformalAlgebra.ext hpartial
    (extendAlpha_unique α₀ H.α hα (by rw [← hpartial]; exact H.alpha_comm_partial))
    (homLieConformalAlgebraOfGenerators_bracket_eq br₀ H hpartial hgen)

end Generators

end FreeDiffModule

end Papers.arxiv_1401_3610
