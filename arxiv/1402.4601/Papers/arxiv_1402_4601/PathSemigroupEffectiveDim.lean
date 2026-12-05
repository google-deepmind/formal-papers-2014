module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Love Forsberg, "Effective Representations
   of Path Semigroups", arXiv:1402.4601v1, https://arxiv.org/abs/1402.4601v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import Papers.arxiv_1402_4601.FreeLoopMonoid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Effective Dimension of Path Semigroups

This module constructs injective upper-triangular matrix representations of free monoids over
purely transcendental extensions, lifts them via strongly connected component peeling to injective
block-matrix representations of `PathSemigroup Q`, and determines the exact minimal effective
dimension `effectiveDim k_Q (PathSemigroup Q) = |A| + |Q_0|` for every finite nonempty quiver `Q`.

## Main declarations

* `Papers.arxiv_1402_4601.upperTriMat`, `Papers.arxiv_1402_4601.freeWordRep`: the `2 × 2`
  upper-triangular representation of `FreeMonoid ι` and explicit formula for its `(0, 1)` entry.
* `Papers.arxiv_1402_4601.freeWordRep_injective_of_algebraicIndependent`,
  `Papers.arxiv_1402_4601.lem105`: injectivity of `freeWordRep` over algebraically independent
  families and specialization to `FractionRing (MvPolynomial (Fin k × Fin 3) ℚ)`.
* `Papers.arxiv_1402_4601.vertexBlockDim`, `Papers.arxiv_1402_4601.pathMatrix`,
  `Papers.arxiv_1402_4601.pathSemigroupMatrixRep`: explicit `(|A| + |Q_0|) × (|A| + |Q_0|)`
  matrix representation of `PathSemigroup Q` and injectivity proof.
* `Papers.arxiv_1402_4601.effectiveDim_pathSemigroup_eq_of_algebraicIndependent`,
  `Papers.arxiv_1402_4601.effectiveDim_pathSemigroup_fractionRing`,
  `Papers.arxiv_1402_4601.thm21`: exact formula `effectiveDim = |A| + |Q_0|`.
* `Papers.arxiv_1402_4601.witness_pathSemigroupEffectiveDim`: joint non-vacuity witness on a
  finite two-vertex quiver with nonempty `A` and nonempty `B`.

## Source correspondence

* Section 2, `main.tex` lines 167–311 (`arXiv:1402.4601v1`):
  - Lemma 3: `upperTriMat`, `freeWordRep`, `freeWordRep_unique`,
    `freeWordRep_01_ofList`, `freeWordRep_injective_of_algebraicIndependent`, `lem105`.
  - Theorem 5: `pathSemigroupMatrixRep`,
    `pathSemigroupMatrixRep_injective_of_algebraicIndependent`,
    `effectiveDim_pathSemigroup_eq_of_algebraicIndependent`,
    `effectiveDim_pathSemigroup_fractionRing`, `thm21`.

## Formalization notes

* In Lemma 3 (`main.tex:186`), the summand subscript `\tau_1 \cdots \tau_{i-1}`
  `\eta_i \zeta_{i+1} \cdots \zeta_l` stands for `i_1, ..., i_{j-1}, i_j, i_{j+1}, ..., i_l`,
  formalized accurately in `freeWordRep_01_ofList`.
* In Theorem 5 (`main.tex:222–226`), the `1 × 2` and `2 × 1` off-diagonal block dimensions swap
  `h(\alpha)` and `t(\alpha)` relative to `D_{h(\alpha)} × D_{t(\alpha)}`; `arrowMatrix` uses the
  exact `D_{h(\alpha)} × D_{t(\alpha)}` shapes.
-/

public section

namespace Papers.arxiv_1402_4601

open PaperLib TauCeti TauCeti.Quiver

universe u v w

/-! ### Upper-triangular free-monoid representations -/

section FreeWordRep

/-- The `2 × 2` upper-triangular matrix `!![τ, η; 0, ζ]`. -/
def upperTriMat {R : Type*} [Zero R] (τ η ζ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![τ, η; 0, ζ]

lemma upperTriMat_def {R : Type*} [Zero R] (τ η ζ : R) :
    upperTriMat τ η ζ = !![τ, η; 0, ζ] := by rfl

@[simp]
lemma upperTriMat_00 {R : Type*} [Zero R] (τ η ζ : R) : upperTriMat τ η ζ 0 0 = τ := by rfl

@[simp]
lemma upperTriMat_01 {R : Type*} [Zero R] (τ η ζ : R) : upperTriMat τ η ζ 0 1 = η := by rfl

@[simp]
lemma upperTriMat_10 {R : Type*} [Zero R] (τ η ζ : R) : upperTriMat τ η ζ 1 0 = 0 := by rfl

@[simp]
lemma upperTriMat_11 {R : Type*} [Zero R] (τ η ζ : R) : upperTriMat τ η ζ 1 1 = ζ := by rfl

/-- The monoid homomorphism `FreeMonoid ι →* Matrix (Fin 2) (Fin 2) R` sending `of i` to
`upperTriMat (τ i) (η i) (ζ i)`. -/
def freeWordRep {ι R : Type*} [CommRing R] (τ η ζ : ι → R) :
    FreeMonoid ι →* Matrix (Fin 2) (Fin 2) R :=
  FreeMonoid.lift fun i ↦ upperTriMat (τ i) (η i) (ζ i)

lemma freeWordRep_def {ι R : Type*} [CommRing R] (τ η ζ : ι → R) :
    freeWordRep τ η ζ = FreeMonoid.lift fun i ↦ upperTriMat (τ i) (η i) (ζ i) := by rfl

@[simp]
lemma freeWordRep_of {ι R : Type*} [CommRing R] (τ η ζ : ι → R) (i : ι) :
    freeWordRep τ η ζ (FreeMonoid.of i) = upperTriMat (τ i) (η i) (ζ i) := by
  rw [freeWordRep_def, FreeMonoid.lift_eval_of]

/-- Uniqueness of any monoid homomorphism sending `FreeMonoid.of i` to
`upperTriMat (τ i) (η i) (ζ i)`. -/
theorem freeWordRep_unique {ι R : Type*} [CommRing R] (τ η ζ : ι → R)
    (f : FreeMonoid ι →* Matrix (Fin 2) (Fin 2) R)
    (hf : ∀ i : ι, f (FreeMonoid.of i) = upperTriMat (τ i) (η i) (ζ i)) :
    f = freeWordRep τ η ζ :=
  FreeMonoid.hom_eq fun i ↦ by rw [hf i, freeWordRep_of]

private lemma list_prod_map_eq_fin_prod {ι R : Type*} [CommMonoid R] (f : ι → R) :
    ∀ w : List ι, (w.map f).prod = ∏ s : Fin w.length, f w[s.1]
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.prod_cons, list_prod_map_eq_fin_prod f xs]
    exact (Fin.prod_univ_succ fun s : Fin (xs.length + 1) ↦ f (x :: xs)[s.1]).symm

/-- Explicit `(1, 0)` entry of `freeWordRep τ η ζ (FreeMonoid.ofList w)`. -/
theorem freeWordRep_10_ofList {ι R : Type*} [CommRing R] (τ η ζ : ι → R) (w : List ι) :
    freeWordRep τ η ζ (FreeMonoid.ofList w) 1 0 = 0 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons, map_mul, freeWordRep_of, Matrix.mul_apply, Fin.sum_univ_two,
      upperTriMat_10, upperTriMat_11, ih, zero_mul, mul_zero, add_zero]

/-- Explicit `(0, 0)` entry of `freeWordRep τ η ζ (FreeMonoid.ofList w)`. -/
theorem freeWordRep_00_ofList {ι R : Type*} [CommRing R] (τ η ζ : ι → R) (w : List ι) :
    freeWordRep τ η ζ (FreeMonoid.ofList w) 0 0 = (w.map τ).prod := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons, map_mul, freeWordRep_of, Matrix.mul_apply, Fin.sum_univ_two,
      upperTriMat_00, upperTriMat_01, ih, freeWordRep_10_ofList, mul_zero, add_zero,
      List.map_cons, List.prod_cons]

/-- Explicit `(1, 1)` entry of `freeWordRep τ η ζ (FreeMonoid.ofList w)`. -/
theorem freeWordRep_11_ofList {ι R : Type*} [CommRing R] (τ η ζ : ι → R) (w : List ι) :
    freeWordRep τ η ζ (FreeMonoid.ofList w) 1 1 = (w.map ζ).prod := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons, map_mul, freeWordRep_of, Matrix.mul_apply, Fin.sum_univ_two,
      upperTriMat_10, upperTriMat_11, zero_mul, zero_add, ih, List.map_cons, List.prod_cons]

/-- Explicit `(0, 1)` entry of `freeWordRep τ η ζ (FreeMonoid.ofList w)`. -/
theorem freeWordRep_01_ofList {ι R : Type*} [CommRing R] (τ η ζ : ι → R) (w : List ι) :
    freeWordRep τ η ζ (FreeMonoid.ofList w) 0 1 =
      ∑ j : Fin w.length,
        (∏ r : Fin j.1, τ (w[r.1]'(Nat.lt_trans r.isLt j.isLt))) * η w[j.1] *
          (∏ s : Fin (w.length - 1 - j.1), ζ (w[j.1 + 1 + s.1]'(by omega))) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → R) (g : Fin b → R),
        (∀ i (hi : i < a), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) → (∏ i : Fin a, f i) = ∏ i : Fin b, g i :=
      fun h f g hfg ↦ by subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i.1 i.isLt
    rw [FreeMonoid.ofList_cons, map_mul, freeWordRep_of, Matrix.mul_apply, Fin.sum_univ_two,
      upperTriMat_00, upperTriMat_01, ih, freeWordRep_11_ofList]
    symm
    refine (Fin.sum_univ_succ fun j : Fin (xs.length + 1) ↦
      (∏ r : Fin j.1, τ ((x :: xs)[r.1]'(Nat.lt_trans r.isLt j.isLt))) * η (x :: xs)[j.1] *
        (∏ s : Fin ((x :: xs).length - 1 - j.1),
          ζ ((x :: xs)[j.1 + 1 + s.1]'(by omega)))).trans ?_
    have h0_first : (∏ r : Fin (0 : Fin (xs.length + 1)).1,
        τ ((x :: xs)[r.1]'(Nat.lt_trans r.isLt (0 : Fin (xs.length + 1)).isLt))) = 1 :=
      Finset.prod_eq_one fun r _ ↦ absurd r.isLt (by simp)
    have h0_last : (∏ s : Fin ((x :: xs).length - 1 - (0 : Fin (xs.length + 1)).1),
        ζ ((x :: xs)[(0 : Fin (xs.length + 1)).1 + 1 + s.1]'(by omega))) =
        (xs.map ζ).prod := by
      rw [list_prod_map_eq_fin_prod]
      exact hcast (by simp) _ _ fun i hi ↦ by simp [Nat.add_comm]
    have hsucc : ∀ j : Fin xs.length,
        (∏ r : Fin j.succ.1,
            τ ((x :: xs)[r.1]'(Nat.lt_trans r.isLt j.succ.isLt))) * η (x :: xs)[j.succ.1] *
          (∏ s : Fin ((x :: xs).length - 1 - j.succ.1),
            ζ ((x :: xs)[j.succ.1 + 1 + s.1]'(by omega))) =
        τ x * ((∏ r : Fin j.1, τ (xs[r.1]'(Nat.lt_trans r.isLt j.isLt))) * η xs[j.1] *
          (∏ s : Fin (xs.length - 1 - j.1), ζ (xs[j.1 + 1 + s.1]'(by omega)))) := by
      intro j
      have hf : (∏ r : Fin j.succ.1,
          τ ((x :: xs)[r.1]'(Nat.lt_trans r.isLt j.succ.isLt))) =
          τ x * ∏ r : Fin j.1, τ (xs[r.1]'(Nat.lt_trans r.isLt j.isLt)) := by
        have hf1 : (∏ r : Fin j.succ.1,
            τ ((x :: xs)[r.1]'(Nat.lt_trans r.isLt j.succ.isLt))) =
            ∏ r : Fin (j.1 + 1),
              τ ((x :: xs)[r.1]'(by have := j.isLt; have := r.isLt; simp; omega)) :=
          hcast (Fin.val_succ j) _ _ fun i hi ↦ rfl
        rw [hf1, Fin.prod_univ_succ]
        simp
      have hb : (∏ s : Fin ((x :: xs).length - 1 - j.succ.1),
          ζ ((x :: xs)[j.succ.1 + 1 + s.1]'(by omega))) =
          ∏ s : Fin (xs.length - 1 - j.1), ζ (xs[j.1 + 1 + s.1]'(by omega)) :=
        hcast (by simp; omega) _ _ fun i hi ↦ by
          have hidx : j.succ.1 + 1 + i = (j.1 + 1 + i) + 1 := by simp; omega
          simp only [hidx, List.getElem_cons_succ]
      have hjv : η (x :: xs)[j.succ.1] = η xs[j.1] := by simp
      rw [hf, hb, hjv]; ring
    rw [h0_first, h0_last]
    simp_rw [hsucc, ← Finset.mul_sum]
    rw [show η (x :: xs)[(0 : Fin (xs.length + 1)).1] = η x by simp, one_mul, add_comm]

private lemma freeWordRep_01_eval_zero_one {ι K : Type*} [CommRing K] (w : List ι) :
    freeWordRep (fun _ : ι ↦ (0 : MvPolynomial ι K)) MvPolynomial.X (fun _ ↦ 1)
      (FreeMonoid.ofList w) 0 1 =
      match w with | [] => 0 | x :: _ => MvPolynomial.X x := by
  cases w with
  | nil => simp
  | cons x xs =>
    rw [FreeMonoid.ofList_cons, map_mul, freeWordRep_of, Matrix.mul_apply, Fin.sum_univ_two,
      upperTriMat_00, upperTriMat_01, zero_mul, zero_add, freeWordRep_11_ofList]
    simp

private lemma freeWordRep_mvPolynomial_injective {ι K : Type*} [CommRing K] [IsDomain K] :
    Function.Injective
      (freeWordRep (ι := ι)
        (fun i ↦ (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (ι × Fin 3) K))
        (fun i ↦ MvPolynomial.X (i, 1)) (fun i ↦ MvPolynomial.X (i, 2))) := by
  let M : List ι → Matrix (Fin 2) (Fin 2) (MvPolynomial (ι × Fin 3) K) := fun w ↦
    freeWordRep (fun i ↦ MvPolynomial.X (i, (0 : Fin 3)))
      (fun i ↦ MvPolynomial.X (i, 1)) (fun i ↦ MvPolynomial.X (i, 2)) (FreeMonoid.ofList w)
  let ψ : MvPolynomial (ι × Fin 3) K →+* MvPolynomial ι K :=
    (MvPolynomial.aeval fun p : ι × Fin 3 ↦
      if p.2 = 0 then 0 else if p.2 = 1 then MvPolynomial.X p.1 else 1).toRingHom
  have hmap : ∀ w : List ι, (M w).map ψ =
      freeWordRep (fun _ : ι ↦ (0 : MvPolynomial ι K)) MvPolynomial.X (fun _ ↦ 1)
        (FreeMonoid.ofList w) := by
    intro w
    induction w with
    | nil => simp [M, Matrix.map_one]
    | cons x xs ih =>
      rw [show M (x :: xs) = upperTriMat (MvPolynomial.X (x, (0 : Fin 3)))
            (MvPolynomial.X (x, 1)) (MvPolynomial.X (x, 2)) * M xs by
            simp [M, FreeMonoid.ofList_cons, map_mul],
        Matrix.map_mul, ih, FreeMonoid.ofList_cons, map_mul, freeWordRep_of]
      congr 1; apply Matrix.ext; intro a b
      fin_cases a <;> fin_cases b <;> simp [upperTriMat, ψ]
  suffices h : ∀ w₁ w₂ : List ι, M w₁ = M w₂ → w₁ = w₂ by
    intro ⟨w₁⟩ ⟨w₂⟩ hw; exact congrArg FreeMonoid.ofList (h w₁ w₂ hw)
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ heq
    have h01 := congrArg (fun A ↦ ψ (A 0 1)) heq
    change ((M []).map ψ) 0 1 = ((M w₂).map ψ) 0 1 at h01
    rw [hmap, hmap, freeWordRep_01_eval_zero_one, freeWordRep_01_eval_zero_one] at h01
    cases w₂ with
    | nil => rfl
    | cons y _ => exact absurd h01.symm (MvPolynomial.X_ne_zero y)
  | cons x xs ih =>
    intro w₂ heq
    have h01 := congrArg (fun A ↦ ψ (A 0 1)) heq
    change ((M (x :: xs)).map ψ) 0 1 = ((M w₂).map ψ) 0 1 at h01
    rw [hmap, hmap, freeWordRep_01_eval_zero_one, freeWordRep_01_eval_zero_one] at h01
    cases w₂ with
    | nil => exact absurd h01 (MvPolynomial.X_ne_zero x)
    | cons y ys =>
      obtain rfl : x = y := MvPolynomial.X_injective h01
      have hmul : upperTriMat (MvPolynomial.X (x, (0 : Fin 3)) : MvPolynomial (ι × Fin 3) K)
          (MvPolynomial.X (x, 1)) (MvPolynomial.X (x, 2)) * M xs =
          upperTriMat (MvPolynomial.X (x, (0 : Fin 3))) (MvPolynomial.X (x, 1))
            (MvPolynomial.X (x, 2)) * M ys := by
        simpa [M, FreeMonoid.ofList_cons, map_mul] using heq
      let τ : MvPolynomial (ι × Fin 3) K := MvPolynomial.X (x, (0 : Fin 3))
      let η : MvPolynomial (ι × Fin 3) K := MvPolynomial.X (x, 1)
      let ζ : MvPolynomial (ι × Fin 3) K := MvPolynomial.X (x, 2)
      have hadj : !![ζ, -η; 0, τ] * upperTriMat τ η ζ =
          (τ * ζ) • (1 : Matrix (Fin 2) (Fin 2) _) := by
        apply Matrix.ext; intro a b
        fin_cases a <;> fin_cases b <;>
          simp [upperTriMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring
      have hsmul : (τ * ζ) • M xs = (τ * ζ) • M ys := by
        have h1 := congrArg (fun A ↦ !![ζ, -η; 0, τ] * A) hmul
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hadj, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.one_mul] at h1
        exact h1
      have htz : τ * ζ ≠ 0 :=
        mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
      have hxs : M xs = M ys := by
        apply Matrix.ext; intro a b
        exact mul_left_cancel₀ htz (congrFun (congrFun hsmul a) b)
      rw [ih ys hxs]

/-- Injectivity of `freeWordRep` for any algebraically independent family `X : ι × Fin 3 → Ω`. -/
theorem freeWordRep_injective_of_algebraicIndependent {ι K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {X : ι × Fin 3 → Ω} (hX : AlgebraicIndependent K X) :
    Function.Injective
      (freeWordRep (fun i ↦ X (i, 0)) (fun i ↦ X (i, 1)) (fun i ↦ X (i, 2))) := by
  let φ : MvPolynomial (ι × Fin 3) K →+* Ω := (MvPolynomial.aeval X).toRingHom
  have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hX
  have hcomp : φ.mapMatrix.toMonoidHom.comp
      (freeWordRep (fun i ↦ (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (ι × Fin 3) K))
        (fun i ↦ MvPolynomial.X (i, 1)) (fun i ↦ MvPolynomial.X (i, 2))) =
      freeWordRep (fun i ↦ X (i, 0)) (fun i ↦ X (i, 1)) (fun i ↦ X (i, 2)) := by
    apply FreeMonoid.hom_eq
    intro i
    simp only [MonoidHom.comp_apply, freeWordRep_of, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply]
    apply Matrix.ext; intro a b
    fin_cases a <;> fin_cases b <;> simp [upperTriMat, φ]
  rw [← hcomp, MonoidHom.coe_comp]
  refine Function.Injective.comp (fun A B hAB ↦ ?_)
    (freeWordRep_mvPolynomial_injective (ι := ι) (K := K))
  apply Matrix.ext; intro a b
  exact hφ_inj (congrFun (congrFun hAB a) b)

/-- Over `FractionRing (MvPolynomial (Fin k × Fin 3) ℚ)`, there is a unique monoid homomorphism
from `FreeMonoid (Fin k)` sending `of i` to `upperTriMat (X (i, 0)) (X (i, 1)) (X (i, 2))`,
and this homomorphism is injective. -/
theorem lem105 (k : ℕ) (_hk : 0 < k) :
    let L := FractionRing (MvPolynomial (Fin k × Fin 3) ℚ)
    let X := MvPolynomial.fractionRingX ℚ (Fin k × Fin 3)
    (∃! R : FreeMonoid (Fin k) →* Matrix (Fin 2) (Fin 2) L,
      ∀ i : Fin k, R (FreeMonoid.of i) = upperTriMat (X (i, 0)) (X (i, 1)) (X (i, 2))) ∧
    Function.Injective (freeWordRep (fun i : Fin k ↦ X (i, 0))
      (fun i : Fin k ↦ X (i, 1)) (fun i : Fin k ↦ X (i, 2))) := by
  intro L X
  refine ⟨⟨freeWordRep (fun i ↦ X (i, 0)) (fun i ↦ X (i, 1)) (fun i ↦ X (i, 2)),
    fun i ↦ freeWordRep_of _ _ _ i, fun R hR ↦ freeWordRep_unique _ _ _ R hR⟩, ?_⟩
  exact freeWordRep_injective_of_algebraicIndependent
    (MvPolynomial.algebraicIndependent_fractionRingX ℚ (Fin k × Fin 3))

end FreeWordRep

/-! ### Path matrix representation and SCC-peeling injectivity -/

section PathMatrixRep

/-- Block dimension `D_x` of vertex `x`: `2` if `x ∈ noncommVertices Q`, `1` otherwise. -/
noncomputable def vertexBlockDim (Q : Type u) [Quiver.{v} Q] (x : Q) : ℕ := by
  classical
  exact if x ∈ noncommVertices Q then 2 else 1

private lemma vertexBlockDim_of_mem {Q : Type u} [Quiver.{v} Q] {x : Q}
    (hx : x ∈ noncommVertices Q) : vertexBlockDim Q x = 2 := by
  classical
  change (if x ∈ noncommVertices Q then 2 else 1) = 2
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma vertexBlockDim_of_notMem {Q : Type u} [Quiver.{v} Q] {x : Q}
    (hx : x ∉ noncommVertices Q) : vertexBlockDim Q x = 1 := by
  classical
  change (if x ∈ noncommVertices Q then 2 else 1) = 1
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma one_le_vertexBlockDim {Q : Type u} [Quiver.{v} Q] (x : Q) :
    1 ≤ vertexBlockDim Q x := by
  classical
  change 1 ≤ if x ∈ noncommVertices Q then 2 else 1
  split_ifs <;> omega

private lemma vertexBlockDim_le_two {Q : Type u} [Quiver.{v} Q] (x : Q) :
    vertexBlockDim Q x ≤ 2 := by
  classical
  change (if x ∈ noncommVertices Q then 2 else 1) ≤ 2
  split_ifs <;> omega

private lemma sum_vertexBlockDim_eq {Q : Type u} [Quiver.{v} Q] [Fintype Q] :
    ∑ x : Q, vertexBlockDim Q x = (noncommVertices Q).ncard + Fintype.card Q := by
  classical
  have hpoint : ∀ x : Q, vertexBlockDim Q x = (if x ∈ noncommVertices Q then 1 else 0) + 1 := by
    intro x
    by_cases hx : x ∈ noncommVertices Q
    · rw [vertexBlockDim_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [vertexBlockDim_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Finset.sum_boole, Nat.cast_id]
  have hncard : (Finset.univ.filter (fun x : Q ↦ x ∈ noncommVertices Q)).card =
      (noncommVertices Q).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Fintype.card_of_subtype (Finset.univ.filter (fun x : Q ↦ x ∈ noncommVertices Q))
      (fun x ↦ by simp)).symm
  rw [hncard]

/-- Entry `(i, j)` of the `D_y × D_x` arrow matrix attached to `e : x ⟶ y`. -/
noncomputable def arrowMatrixEntry {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    (τ η ζ : Quiver.Total Q → R) {x y : Q} (e : x ⟶ y) (i j : ℕ) : R := by
  classical
  exact
    let α : Quiver.Total Q := ⟨x, y, e⟩
    if i = 0 ∧ j = 0 then τ α
    else if i = 0 ∧ j = 1 then if y ∈ noncommVertices Q then η α else ζ α
    else if i = 1 ∧ j = 0 then if x ∈ noncommVertices Q then 0 else ζ α
    else if i = 1 ∧ j = 1 then ζ α
    else 0

private lemma arrowMatrixEntry_cases {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    (τ η ζ : Quiver.Total Q → R) {x y : Q} (e : x ⟶ y) :
    arrowMatrixEntry τ η ζ e 0 0 = τ ⟨x, y, e⟩ ∧
    arrowMatrixEntry τ η ζ e 1 1 = ζ ⟨x, y, e⟩ ∧
    (y ∈ noncommVertices Q → arrowMatrixEntry τ η ζ e 0 1 = η ⟨x, y, e⟩) ∧
    (y ∉ noncommVertices Q → arrowMatrixEntry τ η ζ e 0 1 = ζ ⟨x, y, e⟩) ∧
    (x ∈ noncommVertices Q → arrowMatrixEntry τ η ζ e 1 0 = 0) ∧
    (x ∉ noncommVertices Q → arrowMatrixEntry τ η ζ e 1 0 = ζ ⟨x, y, e⟩) := by
  classical
  refine ⟨?_, ?_, fun hy ↦ ?_, fun hy ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩ <;>
    change (if _ then _ else _) = _ <;> simp [*]

/-- The `D_y × D_x` matrix assigned to an arrow `e : x ⟶ y`. -/
noncomputable def arrowMatrix {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    (τ η ζ : Quiver.Total Q → R) {x y : Q} (e : x ⟶ y) :
    Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R :=
  Matrix.of fun i j ↦ arrowMatrixEntry τ η ζ e i.1 j.1

/-- The `D_y × D_x` matrix assigned to an oriented path `p : Quiver.Path x y`. -/
noncomputable def pathMatrix {Q : Type u} [Quiver.{v} Q] {R : Type*} [CommRing R]
    (τ η ζ : Quiver.Total Q → R) {x : Q} :
    ∀ {y : Q}, Quiver.Path x y →
      Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R
  | _, .nil => 1
  | _, .cons p e => arrowMatrix τ η ζ e * pathMatrix τ η ζ p

/-- The trivial path at `x` maps to the `D_x × D_x` identity matrix. -/
lemma pathMatrix_nil {Q : Type u} [Quiver.{v} Q] {R : Type*} [CommRing R]
    (τ η ζ : Quiver.Total Q → R) (x : Q) :
    pathMatrix τ η ζ (Quiver.Path.nil : Quiver.Path x x) = 1 := by rfl

/-- Snoc-extension of a path left-multiplies `pathMatrix` by `arrowMatrix τ η ζ e`. -/
lemma pathMatrix_cons {Q : Type u} [Quiver.{v} Q] {R : Type*} [CommRing R]
    (τ η ζ : Quiver.Total Q → R) {x y z : Q} (p : Quiver.Path x y) (e : y ⟶ z) :
    pathMatrix τ η ζ (p.cons e) = arrowMatrix τ η ζ e * pathMatrix τ η ζ p := by rfl

/-- Path composition maps to matrix multiplication in later-factor-first order. -/
lemma pathMatrix_comp {Q : Type u} [Quiver.{v} Q] {R : Type*} [CommRing R]
    (τ η ζ : Quiver.Total Q → R) {x y z : Q} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    pathMatrix τ η ζ (p.comp q) = pathMatrix τ η ζ q * pathMatrix τ η ζ p := by
  induction q with
  | nil => rw [Quiver.Path.comp_nil, pathMatrix_nil, Matrix.one_mul]
  | cons _ _ ih =>
    rw [Quiver.Path.comp_cons, pathMatrix_cons, pathMatrix_cons, ih, Matrix.mul_assoc]

private lemma map_arrowMatrix {Q : Type u} [Quiver.{v} Q] {R₁ R₂ : Type*}
    [Semiring R₁] [Semiring R₂] (φ : R₁ →+* R₂)
    (τ η ζ : Quiver.Total Q → R₁) {x y : Q} (e : x ⟶ y) :
    (arrowMatrix τ η ζ e).map φ = arrowMatrix (φ ∘ τ) (φ ∘ η) (φ ∘ ζ) e := by
  classical
  ext i j
  simp only [Matrix.map_apply, arrowMatrix, Matrix.of_apply, arrowMatrixEntry]
  split_ifs <;> simp

private lemma map_pathMatrix {Q : Type u} [Quiver.{v} Q] {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    (τ η ζ : Quiver.Total Q → R₁) {x y : Q} (p : Quiver.Path x y) :
    (pathMatrix τ η ζ p).map φ = pathMatrix (φ ∘ τ) (φ ∘ η) (φ ∘ ζ) p := by
  induction p with
  | nil => simp [pathMatrix_nil, Matrix.map_one]
  | cons _ _ ih => rw [pathMatrix_cons, pathMatrix_cons, Matrix.map_mul, map_arrowMatrix, ih]

private lemma aeval_pathMatrix_eq_self {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    (f : Quiver.Total Q × Fin 3 → MvPolynomial (Quiver.Total Q × Fin 3) K) {x y : Q}
    (p : Quiver.Path x y)
    (hf : ∀ α ∈ p.toTotalList,
      f (α, 0) = MvPolynomial.X (α, 0) ∧
      f (α, 1) = MvPolynomial.X (α, 1) ∧
      f (α, 2) = MvPolynomial.X (α, 2)) :
    (pathMatrix
        (fun α ↦ (MvPolynomial.X (α, (0 : Fin 3)) : MvPolynomial (Quiver.Total Q × Fin 3) K))
        (fun α ↦ MvPolynomial.X (α, 1)) (fun α ↦ MvPolynomial.X (α, 2)) p).map
        (MvPolynomial.aeval f).toRingHom =
      pathMatrix (fun α ↦ MvPolynomial.X (α, (0 : Fin 3)))
        (fun α ↦ MvPolynomial.X (α, 1)) (fun α ↦ MvPolynomial.X (α, 2)) p := by
  induction p with
  | nil => simp [pathMatrix_nil, Matrix.map_one]
  | cons q e ih =>
    rw [pathMatrix_cons, Matrix.map_mul, map_arrowMatrix, ih fun α hα ↦ hf α (by simp [hα])]
    have he := hf ⟨_, _, e⟩ (by simp)
    congr 1
    classical
    apply Matrix.ext; intro i j
    simp only [arrowMatrix, Matrix.of_apply, arrowMatrixEntry, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    split_ifs <;> simp [he]

private abbrev PolyVar (Q : Type u) [Quiver.{v} Q] (K : Type*) [CommSemiring K] :=
  MvPolynomial (Quiver.Total Q × Fin 3) K

private noncomputable def tauV {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    (α : Quiver.Total Q) : PolyVar Q K := MvPolynomial.X (α, 0)

private noncomputable def etaV {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    (α : Quiver.Total Q) : PolyVar Q K := MvPolynomial.X (α, 1)

private noncomputable def zetaV {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    (α : Quiver.Total Q) : PolyVar Q K := MvPolynomial.X (α, 2)

private noncomputable def pathPolyMat {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    {x y : Q} (p : Quiver.Path x y) :
    Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) (PolyVar Q K) :=
  pathMatrix tauV etaV zetaV p

private lemma pathPolyMat_cons {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    {x y z : Q} (p : Quiver.Path x y) (e : y ⟶ z) :
    (pathPolyMat (K := K) (p.cons e)) = arrowMatrix tauV etaV zetaV e * pathPolyMat p := by rfl

private lemma pathPolyMat_toPath {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    {x y : Q} (e : x ⟶ y) :
    (pathPolyMat (K := K) e.toPath) = arrowMatrix tauV etaV zetaV e := by
  simp [pathPolyMat, Quiver.Hom.toPath, pathMatrix_cons, pathMatrix_nil]

private lemma pathPolyMat_comp {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    {x y z : Q} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    (pathPolyMat (K := K) (p.comp q)) = pathPolyMat q * pathPolyMat p :=
  pathMatrix_comp tauV etaV zetaV p q

private noncomputable def killEtaZeta {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K] :
    PolyVar Q K →+* PolyVar Q K :=
  (MvPolynomial.aeval fun p : Quiver.Total Q × Fin 3 ↦
    if p.2 = 0 then MvPolynomial.X p else 0).toRingHom

private lemma killEtaZeta_pathPolyMat {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x y : Q} (p : Quiver.Path x y) :
    killEtaZeta
        (pathPolyMat (K := K) p ⟨0, one_le_vertexBlockDim y⟩ ⟨0, one_le_vertexBlockDim x⟩) =
      (p.toTotalList.map (tauV (Q := Q) (K := K))).prod ∧
      ∀ (i : Fin (vertexBlockDim Q y)) (j : Fin (vertexBlockDim Q x)),
        i.1 ≠ j.1 → killEtaZeta (pathPolyMat (K := K) p i j) = 0 := by
  induction p with
  | nil =>
    refine ⟨by simp [pathPolyMat, pathMatrix_nil], fun i j hij ↦ ?_⟩
    simp [pathPolyMat, pathMatrix_nil, Fin.ext_iff.ne.mpr hij]
  | @cons b c q e ih =>
    have harrow : ∀ (i : Fin (vertexBlockDim Q c)) (k : Fin (vertexBlockDim Q b)),
        killEtaZeta (arrowMatrix (R := PolyVar Q K) tauV etaV zetaV e i k) =
          if i.1 = 0 ∧ k.1 = 0 then tauV ⟨b, c, e⟩ else 0 := by
      intro i k
      classical
      simp only [arrowMatrix, Matrix.of_apply, arrowMatrixEntry]
      split_ifs <;> simp [killEtaZeta, tauV, etaV, zetaV]
    have hmul : ∀ (i : Fin (vertexBlockDim Q c)) (j : Fin (vertexBlockDim Q x)),
        killEtaZeta (pathPolyMat (K := K) (q.cons e) i j) =
          if i.1 = 0 then
            tauV ⟨b, c, e⟩ * killEtaZeta (pathPolyMat (K := K) q ⟨0, one_le_vertexBlockDim b⟩ j)
          else 0 := by
      intro i j
      rw [pathPolyMat_cons, Matrix.mul_apply, map_sum]
      simp_rw [map_mul, harrow]
      rw [Finset.sum_eq_single ⟨0, one_le_vertexBlockDim b⟩]
      · by_cases hi : i.1 = 0 <;> simp [hi]
      · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hk0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine ⟨?_, fun i j hij ↦ ?_⟩
    · simp [hmul, ih.1, Quiver.Path.toTotalList_cons, mul_comm]
    · rw [hmul]
      by_cases hi : i.1 = 0
      · have hij0 : (⟨0, one_le_vertexBlockDim b⟩ : Fin (vertexBlockDim Q b)).1 ≠ j.1 := by
          simpa [hi] using hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ih.2 ⟨0, one_le_vertexBlockDim b⟩ j hij0,
          mul_zero]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

private lemma list_prod_tauV_eq_monomial {Q : Type u} [Quiver.{v} Q] {K : Type*} [CommRing K]
    (l : List (Quiver.Total Q)) :
    (l.map (tauV (Q := Q) (K := K))).prod =
      MvPolynomial.monomial (l.map fun α ↦ Finsupp.single (α, (0 : Fin 3)) 1).sum (1 : K) := by
  induction l with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons α l ihl =>
    rw [List.map_cons, List.prod_cons, ihl, List.map_cons, List.sum_cons]
    have hα : tauV (Q := Q) (K := K) α =
        MvPolynomial.monomial (Finsupp.single (α, (0 : Fin 3)) 1) 1 := by
      simpa [tauV] using MvPolynomial.X_pow_eq_monomial (n := (α, (0 : Fin 3))) (e := 1) (R := K)
    rw [hα, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma pathPolyMat_00_ne_zero {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x y : Q} (p : Quiver.Path x y) :
    (pathPolyMat p : Matrix _ _ (PolyVar Q K))
      ⟨0, one_le_vertexBlockDim y⟩ ⟨0, one_le_vertexBlockDim x⟩ ≠ 0 := by
  intro h
  have hk := congrArg (killEtaZeta (Q := Q) (K := K)) h
  rw [(killEtaZeta_pathPolyMat p).1, list_prod_tauV_eq_monomial, map_zero] at hk
  exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hk)

private lemma toTotalList_perm_of_pathPolyMat_eq {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x y : Q} {p p' : Quiver.Path x y}
    (h : (pathPolyMat p : Matrix _ _ (PolyVar Q K)) = pathPolyMat p') :
    p.toTotalList.Perm p'.toTotalList := by
  classical
  have h00 := congrArg (fun M ↦ killEtaZeta
    (M ⟨0, one_le_vertexBlockDim y⟩ ⟨0, one_le_vertexBlockDim x⟩)) h
  rw [(killEtaZeta_pathPolyMat p).1, (killEtaZeta_pathPolyMat p').1,
    list_prod_tauV_eq_monomial, list_prod_tauV_eq_monomial] at h00
  have hdeg := (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : K) ≠ 0)).mp h00
  refine List.perm_iff_count.mpr fun α ↦ ?_
  have hcnt : ∀ l : List (Quiver.Total Q),
      (l.map fun γ ↦ Finsupp.single (γ, (0 : Fin 3)) 1).sum (α, (0 : Fin 3)) = l.count α := by
    intro l
    induction l with
    | nil => simp
    | cons γ l ihl =>
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, ihl,
        Finsupp.single_apply, Prod.mk.injEq, and_true, List.count_cons]
      by_cases hγα : γ = α
      · simp [hγα, Nat.add_comm]
      · simp [hγα]
  have hα := congrArg (fun d : (Quiver.Total Q × Fin 3) →₀ ℕ ↦ d (α, (0 : Fin 3))) hdeg
  rwa [hcnt, hcnt] at hα

private noncomputable def evalArrowAt {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    (α : Quiver.Total Q) (a b c : K) :
    Quiver.Total Q × Fin 3 → PolyVar Q K := by
  classical
  exact fun q ↦
    if q = (α, 0) then MvPolynomial.C a
    else if q = (α, 1) then MvPolynomial.C b
    else if q = (α, 2) then MvPolynomial.C c
    else MvPolynomial.X q

private lemma right_cancel_arrowMatrix {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {u v y : Q} (β : u ⟶ v) {p₂ p₂' : Quiver.Path v y}
    (hp₂ : ⟨u, v, β⟩ ∉ p₂.toTotalList) (hp₂' : ⟨u, v, β⟩ ∉ p₂'.toTotalList)
    (heq : pathPolyMat p₂ * arrowMatrix (R := PolyVar Q K) tauV etaV zetaV β =
      pathPolyMat p₂' * arrowMatrix tauV etaV zetaV β) :
    (pathPolyMat p₂ : Matrix _ _ (PolyVar Q K)) = pathPolyMat p₂' := by
  let α : Quiver.Total Q := ⟨u, v, β⟩
  have heval : ∀ (a b c : K),
      (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α a b c)).toRingHom
          (tauV (K := K) ⟨u, v, β⟩) = MvPolynomial.C a ∧
        (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α a b c)).toRingHom
          (etaV (K := K) ⟨u, v, β⟩) = MvPolynomial.C b ∧
        (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α a b c)).toRingHom
          (zetaV (K := K) ⟨u, v, β⟩) = MvPolynomial.C c := by
    intro a b c
    classical
    simp [tauV, etaV, zetaV, evalArrowAt, α]
  have hcol : ∀ (a b c : K) (k₀ : Fin (vertexBlockDim Q v)) (j₀ : Fin (vertexBlockDim Q u)),
      (∀ k : Fin (vertexBlockDim Q v),
        (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α a b c)).toRingHom
          (arrowMatrixEntry (R := PolyVar Q K) tauV etaV zetaV β k.1 j₀.1) =
          if k = k₀ then 1 else 0) →
      ∀ i : Fin (vertexBlockDim Q y),
        (pathPolyMat p₂ : Matrix _ _ (PolyVar Q K)) i k₀ = pathPolyMat p₂' i k₀ := by
    intro a b c k₀ j₀ hspec i
    let φ : PolyVar Q K →+* PolyVar Q K :=
      (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α a b c)).toRingHom
    have hkeep : ∀ {q : Quiver.Path v y}, α ∉ q.toTotalList →
        (pathPolyMat (K := K) q).map φ = pathPolyMat q := by
      intro q hq
      refine aeval_pathMatrix_eq_self _ _ fun γ hγ ↦ ?_
      classical
      have hne : γ ≠ α := fun heq ↦ hq (heq ▸ hγ)
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [evalArrowAt, Prod.mk.injEq, and_true, Fin.reduceEq, and_false, ite_false];
          split_ifs with h <;> first | rfl | exact absurd h hne)
    have hφ : (pathPolyMat (K := K) p₂ *
          (arrowMatrix (R := PolyVar Q K) tauV etaV zetaV β).map φ) i j₀ =
        (pathPolyMat (K := K) p₂' *
          (arrowMatrix (R := PolyVar Q K) tauV etaV zetaV β).map φ) i j₀ := by
      have hm := congrArg (fun M : Matrix _ _ (PolyVar Q K) ↦ (M.map φ) i j₀) heq
      rwa [Matrix.map_mul, Matrix.map_mul, hkeep hp₂, hkeep hp₂'] at hm
    have hterm : ∀ k : Fin (vertexBlockDim Q v),
        ((arrowMatrix (R := PolyVar Q K) tauV etaV zetaV β).map φ) k j₀ =
          if k = k₀ then 1 else 0 := by
      intro k
      rw [Matrix.map_apply, arrowMatrix, Matrix.of_apply]
      exact hspec k
    rw [Matrix.mul_apply, Matrix.mul_apply] at hφ
    simp_rw [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at hφ
    exact hφ
  apply Matrix.ext; intro i j
  have hj : j.1 = 0 ∨ j.1 = 1 := by
    have := j.isLt; have := vertexBlockDim_le_two v; omega
  rcases hj with hj0 | hj1
  · rw [show j = ⟨0, one_le_vertexBlockDim v⟩ from Fin.ext hj0]
    refine hcol 1 0 0 ⟨0, one_le_vertexBlockDim v⟩ ⟨0, one_le_vertexBlockDim u⟩ (fun k ↦ ?_) i
    have hk : k.1 = 0 ∨ k.1 = 1 := by
      have := k.isLt; have := vertexBlockDim_le_two v; omega
    rcases hk with hk0 | hk1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hk0) h, hk0,
        show (⟨0, one_le_vertexBlockDim u⟩ : Fin (vertexBlockDim Q u)).1 = 0 from rfl,
        (arrowMatrixEntry_cases tauV etaV zetaV β).1, (heval 1 0 0).1, map_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ by simp [h] at hk1, hk1,
        show (⟨0, one_le_vertexBlockDim u⟩ : Fin (vertexBlockDim Q u)).1 = 0 from rfl]
      by_cases hu : u ∈ noncommVertices Q
      · rw [(arrowMatrixEntry_cases tauV etaV zetaV β).2.2.2.2.1 hu, map_zero]
      · rw [(arrowMatrixEntry_cases tauV etaV zetaV β).2.2.2.2.2 hu,
          (heval 1 0 0).2.2, map_zero]
  · have hv : v ∈ noncommVertices Q := by
      by_contra hnv; have := vertexBlockDim_of_notMem hnv; omega
    rw [show j = ⟨1, by rw [vertexBlockDim_of_mem hv]; omega⟩ from Fin.ext hj1]
    have hspec : ∀ {j₀ : Fin (vertexBlockDim Q u)},
        (j₀.1 = 1 → u ∈ noncommVertices Q) →
        (j₀.1 = 0 → u ∉ noncommVertices Q) →
        ∀ k : Fin (vertexBlockDim Q v),
          (MvPolynomial.aeval (R := K) (evalArrowAt (K := K) α 0 0 1)).toRingHom
            (arrowMatrixEntry (R := PolyVar Q K) tauV etaV zetaV β k.1 j₀.1) =
            if k = ⟨1, by rw [vertexBlockDim_of_mem hv]; omega⟩ then 1 else 0 := by
      intro j₀ h1 h0 k
      have hk_lt : k.1 < 2 := Nat.lt_of_lt_of_eq k.isLt (vertexBlockDim_of_mem hv)
      have hk : k.1 = 0 ∨ k.1 = 1 := by omega
      have hj0 : j₀.1 = 0 ∨ j₀.1 = 1 := by
        have := j₀.isLt; have := vertexBlockDim_le_two u; omega
      rcases hk with hk0 | hk1
      · rw [ite_eq_right_iff.mpr fun h ↦ by simp [h] at hk0, hk0]
        rcases hj0 with hj₀ | hj₀
        · rw [hj₀, (arrowMatrixEntry_cases tauV etaV zetaV β).1, (heval 0 0 1).1, map_zero]
        · rw [hj₀, (arrowMatrixEntry_cases tauV etaV zetaV β).2.2.1 hv,
            (heval 0 0 1).2.1, map_zero]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hk1) h, hk1]
        rcases hj0 with hj₀ | hj₀
        · rw [hj₀, (arrowMatrixEntry_cases tauV etaV zetaV β).2.2.2.2.2 (h0 hj₀),
            (heval 0 0 1).2.2, map_one]
        · rw [hj₀, (arrowMatrixEntry_cases tauV etaV zetaV β).2.1, (heval 0 0 1).2.2, map_one]
    by_cases hu : u ∈ noncommVertices Q
    · exact hcol 0 0 1 ⟨1, by rw [vertexBlockDim_of_mem hv]; omega⟩
        ⟨1, by rw [vertexBlockDim_of_mem hu]; omega⟩ (hspec (fun _ ↦ hu) (by simp)) i
    · exact hcol 0 0 1 ⟨1, by rw [vertexBlockDim_of_mem hv]; omega⟩
        ⟨0, one_le_vertexBlockDim u⟩ (hspec (by simp) (fun _ ↦ hu)) i

private lemma split_first_exit {Q : Type u} [Quiver.{v} Q] (C : Set Q) {x : Q} (hx : x ∈ C) :
    ∀ {y : Q} (p : Quiver.Path x y),
      (∀ α ∈ p.toTotalList, α.right ∈ C) ∨
        ∃ (u v : Q) (p₁ : Quiver.Path x u) (β : u ⟶ v) (p₂ : Quiver.Path v y),
          p = (p₁.comp β.toPath).comp p₂ ∧
          (∀ α ∈ p₁.toTotalList, α.right ∈ C) ∧ u ∈ C ∧ v ∉ C := by
  intro y p
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b q e ih =>
    rcases ih with hq | ⟨u, v, p₁, β, p₂, rfl, hp₁, hu, hv⟩
    · have ha : a ∈ C := match q with | .nil => hx | .cons _ e' => hq ⟨_, _, e'⟩ (by simp)
      by_cases hb : b ∈ C
      · refine Or.inl fun α hα ↦ ?_
        rw [Quiver.Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hα
        exact hα.elim (hq α) fun h ↦ h ▸ hb
      · exact Or.inr ⟨a, b, q, e, Quiver.Path.nil, by simp, hq, ha, hb⟩
    · exact Or.inr ⟨u, v, p₁, β, p₂.cons e, by simp [Quiver.Path.comp_cons], hp₁, hu, hv⟩

private lemma left_mem_of_right_mem {Q : Type u} [Quiver.{v} Q] (C : Set Q) {x : Q} (hx : x ∈ C) :
    ∀ {y : Q} (p : Quiver.Path x y),
      (∀ α ∈ p.toTotalList, α.right ∈ C) → ∀ α ∈ p.toTotalList, α.left ∈ C := by
  intro y p hp α hα
  induction p with
  | nil => simp at hα
  | @cons _ _ q _ ih =>
    rw [Quiver.Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hα
    rcases hα with hqα | rfl
    · exact ih (fun γ hγ ↦ hp γ (by simp [hγ])) hqα
    · cases q with | nil => exact hx | cons _ e' => exact hp ⟨_, _, e'⟩ (by simp)

private lemma tail_avoids_scc {Q : Type u} [Quiver.{v} Q] {x v y : Q}
    (hxv : Nonempty (Quiver.Path x v)) (hnv : ¬ mutualReach Q x v)
    (p : Quiver.Path v y) :
    ∀ α ∈ p.toTotalList, ¬ mutualReach Q x α.left ∧ ¬ mutualReach Q x α.right := by
  have hreach : ∀ {a b : Q} (q : Quiver.Path a b), ∀ α ∈ q.toTotalList,
      Nonempty (Quiver.Path a α.left) ∧ Nonempty (Quiver.Path α.right b) := by
    intro a b q α hα
    induction q with
    | nil => simp at hα
    | @cons _ _ q' e ih =>
      rw [Quiver.Path.toTotalList_cons, List.mem_append, List.mem_singleton] at hα
      rcases hα with hq | rfl
      · exact ⟨(ih hq).1, ⟨(ih hq).2.some.cons e⟩⟩
      · exact ⟨⟨q'⟩, ⟨Quiver.Path.nil⟩⟩
  intro α hα
  obtain ⟨hvl, _⟩ := hreach p α hα
  exact ⟨fun h ↦ hnv (mutualReach_iff.mpr ⟨hxv, ⟨hvl.some.comp (mutualReach_iff.mp h).2.some⟩⟩),
    fun h ↦ hnv (mutualReach_iff.mpr
      ⟨hxv, ⟨(hvl.some.cons α.hom).comp (mutualReach_iff.mp h).2.some⟩⟩)⟩

private lemma pathPolyMat_inside_noncomm {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x y : Q} (hx : x ∈ noncommVertices Q) (hy : y ∈ noncommVertices Q) (p : Quiver.Path x y)
    (hp : ∀ α ∈ p.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) :
    ∀ (i : Fin (vertexBlockDim Q y)) (j : Fin (vertexBlockDim Q x)),
      (pathPolyMat p : Matrix _ _ (PolyVar Q K)) i j =
        freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
          (FreeMonoid.ofList p.toTotalList.reverse)
          ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_mem hy)⟩
          ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (vertexBlockDim_of_mem hx)⟩ := by
  induction p with
  | nil =>
    intro i j; simp [pathPolyMat, pathMatrix_nil, Matrix.one_apply, Fin.ext_iff]
  | @cons a b q e ih =>
    intro i j
    have ha : a ∈ noncommVertices Q := (hp ⟨a, b, e⟩ (by simp)).1
    rw [pathPolyMat_cons, Matrix.mul_apply, Quiver.Path.toTotalList_cons,
      List.reverse_append, List.reverse_singleton, List.singleton_append, FreeMonoid.ofList_cons,
      map_mul, freeWordRep_of, Matrix.mul_apply]
    have hdim_a : vertexBlockDim Q a = 2 := vertexBlockDim_of_mem ha
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
    have ihk := ih ha (fun α hα ↦ hp α (by simp [hα])) ⟨k.1, by omega⟩ j
    have hi2 : i.1 < 2 := Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_mem hy)
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.isLt; omega
    have harr : arrowMatrix (R := PolyVar Q K) tauV etaV zetaV e i ⟨k.1, by omega⟩ =
        upperTriMat (tauV ⟨a, b, e⟩) (etaV ⟨a, b, e⟩) (zetaV ⟨a, b, e⟩)
          ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_mem hy)⟩ ⟨k.1, by omega⟩ := by
      rcases hi with h0 | h0 <;> rcases hk with h1 | h1 <;>
        simp [arrowMatrix, h0, h1, (arrowMatrixEntry_cases tauV etaV zetaV e).1,
          (arrowMatrixEntry_cases tauV etaV zetaV e).2.1,
          (arrowMatrixEntry_cases tauV etaV zetaV e).2.2.1 hy,
          (arrowMatrixEntry_cases tauV etaV zetaV e).2.2.2.2.1 ha, upperTriMat]
    rw [harr, ihk]

private lemma pathPolyMat_inside_comm {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x y : Q} (_hx : x ∉ noncommVertices Q) (hy : y ∉ noncommVertices Q) (p : Quiver.Path x y)
    (hp : ∀ α ∈ p.toTotalList, α.left ∉ noncommVertices Q ∧ α.right ∉ noncommVertices Q) :
    (pathPolyMat p : Matrix _ _ (PolyVar Q K))
      ⟨0, one_le_vertexBlockDim y⟩ ⟨0, one_le_vertexBlockDim x⟩ =
        (p.toTotalList.map (tauV (Q := Q) (K := K))).prod := by
  induction p with
  | nil => simp [pathPolyMat, pathMatrix_nil]
  | @cons a b q e ih =>
    have ha : a ∉ noncommVertices Q := (hp ⟨a, b, e⟩ (by simp)).1
    rw [pathPolyMat_cons, Matrix.mul_apply, Finset.sum_eq_single ⟨0, one_le_vertexBlockDim a⟩]
    · rw [ih ha fun α hα ↦ hp α (by simp [hα])]
      simp [arrowMatrix, (arrowMatrixEntry_cases tauV etaV zetaV e).1,
        Quiver.Path.toTotalList_cons, mul_comm]
    · intro k _ hk
      have hk1 : k.1 < 1 := Nat.lt_of_lt_of_eq k.isLt (vertexBlockDim_of_notMem ha)
      exact absurd (Fin.ext (Nat.lt_one_iff.mp hk1)) hk
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma path_eq_of_length_eq_inside_comm {Q : Type u} [Quiver.{v} Q]
    {x y : Q} (hx : x ∉ noncommVertices Q) (hxy : mutualReach Q x y)
    {ω ω' : Quiver.Path x y} (hlen : ω.length = ω'.length) : ω = ω' := by
  obtain ⟨-, ⟨q⟩⟩ := mutualReach_iff.mp hxy
  have hsub : (irreducibleCycles Q x).Subsingleton :=
    commutative_vertexLoop_iff.mp (mem_commVertices_iff.mp (by simpa [commVertices_def] using hx))
  have hsub' : Subsingleton (irreducibleCycles Q x) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hsub ha hb)⟩
  let e := freeMonoidEquivVertexLoop Q x
  obtain ⟨w₁, hw₁⟩ := e.surjective ⟨ω.comp q⟩
  obtain ⟨w₂, hw₂⟩ := e.surjective ⟨ω'.comp q⟩
  have hwlen : w₁.toList.length = w₂.toList.length := by
    have hlist_len : ∀ (w : FreeMonoid (irreducibleCycles Q x)) (c : irreducibleCycles Q x),
        (e w).path.length = w.toList.length * c.1.path.length := by
      intro w c
      induction w using FreeMonoid.inductionOn' with
      | one => simp [map_one]
      | of_mul g tail ih =>
        rw [map_mul, freeMonoidEquivVertexLoop_of, VertexLoop.length_mul, ih,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
          Subsingleton.elim g c, Nat.add_comm 1, Nat.succ_mul, Nat.add_comm]
    rcases isEmpty_or_nonempty (irreducibleCycles Q x) with hemp | ⟨⟨c⟩⟩
    · have h0 : ∀ w : FreeMonoid (irreducibleCycles Q x), w.toList.length = 0 := fun w ↦ by
        by_contra h
        obtain ⟨a, _⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
        exact hemp.false a
      rw [h0 w₁, h0 w₂]
    · have h1 := hlist_len w₁ c
      have h2 := hlist_len w₂ c
      have hlen_eq : (e w₁).path.length = (e w₂).path.length := by
        rw [hw₁, hw₂]; simp [Quiver.Path.length_comp, hlen]
      exact Nat.mul_right_cancel (mem_irreducibleCycles_iff.mp c.2).1
        ((h1.symm.trans hlen_eq).trans h2)
  have hw_eq : w₁ = w₂ := by ext1; exact List.ext_getElem hwlen fun _ _ _ ↦ Subsingleton.elim _ _
  exact Quiver.Path.comp_injective_left q (congrArg VertexLoop.path (by rw [← hw₁, ← hw₂, hw_eq]))

private lemma peel_exit {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K]
    {x u v y : Q} (p₁ p₁' : Quiver.Path x u) (β : u ⟶ v) (p₂ p₂' : Quiver.Path v y)
    (huC : mutualReach Q x u) (hvC : ¬ mutualReach Q x v)
    (hp₁ : ∀ α ∈ p₁.toTotalList, mutualReach Q x α.left ∧ mutualReach Q x α.right)
    (hp₁' : ∀ α ∈ p₁'.toTotalList, mutualReach Q x α.left ∧ mutualReach Q x α.right)
    (hp₂_avoid : ∀ α ∈ p₂.toTotalList, ¬ mutualReach Q x α.left)
    (hp₂'_avoid : ∀ α ∈ p₂'.toTotalList, ¬ mutualReach Q x α.left)
    (hfilt₁ : p₁.toTotalList.Perm p₁'.toTotalList)
    (heq_mul : (pathPolyMat (K := K) (β.toPath.comp p₂)) * pathPolyMat p₁ =
      pathPolyMat (β.toPath.comp p₂') * pathPolyMat p₁') :
    (pathPolyMat (K := K) (β.toPath.comp p₂)) = pathPolyMat (β.toPath.comp p₂') ∧
      (pathPolyMat (K := K) p₁) = pathPolyMat p₁' := by
  let L := pathPolyMat (K := K) (β.toPath.comp p₂)
  let L' := pathPolyMat (K := K) (β.toPath.comp p₂')
  by_cases hxA : x ∈ noncommVertices Q
  · classical
    have huA : u ∈ noncommVertices Q := (mem_noncommVertices_iff_of_mutualReach huC).mp hxA
    have to_in : ∀ {q : Quiver.Path x u},
        (∀ α ∈ q.toTotalList, mutualReach Q x α.left ∧ mutualReach Q x α.right) →
        ∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q :=
      fun hq α hα ↦ ⟨(mem_noncommVertices_iff_of_mutualReach (hq α hα).1).mp hxA,
        (mem_noncommVertices_iff_of_mutualReach (hq α hα).2).mp hxA⟩
    have hp₁_in := to_in hp₁; have hp₁'_in := to_in hp₁'
    let x0 : Fin (vertexBlockDim Q x) := ⟨0, one_le_vertexBlockDim x⟩
    let x1 : Fin (vertexBlockDim Q x) := ⟨1, by rw [vertexBlockDim_of_mem hxA]; omega⟩
    let u0 : Fin (vertexBlockDim Q u) := ⟨0, one_le_vertexBlockDim u⟩
    let u1 : Fin (vertexBlockDim Q u) := ⟨1, by rw [vertexBlockDim_of_mem huA]; omega⟩
    let y0 : Fin (vertexBlockDim Q y) := ⟨0, one_le_vertexBlockDim y⟩
    have hsum_u : ∀ f : Fin (vertexBlockDim Q u) → PolyVar Q K, (∑ k, f k) = f u0 + f u1 :=
      fun f ↦
        Finset.sum_eq_add u0 u1 (by intro h; cases Fin.ext_iff.mp h)
          (fun k _ ⟨hka, hkb⟩ ↦ False.elim <| by
            have hk2 : k.1 < 2 := Nat.lt_of_lt_of_eq k.isLt (vertexBlockDim_of_mem huA)
            have hk : k.1 = 0 ∨ k.1 = 1 := by omega
            rcases hk with h0 | h1
            · exact hka (Fin.ext h0)
            · exact hkb (Fin.ext h1))
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)
    have ha_eq : (p₁.toTotalList.map (tauV (Q := Q) (K := K))).prod =
        (p₁'.toTotalList.map (tauV (Q := Q) (K := K))).prod := (hfilt₁.map _).prod_eq
    have hc_eq : (p₁.toTotalList.map (zetaV (Q := Q) (K := K))).prod =
        (p₁'.toTotalList.map (zetaV (Q := Q) (K := K))).prod := (hfilt₁.map _).prod_eq
    have hX_ne : ∀ g : Quiver.Total Q → Fin 3,
        (p₁.toTotalList.map fun α ↦ (MvPolynomial.X (α, g α) : PolyVar Q K)).prod ≠ 0 :=
      fun g ↦ List.prod_ne_zero fun h ↦ by
        rcases List.mem_map.mp h with ⟨_, _, h0⟩; exact MvPolynomial.X_ne_zero _ h0
    let killC : Quiver.Total Q × Fin 3 → PolyVar Q K := fun q ↦
      if q.2 = 1 ∧ mutualReach Q x q.1.left ∧ mutualReach Q x q.1.right then 0
      else MvPolynomial.X q
    let φC : PolyVar Q K →+* PolyVar Q K := (MvPolynomial.aeval (R := K) killC).toRingHom
    have hφC_keep : ∀ (q : Quiver.Path v y), (∀ α ∈ q.toTotalList, ¬ mutualReach Q x α.left) →
        (pathPolyMat (K := K) (β.toPath.comp q)).map φC = pathPolyMat (β.toPath.comp q) :=
      fun q hq ↦ aeval_pathMatrix_eq_self killC (β.toPath.comp q) fun γ hγ ↦ by
        rw [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath, List.mem_append,
          List.mem_singleton] at hγ
        have hnot : ¬ (mutualReach Q x γ.left ∧ mutualReach Q x γ.right) := by
          rcases hγ with rfl | hqm
          · exact fun h ↦ hvC h.2
          · exact fun h ↦ hq γ hqm h.1
        refine ⟨ite_eq_right_iff.mpr fun h ↦ absurd (show (0 : Fin 3) = 1 from h.1) (by decide),
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot,
          ite_eq_right_iff.mpr fun h ↦ absurd (show (2 : Fin 3) = 1 from h.1) (by decide)⟩
    have hφC_L := hφC_keep p₂ hp₂_avoid; have hφC_L' := hφC_keep p₂' hp₂'_avoid
    have hq00 : ∀ q : Quiver.Path x u,
        (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
        (pathPolyMat (K := K) q) u0 x0 = (q.toTotalList.map (tauV (Q := Q) (K := K))).prod := by
      intro q hq
      rw [pathPolyMat_inside_noncomm hxA huA q hq]
      change freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
        (FreeMonoid.ofList q.toTotalList.reverse) 0 0 = _
      rw [freeWordRep_00_ofList, List.map_reverse, List.prod_reverse]
    have hq10 : ∀ q : Quiver.Path x u,
        (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
        (pathPolyMat (K := K) q) u1 x0 = 0 := by
      intro q hq
      rw [pathPolyMat_inside_noncomm hxA huA q hq]
      change freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
        (FreeMonoid.ofList q.toTotalList.reverse) 1 0 = 0
      exact freeWordRep_10_ofList _ _ _ _
    have hq11 : ∀ q : Quiver.Path x u,
        (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
        (pathPolyMat (K := K) q) u1 x1 = (q.toTotalList.map (zetaV (Q := Q) (K := K))).prod := by
      intro q hq
      rw [pathPolyMat_inside_noncomm hxA huA q hq]
      change freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
        (FreeMonoid.ofList q.toTotalList.reverse) 1 1 = _
      rw [freeWordRep_11_ofList, List.map_reverse, List.prod_reverse]
    have hq01 : ∀ q : Quiver.Path x u,
        (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
        (pathPolyMat (K := K) q) u0 x1 =
          freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
            (FreeMonoid.ofList q.toTotalList.reverse) 0 1 := by
      intro q hq
      rw [pathPolyMat_inside_noncomm hxA huA q hq]; rfl
    have hL0 : ∀ i, L i u0 = L' i u0 := fun i ↦ by
      have hi0 := congrFun (congrFun heq_mul i) x0
      have h0 : ∀ (M : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q u)) (PolyVar Q K))
          (q : Quiver.Path x u),
          (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
          (M * pathPolyMat (K := K) q) i x0 =
            M i u0 * (q.toTotalList.map (tauV (Q := Q) (K := K))).prod :=
        fun M q hq ↦ by
          rw [Matrix.mul_apply, hsum_u, hq00 q hq, hq10 q hq, mul_zero, add_zero]
      rw [h0 L p₁ hp₁_in, h0 L' p₁' hp₁'_in, ← ha_eq] at hi0
      exact mul_right_cancel₀ (hX_ne fun _ ↦ 0) hi0
    have hL1 : ∀ i, L i u1 = L' i u1 := fun i ↦ by
      have hi1 := congrArg φC (congrFun (congrFun heq_mul i) x1)
      have h1 : ∀ (M : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q u)) (PolyVar Q K))
          (q : Quiver.Path x u),
          (∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q) →
          (∀ α ∈ q.toTotalList, mutualReach Q x α.left ∧ mutualReach Q x α.right) →
          M.map φC = M →
          φC ((M * pathPolyMat (K := K) q) i x1) =
            M i u1 * (q.toTotalList.map (zetaV (Q := Q) (K := K))).prod :=
        fun M q hq hqC hM ↦ by
          rw [Matrix.mul_apply, map_sum, hsum_u, map_mul, map_mul, hq01 q hq, hq11 q hq,
            freeWordRep_01_ofList, map_sum, Finset.sum_eq_zero (fun j _ ↦ ?_), mul_zero,
            zero_add]
          · have hMi : φC (M i u1) = M i u1 := by
              simpa [Matrix.map_apply] using congrFun (congrFun hM i) u1
            have hprod : φC (q.toTotalList.map (zetaV (Q := Q) (K := K))).prod =
                (q.toTotalList.map (zetaV (Q := Q) (K := K))).prod := by
              induction q.toTotalList with
              | nil => simp
              | cons α _ ih =>
                rw [List.map_cons, List.prod_cons, map_mul, ih]
                have hζ : φC (zetaV (Q := Q) (K := K) α) = zetaV α := by
                  change (MvPolynomial.aeval (R := K) killC) (MvPolynomial.X (α, 2)) = _
                  rw [MvPolynomial.aeval_X]
                  exact ite_eq_right_iff.mpr fun h ↦
                    absurd (show (2 : Fin 3) = 1 from h.1) (by decide)
                rw [hζ]
            rw [hMi, hprod]
          · have hjmem : q.toTotalList.reverse[j.1] ∈ q.toTotalList :=
              List.mem_reverse.mp (List.getElem_mem j.isLt)
            let α := q.toTotalList.reverse[j.1]
            have hη : φC (etaV (Q := Q) (K := K) α) = 0 := by
              change (MvPolynomial.aeval (R := K) killC) (MvPolynomial.X (α, 1)) = 0
              rw [MvPolynomial.aeval_X]
              exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, (hqC _ hjmem).1, (hqC _ hjmem).2⟩ h
            rw [map_mul, map_mul, hη, mul_zero, zero_mul]
      rw [h1 L p₁ hp₁_in hp₁ hφC_L, h1 L' p₁' hp₁'_in hp₁' hφC_L', ← hc_eq] at hi1
      exact mul_right_cancel₀ (hX_ne fun _ ↦ 2) hi1
    have hL_eq : L = L' := by
      apply Matrix.ext; intro i j
      have hj2 : j.1 < 2 := Nat.lt_of_lt_of_eq j.isLt (vertexBlockDim_of_mem huA)
      have hj : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hj with hj0 | hj1
      · rw [show j = u0 from Fin.ext hj0]; exact hL0 i
      · rw [show j = u1 from Fin.ext hj1]; exact hL1 i
    refine ⟨hL_eq, ?_⟩
    have heq_L : L * pathPolyMat (K := K) p₁ = L * pathPolyMat (K := K) p₁' := by
      change L * pathPolyMat (K := K) p₁ = L' * pathPolyMat (K := K) p₁' at heq_mul
      rw [← hL_eq] at heq_mul; exact heq_mul
    have hc11 : (pathPolyMat (K := K) p₁) u1 x1 = (pathPolyMat (K := K) p₁') u1 x1 := by
      rw [hq11 p₁ hp₁_in, hq11 p₁' hp₁'_in]; exact hc_eq
    have hp01 : (pathPolyMat (K := K) p₁) u0 x1 = (pathPolyMat (K := K) p₁') u0 x1 := by
      have h01 := congrFun (congrFun heq_L y0) x1
      rw [Matrix.mul_apply, Matrix.mul_apply, hsum_u, hsum_u, hc11] at h01
      exact mul_left_cancel₀ (pathPolyMat_00_ne_zero (β.toPath.comp p₂)) (add_right_cancel h01)
    apply Matrix.ext; intro i j
    have hi2 : i.1 < 2 := Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_mem huA)
    have hj2 : j.1 < 2 := Nat.lt_of_lt_of_eq j.isLt (vertexBlockDim_of_mem hxA)
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    have hj : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · rw [show i = u0 from Fin.ext hi0, show j = x0 from Fin.ext hj0,
        hq00 p₁ hp₁_in, hq00 p₁' hp₁'_in]
      exact ha_eq
    · rw [show i = u0 from Fin.ext hi0, show j = x1 from Fin.ext hj1]; exact hp01
    · rw [show i = u1 from Fin.ext hi1, show j = x0 from Fin.ext hj0,
        hq10 p₁ hp₁_in, hq10 p₁' hp₁'_in]
    · rw [show i = u1 from Fin.ext hi1, show j = x1 from Fin.ext hj1]; exact hc11
  · have huB : u ∉ noncommVertices Q := mt (mem_noncommVertices_iff_of_mutualReach huC).mpr hxA
    have to_out : ∀ {q : Quiver.Path x u},
        (∀ α ∈ q.toTotalList, mutualReach Q x α.left ∧ mutualReach Q x α.right) →
        ∀ α ∈ q.toTotalList, α.left ∉ noncommVertices Q ∧ α.right ∉ noncommVertices Q :=
      fun hq α hα ↦ ⟨mt (mem_noncommVertices_iff_of_mutualReach (hq α hα).1).mpr hxA,
        mt (mem_noncommVertices_iff_of_mutualReach (hq α hα).2).mpr hxA⟩
    let u0 : Fin (vertexBlockDim Q u) := ⟨0, one_le_vertexBlockDim u⟩
    let x0 : Fin (vertexBlockDim Q x) := ⟨0, one_le_vertexBlockDim x⟩
    have hu_uniq : ∀ i : Fin (vertexBlockDim Q u), i = u0 := fun i ↦ by
      have hi1 : i.1 < 1 := Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_notMem huB)
      exact Fin.ext (Nat.lt_one_iff.mp hi1)
    have hx_uniq : ∀ j : Fin (vertexBlockDim Q x), j = x0 := fun j ↦ by
      have hj1 : j.1 < 1 := Nat.lt_of_lt_of_eq j.isLt (vertexBlockDim_of_notMem hxA)
      exact Fin.ext (Nat.lt_one_iff.mp hj1)
    have hp₁_mat : (pathPolyMat (K := K) p₁) = pathPolyMat p₁' := by
      apply Matrix.ext; intro i j
      rw [hu_uniq i, hx_uniq j, pathPolyMat_inside_comm hxA huB p₁ (to_out hp₁),
        pathPolyMat_inside_comm hxA huB p₁' (to_out hp₁')]
      exact (hfilt₁.map _).prod_eq
    refine ⟨?_, hp₁_mat⟩
    apply Matrix.ext; intro i j; rw [hu_uniq j]
    have hi0 := congrFun (congrFun heq_mul i) x0
    rw [Matrix.mul_apply, Matrix.mul_apply, hp₁_mat,
      Finset.sum_eq_single u0 (fun k _ hk ↦ absurd (hu_uniq k) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single u0 (fun k _ hk ↦ absurd (hu_uniq k) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hi0
    have hne : (pathPolyMat (K := K) p₁') u0 x0 ≠ 0 := hp₁_mat ▸ pathPolyMat_00_ne_zero p₁
    exact mul_right_cancel₀ hne hi0

private lemma pathPolyMat_injective_aux {Q : Type u} [Quiver.{v} Q] {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ {x y : Q} (ω ω' : Quiver.Path x y), ω.length ≤ n →
      (pathPolyMat ω : Matrix _ _ (PolyVar Q K)) = pathPolyMat ω' → ω = ω' := by
  intro n
  induction n with
  | zero =>
    intro x y ω ω' hlen heq
    have h0 : ω.length = 0 := Nat.eq_zero_of_le_zero hlen
    have h0' : ω'.length = 0 := by
      simpa using (toTotalList_perm_of_pathPolyMat_eq heq).length_eq.symm.trans (by simp [h0])
    have hx : x = y := ω.eq_of_length_zero h0
    subst hx; rw [ω.eq_nil_of_length_zero h0, ω'.eq_nil_of_length_zero h0']
  | succ n ih =>
    intro x y ω ω' hlen heq
    classical
    have hperm := toTotalList_perm_of_pathPolyMat_eq heq
    let C : Set Q := {z | mutualReach Q x z}
    have hxC : x ∈ C := (equivalence_mutualReach Q).refl x
    rcases split_first_exit C hxC ω with hinside | ⟨u, v, p₁, β, p₂, rfl, hp₁, huC, hvC⟩
    · have hyC : y ∈ C := match ω with | .nil => hxC | .cons _ e => hinside ⟨_, _, e⟩ (by simp)
      by_cases hxA : x ∈ noncommVertices Q
      · have hyA : y ∈ noncommVertices Q := (mem_noncommVertices_iff_of_mutualReach hyC).mp hxA
        have hleft := left_mem_of_right_mem C hxC ω hinside
        have hinside' : ∀ α ∈ ω'.toTotalList, α.right ∈ C :=
          fun α hα ↦ hinside α (hperm.symm.subset hα)
        have hleft' := left_mem_of_right_mem C hxC ω' hinside'
        have to_in : ∀ {q : Quiver.Path x y},
            (∀ α ∈ q.toTotalList, α.left ∈ C) → (∀ α ∈ q.toTotalList, α.right ∈ C) →
            ∀ α ∈ q.toTotalList, α.left ∈ noncommVertices Q ∧ α.right ∈ noncommVertices Q :=
          fun hl hr α hα ↦ ⟨(mem_noncommVertices_iff_of_mutualReach (hl α hα)).mp hxA,
            (mem_noncommVertices_iff_of_mutualReach (hr α hα)).mp hxA⟩
        have hfree : freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
            (FreeMonoid.ofList ω.toTotalList.reverse) =
            freeWordRep (tauV (Q := Q) (K := K)) etaV zetaV
              (FreeMonoid.ofList ω'.toTotalList.reverse) := by
          apply Matrix.ext; intro i j
          have hij := congrFun (congrFun heq
            ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (vertexBlockDim_of_mem hyA).symm⟩)
            ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (vertexBlockDim_of_mem hxA).symm⟩
          rwa [pathPolyMat_inside_noncomm hxA hyA ω (to_in hleft hinside),
            pathPolyMat_inside_noncomm hxA hyA ω' (to_in hleft' hinside')] at hij
        have hrev := congrArg FreeMonoid.toList (freeWordRep_mvPolynomial_injective hfree)
        exact Quiver.Path.toTotalList_injective x y (List.reverse_injective hrev)
      · exact path_eq_of_length_eq_inside_comm hxA hyC (by simpa using hperm.length_eq)
    · rcases split_first_exit C hxC ω' with hinside' | ⟨u', v', p₁', β', p₂', rfl, hp₁', _, hv'C⟩
      · exact absurd (hinside' ⟨u, v, β⟩ (hperm.subset (by simp))) hvC
      · have hp₂_avoid := tail_avoids_scc ⟨p₁.comp β.toPath⟩ hvC p₂
        have hp₂'_avoid := tail_avoids_scc ⟨p₁'.comp β'.toPath⟩ hv'C p₂'
        have hmem : (⟨u, v, β⟩ : Quiver.Total Q) ∈
            ((p₁'.comp β'.toPath).comp p₂').toTotalList := hperm.subset (by simp)
        simp only [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath,
          List.mem_append, List.mem_singleton] at hmem
        have hβ_eq : (⟨u', v', β'⟩ : Quiver.Total Q) = ⟨u, v, β⟩ := by
          rcases hmem with (h1 | h2) | h3
          · exact absurd (hp₁' ⟨u, v, β⟩ h1) hvC
          · exact h2.symm
          · exact absurd huC (hp₂'_avoid ⟨u, v, β⟩ h3).1
        cases hβ_eq
        have hleft₁ := left_mem_of_right_mem C hxC p₁ hp₁
        have hleft₁' := left_mem_of_right_mem C hxC p₁' hp₁'
        have hfilt₁ : p₁.toTotalList.Perm p₁'.toTotalList := by
          have hf := hperm.filter (fun α : Quiver.Total Q ↦ decide (α.right ∈ C))
          have hfill : ∀ (q₁ : Quiver.Path x u) (q₂ : Quiver.Path v y),
              (∀ α ∈ q₁.toTotalList, α.right ∈ C) →
              (∀ α ∈ q₂.toTotalList, ¬ mutualReach Q x α.right) →
              (((q₁.comp β.toPath).comp q₂).toTotalList).filter
                (fun α : Quiver.Total Q ↦ decide (α.right ∈ C)) = q₁.toTotalList := by
            intro q₁ q₂ hq₁ hq₂
            simp only [Quiver.Path.toTotalList_comp, Quiver.Path.toTotalList_toPath,
              List.filter_append, List.filter_cons, List.filter_nil]
            rw [List.filter_eq_self.mpr (fun α hα ↦ decide_eq_true (hq₁ α hα)),
              List.filter_eq_nil_iff.mpr (fun α hα ↦ by
                simp only [decide_eq_true_eq]; exact hq₂ α hα)]
            simp [decide_eq_false hvC]
          rw [hfill p₁ p₂ hp₁ (fun α hα ↦ (hp₂_avoid α hα).2),
            hfill p₁' p₂' hp₁' (fun α hα ↦ (hp₂'_avoid α hα).2)] at hf
          exact hf
        have hlen₁ : p₁.length ≤ n := by
          simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hlen; omega
        have hlen₂ : p₂.length ≤ n := by
          simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hlen; omega
        have heq_mul : pathPolyMat (K := K) (β.toPath.comp p₂) * pathPolyMat p₁ =
            pathPolyMat (β.toPath.comp p₂') * pathPolyMat p₁' := by
          simpa only [pathPolyMat_comp, pathPolyMat_toPath, Matrix.mul_assoc] using heq
        obtain ⟨hL_eq, hp₁_mat⟩ := peel_exit p₁ p₁' β p₂ p₂' huC hvC
          (fun α hα ↦ ⟨hleft₁ α hα, hp₁ α hα⟩) (fun α hα ↦ ⟨hleft₁' α hα, hp₁' α hα⟩)
          (fun α hα ↦ (hp₂_avoid α hα).1) (fun α hα ↦ (hp₂'_avoid α hα).1) hfilt₁ heq_mul
        have hp₂_mat : (pathPolyMat (K := K) p₂) = pathPolyMat p₂' :=
          right_cancel_arrowMatrix β (fun hm ↦ (hp₂_avoid ⟨u, v, β⟩ hm).1 huC)
            (fun hm ↦ (hp₂'_avoid ⟨u, v, β⟩ hm).1 huC)
            (by simpa only [pathPolyMat_comp, pathPolyMat_toPath] using hL_eq)
        obtain rfl : p₂ = p₂' := ih p₂ p₂' hlen₂ hp₂_mat
        obtain rfl : p₁ = p₁' := ih p₁ p₁' hlen₁ hp₁_mat
        rfl

private abbrev RepIdx (Q : Type u) [Quiver.{v} Q] := Σ x : Q, Fin (vertexBlockDim Q x)

private noncomputable def blockEmbed {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    {x y : Q} (A : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R) :
    Matrix (RepIdx Q) (RepIdx Q) R := by
  classical
  exact Matrix.of fun r c ↦
    if hr : r.1 = y then if hc : c.1 = x then A (hr ▸ r.2) (hc ▸ c.2) else 0 else 0

private lemma blockEmbed_apply_same {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    {x y : Q} (A : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R)
    (i : Fin (vertexBlockDim Q y)) (j : Fin (vertexBlockDim Q x)) :
    blockEmbed A ⟨y, i⟩ ⟨x, j⟩ = A i j := by
  classical
  change (if hr : y = y then if hc : x = x then A (hr ▸ i) (hc ▸ j) else 0 else 0) = _; simp

private lemma blockEmbed_apply_of_ne {Q : Type u} [Quiver.{v} Q] {R : Type*} [Zero R]
    {x y : Q} (A : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R)
    {r c : RepIdx Q} (h : r.1 ≠ y ∨ c.1 ≠ x) : blockEmbed A r c = 0 := by
  classical
  change (if hr : r.1 = y then if hc : c.1 = x then A (hr ▸ r.2) (hc ▸ c.2) else 0 else 0) = 0
  rcases h with hr | hc
  · simp [hr]
  · by_cases hr : r.1 = y <;> simp [hr, hc]

private lemma blockEmbed_mul_of_eq {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    {R : Type*} [NonUnitalNonAssocSemiring R] {a b c : Q}
    (A : Matrix (Fin (vertexBlockDim Q b)) (Fin (vertexBlockDim Q a)) R)
    (B : Matrix (Fin (vertexBlockDim Q a)) (Fin (vertexBlockDim Q c)) R) :
    blockEmbed A * blockEmbed B = blockEmbed (A * B) := by
  classical
  ext r c'
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · by_cases hr : r.1 = b
    · by_cases hc : c'.1 = c
      · rcases r, c' with ⟨⟨r₁, r₂⟩, ⟨c₁, c₂⟩⟩
        dsimp only at hr hc; subst hr hc
        rw [blockEmbed_apply_same, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [blockEmbed_apply_same, blockEmbed_apply_same]
      · rw [blockEmbed_apply_of_ne (A * B) (Or.inr hc)]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [blockEmbed_apply_of_ne B (Or.inr hc), mul_zero]
    · rw [blockEmbed_apply_of_ne (A * B) (Or.inl hr)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [blockEmbed_apply_of_ne A (Or.inl hr), zero_mul]
  · intro z _ hza
    exact Finset.sum_eq_zero fun k _ ↦ by rw [blockEmbed_apply_of_ne A (Or.inr hza), zero_mul]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private lemma blockEmbed_mul_of_ne {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    {R : Type*} [NonUnitalNonAssocSemiring R] {a b c d : Q} (hne : a ≠ c)
    (A : Matrix (Fin (vertexBlockDim Q b)) (Fin (vertexBlockDim Q a)) R)
    (B : Matrix (Fin (vertexBlockDim Q c)) (Fin (vertexBlockDim Q d)) R) :
    blockEmbed A * blockEmbed B = 0 := by
  ext r c'
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hza : z = a
  · rw [blockEmbed_apply_of_ne B (Or.inl (hza ▸ hne)), mul_zero]
  · rw [blockEmbed_apply_of_ne A (Or.inr hza), zero_mul]

private lemma map_blockEmbed {Q : Type u} [Quiver.{v} Q] {R₁ R₂ : Type*}
    [Semiring R₁] [Semiring R₂] (φ : R₁ →+* R₂) {x y : Q}
    (A : Matrix (Fin (vertexBlockDim Q y)) (Fin (vertexBlockDim Q x)) R₁) :
    (blockEmbed A).map φ = @blockEmbed Q _ R₂ _ x y (A.map φ) := by
  classical
  ext r c
  change φ (if hr : r.1 = y then if hc : c.1 = x then A _ _ else 0 else 0) =
    if hr : r.1 = y then if hc : c.1 = x then φ (A _ _) else 0 else 0
  split_ifs <;> simp

/-- Block-matrix representation of `PathSemigroup Q` of size `|A| + |Q_0|`. -/
noncomputable def pathSemigroupMatrixRep {Q : Type u} [Quiver.{v} Q] [Fintype Q]
    {R : Type*} [CommRing R] (τ η ζ : Quiver.Total Q → R) :
    PathSemigroup Q →ₙ*
      Matrix (Fin ((noncommVertices Q).ncard + Fintype.card Q))
        (Fin ((noncommVertices Q).ncard + Fintype.card Q)) R :=
  let e : RepIdx Q ≃ Fin ((noncommVertices Q).ncard + Fintype.card Q) :=
    (Fintype.equivFin (RepIdx Q)).trans
      (finCongr (by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_fin]
        exact sum_vertexBlockDim_eq))
  let blockHom : PathSemigroup Q →ₙ* Matrix (RepIdx Q) (RepIdx Q) R :=
    { toFun := fun s ↦ s.toOption.elim 0 fun p ↦ blockEmbed (pathMatrix τ η ζ p.2.2)
      map_mul' := fun s₁ s₂ ↦ by
        rcases s₁.eq_zero_or_ofPath with rfl | ⟨⟨a, b, p⟩, rfl⟩
        · simp
        · rcases s₂.eq_zero_or_ofPath with rfl | ⟨⟨c, d, q⟩, rfl⟩
          · simp
          · simp only [PathSemigroup.toOption_ofPath, Option.elim_some]
            by_cases hda : d = a
            · subst hda
              rw [PathSemigroup.ofPath_mul_ofPath_of_comp, PathSemigroup.toOption_ofPath,
                Option.elim_some, blockEmbed_mul_of_eq, pathMatrix_comp]
            · rw [PathSemigroup.ofPath_mul_ofPath_of_not_comp hda, PathSemigroup.toOption_zero,
                Option.elim_none, blockEmbed_mul_of_ne (fun h ↦ hda h.symm)] }
  (Matrix.reindexRingEquiv R e).toMulEquiv.toMulHom.comp blockHom

/-- `pathSemigroupMatrixRep` is injective whenever the `3 * |Q_1|` parameters are algebraically
independent over a subfield `K`. -/
theorem pathSemigroupMatrixRep_injective_of_algebraicIndependent {Q : Type u} [Quiver.{v} Q]
    [Fintype Q] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {X : Quiver.Total Q × Fin 3 → Ω} (hX : AlgebraicIndependent K X) :
    Function.Injective (pathSemigroupMatrixRep (Q := Q) (R := Ω)
      (fun α ↦ X (α, 0)) (fun α ↦ X (α, 1)) (fun α ↦ X (α, 2))) := by
  let φ : PolyVar Q K →+* Ω := (MvPolynomial.aeval X).toRingHom
  have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hX
  intro s₁ s₂ hs
  have hs_block := (Matrix.reindexRingEquiv Ω _).injective hs
  have hs_poly : (s₁.toOption.elim 0 fun p ↦ blockEmbed (pathPolyMat (K := K) p.2.2)) =
      s₂.toOption.elim 0 fun p ↦ blockEmbed (pathPolyMat (K := K) p.2.2) := by
    apply Matrix.ext; intro r c
    apply hφ_inj
    have hentry := congrFun (congrFun hs_block r) c
    have hmap : ∀ s : PathSemigroup Q,
        (s.toOption.elim 0 fun p ↦ blockEmbed (pathPolyMat (K := K) p.2.2)).map φ =
          s.toOption.elim 0 fun p ↦ blockEmbed (pathMatrix (fun α ↦ X (α, 0))
            (fun α ↦ X (α, 1)) (fun α ↦ X (α, 2)) p.2.2) := by
      intro s
      rcases s.eq_zero_or_ofPath with rfl | ⟨⟨a, b, p⟩, rfl⟩
      · simp
      · simp only [PathSemigroup.toOption_ofPath, Option.elim_some, map_blockEmbed]
        have hτ : φ ∘ tauV = fun α ↦ X (α, 0) := funext fun α ↦ by simp [φ, tauV]
        have hη : φ ∘ etaV = fun α ↦ X (α, 1) := funext fun α ↦ by simp [φ, etaV]
        have hζ : φ ∘ zetaV = fun α ↦ X (α, 2) := funext fun α ↦ by simp [φ, zetaV]
        congr 1; exact (map_pathMatrix φ tauV etaV zetaV p).trans (by rw [hτ, hη, hζ])
    rw [← Matrix.map_apply (f := φ), ← Matrix.map_apply (f := φ), hmap s₁, hmap s₂]
    exact hentry
  rcases s₁.eq_zero_or_ofPath with rfl | ⟨⟨x₁, y₁, p₁⟩, rfl⟩
  · rcases s₂.eq_zero_or_ofPath with rfl | ⟨⟨x₂, y₂, p₂⟩, rfl⟩
    · rfl
    · exfalso
      have h00 := congrFun (congrFun hs_poly ⟨y₂, ⟨0, one_le_vertexBlockDim y₂⟩⟩)
        ⟨x₂, ⟨0, one_le_vertexBlockDim x₂⟩⟩
      simp only [PathSemigroup.toOption_zero, Option.elim_none, Matrix.zero_apply,
        PathSemigroup.toOption_ofPath, Option.elim_some, blockEmbed_apply_same] at h00
      exact pathPolyMat_00_ne_zero p₂ h00.symm
  · rcases s₂.eq_zero_or_ofPath with rfl | ⟨⟨x₂, y₂, p₂⟩, rfl⟩
    · exfalso
      have h00 := congrFun (congrFun hs_poly ⟨y₁, ⟨0, one_le_vertexBlockDim y₁⟩⟩)
        ⟨x₁, ⟨0, one_le_vertexBlockDim x₁⟩⟩
      simp only [PathSemigroup.toOption_ofPath, Option.elim_some, blockEmbed_apply_same,
        PathSemigroup.toOption_zero, Option.elim_none, Matrix.zero_apply] at h00
      exact pathPolyMat_00_ne_zero p₁ h00
    · simp only [PathSemigroup.toOption_ofPath, Option.elim_some] at hs_poly
      have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
        by_contra hne
        have h00 := congrFun (congrFun hs_poly ⟨y₁, ⟨0, one_le_vertexBlockDim y₁⟩⟩)
          ⟨x₁, ⟨0, one_le_vertexBlockDim x₁⟩⟩
        rw [blockEmbed_apply_same, blockEmbed_apply_of_ne _ (by tauto)] at h00
        exact pathPolyMat_00_ne_zero p₁ h00
      obtain ⟨rfl, rfl⟩ := hxy
      have hmat : (pathPolyMat (K := K) p₁) = pathPolyMat p₂ := by
        apply Matrix.ext; intro i j
        have h1 := congrFun (congrFun hs_poly ⟨y₁, i⟩) ⟨x₁, j⟩
        rwa [blockEmbed_apply_same, blockEmbed_apply_same] at h1
      obtain rfl := pathPolyMat_injective_aux p₁.length p₁ p₂ le_rfl hmat
      rfl

/-- Exact effective dimension of `PathSemigroup Q` over any field extension `Ω / K` admitting
an algebraically independent family indexed by `Quiver.Total Q × Fin 3`. -/
theorem effectiveDim_pathSemigroup_eq_of_algebraicIndependent {Q : Type u} [Quiver.{v} Q]
    [Fintype Q] [Nonempty Q] {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {X : Quiver.Total Q × Fin 3 → Ω} (hX : AlgebraicIndependent K X) :
    effectiveDim Ω (PathSemigroup Q) = ((noncommVertices Q).ncard + Fintype.card Q : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine effectiveDim_le_of_injective (Nat.add_pos_right _ Fintype.card_pos)
      (pathSemigroupMatrixRep (fun α ↦ X (α, 0)) (fun α ↦ X (α, 1)) (fun α ↦ X (α, 2)))
      (pathSemigroupMatrixRep_injective_of_algebraicIndependent hX)
  · simpa [Nat.card_eq_fintype_card] using le_effectiveDim_pathSemigroup Ω Q

/-- Exact effective dimension of `PathSemigroup Q` over the purely transcendental field
`FractionRing (MvPolynomial (Quiver.Total Q × Fin 3) ℚ)`. -/
theorem effectiveDim_pathSemigroup_fractionRing (Q : Type u) [Quiver.{v} Q] [Fintype Q]
    [Nonempty Q] :
    effectiveDim (FractionRing (MvPolynomial (Quiver.Total Q × Fin 3) ℚ)) (PathSemigroup Q) =
      ((noncommVertices Q).ncard + Fintype.card Q : ℕ∞) :=
  effectiveDim_pathSemigroup_eq_of_algebraicIndependent
    (MvPolynomial.algebraicIndependent_fractionRingX ℚ (Quiver.Total Q × Fin 3))

/-- Main formula for the minimal effective dimension of the path semigroup of a finite nonempty
quiver over `k_Q := FractionRing (MvPolynomial (Quiver.Total Q × Fin 3) ℚ)`. -/
theorem thm21 (Q : Type u) [Quiver.{v} Q] [Finite Q] [Nonempty Q] :
    effectiveDim (FractionRing (MvPolynomial (Quiver.Total Q × Fin 3) ℚ)) (PathSemigroup Q) =
      ((noncommVertices Q).ncard + Nat.card Q : ℕ∞) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card]
  exact effectiveDim_pathSemigroup_fractionRing Q

end PathMatrixRep

/-! ### Joint non-vacuity witness -/

section NonVacuityWitness

/-- Two-vertex quiver carrier `{v₀, v₁}` witnessing nonempty `noncommVertices` and nonempty
`commVertices`. -/
inductive WitnessVertex : Type
  | v₀ : WitnessVertex
  | v₁ : WitnessVertex
  deriving DecidableEq

/-- Directed arrows of `WitnessVertex`: two loops at `v₀` and one bridge `v₀ ⟶ v₁`. -/
inductive WitnessArrow : WitnessVertex → WitnessVertex → Type
  | loop₀ : WitnessArrow .v₀ .v₀
  | loop₁ : WitnessArrow .v₀ .v₀
  | bridge : WitnessArrow .v₀ .v₁

/-- Finite vertex type instance for `WitnessVertex`. -/
instance : Fintype WitnessVertex where
  elems := {.v₀, .v₁}
  complete x := by cases x <;> simp

/-- Nonempty instance for `WitnessVertex`. -/
instance : Nonempty WitnessVertex := ⟨.v₀⟩

/-- Quiver structure on `WitnessVertex` with arrows given by `WitnessArrow`. -/
instance : Quiver WitnessVertex := ⟨WitnessArrow⟩

private lemma witness_v₀_mem_noncommVertices :
    WitnessVertex.v₀ ∈ noncommVertices WitnessVertex := by
  rw [mem_noncommVertices_iff]
  intro hcomm
  let a : VertexLoop WitnessVertex .v₀ :=
    ⟨Quiver.Hom.toPath (WitnessArrow.loop₀ : WitnessVertex.v₀ ⟶ WitnessVertex.v₀)⟩
  let b : VertexLoop WitnessVertex .v₀ :=
    ⟨Quiver.Hom.toPath (WitnessArrow.loop₁ : WitnessVertex.v₀ ⟶ WitnessVertex.v₀)⟩
  cases congrArg VertexLoop.path (hcomm a b)

private lemma witness_v₁_mem_commVertices :
    WitnessVertex.v₁ ∈ commVertices WitnessVertex := by
  rw [mem_commVertices_iff]
  intro a b
  have hnil : ∀ p : Quiver.Path WitnessVertex.v₁ WitnessVertex.v₁, p = Quiver.Path.nil := by
    intro p; by_contra hne
    obtain ⟨_, e, _, _⟩ :=
      p.length_ne_zero_iff_eq_comp.mp fun h0 ↦ hne (p.eq_nil_of_length_zero h0)
    cases e
  ext; rw [VertexLoop.mul_path, VertexLoop.mul_path, hnil a.path, hnil b.path]

/-- Joint non-vacuity witness simultaneously verifying nontriviality and commutativity criteria,
irreducible cycle generation, mutual-reachability separation, and `thm21` on `WitnessVertex`. -/
theorem witness_pathSemigroupEffectiveDim :
    Nontrivial (irreducibleCycles WitnessVertex .v₀) ∧
    (irreducibleCycles WitnessVertex .v₁).Subsingleton ∧
    ¬ mutualReach WitnessVertex .v₀ .v₁ ∧
    (noncommVertices WitnessVertex).Nonempty ∧
    (commVertices WitnessVertex).Nonempty ∧
    effectiveDim (FractionRing (MvPolynomial (Quiver.Total WitnessVertex × Fin 3) ℚ))
      (PathSemigroup WitnessVertex) = 3 := by
  have hv₀ := witness_v₀_mem_noncommVertices
  have hv₁ := witness_v₁_mem_commVertices
  have hset : noncommVertices WitnessVertex = {.v₀} := by
    ext x
    cases x with
    | v₀ => simp [hv₀]
    | v₁ =>
      have hv₁' : WitnessVertex.v₁ ∉ noncommVertices WitnessVertex := by
        simpa [commVertices_def] using hv₁
      simp [hv₁']
  have hcardA : (noncommVertices WitnessVertex).ncard = 1 := by rw [hset, Set.ncard_singleton]
  have hcardQ : Fintype.card WitnessVertex = 2 := by decide
  refine ⟨mem_noncommVertices_iff_nontrivial.mp hv₀,
    commutative_vertexLoop_iff.mp (mem_commVertices_iff.mp hv₁), ?_,
    ⟨.v₀, hv₀⟩, ⟨.v₁, hv₁⟩, ?_⟩
  · intro h
    rw [mutualReach_iff] at h
    obtain ⟨_, ⟨q⟩⟩ := h
    obtain ⟨_, e, _, _⟩ := q.length_ne_zero_iff_eq_comp.mp fun h0 ↦
      absurd (q.eq_of_length_zero h0) (by decide)
    cases e
  · rw [effectiveDim_pathSemigroup_fractionRing, hcardA, hcardQ]; norm_num

end NonVacuityWitness

end Papers.arxiv_1402_4601
