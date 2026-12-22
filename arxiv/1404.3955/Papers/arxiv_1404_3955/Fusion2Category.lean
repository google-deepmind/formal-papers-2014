/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, Kevin Walker, "The centre
   of the extended Haagerup subfactor has 22 simple objects", arXiv:1404.3955 (v1),
   https://arxiv.org/abs/1404.3955. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1404_3955.AlgebraicDecomposition

/-!
# Fusion 2-categories, their centres, and Theorem 2.1

This module formalizes Section 1 of Morrison and Walker (arXiv:1404.3955v1) and the first result
of Section 2.

The paper works with a fusion 2-category `C` (for instance the two fusion categories and two
bimodule categories of a subfactor) and its centre `Z(C)`, and uses only four facts about them,
Facts 1 to 4, all quoted from the literature. As the paper says, "the only input is the fusion
ring `K(C)` and the dimension function". Accordingly we do not construct `Z(C)`. The structure
`Fusion2CategoryCenterData K` records

* the Grothendieck ring of `C` with its dimension function, valued in a field `K`: the simple
  1-morphisms, their fusion multiplicities, units, duals and dimensions;
* the simple objects of `Z(C)`, their dimensions, and the multiplicities of the induction
  functors `I_a : End_C(a) → Z(C)`;
* Facts 1 to 4 as hypotheses on these data.

## Main definitions

For an enumeration `eEnd` of the simple endomorphisms of all objects of `C` and an enumeration
`eCenter` of the simple objects of `Z(C)`:

* `Fusion2CategoryCenterData.annularHomMatrix`: the matrix `M` with entries
  `dim Hom_{Z(C)}(I(X), I(Y))`, computed by Equation (1.1);
* `Fusion2CategoryCenterData.stackedIndMatrix`: the induction matrix `A`, made by stacking the
  matrices `A_a` of the functors `I_a`;
* `Fusion2CategoryCenterData.paddedDimVec`: the vector `v_a` of dimensions of the simple
  endomorphisms of `a`, padded with zeroes.

## Main results

* `theorem_2_1_induction_isAlgDecomp` (Theorem 2.1): `A` is an algebraic decomposition of
  `(M, {v_a}, dim(C))`.
* `annularHomMatrix_mulVec_totalDim`: the remark after Theorem 2.1 that `k * dim(C)` is an
  eigenvalue of `M`, where `k` is the number of objects of `C`. We prove this when `C` is
  connected, which the remark needs.
* `trivialFusion2CategoryData`: the structure is inhabited, by the fusion category of vector
  spaces.

## How the statements here differ from the paper

Fact 3 says that induction `I : End_C(a) → Z(C)` is a pivotal functor inducing a ring
homomorphism and preserving dimensions. These properties belong to its adjoint, the restriction
functor `Z(C) → End_C(a)`. What is used later is the resulting formula
`dim(U) = ∑ X, A_a(X, U) * dim(X)` for a simple object `U` of `Z(C)`, and this is what the field
`fact3_dim_restrict` records.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-- The Grothendieck ring of a fusion 2-category `C`, with dimensions in a field `K`, together
with the data of its centre `Z(C)` used in Section 1: the simple objects of `Z(C)`, their
dimensions, and the induction multiplicities, subject to Facts 1 to 4.

The first group of fields, up to `globalDim_eq`, is the fusion ring `K(C)` and its dimension
function, which Section 1 takes as given. The second group describes `Z(C)` and states the four
facts about it that the paper quotes. -/
structure Fusion2CategoryCenterData (K : Type*) [Field K] where
  /-- The objects of the fusion 2-category `C`, finitely many. -/
  Obj : Type
  /-- There are finitely many objects. -/
  [instFintypeObj : Fintype Obj]
  /-- Equality of objects is decidable. -/
  [instDecEqObj : DecidableEq Obj]
  /-- The simple 1-morphisms in `Hom_C(a, b)`, up to isomorphism. For `a = b` these are the
  simple objects of the fusion category `End_C(a)`. -/
  HomSimple : Obj → Obj → Type
  /-- There are finitely many simple 1-morphisms between two objects. -/
  [instFintypeHom : ∀ a b, Fintype (HomSimple a b)]
  /-- Equality of simple 1-morphisms is decidable. -/
  [instDecEqHom : ∀ a b, DecidableEq (HomSimple a b)]
  /-- The fusion multiplicity `homMult f g h = dim Hom²_C(h, f ⊗ g)` of the simple 1-morphism
  `h` in the composite `f ⊗ g`. These are the structure constants of the fusion ring `K(C)`, in
  terms of which Equation (1.1) is written. -/
  homMult : ∀ {a b c : Obj}, HomSimple a b → HomSimple b c → HomSimple a c → ℕ
  /-- Composition of 1-morphisms is associative in `K(C)`. -/
  homMult_assoc : ∀ {a b c d : Obj} (f : HomSimple a b) (g : HomSimple b c)
    (h : HomSimple c d) (k : HomSimple a d),
    ∑ u : HomSimple a c, homMult f g u * homMult u h k =
      ∑ v : HomSimple b d, homMult g h v * homMult f v k
  /-- The identity 1-morphism of the object `a`, which is simple. -/
  unit : ∀ a : Obj, HomSimple a a
  /-- The identity 1-morphism is a left unit in `K(C)`. -/
  homMult_unit_left : ∀ {a b : Obj} (f g : HomSimple a b),
    homMult (unit a) f g = if f = g then 1 else 0
  /-- The identity 1-morphism is a right unit in `K(C)`. -/
  homMult_unit_right : ∀ {a b : Obj} (f g : HomSimple a b),
    homMult f (unit b) g = if f = g then 1 else 0
  /-- The dual `f*` of a simple 1-morphism `f`. -/
  dual : ∀ {a b : Obj}, HomSimple a b → HomSimple b a
  /-- The double dual of a simple 1-morphism is itself. -/
  dual_involutive : ∀ {a b : Obj} (f : HomSimple a b), dual (dual f) = f
  /-- Frobenius reciprocity on the left: `g` occurs in `f* ⊗ h` as often as `h` occurs in
  `f ⊗ g`. -/
  homMult_dual_left : ∀ {a b c : Obj} (f : HomSimple a b) (g : HomSimple b c)
    (h : HomSimple a c), homMult (dual f) h g = homMult f g h
  /-- Frobenius reciprocity on the right: `f` occurs in `h ⊗ g*` as often as `h` occurs in
  `f ⊗ g`. -/
  homMult_dual_right : ∀ {a b c : Obj} (f : HomSimple a b) (g : HomSimple b c)
    (h : HomSimple a c), homMult h (dual g) f = homMult f g h
  /-- The dimension function on the simple 1-morphisms of `C`, with values in `K`. In the
  paper `K` is the number field `ℚ(d)`. -/
  dimHom : ∀ a b : Obj, HomSimple a b → K
  /-- The identity 1-morphism has dimension `1`. -/
  dimHom_unit : ∀ a : Obj, dimHom a a (unit a) = 1
  /-- A simple 1-morphism and its dual have the same dimension. -/
  dimHom_dual : ∀ {a b : Obj} (f : HomSimple a b), dimHom b a (dual f) = dimHom a b f
  /-- The dimension function is multiplicative: `dim(f) * dim(g) = dim(f ⊗ g)`. -/
  dimHom_mul : ∀ {a b c : Obj} (f : HomSimple a b) (g : HomSimple b c),
    dimHom a b f * dimHom b c g = ∑ h : HomSimple a c, (homMult f g h : K) * dimHom a c h
  /-- The global dimension `dim(C)`, which is the paper's `𝒟` in Theorem 2.1. -/
  globalDim : K
  /-- "For a fusion 2-category `dim(C)` can be computed as the sum of `dim(X)²` over `X` in the
  collection of simple endomorphisms of any chosen object" (Section 1, after Fact 1). -/
  globalDim_eq : ∀ a : Obj, globalDim = ∑ X : HomSimple a a, (dimHom a a X) ^ 2
  /-- The simple objects of the centre `Z(C)`, up to isomorphism. -/
  CenterSimple : Type
  /-- The centre has finitely many simple objects. -/
  [instFintypeCenter : Fintype CenterSimple]
  /-- Equality of simple objects of `Z(C)` is decidable. -/
  [instDecEqCenter : DecidableEq CenterSimple]
  /-- The dimension of a simple object of `Z(C)`. -/
  dimCenter : CenterSimple → K
  /-- The matrix `A_a` of the induction functor `I_a : End_C(a) → Z(C)` "with respect to the
  basis of simples ... with rows indexed by simples in `End_C(a)` and columns indexed by simples
  in `Z(C)`" (Section 1, after Fact 4): `indMat a X U` is the multiplicity of the simple object
  `U` of `Z(C)` in `I_a(X)`. -/
  indMat : ∀ a : Obj, HomSimple a a → CenterSimple → ℕ
  /-- The dimension of the space `Hom_{Z(C)}(I(X), I(Y))` of Fact 4, for simple endomorphisms
  `X` of `a` and `Y` of `b`. This is the entry of the paper's matrix `M_{ab}`. -/
  dimHomCenterInd : ∀ a b : Obj, HomSimple a a → HomSimple b b → ℕ
  /-- Since `Z(C)` is semisimple, `dim Hom_{Z(C)}(I(X), I(Y))` is the sum over the simple
  objects `U` of `Z(C)` of the product of the multiplicities of `U` in `I(X)` and in `I(Y)`.
  Together with Fact 4 this is the sentence "Equation (1.1) tells us that `M_{ab} = A_a A_bᵀ`"
  of Section 1. -/
  hom_ind_eq_sum_simple : ∀ (a b : Obj) (X : HomSimple a a) (Y : HomSimple b b),
    dimHomCenterInd a b X Y = ∑ U : CenterSimple, indMat a X U * indMat b Y U
  /-- **Fact 1**: for each simple object `U` of `Z(C)`, `dim(U)` divides `dim(C)` as an algebraic
  integer. The paper derives this from Lemma 1.2 of Etingof and Gelaki and
  `dim(Z(C)) = dim(C)²`. -/
  fact1_dvd : ∀ U : CenterSimple, AlgIntDvd (dimCenter U) globalDim
  /-- **Fact 2**: for each simple object `U` of `Z(C)`, `dim(U)` is a $d$-number in the sense of
  Ostrik. -/
  fact2_dNumber : ∀ U : CenterSimple, IsOstrikDNumber (dimCenter U)
  /-- **Fact 3**, in the form in which it is used: for each object `a` and each simple object
  `U` of `Z(C)`, `dim(U) = ∑ X, A_a(X, U) * dim(X)`, the sum being over the simple endomorphisms
  `X` of `a`.

  The paper states Fact 3 for the induction functor `I : End_C(a) → Z(C)`: it "is a pivotal
  functor", "induces a ring homomorphism", "and it preserves dimensions". Those properties hold
  for the adjoint restriction functor `Z(C) → End_C(a)`, whose matrix is the transpose of
  `A_a`; applying "preserves dimensions" to the restriction of `U` gives the formula here. -/
  fact3_dim_restrict : ∀ (a : Obj) (U : CenterSimple),
    dimCenter U = ∑ X : HomSimple a a, (indMat a X U : K) * dimHom a a X
  /-- **Fact 4**, Equation (1.1): for simple endomorphisms `X` of `a` and `Y` of `b`,
  `dim Hom_{Z(C)}(I(X), I(Y)) = ∑ W Z, dim Hom²_C(W, Y ⊗ Z) * dim Hom²_C(Z ⊗ X, W)`, the sum
  being over the simple 1-morphisms `W` and `Z` in `Hom_C(b, a)`. The paper obtains this from
  the explicit basis of `Hom_{Z(C)}(I(X), I(Y))` given by the spine lemma. -/
  fact4_eq_dim : ∀ (a b : Obj) (X : HomSimple a a) (Y : HomSimple b b),
    dimHomCenterInd a b X Y =
      ∑ W : HomSimple b a, ∑ Z : HomSimple b a, homMult Y Z W * homMult Z X W

attribute [instance] Fusion2CategoryCenterData.instFintypeObj
  Fusion2CategoryCenterData.instDecEqObj
  Fusion2CategoryCenterData.instFintypeHom
  Fusion2CategoryCenterData.instDecEqHom
  Fusion2CategoryCenterData.instFintypeCenter
  Fusion2CategoryCenterData.instDecEqCenter

namespace Fusion2CategoryCenterData

variable {K : Type*} [Field K] (C : Fusion2CategoryCenterData K)

/-! ### The fusion ring of `C` -/

/-- The dimension of a simple endomorphism `X` of the object `a`. -/
def dimEnd (a : C.Obj) (X : C.HomSimple a a) : K :=
  C.dimHom a a X

lemma dimEnd_apply (a : C.Obj) (X : C.HomSimple a a) : C.dimEnd a X = C.dimHom a a X := by rfl

/-- Duality as a bijection between the simple 1-morphisms `a → b` and `b → a`. -/
def dualEquiv (a b : C.Obj) : C.HomSimple a b ≃ C.HomSimple b a where
  toFun := C.dual
  invFun := C.dual
  left_inv := C.dual_involutive
  right_inv := C.dual_involutive

lemma dualEquiv_apply (a b : C.Obj) (f : C.HomSimple a b) : C.dualEquiv a b f = C.dual f := by
  rfl

/-- Duality reverses composition: `h*` occurs in `g* ⊗ f*` as often as `h` occurs in
`f ⊗ g`. -/
lemma homMult_dual_dual {a b c : C.Obj}
    (f : C.HomSimple a b) (g : C.HomSimple b c) (h : C.HomSimple a c) :
    C.homMult (C.dual g) (C.dual f) (C.dual h) = C.homMult f g h := by
  calc C.homMult (C.dual g) (C.dual f) (C.dual h)
      = C.homMult g (C.dual h) (C.dual f) := C.homMult_dual_left g (C.dual h) (C.dual f)
    _ = C.homMult (C.dual f) h g := C.homMult_dual_right (C.dual f) h g
    _ = C.homMult f g h := C.homMult_dual_left f g h

/-- Summing over the first factor: `∑ f, [f ⊗ g : h] * dim(f) = dim(h) * dim(g)`. By Frobenius
reciprocity the left side is the dimension of `h ⊗ g*`. -/
lemma sum_homMult_mul_dimHom_left {a b c : C.Obj} (g : C.HomSimple b c) (h : C.HomSimple a c) :
    ∑ f : C.HomSimple a b, (C.homMult f g h : K) * C.dimHom a b f =
      C.dimHom a c h * C.dimHom b c g := by
  rw [← C.dimHom_dual g, C.dimHom_mul h (C.dual g)]
  simp only [C.homMult_dual_right]

/-- Summing over the second factor: `∑ g, [f ⊗ g : h] * dim(g) = dim(f) * dim(h)`. By Frobenius
reciprocity the left side is the dimension of `f* ⊗ h`. -/
lemma sum_homMult_mul_dimHom_right {a b c : C.Obj} (f : C.HomSimple a b) (h : C.HomSimple a c) :
    ∑ g : C.HomSimple b c, (C.homMult f g h : K) * C.dimHom b c g =
      C.dimHom a b f * C.dimHom a c h := by
  rw [← C.dimHom_dual f, C.dimHom_mul (C.dual f) h]
  simp only [C.homMult_dual_left]

/-- The global dimension can be computed from any nonzero `Hom_C(b, a)`: if some simple
1-morphism `b → a` has nonzero dimension, then the sum of `dim(Z)²` over the simple 1-morphisms
`Z : b → a` is `dim(C)`. -/
lemma sum_dimHom_sq_eq_globalDim (a b : C.Obj)
    (hConn : ∃ f : C.HomSimple b a, C.dimHom b a f ≠ 0) :
    ∑ Z : C.HomSimple b a, (C.dimHom b a Z) ^ 2 = C.globalDim := by
  obtain ⟨f, hf⟩ := hConn
  -- Compute `dim(f) * ∑ Z, dim(Z)²` by expanding `dim(f) * dim(Z) = ∑ X, [f ⊗ X : Z] * dim(X)`
  -- over the simple endomorphisms `X` of `a`, and then summing over `Z` first.
  refine mul_left_cancel₀ hf ?_
  calc C.dimHom b a f * ∑ Z : C.HomSimple b a, (C.dimHom b a Z) ^ 2
      = ∑ Z : C.HomSimple b a, C.dimHom b a Z *
          ∑ X : C.HomSimple a a, (C.homMult f X Z : K) * C.dimHom a a X := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [C.sum_homMult_mul_dimHom_right f Z]
        ring
    _ = ∑ X : C.HomSimple a a, C.dimHom a a X *
          ∑ Z : C.HomSimple b a, (C.homMult f X Z : K) * C.dimHom b a Z := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Z _ => by ring
    _ = C.dimHom b a f * C.globalDim := by
        rw [C.globalDim_eq a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [← C.dimHom_mul f X]
        ring

/-! ### The matrices `M` and `A` and the vectors `v_a` -/

section Matrices

variable {n m : ℕ} (eEnd : (Σ a : C.Obj, C.HomSimple a a) ≃ Fin n)
  (eCenter : C.CenterSimple ≃ Fin m)

/-- The matrix `M` of Section 1, the block matrix whose `(a, b)` block is `M_{ab}`: its entry
at simple endomorphisms `X` of `a` and `Y` of `b` is `dim Hom_{Z(C)}(I(X), I(Y))` as computed by
Equation (1.1). The rows and columns are indexed by the simple endomorphisms of all objects of
`C`, enumerated by `eEnd`. -/
def annularHomMatrix : Matrix (Fin n) (Fin n) ℕ :=
  fun i j =>
    let p := eEnd.symm i
    let q := eEnd.symm j
    ∑ W : C.HomSimple q.fst p.fst, ∑ Z : C.HomSimple q.fst p.fst,
      C.homMult q.snd Z W * C.homMult Z p.snd W

/-- The induction matrix `A` of Section 1, "made by stacking the matrices `A_a` above each
other". Its rows are indexed by the simple endomorphisms of all objects of `C`, enumerated by
`eEnd`, and its columns by the simple objects of `Z(C)`, enumerated by `eCenter`. -/
def stackedIndMatrix : Matrix (Fin n) (Fin m) ℕ :=
  fun i j =>
    let p := eEnd.symm i
    C.indMat p.fst p.snd (eCenter.symm j)

/-- The vector `v_a` of Section 2: the dimensions of the simple endomorphisms of `a`, regarded
as a vector indexed by the simple endomorphisms of all objects "by padding with zeroes". -/
def paddedDimVec (a : C.Obj) : Fin n → K :=
  fun i =>
    let p := eEnd.symm i
    if h : p.fst = a then C.dimEnd a (h ▸ p.snd) else 0

lemma annularHomMatrix_apply (i j : Fin n) :
    C.annularHomMatrix eEnd i j =
      ∑ W : C.HomSimple (eEnd.symm j).fst (eEnd.symm i).fst,
        ∑ Z : C.HomSimple (eEnd.symm j).fst (eEnd.symm i).fst,
          C.homMult (eEnd.symm j).snd Z W * C.homMult Z (eEnd.symm i).snd W := by
  rfl

lemma stackedIndMatrix_apply (i : Fin n) (j : Fin m) :
    C.stackedIndMatrix eEnd eCenter i j =
      C.indMat (eEnd.symm i).fst (eEnd.symm i).snd (eCenter.symm j) := by
  rfl

lemma paddedDimVec_apply (a : C.Obj) (i : Fin n) :
    C.paddedDimVec eEnd a i =
      if h : (eEnd.symm i).fst = a then C.dimEnd a (h ▸ (eEnd.symm i).snd) else 0 := by
  rfl

/-- The entry of `M` at simple endomorphisms `X` of `a` and `Y` of `b` is the right side of
Equation (1.1). -/
lemma annularHomMatrix_apply_apply {a b : C.Obj} (X : C.HomSimple a a) (Y : C.HomSimple b b) :
    C.annularHomMatrix eEnd (eEnd ⟨a, X⟩) (eEnd ⟨b, Y⟩) =
      ∑ W : C.HomSimple b a, ∑ Z : C.HomSimple b a, C.homMult Y Z W * C.homMult Z X W := by
  rw [annularHomMatrix_apply, eEnd.symm_apply_apply, eEnd.symm_apply_apply]

/-- The entry of `A` at a simple endomorphism `X` of `a` and a simple object `U` of `Z(C)` is
the entry `A_a(X, U)` of the matrix of `I_a`. -/
lemma stackedIndMatrix_apply_apply {a : C.Obj} (X : C.HomSimple a a) (U : C.CenterSimple) :
    C.stackedIndMatrix eEnd eCenter (eEnd ⟨a, X⟩) (eCenter U) = C.indMat a X U := by
  rw [stackedIndMatrix_apply, eEnd.symm_apply_apply, eCenter.symm_apply_apply]

/-- On the block of `a`, the vector `v_a` lists the dimensions of the simple endomorphisms of
`a`. -/
lemma paddedDimVec_apply_self {a : C.Obj} (X : C.HomSimple a a) :
    C.paddedDimVec eEnd a (eEnd ⟨a, X⟩) = C.dimEnd a X := by
  rw [paddedDimVec_apply, eEnd.symm_apply_apply]
  exact dite_eq_left rfl

/-- The vector `v_a` vanishes on the blocks of the other objects. -/
lemma paddedDimVec_apply_of_ne {a b : C.Obj} (h : b ≠ a) (X : C.HomSimple b b) :
    C.paddedDimVec eEnd a (eEnd ⟨b, X⟩) = 0 := by
  rw [paddedDimVec_apply, eEnd.symm_apply_apply]
  exact dite_eq_right h

/-- The dot product of `v_a` with the column of `A` belonging to a simple object `U` of `Z(C)`
is `dim(U)`. This is Fact 3. -/
lemma dot_paddedDimVec_eq_dimCenter (a : C.Obj) (j : Fin m) :
    ∑ i : Fin n, (C.stackedIndMatrix eEnd eCenter i j : K) * C.paddedDimVec eEnd a i =
      C.dimCenter (eCenter.symm j) := by
  obtain ⟨U, rfl⟩ := eCenter.surjective j
  -- Sum over the pairs `(b, X)` of an object `b` and a simple endomorphism `X` of `b`; only
  -- the terms with `b = a` contribute.
  rw [eCenter.symm_apply_apply, C.fact3_dim_restrict a U, ← Equiv.sum_comp eEnd,
    Fintype.sum_sigma, Fintype.sum_eq_single a]
  · simp only [stackedIndMatrix_apply_apply, paddedDimVec_apply_self, dimEnd_apply]
  · intro b hb
    simp only [C.paddedDimVec_apply_of_ne eEnd hb, mul_zero, Finset.sum_const_zero]

end Matrices

end Fusion2CategoryCenterData

/-! ### Theorem 2.1 -/

section Theorem21

variable {K : Type*} [Field K] (C : Fusion2CategoryCenterData K)

/-- **Theorem 2.1**. Let `C` be a fusion 2-category, `M` the matrix of inner products defined by
Equation (1.1), and `A` the induction matrix. Then `A` is an algebraic decomposition of
`(M, {v_a}, dim(C))`.

That `M = A * Aᵀ` is Fact 4 together with the semisimplicity of `Z(C)`. The column of `A`
belonging to a simple object `U` of `Z(C)` has dot product `dim(U)` with each `v_a` by Fact 3,
and `dim(U)` is an Ostrik $d$-number dividing `dim(C)` by Facts 2 and 1. -/
theorem theorem_2_1_induction_isAlgDecomp {n m : ℕ}
    (eEnd : (Σ a : C.Obj, C.HomSimple a a) ≃ Fin n)
    (eCenter : C.CenterSimple ≃ Fin m) :
    IsAlgDecomp (C.annularHomMatrix eEnd) (C.paddedDimVec eEnd) C.globalDim
      (C.stackedIndMatrix eEnd eCenter) := by
  rw [isAlgDecomp_iff, isDecomposition_iff]
  refine ⟨?_, fun j => ?_⟩
  · ext i j
    obtain ⟨⟨a, X⟩, rfl⟩ := eEnd.surjective i
    obtain ⟨⟨b, Y⟩, rfl⟩ := eEnd.surjective j
    rw [C.annularHomMatrix_apply_apply, ← C.fact4_eq_dim, C.hom_ind_eq_sum_simple, Matrix.mul_apply,
      ← Equiv.sum_comp eCenter]
    simp only [transpose_apply, C.stackedIndMatrix_apply_apply]
  · rw [isAlgCol_iff]
    intro a
    rw [C.dot_paddedDimVec_eq_dimCenter eEnd eCenter a j]
    exact ⟨C.fact2_dNumber _, C.fact1_dvd _⟩

end Theorem21

/-! ### The remark after Theorem 2.1 -/

section Eigenvalue

variable {K : Type*} [Field K] (C : Fusion2CategoryCenterData K)

/-- For a simple endomorphism `X` of `a` and an object `b` such that `Hom_C(b, a)` contains a
simple 1-morphism of nonzero dimension, the `(a, b)` block `M_{ab}` of `M` sends the dimension
vector of `End_C(b)` to `dim(C)` times that of `End_C(a)`:
`∑ Y, M_{ab}(X, Y) * dim(Y) = dim(C) * dim(X)`. -/
private lemma sum_annularHom_mul_dimHom {a : C.Obj} (X : C.HomSimple a a) (b : C.Obj)
    (hConn : ∃ f : C.HomSimple b a, C.dimHom b a f ≠ 0) :
    ∑ Y : C.HomSimple b b,
      ((∑ W : C.HomSimple b a, ∑ Z : C.HomSimple b a,
          C.homMult Y Z W * C.homMult Z X W : ℕ) : K) * C.dimHom b b Y =
      C.globalDim * C.dimHom a a X := by
  calc ∑ Y : C.HomSimple b b,
        ((∑ W : C.HomSimple b a, ∑ Z : C.HomSimple b a,
            C.homMult Y Z W * C.homMult Z X W : ℕ) : K) * C.dimHom b b Y
      = ∑ W : C.HomSimple b a, ∑ Z : C.HomSimple b a, (C.homMult Z X W : K) *
          ∑ Y : C.HomSimple b b, (C.homMult Y Z W : K) * C.dimHom b b Y := by
        simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Y _ => by ring
    _ = ∑ Z : C.HomSimple b a, C.dimHom b a Z *
          ∑ W : C.HomSimple b a, (C.homMult Z X W : K) * C.dimHom b a W := by
        -- `∑ Y, [Y ⊗ Z : W] * dim(Y) = dim(W) * dim(Z)`
        simp only [C.sum_homMult_mul_dimHom_left, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun W _ => by ring
    _ = (∑ Z : C.HomSimple b a, (C.dimHom b a Z) ^ 2) * C.dimHom a a X := by
        -- `∑ W, [Z ⊗ X : W] * dim(W) = dim(Z) * dim(X)`
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [← C.dimHom_mul Z X]
        ring
    _ = C.globalDim * C.dimHom a a X := by rw [C.sum_dimHom_sq_eq_globalDim a b hConn]

/-- The entry of the total dimension vector at a simple endomorphism `X` of `a`. -/
private lemma dimEnd_symm_apply {n : ℕ} (eEnd : (Σ a : C.Obj, C.HomSimple a a) ≃ Fin n)
    {a : C.Obj} (X : C.HomSimple a a) :
    C.dimEnd (eEnd.symm (eEnd ⟨a, X⟩)).fst (eEnd.symm (eEnd ⟨a, X⟩)).snd = C.dimHom a a X := by
  rw [eEnd.symm_apply_apply, C.dimEnd_apply]

/-- The remark after Theorem 2.1, that the Frobenius-Perron eigenvalue of `M` is `k * dim(C)`,
where `k` is the number of objects of `C`. Precisely, the vector `∑ a, v_a` of the dimensions of
all simple endomorphisms is an eigenvector of `M` with eigenvalue `k * dim(C)`.

This requires `C` to be connected, in the sense that every `Hom_C(b, a)` contains a simple
1-morphism of nonzero dimension, a hypothesis the paper leaves implicit. -/
theorem annularHomMatrix_mulVec_totalDim {n : ℕ}
    (eEnd : (Σ a : C.Obj, C.HomSimple a a) ≃ Fin n)
    (hConn : ∀ a b : C.Obj, ∃ f : C.HomSimple b a, C.dimHom b a f ≠ 0) :
    ((C.annularHomMatrix eEnd).map (Nat.cast : ℕ → K)).mulVec
        (fun i => C.dimEnd (eEnd.symm i).fst (eEnd.symm i).snd) =
      ((Fintype.card C.Obj : K) * C.globalDim) •
        (fun i => C.dimEnd (eEnd.symm i).fst (eEnd.symm i).snd) := by
  ext i
  obtain ⟨⟨a, X⟩, rfl⟩ := eEnd.surjective i
  simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul]
  -- Sum over the pairs `(b, Y)` of an object `b` and a simple endomorphism `Y` of `b`. Each
  -- object `b` contributes `dim(C) * dim(X)`.
  rw [← Equiv.sum_comp eEnd, Fintype.sum_sigma]
  simp only [dimEnd_symm_apply C, C.annularHomMatrix_apply_apply]
  rw [Finset.sum_congr rfl fun b _ => sum_annularHom_mul_dimHom C X b (hConn a b),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Eigenvalue

/-! ### Non-vacuity -/

section NonVacuityWitness

/-- The structure `Fusion2CategoryCenterData` is inhabited: the fusion category `Vec` of vector
spaces, regarded as a fusion 2-category with one object, has centre `Vec`, with one simple
object of dimension `1`. -/
def trivialFusion2CategoryData : Fusion2CategoryCenterData ℚ where
  Obj := Unit
  HomSimple _ _ := Unit
  homMult _ _ _ := 1
  homMult_assoc _ _ _ _ := by simp
  unit _ := ()
  homMult_unit_left f g := by cases f; cases g; simp
  homMult_unit_right f g := by cases f; cases g; simp
  dual _ := ()
  dual_involutive f := by cases f; rfl
  homMult_dual_left _ _ _ := rfl
  homMult_dual_right _ _ _ := rfl
  dimHom _ _ _ := 1
  dimHom_unit _ := rfl
  dimHom_dual _ := rfl
  dimHom_mul _ _ := by simp
  globalDim := 1
  globalDim_eq _ := by simp
  CenterSimple := Unit
  dimCenter _ := 1
  indMat _ _ _ := 1
  dimHomCenterInd _ _ _ _ := 1
  hom_ind_eq_sum_simple _ _ _ _ := by simp
  fact1_dvd _ := algIntDvd_one_left isIntegral_one
  fact2_dNumber _ := by
    simpa using isOstrikDNumber_intCast (K := ℚ) 1
  fact3_dim_restrict _ _ := by simp
  fact4_eq_dim _ _ _ _ := by simp

/-- Theorem 2.1 applies to `trivialFusion2CategoryData`. -/
example :
    let eEnd : (Σ a : trivialFusion2CategoryData.Obj,
        trivialFusion2CategoryData.HomSimple a a) ≃ Fin 1 :=
      ⟨fun _ => 0, fun _ => ⟨(), ()⟩, fun ⟨(), ()⟩ => rfl, fun i => (Fin.eq_zero i).symm⟩
    let eCenter : trivialFusion2CategoryData.CenterSimple ≃ Fin 1 :=
      ⟨fun _ => 0, fun _ => (), fun () => rfl, fun i => (Fin.eq_zero i).symm⟩
    IsAlgDecomp
      (trivialFusion2CategoryData.annularHomMatrix eEnd)
      (trivialFusion2CategoryData.paddedDimVec eEnd)
      trivialFusion2CategoryData.globalDim
      (trivialFusion2CategoryData.stackedIndMatrix eEnd eCenter) :=
  theorem_2_1_induction_isAlgDecomp trivialFusion2CategoryData _ _

end NonVacuityWitness

end Papers.arxiv_1404_3955
