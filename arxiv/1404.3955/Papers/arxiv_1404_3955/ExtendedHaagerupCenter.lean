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

public import Papers.arxiv_1404_3955.ExtendedHaagerupInduction

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The hypotheses of the main theorem are satisfiable

The main theorem `extended_haagerup_center_has_22_simple_objects` is about any
`Fusion2CategoryCenterData` with the fusion rules and dimensions of the extended Haagerup
subfactor. This module shows that the theorem is not vacuous, by constructing such data,
`ehFusion2CategoryData`, from the tables of Section 3 and the induction matrices of page 1.

* There are two objects. The simple 1-morphisms (`ehHomSimple`) are the six simple objects of
  `EH1`, the eight simple objects of `EH2`, and the six simple bimodules in each direction.
* Composition multiplicities (`ehHomMult`) are read off from `eh1Fusion`, `eh2Fusion`,
  `ehLeftMod` and `ehRightMod`, using duality (`ehHomDual`, which exchanges the last two simple
  objects of `EH2` and identifies the bimodules in the two directions) for composites that
  involve a 1-morphism from the second object to the first.
* The axioms of a fusion 2-ring (associativity in all 16 configurations, units, Frobenius
  reciprocity) and multiplicativity of dimensions are finite checks, evaluated by the kernel.
* The centre has 22 simple objects, with induction matrices `I_EH1` and `I_EH2`; Facts 1 to 4
  hold because `[I_EH1; I_EH2]` is an algebraic decomposition of `ehM`
  (`ehA_isAlgDecomp`) and `ehM` satisfies Equation (1.1) (`ehM_eq_equation_1_1`).

The conclusion is `extended_haagerup_nonvacuous`. Note that this is a statement about
Grothendieck-ring data only: it does not construct the extended Haagerup subfactor.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix BigOperators

section Fusion2Ring

/-- Simple 1-morphisms of the extended Haagerup fusion 2-category, which has two objects `0`
and `1`: `Hom(0, 0)` is the set of six simple objects of `EH1`, `Hom(1, 1)` the eight simple
objects of `EH2`, and `Hom(0, 1)`, `Hom(1, 0)` are the six simple bimodules and their duals. -/
@[expose]
def ehHomSimple : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => Fin 6
  | ⟨0, _⟩, ⟨1, _⟩ => Fin 6
  | ⟨1, _⟩, ⟨0, _⟩ => Fin 6
  | ⟨1, _⟩, ⟨1, _⟩ => Fin 8

instance : ∀ (a b : Fin 2), Fintype (ehHomSimple a b)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 6))
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 6))
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 6))
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 8))

instance : ∀ (a b : Fin 2), DecidableEq (ehHomSimple a b)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 6))
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 6))
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 6))
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 8))

/-- Composition multiplicities `[f ⊗ g : h]` of the extended Haagerup fusion 2-category. A
simple 1-morphism `1 → 0` is the dual of the bimodule with the same label, so the multiplicities
of composites involving it are obtained from the bimodule structure by Frobenius reciprocity. -/
@[expose]
def ehHomMult : ∀ {a b c : Fin 2}, ehHomSimple a b → ehHomSimple b c → ehHomSimple a c → ℕ
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, x, y, z => eh1Fusion x y z
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, x, y, z => eh2Fusion x y z
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, x, m, n => ehLeftMod x m n
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, m, y, n => ehRightMod m y n
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, y, m, n => ehRightMod m (eh2Dual y) n
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, m, x, n => ehLeftMod x m n
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, m, n, x => ehLeftMod x n m
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, m, n, y => ehRightMod m y n

/-- The identity 1-morphisms: the tensor units of `EH1` and `EH2`. -/
@[expose]
def ehHomUnit : ∀ a : Fin 2, ehHomSimple a a
  | ⟨0, _⟩ => (0 : Fin 6)
  | ⟨1, _⟩ => (0 : Fin 8)

/-- Duality on simple 1-morphisms: trivial on `EH1`, `eh2Dual` on `EH2`, and the identification
of labels between the bimodules `0 → 1` and their duals `1 → 0`. -/
@[expose]
def ehHomDual : ∀ {a b : Fin 2}, ehHomSimple a b → ehHomSimple b a
  | ⟨0, _⟩, ⟨0, _⟩, x => x
  | ⟨1, _⟩, ⟨1, _⟩, y => eh2Dual y
  | ⟨0, _⟩, ⟨1, _⟩, m => m
  | ⟨1, _⟩, ⟨0, _⟩, m => m

/-! Associativity. Of the 16 configurations of four objects, five are the associativity and
compatibility identities already checked in `ExtendedHaagerupData.lean`; the remaining eleven
are the following finite checks. -/

private lemma ehAssoc_0010 : ∀ f g h k : Fin 6,
    ∑ u : Fin 6, ehLeftMod f g u * ehLeftMod k h u =
      ∑ v : Fin 6, ehLeftMod v h g * eh1Fusion f v k := by decide

private lemma ehAssoc_0100 : ∀ f g h k : Fin 6,
    ∑ u : Fin 6, ehLeftMod u g f * eh1Fusion u h k =
      ∑ v : Fin 6, ehLeftMod h g v * ehLeftMod k v f := by decide

private lemma ehAssoc_0101 : ∀ f g h k : Fin 6,
    ∑ u : Fin 6, ehLeftMod u g f * ehLeftMod u h k =
      ∑ v : Fin 8, ehRightMod g v h * ehRightMod f v k := by decide

private lemma ehAssoc_0110 : ∀ (f g : Fin 6) (h : Fin 8) (k : Fin 6),
    ∑ u : Fin 6, ehRightMod f h u * ehLeftMod k g u =
      ∑ v : Fin 6, ehRightMod g (eh2Dual h) v * ehLeftMod k v f := by decide

private lemma ehAssoc_1000 : ∀ f g h k : Fin 6,
    ∑ u : Fin 6, ehLeftMod g f u * ehLeftMod h u k =
      ∑ v : Fin 6, eh1Fusion g h v * ehLeftMod v f k := by decide

private lemma ehAssoc_1001 : ∀ (f g h : Fin 6) (k : Fin 8),
    ∑ u : Fin 6, ehLeftMod g f u * ehRightMod u k h =
      ∑ v : Fin 6, ehLeftMod g h v * ehRightMod f k v := by decide

private lemma ehAssoc_1010 : ∀ f g h k : Fin 6,
    ∑ u : Fin 8, ehRightMod f u g * ehRightMod h (eh2Dual u) k =
      ∑ v : Fin 6, ehLeftMod v h g * ehLeftMod v f k := by decide

private lemma ehAssoc_1011 : ∀ (f g : Fin 6) (h k : Fin 8),
    ∑ u : Fin 8, ehRightMod f u g * eh2Fusion u h k =
      ∑ v : Fin 6, ehRightMod g h v * ehRightMod f k v := by decide

private lemma ehAssoc_1100 : ∀ (f : Fin 8) (g h k : Fin 6),
    ∑ u : Fin 6, ehRightMod g (eh2Dual f) u * ehLeftMod h u k =
      ∑ v : Fin 6, ehLeftMod h g v * ehRightMod v (eh2Dual f) k := by decide

private lemma ehAssoc_1101 : ∀ (f : Fin 8) (g h : Fin 6) (k : Fin 8),
    ∑ u : Fin 6, ehRightMod g (eh2Dual f) u * ehRightMod u k h =
      ∑ v : Fin 8, ehRightMod g v h * eh2Fusion f v k := by decide

private lemma ehAssoc_1110 : ∀ (f g : Fin 8) (h k : Fin 6),
    ∑ u : Fin 8, eh2Fusion f g u * ehRightMod h (eh2Dual u) k =
      ∑ v : Fin 6, ehRightMod h (eh2Dual g) v * ehRightMod v (eh2Dual f) k := by decide

/-- Full 16-quadruple associativity of the extended Haagerup fusion 2-ring `ehHomMult`. -/
theorem ehHomMult_assoc :
    ∀ {a b c d : Fin 2} (f : ehHomSimple a b) (g : ehHomSimple b c)
      (h : ehHomSimple c d) (k : ehHomSimple a d),
      ∑ u : ehHomSimple a c, ehHomMult f g u * ehHomMult u h k =
        ∑ v : ehHomSimple b d, ehHomMult g h v * ehHomMult f v k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g, h, k => eh1Fusion_assoc f g h k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g, h, k => ehLeftMod_assoc f g h k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_0010 f g h k
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g, h, k => ehBimod_compat f g k h
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_0100 f g h k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g, h, k => ehAssoc_0101 f g h k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_0110 f h g k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g, h, k => ehRightMod_assoc f k g h
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_1000 f g h k
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g, h, k => ehAssoc_1001 f g h k
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_1010 f g h k
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g, h, k => ehAssoc_1011 f g h k
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_1100 f g h k
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g, h, k => ehAssoc_1101 f g h k
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g, h, k => ehAssoc_1110 f g h k
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g, h, k => eh2Fusion_assoc f g h k

private lemma ehHomMult_unit_left :
    ∀ {a b : Fin 2} (f g : ehHomSimple a b),
      ehHomMult (ehHomUnit a) f g = if f = g then 1 else 0
  | ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g : Fin 6, eh1Fusion 0 f g = if f = g then 1 else 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (by decide : ∀ f g : Fin 6, ehLeftMod 0 f g = if f = g then 1 else 0)
  | ⟨1, _⟩, ⟨0, _⟩ =>
    (by decide : ∀ f g : Fin 6, ehRightMod f (eh2Dual 0) g = if f = g then 1 else 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (by decide : ∀ f g : Fin 8, eh2Fusion 0 f g = if f = g then 1 else 0)

private lemma ehHomMult_unit_right :
    ∀ {a b : Fin 2} (f g : ehHomSimple a b),
      ehHomMult f (ehHomUnit b) g = if f = g then 1 else 0
  | ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g : Fin 6, eh1Fusion f 0 g = if f = g then 1 else 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (by decide : ∀ f g : Fin 6, ehRightMod f 0 g = if f = g then 1 else 0)
  | ⟨1, _⟩, ⟨0, _⟩ => (by decide : ∀ f g : Fin 6, ehLeftMod 0 f g = if f = g then 1 else 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (by decide : ∀ f g : Fin 8, eh2Fusion f 0 g = if f = g then 1 else 0)

private lemma ehHomDual_involutive :
    ∀ {a b : Fin 2} (f : ehHomSimple a b), ehHomDual (ehHomDual f) = f
  | ⟨0, _⟩, ⟨0, _⟩ => fun _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => fun _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => fun _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => eh2Dual_involutive

/-- Frobenius reciprocity `[f* ⊗ h : g] = [f ⊗ g : h]`. -/
private lemma ehHomMult_dual_left :
    ∀ {a b c : Fin 2} (f : ehHomSimple a b) (g : ehHomSimple b c) (h : ehHomSimple a c),
      ehHomMult (ehHomDual f) h g = ehHomMult f g h
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g h : Fin 6, eh1Fusion f h g = eh1Fusion f g h)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => (by decide : ∀ f g h : Fin 6, ehLeftMod f h g = ehLeftMod f g h)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => (by decide : ∀ f g h : Fin 6, ehLeftMod h f g = ehLeftMod h g f)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => fun _ _ _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g h : Fin 6, ehLeftMod g h f = ehLeftMod g f h)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => fun _ _ _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    (by decide : ∀ (f : Fin 8) (g h : Fin 6),
      ehRightMod h (eh2Dual (eh2Dual f)) g = ehRightMod g (eh2Dual f) h)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    (by decide : ∀ f g h : Fin 8, eh2Fusion (eh2Dual f) h g = eh2Fusion f g h)

/-- Frobenius reciprocity `[h ⊗ g* : f] = [f ⊗ g : h]`. -/
private lemma ehHomMult_dual_right :
    ∀ {a b c : Fin 2} (f : ehHomSimple a b) (g : ehHomSimple b c) (h : ehHomSimple a c),
      ehHomMult h (ehHomDual g) f = ehHomMult f g h
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g h : Fin 6, eh1Fusion h g f = eh1Fusion f g h)
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => fun _ _ _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => fun _ _ _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    (by decide : ∀ (f : Fin 6) (g : Fin 8) (h : Fin 6),
      ehRightMod h (eh2Dual g) f = ehRightMod f g h)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (by decide : ∀ f g h : Fin 6, ehLeftMod g h f = ehLeftMod g f h)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    (by decide : ∀ (f g : Fin 6) (h : Fin 8), ehRightMod g (eh2Dual h) f = ehRightMod f h g)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    (by decide : ∀ (f : Fin 8) (g h : Fin 6), ehRightMod h f g = ehRightMod g (eh2Dual f) h)
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    (by decide : ∀ f g h : Fin 8, eh2Fusion h (eh2Dual g) f = eh2Fusion f g h)

end Fusion2Ring

section Dimensions

/-- A square root `δ` of the index `δ² = 3 + η₁` of the subfactor. The bimodule `M_m` has
dimension `ehBimodNumCubic m / δ`. -/
private noncomputable def ehDelta : ℂ :=
  Complex.exp (Complex.log ehIndexCubic.toComplex / 2)

private lemma ehDelta_mul_self : ehDelta * ehDelta = ehIndexCubic.toComplex := by
  unfold ehDelta
  rw [← Complex.exp_add, add_halves, Complex.exp_log ehIndexCubic_ne_zero]

/-- Dimensions of the simple 1-morphisms of the extended Haagerup fusion 2-category. -/
private noncomputable def ehDimHom : ∀ a b : Fin 2, ehHomSimple a b → ℂ
  | ⟨0, _⟩, ⟨0, _⟩, x => (eh1DimCubic x).toComplex
  | ⟨1, _⟩, ⟨1, _⟩, y => (eh2DimCubic y).toComplex
  | ⟨0, _⟩, ⟨1, _⟩, m => (ehBimodNumCubic m).toComplex / ehDelta
  | ⟨1, _⟩, ⟨0, _⟩, m => (ehBimodNumCubic m).toComplex / ehDelta

private lemma ehDimHom_unit : ∀ a : Fin 2, ehDimHom a a (ehHomUnit a) = 1
  | ⟨0, _⟩ => CubicInt.toComplex_one
  | ⟨1, _⟩ => CubicInt.toComplex_one

private lemma ehDimHom_dual : ∀ {a b : Fin 2} (f : ehHomSimple a b),
    ehDimHom b a (ehHomDual f) = ehDimHom a b f
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, f => congrArg CubicInt.toComplex (eh2DimCubic_dual f)

/-- Dividing a character identity `∑ᵢ cᵢ βᵢ = P` by `δ`. -/
private lemma sum_mul_div_eq {n : ℕ} {c β : Fin n → ℂ} {P : ℂ} (h : ∑ i, c i * β i = P)
    (δ : ℂ) : ∑ i, c i * (β i / δ) = P / δ := by
  rw [← h, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_assoc]

/-! Multiplicativity of dimensions for composites involving bimodules. Each is one of the
character identities of `ExtendedHaagerupData.lean`, divided by `δ` or by `δ² = 3 + η₁`. -/

private lemma ehDim_mul_obj_bimod (x m : Fin 6) :
    (eh1DimCubic x).toComplex * ((ehBimodNumCubic m).toComplex / ehDelta) =
      ∑ n : Fin 6, (ehLeftMod x m n : ℂ) * ((ehBimodNumCubic n).toComplex / ehDelta) := by
  rw [sum_mul_div_eq (ehLeftMod_dim_character x m), mul_div_assoc]

private lemma ehDim_mul_bimod_obj (m : Fin 6) (y : Fin 8) :
    ((ehBimodNumCubic m).toComplex / ehDelta) * (eh2DimCubic y).toComplex =
      ∑ n : Fin 6, (ehRightMod m y n : ℂ) * ((ehBimodNumCubic n).toComplex / ehDelta) := by
  rw [sum_mul_div_eq (ehRightMod_dim_character m y), div_mul_eq_mul_div]

private lemma ehDim_mul_dualBimod_obj (m x : Fin 6) :
    ((ehBimodNumCubic m).toComplex / ehDelta) * (eh1DimCubic x).toComplex =
      ∑ n : Fin 6, (ehLeftMod x m n : ℂ) * ((ehBimodNumCubic n).toComplex / ehDelta) := by
  rw [sum_mul_div_eq (ehLeftMod_dim_character x m), div_mul_eq_mul_div, mul_comm]

private lemma ehDim_mul_obj_dualBimod (y : Fin 8) (m : Fin 6) :
    (eh2DimCubic y).toComplex * ((ehBimodNumCubic m).toComplex / ehDelta) =
      ∑ n : Fin 6, (ehRightMod m (eh2Dual y) n : ℂ) *
        ((ehBimodNumCubic n).toComplex / ehDelta) := by
  rw [sum_mul_div_eq (ehRightMod_dim_character m (eh2Dual y)), eh2DimCubic_dual]
  ring

private lemma ehDim_mul_bimod_dualBimod (m n : Fin 6) :
    ((ehBimodNumCubic m).toComplex / ehDelta) * ((ehBimodNumCubic n).toComplex / ehDelta) =
      ∑ x : Fin 6, (ehLeftMod x n m : ℂ) * (eh1DimCubic x).toComplex := by
  rw [div_mul_div_comm, ehDelta_mul_self, ← ehBimod_eh1_character m n,
    mul_div_cancel_left₀ _ ehIndexCubic_ne_zero]

private lemma ehDim_mul_dualBimod_bimod (m n : Fin 6) :
    ((ehBimodNumCubic m).toComplex / ehDelta) * ((ehBimodNumCubic n).toComplex / ehDelta) =
      ∑ y : Fin 8, (ehRightMod m y n : ℂ) * (eh2DimCubic y).toComplex := by
  rw [div_mul_div_comm, ehDelta_mul_self, ← ehBimod_eh2_character m n,
    mul_div_cancel_left₀ _ ehIndexCubic_ne_zero]

/-- Dimensions are multiplicative: `dim f · dim g = ∑ₕ [f ⊗ g : h] dim h`, in each of the eight
configurations of three objects. -/
private lemma ehDimHom_mul : ∀ {a b c : Fin 2} (f : ehHomSimple a b) (g : ehHomSimple b c),
    ehDimHom a b f * ehDimHom b c g =
      ∑ h : ehHomSimple a c, (ehHomMult f g h : ℂ) * ehDimHom a c h
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g => (eh1Dim_character f g).symm
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g => (eh2Dim_character f g).symm
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g => ehDim_mul_obj_bimod f g
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, f, g => ehDim_mul_bimod_obj f g
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, f, g => ehDim_mul_dualBimod_obj f g
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g => ehDim_mul_obj_dualBimod f g
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, f, g => ehDim_mul_bimod_dualBimod f g
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, f, g => ehDim_mul_dualBimod_bimod f g

end Dimensions

section Centre

/-- The position among the 14 rows of `ehM` and `ehA` of a simple endomorphism: the simple
objects of `EH1` come first, then those of `EH2`. -/
private def ehEndIdx : ∀ a : Fin 2, ehHomSimple a a → Fin 14
  | ⟨0, _⟩, x => Fin.castAdd 8 x
  | ⟨1, _⟩, y => Fin.natAdd 6 y

/-- The induction matrices: `I_EH1` for the first object and `I_EH2` for the second. -/
private def ehIndMat (a : Fin 2) (X : ehHomSimple a a) (j : Fin 22) : ℕ :=
  ehA (ehEndIdx a X) j

/-- The dimensions of the annular Hom spaces: the entries of `ehM`. -/
private def ehDimHomCenterInd (a b : Fin 2) (X : ehHomSimple a a) (Y : ehHomSimple b b) : ℕ :=
  ehM (ehEndIdx a X) (ehEndIdx b Y)

/-- The dimension of the `j`-th simple object of the centre. -/
private noncomputable def ehDimCenter (j : Fin 22) : ℂ :=
  (ehDotVR (Vec6.ofFin fun i => ehAPrime i j)).toComplex

/-- Facts 1 and 2 for the witness: the dimension of each simple object of the centre is a
d-number and divides the global dimension. -/
private lemma ehDimCenter_isAlg (j : Fin 22) :
    IsOstrikDNumber (ehDimCenter j) ∧ AlgIntDvd (ehDimCenter j) ehDimD.toComplex := by
  have h := (isAlgCol_iff _ _ _).mp
    (((isAlgDecomp_iff _ _ _ _).mp ehAPrime_isAlgDecomp).right j) 0
  simpa [ehDimCenter, ehDotVR_toComplex _ 0] using h

/-- Fact 3 for the witness: the dimension of a simple object of the centre is the dimension of
its restriction to either object. -/
private lemma ehFact3_dim_restrict (a : Fin 2) (j : Fin 22) :
    ehDimCenter j = ∑ X : ehHomSimple a a, (ehIndMat a X j : ℂ) * ehDimHom a a X := by
  have hsplit := Fin.sum_univ_add (a := 6) (b := 8) fun i => (ehA i j : ℂ) * ehV a i
  rw [ehDimCenter, ← ehA_col_dot_ehV a j]
  refine hsplit.trans ?_
  match a with
  | 0 =>
    simp only [ehV_zero_castAdd, ehV_zero_natAdd, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  | 1 =>
    simp only [ehV_one_castAdd, ehV_one_natAdd, mul_zero, Finset.sum_const_zero, zero_add]
    rfl

/-- The entries of `ehM` are the inner products of the rows of `[I_EH1; I_EH2]`. -/
private lemma ehHomInd_eq_sum_simple (a b : Fin 2) (X : ehHomSimple a a) (Y : ehHomSimple b b) :
    ehDimHomCenterInd a b X Y = ∑ U : Fin 22, ehIndMat a X U * ehIndMat b Y U :=
  congrFun₂ ((isDecomposition_iff ehM ehA).mp ehA_isDecomposition) _ _

/-- Fact 4 for the witness: Equation (1.1), verified in `ehM_eq_equation_1_1`. -/
private lemma ehFact4_eq_dim :
    ∀ (a b : Fin 2) (X : ehHomSimple a a) (Y : ehHomSimple b b),
      ehDimHomCenterInd a b X Y =
        ∑ W : ehHomSimple b a, ∑ Z : ehHomSimple b a, ehHomMult Y Z W * ehHomMult Z X W
  | ⟨0, _⟩, ⟨0, _⟩, X, Y => ehM_eq_equation_1_1.left X Y
  | ⟨0, _⟩, ⟨1, _⟩, X, Y => ehM_eq_equation_1_1.right.left X Y
  | ⟨1, _⟩, ⟨0, _⟩, X, Y => ehM_eq_equation_1_1.right.right.left X Y
  | ⟨1, _⟩, ⟨1, _⟩, X, Y => ehM_eq_equation_1_1.right.right.right X Y

/-- Grothendieck-ring data with the fusion rules and dimensions of the extended Haagerup
subfactor, whose centre has 22 simple objects with induction matrices `I_EH1` and `I_EH2`. It
satisfies all the axioms of `Fusion2CategoryCenterData`, including Facts 1 to 4 of the paper. -/
noncomputable def ehFusion2CategoryData : Fusion2CategoryCenterData ℂ where
  Obj := Fin 2
  HomSimple := ehHomSimple
  homMult := @ehHomMult
  homMult_assoc := @ehHomMult_assoc
  unit := ehHomUnit
  homMult_unit_left := @ehHomMult_unit_left
  homMult_unit_right := @ehHomMult_unit_right
  dual := @ehHomDual
  dual_involutive := @ehHomDual_involutive
  homMult_dual_left := @ehHomMult_dual_left
  homMult_dual_right := @ehHomMult_dual_right
  dimHom := ehDimHom
  dimHom_unit := ehDimHom_unit
  dimHom_dual := @ehDimHom_dual
  dimHom_mul := @ehDimHom_mul
  globalDim := ehDimD.toComplex
  globalDim_eq
    | ⟨0, _⟩ => eh1_sum_dim_sq.symm
    | ⟨1, _⟩ => eh2_sum_dim_sq.symm
  CenterSimple := Fin 22
  dimCenter := ehDimCenter
  indMat := ehIndMat
  dimHomCenterInd := ehDimHomCenterInd
  hom_ind_eq_sum_simple := ehHomInd_eq_sum_simple
  fact1_dvd j := (ehDimCenter_isAlg j).right
  fact2_dNumber j := (ehDimCenter_isAlg j).left
  fact3_dim_restrict := ehFact3_dim_restrict
  fact4_eq_dim := ehFact4_eq_dim

/-- **The main theorem is not vacuous.** There is a `Fusion2CategoryCenterData` satisfying all
the hypotheses of `extended_haagerup_center_has_22_simple_objects`. -/
theorem extended_haagerup_nonvacuous :
    ∃ (C : Fusion2CategoryCenterData ℂ) (eObj : C.Obj ≃ Fin 2)
      (e00 : C.HomSimple (eObj.symm 0) (eObj.symm 0) ≃ Fin 6)
      (e11 : C.HomSimple (eObj.symm 1) (eObj.symm 1) ≃ Fin 8)
      (e01 : C.HomSimple (eObj.symm 0) (eObj.symm 1) ≃ Fin 6),
      (∀ x y z : Fin 6, C.homMult (e00.symm x) (e00.symm y) (e00.symm z) = eh1Fusion x y z) ∧
      (∀ x y z : Fin 8, C.homMult (e11.symm x) (e11.symm y) (e11.symm z) = eh2Fusion x y z) ∧
      (∀ x m n : Fin 6, C.homMult (e00.symm x) (e01.symm m) (e01.symm n) = ehLeftMod x m n) ∧
      (∀ (m : Fin 6) (y : Fin 8) (n : Fin 6),
        C.homMult (e01.symm m) (e11.symm y) (e01.symm n) = ehRightMod m y n) ∧
      (∀ x : Fin 6, C.dimEnd (eObj.symm 0) (e00.symm x) = (eh1DimCubic x).toComplex) ∧
      (∀ y : Fin 8, C.dimEnd (eObj.symm 1) (e11.symm y) = (eh2DimCubic y).toComplex) := by
  let eObj : ehFusion2CategoryData.Obj ≃ Fin 2 := Equiv.refl _
  refine ⟨ehFusion2CategoryData, eObj, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro x; rw [Fusion2CategoryCenterData.dimEnd_apply]; rfl
  · intro y; rw [Fusion2CategoryCenterData.dimEnd_apply]; rfl

end Centre

end Papers.arxiv_1404_3955
