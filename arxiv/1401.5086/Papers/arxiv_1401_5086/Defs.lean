module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Core Definitions for Over-Constrained Weierstrass Iteration

This module defines the shared carriers, subspaces, norms, generalized Vandermonde matrices,
regular loci, generalized Lagrange bases, and generalized Weierstrass maps for the univariate
polynomial and multivariate analytic over-constrained nearest-consistent-system problems of
arXiv:1401.5086v1.

## Main declarations

- `Papers.«arxiv-1401.5086».polySupportSubmodule`, `Papers.«arxiv-1401.5086».polyNormSq`:
  complex polynomials with support contained in a finite exponent set `I : Finset ℕ` and their
  squared Euclidean coefficient `ℓ²`-norm.
- `Papers.«arxiv-1401.5086».univVandermonde`, `Papers.«arxiv-1401.5086».univGram`,
  `Papers.«arxiv-1401.5086».univRegLocus`, `Papers.«arxiv-1401.5086».univJointRegLocus`,
  `Papers.«arxiv-1401.5086».omegaUniv`: univariate generalized Vandermonde and Gram matrices,
  full-row-rank regular loci, and admissible perturbation pairs.
- `Papers.«arxiv-1401.5086».univLagrangePoly`, `Papers.«arxiv-1401.5086».univInterpPoly`,
  `Papers.«arxiv-1401.5086».univWeierstrassMap`: univariate generalized Lagrange interpolation
  polynomials and generalized Weierstrass map.
- `Papers.«arxiv-1401.5086».IsEntireOn`, `Papers.«arxiv-1401.5086».multVandermonde`,
  `Papers.«arxiv-1401.5086».multGram`, `Papers.«arxiv-1401.5086».multRegLocus`,
  `Papers.«arxiv-1401.5086».multJointRegLocus`, `Papers.«arxiv-1401.5086».basisCoeffNormSq`,
  `Papers.«arxiv-1401.5086».omegaMult`, `Papers.«arxiv-1401.5086».multLagrange`,
  `Papers.«arxiv-1401.5086».multInterp`, `Papers.«arxiv-1401.5086».multWeierstrassMap`:
  multivariate analytic perturbation spaces, generalized Vandermonde and Gram matrices,
  generalized Lagrange functions, and multivariate generalized Weierstrass map.

## Source correspondence

- `Submitted.tex` §1.2 (Notations, L301–L329), §2.1 (Definitions 2.1, Definition 2.2, L361–L410;
  Theorem 2.5 `FIGJ`, L476–L479), §2.2 (Definition 2.6 `Weierstrassmap`, L524–L539), §3
  (Definition 3.1 `firstanal`, L790–L799; Definition 3.2 `VB`, L816–L831; Definition 3.4
  `MLagrange`, L844–L852; Theorem 3.7 `MLagTheorem`, L894–L915; Definition 3.8 `multWeiermap`,
  L945–L963).

## Implementation notes

- At `Submitted.tex:378` (Definitions 2.1), the univariate Gram matrix note writes
  `M_I(z) = V_I(z)^* V_I(z)`; since `V_I(z)` has size `k × |I|`, the `k × k` matrix `M_I(z)`
  equals `V_I(z) V_I(z)^*` (matching the multivariate definition at `Submitted.tex:883`).
- At `Submitted.tex:440` (Proposition 2.4), the sum index starts at `i = 0` rather than `i = 1`;
  the `k`-tuple indexing is `Fin k`.
-/

public section

namespace Papers.arxiv_1401_5086

open Polynomial
open scoped ComplexOrder Matrix

/-! ### Univariate polynomial support spaces and Euclidean coefficient norms -/

section UnivariateDefs

/-- The `ℂ`-subspace `ℂ[x]_I` of univariate complex polynomials whose monomial support is
contained in a finite exponent set `I : Finset ℕ`. -/
noncomputable def polySupportSubmodule (I : Finset ℕ) : Submodule ℂ ℂ[X] where
  carrier := {p : ℂ[X] | p.support ⊆ I}
  add_mem' {p q} hp hq := Finset.Subset.trans Polynomial.support_add (Finset.union_subset hp hq)
  zero_mem' := by simp
  smul_mem' c {p} hp := Finset.Subset.trans (Polynomial.support_smul c p) hp

/-- Definitional membership characterization for `polySupportSubmodule`. -/
theorem mem_polySupportSubmodule_def (I : Finset ℕ) (p : ℂ[X]) :
    p ∈ polySupportSubmodule I ↔ p.support ⊆ I := by
  rfl

/-- Membership characterization for `polySupportSubmodule`. -/
@[simp, grind =]
theorem mem_polySupportSubmodule_iff {I : Finset ℕ} {p : ℂ[X]} :
    p ∈ polySupportSubmodule I ↔ p.support ⊆ I := by
  rfl

/-- Squared Euclidean `ℓ²`-norm of the coefficient vector of a complex polynomial `p : ℂ[X]`. -/
noncomputable def polyNormSq (p : ℂ[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2

/-- Definitional formula for `polyNormSq`. -/
theorem polyNormSq_def (p : ℂ[X]) :
    polyNormSq p = ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 := by
  rfl

/-- Coefficient `ℓ²`-norm squared over any bounding finite support `I ⊇ p.support`. -/
theorem polyNormSq_eq_sum_of_subset {I : Finset ℕ} {p : ℂ[X]} (hp : p.support ⊆ I) :
    polyNormSq p = ∑ i ∈ I, ‖p.coeff i‖ ^ 2 := by
  rw [polyNormSq_def]
  refine Finset.sum_subset hp fun i _ hi ↦ ?_
  have hc : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
  simp [hc]

/-- The squared coefficient norm of the zero polynomial vanishes. -/
@[simp, grind =]
theorem polyNormSq_zero : polyNormSq (0 : ℂ[X]) = 0 := by
  simp [polyNormSq_def]

/-- Nonnegativity of `polyNormSq`. -/
theorem polyNormSq_nonneg (p : ℂ[X]) : 0 ≤ polyNormSq p :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Generalized univariate Vandermonde matrix `V_I(z)` of size `k × |I|` with `(s, i)` entry
`z s ^ (i : ℕ)` for `s : Fin k` and `i : I`. -/
def univVandermonde {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) : Matrix (Fin k) I ℂ :=
  Matrix.of fun s (i : I) ↦ z s ^ (i : ℕ)

/-- Definitional formula for `univVandermonde`. -/
theorem univVandermonde_def {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) :
    univVandermonde I z = Matrix.of fun s (i : I) ↦ z s ^ (i : ℕ) := by
  rfl

/-- Entrywise evaluation of `univVandermonde`. -/
@[simp, grind =]
theorem univVandermonde_apply {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (s : Fin k) (i : I) :
    univVandermonde I z s i = z s ^ (i : ℕ) := by
  rfl

/-- Univariate Gram matrix `M_I(z)` of size `k × k` with `(s, t)` entry
`∑ i ∈ I, (z s * star (z t)) ^ i`. -/
def univGram {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun s t ↦ ∑ i ∈ I, (z s * star (z t)) ^ i

/-- Definitional formula for `univGram`. -/
theorem univGram_def {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) :
    univGram I z = Matrix.of fun s t ↦ ∑ i ∈ I, (z s * star (z t)) ^ i := by
  rfl

/-- Entrywise evaluation of `univGram`. -/
@[simp, grind =]
theorem univGram_apply {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (s t : Fin k) :
    univGram I z s t = ∑ i ∈ I, (z s * star (z t)) ^ i := by
  rfl

/-- The Gram matrix `M_I(z)` equals `V_I(z) * V_I(z)ᴴ` (correcting the transposed product
order `V_I(z)^* V_I(z)` noted in `Submitted.tex:378`). -/
theorem univGram_eq_mul_conjTranspose {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) :
    univGram I z = univVandermonde I z * (univVandermonde I z)ᴴ := by
  ext s t
  simp only [univGram_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, univVandermonde_apply,
    mul_pow, Finset.univ_eq_attach]
  rw [← Finset.sum_attach (s := I) (f := fun i ↦ z s ^ i * star (z t) ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← star_pow]

/-- Regular locus `R_I = {z ∈ ℂ^k | rank (V_I(z)) = k}`. -/
noncomputable def univRegLocus (I : Finset ℕ) (k : ℕ) : Set (Fin k → ℂ) :=
  {z : Fin k → ℂ | (univVandermonde I z).rank = k}

/-- Definitional membership for `univRegLocus`. -/
theorem mem_univRegLocus_def (I : Finset ℕ) (k : ℕ) (z : Fin k → ℂ) :
    z ∈ univRegLocus I k ↔ (univVandermonde I z).rank = k := by
  rfl

/-- Membership characterization for `univRegLocus`. -/
@[simp, grind =]
theorem mem_univRegLocus_iff {I : Finset ℕ} {k : ℕ} {z : Fin k → ℂ} :
    z ∈ univRegLocus I k ↔ (univVandermonde I z).rank = k := by
  rfl

/-- Joint regular locus `R_{I, J} = R_I ∩ R_J`. -/
noncomputable def univJointRegLocus (I J : Finset ℕ) (k : ℕ) : Set (Fin k → ℂ) :=
  univRegLocus I k ∩ univRegLocus J k

/-- Definitional membership for `univJointRegLocus`. -/
theorem mem_univJointRegLocus_def (I J : Finset ℕ) (k : ℕ) (z : Fin k → ℂ) :
    z ∈ univJointRegLocus I J k ↔ z ∈ univRegLocus I k ∧ z ∈ univRegLocus J k := by
  rfl

/-- Membership characterization for `univJointRegLocus`. -/
@[simp, grind =]
theorem mem_univJointRegLocus_iff {I J : Finset ℕ} {k : ℕ} {z : Fin k → ℂ} :
    z ∈ univJointRegLocus I J k ↔ z ∈ univRegLocus I k ∧ z ∈ univRegLocus J k := by
  rfl

/-- Set `Ω_{I, J, k}(f, g)` of polynomial pairs `(f̃, g̃)` obtained from `(f, g)` by
perturbations supported in `I` and `J` respectively that share at least `k` common roots
forming a tuple `z ∈ R_{I, J}`. -/
def omegaUniv (I J : Finset ℕ) (k : ℕ) (f g : ℂ[X]) : Set (ℂ[X] × ℂ[X]) :=
  {p : ℂ[X] × ℂ[X] |
    (∃ z ∈ univJointRegLocus I J k, ∀ i : Fin k, p.1.eval (z i) = 0 ∧ p.2.eval (z i) = 0) ∧
      f - p.1 ∈ polySupportSubmodule I ∧ g - p.2 ∈ polySupportSubmodule J}

/-- Definitional membership for `omegaUniv`. -/
theorem mem_omegaUniv_def (I J : Finset ℕ) (k : ℕ) (f g : ℂ[X]) (p : ℂ[X] × ℂ[X]) :
    p ∈ omegaUniv I J k f g ↔
      (∃ z ∈ univJointRegLocus I J k, ∀ i : Fin k, p.1.eval (z i) = 0 ∧ p.2.eval (z i) = 0) ∧
        f - p.1 ∈ polySupportSubmodule I ∧ g - p.2 ∈ polySupportSubmodule J := by
  rfl

/-- Membership characterization for `omegaUniv`. -/
@[simp, grind =]
theorem mem_omegaUniv_iff {I J : Finset ℕ} {k : ℕ} {f g : ℂ[X]} {p : ℂ[X] × ℂ[X]} :
    p ∈ omegaUniv I J k f g ↔
      (∃ z ∈ univJointRegLocus I J k, ∀ i : Fin k, p.1.eval (z i) = 0 ∧ p.2.eval (z i) = 0) ∧
        f - p.1 ∈ polySupportSubmodule I ∧ g - p.2 ∈ polySupportSubmodule J := by
  rfl

/-- Univariate generalized Lagrange polynomial `L_{I, i}(z, x) = ∑ r ∈ I, V_I(z)†_{r, i} x^r`
supported in `I`. -/
noncomputable def univLagrangePoly {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (i : Fin k) : ℂ[X] :=
  ∑ r : I, Polynomial.C ((univVandermonde I z).pinv r i) * Polynomial.X ^ (r : ℕ)

/-- Definitional formula for `univLagrangePoly`. -/
theorem univLagrangePoly_def {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (i : Fin k) :
    univLagrangePoly I z i =
      ∑ r : I, Polynomial.C ((univVandermonde I z).pinv r i) * Polynomial.X ^ (r : ℕ) := by
  rfl

/-- Evaluation of `univLagrangePoly` at a point `x : ℂ`. -/
@[simp, grind =]
theorem univLagrangePoly_eval {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (i : Fin k) (x : ℂ) :
    (univLagrangePoly I z i).eval x =
      ∑ r : I, (univVandermonde I z).pinv r i * x ^ (r : ℕ) := by
  rw [univLagrangePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Univariate minimal-norm interpolating polynomial `F_I(z, x) = ∑ i, f(z_i) L_{I, i}(z, x)`
for values `vals : Fin k → ℂ` (taken as `f ∘ z` for a polynomial `f`). -/
noncomputable def univInterpPoly {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (vals : Fin k → ℂ) :
    ℂ[X] :=
  ∑ i : Fin k, Polynomial.C (vals i) * univLagrangePoly I z i

/-- Definitional formula for `univInterpPoly`. -/
theorem univInterpPoly_def {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (vals : Fin k → ℂ) :
    univInterpPoly I z vals = ∑ i : Fin k, Polynomial.C (vals i) * univLagrangePoly I z i := by
  rfl

/-- Evaluation of `univInterpPoly` at a point `x : ℂ`. -/
@[simp, grind =]
theorem univInterpPoly_eval {k : ℕ} (I : Finset ℕ) (z : Fin k → ℂ) (vals : Fin k → ℂ)
    (x : ℂ) :
    (univInterpPoly I z vals).eval x = ∑ i : Fin k, vals i * (univLagrangePoly I z i).eval x := by
  rw [univInterpPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Univariate generalized Weierstrass map `W_{I, J}(z) = (F_I(z, x), G_J(z, x))` taking
values in `ℂ[x]_I × ℂ[x]_J`. -/
noncomputable def univWeierstrassMap {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    ℂ[X] × ℂ[X] :=
  (univInterpPoly I z (fun i ↦ f.eval (z i)), univInterpPoly J z (fun i ↦ g.eval (z i)))

/-- Definitional formula for `univWeierstrassMap`. -/
theorem univWeierstrassMap_def {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    univWeierstrassMap I J f g z =
      (univInterpPoly I z (fun i ↦ f.eval (z i)), univInterpPoly J z (fun i ↦ g.eval (z i))) := by
  rfl

/-- First coordinate of `univWeierstrassMap`. -/
@[simp, grind =]
theorem univWeierstrassMap_fst {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    (univWeierstrassMap I J f g z).1 = univInterpPoly I z (fun i ↦ f.eval (z i)) := by
  rfl

/-- Second coordinate of `univWeierstrassMap`. -/
@[simp, grind =]
theorem univWeierstrassMap_snd {k : ℕ} (I J : Finset ℕ) (f g : ℂ[X]) (z : Fin k → ℂ) :
    (univWeierstrassMap I J f g z).2 = univInterpPoly J z (fun i ↦ g.eval (z i)) := by
  rfl

end UnivariateDefs

/-! ### Multivariate analytic perturbation spaces, Vandermonde matrices, and Weierstrass maps -/

section MultivariateDefs

/-- Predicate that a function `f : EuclideanSpace ℂ (Fin n) → ℂ` belongs to `ℂ^∞_n`, i.e.,
is complex-analytic everywhere on `ℂ^n`. -/
def IsEntireOn (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Set.univ

/-- Definitional unfolding of `IsEntireOn`. -/
theorem isEntireOn_def (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsEntireOn n f ↔ AnalyticOnNhd ℂ f Set.univ := by
  rfl

/-- Characterization of `IsEntireOn`. -/
@[simp, grind =]
theorem isEntireOn_iff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsEntireOn n f ↔ AnalyticOnNhd ℂ f Set.univ := by
  rfl

/-- Coordinate splitting map converting `z : EuclideanSpace ℂ (Fin k × Fin n)` into a `k`-tuple
of points in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def splitPoints {k n : ℕ} (z : EuclideanSpace ℂ (Fin k × Fin n)) :
    Fin k → EuclideanSpace ℂ (Fin n) :=
  fun i ↦ WithLp.toLp 2 (fun j ↦ z (i, j))

/-- Coordinate evaluation of `splitPoints`. -/
@[simp, grind =]
theorem splitPoints_apply {k n : ℕ} (z : EuclideanSpace ℂ (Fin k × Fin n)) (i : Fin k)
    (j : Fin n) :
    splitPoints z i j = z (i, j) := by
  rfl

/-- Multivariate generalized Vandermonde matrix `V_B(z)` of size `k × m` with `(i, j)` entry
`B j (z i)`. -/
def multVandermonde {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) : Matrix (Fin k) (Fin m) ℂ :=
  Matrix.of fun i j ↦ B j (z i)

/-- Definitional formula for `multVandermonde`. -/
theorem multVandermonde_def {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    multVandermonde B z = Matrix.of fun i j ↦ B j (z i) := by
  rfl

/-- Entrywise evaluation of `multVandermonde`. -/
@[simp, grind =]
theorem multVandermonde_apply {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) (j : Fin m) :
    multVandermonde B z i j = B j (z i) := by
  rfl

/-- Multivariate Gram matrix `M_B(z) = V_B(z) * V_B(z)ᴴ` of size `k × k` with `(i, j)` entry
`∑ r, B r (z i) * star (B r (z j))`. -/
def multGram {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ ∑ r : Fin m, B r (z i) * star (B r (z j))

/-- Definitional formula for `multGram`. -/
theorem multGram_def {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    multGram B z = Matrix.of fun i j ↦ ∑ r : Fin m, B r (z i) * star (B r (z j)) := by
  rfl

/-- Entrywise evaluation of `multGram`. -/
@[simp, grind =]
theorem multGram_apply {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i j : Fin k) :
    multGram B z i j = ∑ r : Fin m, B r (z i) * star (B r (z j)) := by
  rfl

/-- Identity `M_B(z) = V_B(z) * V_B(z)ᴴ`. -/
theorem multGram_eq_mul_conjTranspose {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    multGram B z = multVandermonde B z * (multVandermonde B z)ᴴ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Multivariate regular locus `R_B = {z ∈ (ℂ^n)^k | rank (V_B(z)) = k}`. -/
noncomputable def multRegLocus {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ) :
    Set (Fin k → EuclideanSpace ℂ (Fin n)) :=
  {z | (multVandermonde B z).rank = k}

/-- Definitional membership for `multRegLocus`. -/
theorem mem_multRegLocus_def {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    z ∈ multRegLocus B k ↔ (multVandermonde B z).rank = k := by
  rfl

/-- Membership characterization for `multRegLocus`. -/
@[simp, grind =]
theorem mem_multRegLocus_iff {n m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} {k : ℕ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} :
    z ∈ multRegLocus B k ↔ (multVandermonde B z).rank = k := by
  rfl

/-- Joint regular locus `R_{\vec B} = ⋂ t, R_{B_t}`. -/
noncomputable def multJointRegLocus {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ) :
    Set (Fin k → EuclideanSpace ℂ (Fin n)) :=
  ⋂ t : Fin N, multRegLocus (B t) k

/-- Definitional membership for `multJointRegLocus`. -/
theorem mem_multJointRegLocus_def {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    z ∈ multJointRegLocus B k ↔ ∀ t : Fin N, z ∈ multRegLocus (B t) k :=
  Set.mem_iInter

/-- Membership characterization for `multJointRegLocus`. -/
@[simp, grind =]
theorem mem_multJointRegLocus_iff {N n : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ} {k : ℕ}
    {z : Fin k → EuclideanSpace ℂ (Fin n)} :
    z ∈ multJointRegLocus B k ↔ ∀ t : Fin N, z ∈ multRegLocus (B t) k :=
  Set.mem_iInter

/-- Linear combination `∑ r, c r * B r x` of a finite family of functions `B`. -/
def basisLinearComb {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (c : Fin m → ℂ) (x : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ r : Fin m, c r * B r x

/-- Definitional formula for `basisLinearComb`. -/
theorem basisLinearComb_def {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (c : Fin m → ℂ) :
    basisLinearComb B c = fun x ↦ ∑ r : Fin m, c r * B r x := by
  rfl

/-- Evaluation of `basisLinearComb`. -/
@[simp, grind =]
theorem basisLinearComb_apply {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (c : Fin m → ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    basisLinearComb B c x = ∑ r : Fin m, c r * B r x := by
  rfl

/-- The `ℂ`-span `span_ℂ(B)` of a finite family `B : Fin m → (ℂ^n → ℂ)`. -/
def basisSpan {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n) → ℂ) :=
  Submodule.span ℂ (Set.range B)

/-- Membership in `basisSpan B` is equivalent to being a `basisLinearComb B c`. -/
theorem mem_basisSpan_iff {n m : ℕ} {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ}
    {p : EuclideanSpace ℂ (Fin n) → ℂ} :
    p ∈ basisSpan B ↔ ∃ c : Fin m → ℂ, p = basisLinearComb B c := by
  rw [basisSpan, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext x
    simpa [basisLinearComb_apply] using (congrFun hc x).symm
  · ext x
    simpa [basisLinearComb_apply] using (congrFun hc x).symm

/-- Squared `B`-coefficient `ℓ²`-norm `‖p‖_B^2` of `p ∈ span_ℂ(B)` with respect to a
`ℂ`-linearly independent basis `B`. -/
noncomputable def basisCoeffNormSq {n m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (p : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  by
    classical
    exact if h : ∃ c : Fin m → ℂ, p = basisLinearComb B c then
      ∑ r : Fin m, ‖(Classical.choose h) r‖ ^ 2
    else 0

/-- Definitional formula for `basisCoeffNormSq` given an explicit coefficient representation
for linearly independent `B`. -/
theorem basisCoeffNormSq_eq_of_linearIndependent {n m : ℕ}
    {B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ} (hB : LinearIndependent ℂ B)
    {c : Fin m → ℂ} {p : EuclideanSpace ℂ (Fin n) → ℂ} (hp : p = basisLinearComb B c) :
    basisCoeffNormSq B p = ∑ r : Fin m, ‖c r‖ ^ 2 := by
  classical
  have hex : ∃ c' : Fin m → ℂ, p = basisLinearComb B c' := ⟨c, hp⟩
  rw [basisCoeffNormSq, dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : Classical.choose hex = c := by
    have hsum : ∑ r : Fin m, (Classical.choose hex r - c r) • B r = 0 := by
      ext x
      have h1 := congrFun (Classical.choose_spec hex) x
      have h2 := congrFun hp x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsub : ∑ r : Fin m, (Classical.choose hex r - c r) * B r x =
          (∑ r : Fin m, Classical.choose hex r * B r x) - ∑ r : Fin m, c r * B r x := by
        simp [sub_mul, Finset.sum_sub_distrib]
      rw [hsub, ← basisLinearComb_apply, ← basisLinearComb_apply, ← h1, ← h2, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hB (fun r ↦ Classical.choose hex r - c r) hsum
    ext r
    exact sub_eq_zero.mp (hcoeff r)
  rw [huniq]

/-- Set `Ω_{\vec B, k}(\vec f)` of perturbed systems `f̃ = (f̃_1, ..., f̃_N)` satisfying
`f_t - f̃_t ∈ span_ℂ(B_t)` and vanishing simultaneously on some `z ∈ R_{\vec B}`. -/
def omegaMult {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    Set (Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :=
  {ftilde |
    (∀ t : Fin N, f t - ftilde t ∈ basisSpan (B t)) ∧
      ∃ z ∈ multJointRegLocus B k, ∀ t : Fin N, ∀ i : Fin k, ftilde t (z i) = 0}

/-- Definitional membership for `omegaMult`. -/
theorem mem_omegaMult_def {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ) (k : ℕ)
    (f ftilde : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    ftilde ∈ omegaMult B k f ↔
      (∀ t : Fin N, f t - ftilde t ∈ basisSpan (B t)) ∧
        ∃ z ∈ multJointRegLocus B k, ∀ t : Fin N, ∀ i : Fin k, ftilde t (z i) = 0 := by
  rfl

/-- Membership characterization for `omegaMult`. -/
@[simp, grind =]
theorem mem_omegaMult_iff {N n : ℕ} {m : Fin N → ℕ}
    {B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ} {k : ℕ}
    {f ftilde : Fin N → EuclideanSpace ℂ (Fin n) → ℂ} :
    ftilde ∈ omegaMult B k f ↔
      (∀ t : Fin N, f t - ftilde t ∈ basisSpan (B t)) ∧
        ∃ z ∈ multJointRegLocus B k, ∀ t : Fin N, ∀ i : Fin k, ftilde t (z i) = 0 := by
  rfl

/-- Multivariate generalized Lagrange function
`L_{B, i}(z, x) = ∑ r, V_B(z)†_{r, i} B_r(x)`. -/
noncomputable def multLagrange {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) : EuclideanSpace ℂ (Fin n) → ℂ :=
  fun x ↦ ∑ r : Fin m, (multVandermonde B z).pinv r i * B r x

/-- Definitional formula for `multLagrange`. -/
theorem multLagrange_def {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) :
    multLagrange B z i = fun x ↦ ∑ r : Fin m, (multVandermonde B z).pinv r i * B r x := by
  rfl

/-- Pointwise evaluation of `multLagrange`. -/
@[simp, grind =]
theorem multLagrange_apply {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (i : Fin k) (x : EuclideanSpace ℂ (Fin n)) :
    multLagrange B z i x = ∑ r : Fin m, (multVandermonde B z).pinv r i * B r x := by
  rfl

/-- Multivariate minimal-norm interpolating function
`p(z, x) = ∑ i, vals i * L_{B, i}(z, x)`. -/
noncomputable def multInterp {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (vals : Fin k → ℂ) :
    EuclideanSpace ℂ (Fin n) → ℂ :=
  fun x ↦ ∑ i : Fin k, vals i * multLagrange B z i x

/-- Definitional formula for `multInterp`. -/
theorem multInterp_def {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (vals : Fin k → ℂ) :
    multInterp B z vals = fun x ↦ ∑ i : Fin k, vals i * multLagrange B z i x := by
  rfl

/-- Pointwise evaluation of `multInterp`. -/
@[simp, grind =]
theorem multInterp_apply {n k m : ℕ} (B : Fin m → EuclideanSpace ℂ (Fin n) → ℂ)
    (z : Fin k → EuclideanSpace ℂ (Fin n)) (vals : Fin k → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    multInterp B z vals x = ∑ i : Fin k, vals i * multLagrange B z i x := by
  rfl

/-- Multivariate generalized Weierstrass map `W_{\vec B}(z)` returning the `N`-tuple of
perturbation functions `t ↦ p_t(z, ·) = multInterp (B t) z (fun i ↦ f t (z i))`. -/
noncomputable def multWeierstrassMap {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    Fin N → EuclideanSpace ℂ (Fin n) → ℂ :=
  fun t ↦ multInterp (B t) z (fun i ↦ f t (z i))

/-- Definitional formula for `multWeierstrassMap`. -/
theorem multWeierstrassMap_def {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (z : Fin k → EuclideanSpace ℂ (Fin n)) :
    multWeierstrassMap B f z = fun t ↦ multInterp (B t) z (fun i ↦ f t (z i)) := by
  rfl

/-- Componentwise evaluation of `multWeierstrassMap`. -/
@[simp, grind =]
theorem multWeierstrassMap_apply {N n k : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (f : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (z : Fin k → EuclideanSpace ℂ (Fin n))
    (t : Fin N) :
    multWeierstrassMap B f z t = multInterp (B t) z (fun i ↦ f t (z i)) := by
  rfl

/-- Squared perturbation norm `‖W_{\vec B}(z)‖^2 = ∑ t, ‖p_t(z, ·)‖_{B_t}^2` of a tuple of
perturbation functions. -/
noncomputable def multPerturbNormSq {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (p : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  ∑ t : Fin N, basisCoeffNormSq (B t) (p t)

/-- Definitional formula for `multPerturbNormSq`. -/
theorem multPerturbNormSq_def {N n : ℕ} {m : Fin N → ℕ}
    (B : ∀ t : Fin N, Fin (m t) → EuclideanSpace ℂ (Fin n) → ℂ)
    (p : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) :
    multPerturbNormSq B p = ∑ t : Fin N, basisCoeffNormSq (B t) (p t) := by
  rfl

end MultivariateDefs

end Papers.arxiv_1401_5086
