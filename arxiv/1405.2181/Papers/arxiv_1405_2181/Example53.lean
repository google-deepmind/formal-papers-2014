module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v2,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.CoordMetrics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic

/-!
# Example 5.3: Gödel Spacetime (`arXiv:1405.2181v2`)

Formalizes Example 5.3 (`main.tex`, lines 735–752), the
`4`-dimensional Gödel spacetime `(ℝ⁴, g)` with parameter `a ≠ 0`, under standard Lean axioms:

- Non-conformally flat (`weyl04 ≠ 0` everywhere) with Ricci tensor `S = -(1 / a^2) η ⊗ η` of rank
  `1` (quasi-Einstein) and constant scalar curvature `κ = -1 / a^2`.
- Pseudosymmetric Weyl tensor `C · C = (κ / 6) Q(g, C)` (`IsPseudosymmetricWeyl`).
- Ricci-generalized pseudosymmetric `R · R = Q(S, R)` (`IsRicciGenPseudosymmetric`).
- Neither Chaki pseudosymmetric (`¬ IsChakiPseudosymmetric`) nor Deszcz pseudosymmetric
  (`¬ IsDeszczPseudosymmetric`).
- Conditions `(B1)–(B4)`: `(B1)` holds for `R` and `K` (`concircular04CovForm`), fails together
  with `(B3)` for `C`, `P`, `conh(R)`, `(B2)` is trivial (`α = 0`) for `R, C, P, K, conh(R)`
  (hence `(B3)` is also trivial for `R` and `K`), and `(B4)` fails for `S`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega

private theorem exp_two_mul_eq (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

private theorem exp_neg_two_mul_eq (t : ℝ) : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) * t = -(2 * t) by ring, Real.exp_neg, exp_two_mul_eq]

private theorem exp_neg_eq (t : ℝ) : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t

/-! ### 1. Metric, Inverse, and Levi-Civita Connection -/

section Setup

/-- Open manifold `U₅₃ = ℝ⁴` (`⊤ : Opens (Eucl 4)`). -/
abbrev U₅₃ : TopologicalSpace.Opens (Eucl 4) := ⊤

/-- Gödel spacetime metric matrix `G53 a y` on `ℝ⁴`. -/
def G53 (a : ℝ) (y : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ a ^ 2 * (if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * y 0)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.exp (y 0)
    else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then 1 else 0)

theorem G53_def (a : ℝ) (y : Eucl 4) :
    G53 a y = Matrix.of fun i j ↦ a ^ 2 * (if i = 0 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * y 0)
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.exp (y 0)
      else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then 1 else 0) := by rfl

@[simp]
theorem G53_apply (a : ℝ) (y : Eucl 4) (i j : Fin 4) :
    G53 a y i j = a ^ 2 * (if i = 0 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * y 0)
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.exp (y 0)
      else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then 1 else 0) := by
  rw [G53_def]; rfl

/-- Pointwise inverse matrix `G53inv a y` of `G53 a y`. -/
def G53inv (a : ℝ) (y : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ a⁻¹ ^ 2 * (if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then -2 * Real.exp (-2 * y 0)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 * Real.exp (-y 0)
    else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then -1 else 0)

theorem G53inv_def (a : ℝ) (y : Eucl 4) :
    G53inv a y = Matrix.of fun i j ↦ a⁻¹ ^ 2 * (if i = 0 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then -2 * Real.exp (-2 * y 0)
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 * Real.exp (-y 0)
      else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then -1 else 0) := by rfl

@[simp]
theorem G53inv_apply (a : ℝ) (y : Eucl 4) (i j : Fin 4) :
    G53inv a y i j = a⁻¹ ^ 2 * (if i = 0 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then -2 * Real.exp (-2 * y 0)
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 * Real.exp (-y 0)
      else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then -1 else 0) := by
  rw [G53inv_def]; rfl

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ y 0) :=
  (EuclideanSpace.proj (0 : Fin 4) : Eucl 4 →L[ℝ] ℝ).contDiff

theorem contDiffOn_G53 (a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ G53 a y i j) U₅₃.1 := by
  have h0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (y 0)) :=
    Real.contDiff_exp.comp contDiff_coord0
  have h2 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (2 * y 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_coord0)
  rw [show (fun y : Eucl 4 ↦ G53 a y i j) = _ from funext fun y ↦ G53_apply a y i j]
  refine ContDiff.contDiffOn ?_
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte]
  all_goals refine contDiff_const.mul ?_
  all_goals first | exact contDiff_const | exact contDiff_const.mul h2 | exact h0

theorem isSymm_G53 (a : ℝ) (y : Eucl 4) (_hy : y ∈ U₅₃.1) : (G53 a y).IsSymm := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [Matrix.transpose_apply]

theorem G53_mul_G53inv {a : ℝ} (ha : a ≠ 0) (y : Eucl 4) (_hy : y ∈ U₅₃.1) :
    G53 a y * G53inv a y = 1 := by
  have hexp : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, G53_apply, G53inv_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, exp_two_mul_eq, exp_neg_two_mul_eq, exp_neg_eq] <;>
    (try simp; done) <;> (field_simp [ha, hexp]; ring)

/-- Gödel spacetime semi-Riemannian metric on `U₅₃ = ℝ⁴`. -/
def metric53 (a : ℝ) (ha : a ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 4)) (M := U₅₃) :=
  coordMetric U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a) (G53_mul_G53inv ha)

/-- Definitional formula for `metric53`. -/
theorem metric53_def (a : ℝ) (ha : a ≠ 0) :
    metric53 a ha =
      coordMetric U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
        (G53_mul_G53inv ha) := by rfl

/-- Levi-Civita connection of `metric53 a ha`. -/
def lc53 (a : ℝ) (ha : a ≠ 0) :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U₅₃ → Type _) :=
  coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a) (G53_mul_G53inv ha)

/-- Definitional formula for `lc53`. -/
theorem lc53_def (a : ℝ) (ha : a ≠ 0) :
    lc53 a ha =
      coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
        (G53_mul_G53inv ha) := by rfl

theorem isLeviCivita_lc53 (a : ℝ) (ha : a ≠ 0) :
    (metric53 a ha).IsLeviCivitaConnection (lc53 a ha) :=
  isLeviCivitaConnection_coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
    (G53_mul_G53inv ha)

instance instContMDiffLC53 (a : ℝ) (ha : a ≠ 0) :
    ContMDiffCovariantDerivative (lc53 a ha) ∞ :=
  instContMDiffCovariantDerivativeCoordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a)
    (isSymm_G53 a) (G53_mul_G53inv ha)

end Setup

/-! ### 2. Explicit Christoffel Symbols, Curvature, Ricci Tensor, and Scalar Curvature -/

section ExplicitCurvature

private theorem coordDeriv_const (c : ℝ) (i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun _ : Eucl 4 ↦ c) i x = 0 := by rw [coordDeriv_def]; simp

private theorem coordDeriv_const_mul_exp (c k : ℝ) (i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y : Eucl 4 ↦ c * Real.exp (k * y 0)) i x =
      if i = 0 then c * k * Real.exp (k * x 0) else 0 := by
  have hp : HasFDerivAt (fun y : Eucl 4 ↦ y 0)
      (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4)) x :=
    (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4)).hasFDerivAt
  have hk : HasDerivAt (fun t : ℝ ↦ c * Real.exp (k * t)) (c * k * Real.exp (k * x 0)) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ k * t) k (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul k
    simpa [mul_assoc, mul_comm, mul_left_comm] using (h1.exp.const_mul c)
  have hf : HasFDerivAt (fun y : Eucl 4 ↦ c * Real.exp (k * y 0))
      ((c * k * Real.exp (k * x 0)) •
        (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4))) x := by
    simpa [Function.comp_def] using hk.comp_hasFDerivAt x hp
  rw [coordDeriv_def, hf.fderiv]; simp [eq_comm]

private theorem coordDeriv_const_mul_exp_one (c : ℝ) (i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y : Eucl 4 ↦ c * Real.exp (y 0)) i x =
      if i = 0 then c * Real.exp (x 0) else 0 := by
  have heq : (fun y : Eucl 4 ↦ c * Real.exp (y 0)) =
      fun y : Eucl 4 ↦ c * Real.exp (1 * y 0) := funext fun y ↦ by rw [one_mul]
  rw [heq, coordDeriv_const_mul_exp]; simp only [mul_one, one_mul]

private theorem coordDeriv_neg_exp_neg (i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y : Eucl 4 ↦ -Real.exp (-y 0)) i x =
      if i = 0 then Real.exp (-x 0) else 0 := by
  have heq : (fun y : Eucl 4 ↦ -Real.exp (-y 0)) =
      fun y : Eucl 4 ↦ (-1 : ℝ) * Real.exp ((-1 : ℝ) * y 0) :=
    funext fun y ↦ by simp only [neg_mul, one_mul]
  rw [heq, coordDeriv_const_mul_exp]; simp only [neg_mul, one_mul, mul_neg, mul_one, neg_neg]

private theorem coordDeriv_G53 (a : ℝ) (i j m : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y ↦ G53 a y i j) m x =
      if m = 0 then a ^ 2 * (if i = 1 ∧ j = 1 then Real.exp (2 * x 0)
        else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.exp (x 0) else 0) else 0 := by
  rw [show (fun y ↦ G53 a y i j) = _ from funext fun y ↦ G53_apply a y i j]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte]
  all_goals first
    | (rw [coordDeriv_const]; simp)
    | (have heq : (fun y : Eucl 4 ↦ a ^ 2 * ((1 / 2 : ℝ) * Real.exp (2 * y 0))) =
           fun y ↦ (a ^ 2 * (1 / 2)) * Real.exp (2 * y 0) := funext fun y ↦ by ring
       rw [heq, coordDeriv_const_mul_exp]; split_ifs <;> ring)
    | (rw [coordDeriv_const_mul_exp_one])

/-- Explicit Christoffel symbols `Γ^k_{ij}` of `G53 a`. -/
def christoffel53 (y : Eucl 4) (i j k : Fin 4) : ℝ :=
  if k = 0 then
    if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * y 0)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then (1 / 2 : ℝ) * Real.exp (y 0) else 0
  else if k = 1 then
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -Real.exp (-y 0) else 0
  else if k = 3 then
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 2 : ℝ) * Real.exp (y 0)
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
  else 0

@[simp]
theorem christoffel53_apply (y : Eucl 4) (i j k : Fin 4) :
    christoffel53 y i j k =
      if k = 0 then
        if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * y 0)
        else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then (1 / 2 : ℝ) * Real.exp (y 0) else 0
      else if k = 1 then
        if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -Real.exp (-y 0) else 0
      else if k = 3 then
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 2 : ℝ) * Real.exp (y 0)
        else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
      else 0 := by rfl

theorem coordChristoffel_G53 {a : ℝ} (ha : a ≠ 0) (y : Eucl 4) (i j k : Fin 4) :
    coordChristoffel (G53 a) (G53inv a) y i j k = christoffel53 y i j k := by
  have hexp : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
  simp only [coordChristoffel_def, Fin.sum_univ_four, G53inv_apply, coordDeriv_G53,
    christoffel53]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, exp_two_mul_eq, exp_neg_two_mul_eq, exp_neg_eq] <;>
    (try simp; done) <;> (field_simp [ha, hexp]; ring)

private theorem coordDeriv_christoffel53 (j k l m : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y ↦ christoffel53 y j k l) m x =
      if m = 0 then
        if l = 0 then if j = 1 ∧ k = 1 then Real.exp (2 * x 0)
          else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then (1 / 2 : ℝ) * Real.exp (x 0) else 0
        else if l = 1 then
          if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then Real.exp (-x 0) else 0
        else if l = 3 then
          if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then (1 / 2 : ℝ) * Real.exp (x 0) else 0
        else 0
      else 0 := by
  rw [show (fun y ↦ christoffel53 y j k l) = _ from funext fun y ↦ rfl]
  rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [christoffel53, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte]
  all_goals first
    | (rw [coordDeriv_const]; simp)
    | (rw [coordDeriv_const_mul_exp]; split_ifs <;> ring)
    | (rw [coordDeriv_const_mul_exp_one])
    | (rw [coordDeriv_neg_exp_neg])

/-- Signed bivector indicator `signPair i j p q`: `1` for `(p, q)`, `-1` for `(q, p)`, else `0`. -/
def signPair (i j p q : Fin 4) : ℝ :=
  if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0

@[simp]
theorem signPair_apply (i j p q : Fin 4) :
    signPair i j p q = if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0 := by rfl

/-- Explicit `(1, 3)` Riemann curvature components `R^l_{ijk}` of `G53 a`. -/
def riemann13_53 (y : Eucl 4) (i j k l : Fin 4) : ℝ :=
  signPair i j 0 1 * (if k = 0 ∧ l = 1 then 1 / 2
    else if k = 0 ∧ l = 3 then -Real.exp (y 0)
    else if k = 1 ∧ l = 0 then -(3 / 4 : ℝ) * Real.exp (2 * y 0)
    else if k = 3 ∧ l = 0 then -(1 / 2 : ℝ) * Real.exp (y 0) else 0) +
  signPair i j 0 3 * (if k = 0 ∧ l = 3 then -(1 / 2 : ℝ)
    else if k = 1 ∧ l = 0 then -(1 / 2 : ℝ) * Real.exp (y 0)
    else if k = 3 ∧ l = 0 then -(1 / 2 : ℝ) else 0) +
  signPair i j 1 3 * (if k = 1 ∧ l = 1 then -(1 / 2 : ℝ) * Real.exp (y 0)
    else if k = 1 ∧ l = 3 then (1 / 4 : ℝ) * Real.exp (2 * y 0)
    else if k = 3 ∧ l = 1 then -(1 / 2 : ℝ)
    else if k = 3 ∧ l = 3 then (1 / 2 : ℝ) * Real.exp (y 0) else 0)

@[simp]
theorem riemann13_53_apply (y : Eucl 4) (i j k l : Fin 4) :
    riemann13_53 y i j k l =
      signPair i j 0 1 * (if k = 0 ∧ l = 1 then 1 / 2
        else if k = 0 ∧ l = 3 then -Real.exp (y 0)
        else if k = 1 ∧ l = 0 then -(3 / 4 : ℝ) * Real.exp (2 * y 0)
        else if k = 3 ∧ l = 0 then -(1 / 2 : ℝ) * Real.exp (y 0) else 0) +
      signPair i j 0 3 * (if k = 0 ∧ l = 3 then -(1 / 2 : ℝ)
        else if k = 1 ∧ l = 0 then -(1 / 2 : ℝ) * Real.exp (y 0)
        else if k = 3 ∧ l = 0 then -(1 / 2 : ℝ) else 0) +
      signPair i j 1 3 * (if k = 1 ∧ l = 1 then -(1 / 2 : ℝ) * Real.exp (y 0)
        else if k = 1 ∧ l = 3 then (1 / 4 : ℝ) * Real.exp (2 * y 0)
        else if k = 3 ∧ l = 1 then -(1 / 2 : ℝ)
        else if k = 3 ∧ l = 3 then (1 / 2 : ℝ) * Real.exp (y 0) else 0) := by rfl

theorem coordRiemann13_G53 {a : ℝ} (ha : a ≠ 0) (y : Eucl 4) (i j k l : Fin 4) :
    coordRiemann13 (G53 a) (G53inv a) y i j k l = riemann13_53 y i j k l := by
  have hexp : Real.exp (y 0) ≠ 0 := Real.exp_ne_zero _
  rw [coordRiemann13_def]
  simp_rw [coordChristoffel_G53 ha]
  rw [Fin.sum_univ_four, coordDeriv_christoffel53, coordDeriv_christoffel53]
  simp only [christoffel53, riemann13_53, signPair]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      ↓reduceIte, zero_mul, add_zero, zero_add, sub_self, neg_zero]
  all_goals
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, exp_two_mul_eq, exp_neg_eq] <;>
    (try ring; done) <;> (field_simp [hexp]; ring)

/-- Explicit `(0, 4)` Riemann curvature components `R_{ijkl}` of `G53 a`. -/
def riemann04_53 (a : ℝ) (y : Eucl 4) (i j k l : Fin 4) : ℝ :=
  a ^ 2 * (
    -(3 / 4 : ℝ) * Real.exp (2 * y 0) * signPair i j 0 1 * signPair k l 0 1 -
    (1 / 2 : ℝ) * Real.exp (y 0) *
      (signPair i j 0 1 * signPair k l 0 3 + signPair i j 0 3 * signPair k l 0 1) -
    (1 / 2 : ℝ) * signPair i j 0 3 * signPair k l 0 3 -
    (1 / 4 : ℝ) * Real.exp (2 * y 0) * signPair i j 1 3 * signPair k l 1 3)

@[simp]
theorem riemann04_53_apply (a : ℝ) (y : Eucl 4) (i j k l : Fin 4) :
    riemann04_53 a y i j k l =
      a ^ 2 * (
        -(3 / 4 : ℝ) * Real.exp (2 * y 0) * signPair i j 0 1 * signPair k l 0 1 -
        (1 / 2 : ℝ) * Real.exp (y 0) *
          (signPair i j 0 1 * signPair k l 0 3 + signPair i j 0 3 * signPair k l 0 1) -
        (1 / 2 : ℝ) * signPair i j 0 3 * signPair k l 0 3 -
        (1 / 4 : ℝ) * Real.exp (2 * y 0) * signPair i j 1 3 * signPair k l 1 3) := by rfl

theorem coordRiemann04_G53 {a : ℝ} (ha : a ≠ 0) (y : Eucl 4) (i j k l : Fin 4) :
    coordRiemann04 (G53 a) (G53inv a) y i j k l = riemann04_53 a y i j k l := by
  simp only [coordRiemann04_def, Fin.sum_univ_four, coordRiemann13_G53 ha, G53_apply,
    riemann13_53, riemann04_53, signPair]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte, exp_two_mul_eq] <;>
    ring

/-- Explicit `(0, 2)` Ricci tensor components `S_{jk}` of `G53 a`. -/
def ricci53 (y : Eucl 4) (j k : Fin 4) : ℝ :=
  if j = 1 ∧ k = 1 then -Real.exp (2 * y 0)
  else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then -Real.exp (y 0)
  else if j = 3 ∧ k = 3 then -1 else 0

@[simp]
theorem ricci53_apply (y : Eucl 4) (j k : Fin 4) :
    ricci53 y j k =
      if j = 1 ∧ k = 1 then -Real.exp (2 * y 0)
      else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then -Real.exp (y 0)
      else if j = 3 ∧ k = 3 then -1 else 0 := by rfl

theorem coordRicci_G53 {a : ℝ} (ha : a ≠ 0) (y : Eucl 4) (j k : Fin 4) :
    coordRicci (G53 a) (G53inv a) y j k = ricci53 y j k := by
  simp only [coordRicci_def, Fin.sum_univ_four, coordRiemann13_G53 ha, riemann13_53,
    ricci53, signPair]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp <;> ring

/-- Coordinate component evaluation of `paperRiemann04 (metric53 a ha) (lc53 a ha)`. -/
theorem paperRiemann04_metric53_coordVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (i j k l : Fin 4) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x
        ![coordVec U₅₃ i x, coordVec U₅₃ j x, coordVec U₅₃ k x, coordVec U₅₃ l x] =
      riemann04_53 a x.1 i j k l := by
  change paperRiemann04 (coordMetric U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha))
    (coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha)) x _ = _
  rw [paperRiemann04_coordLC_coordVec, coordRiemann04_G53 ha]

/-- Coordinate component evaluation of `paperRicci (lc53 a ha)`. -/
theorem paperRicci_metric53_coordVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (j k : Fin 4) :
    paperRicci (lc53 a ha) x (coordVec U₅₃ j x) (coordVec U₅₃ k x) = ricci53 x.1 j k := by
  change paperRicci (coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha)) x _ _ = _
  rw [paperRicci_coordLC_coordVec, coordRicci_G53 ha]

theorem contDiffOn_eta53 (a : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞
      (fun y : Eucl 4 ↦ if i = 1 then a * Real.exp (y 0) else if i = 3 then a else 0) U₅₃.1 := by
  refine ContDiff.contDiffOn ?_
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · exact contDiff_const
  · exact contDiff_const.mul (Real.contDiff_exp.comp contDiff_coord0)
  · exact contDiff_const
  · exact contDiff_const

/-- Smooth `1`-form `η = a e^{x⁰} dx¹ + a dx³` on `U₅₃`. -/
def eta53 (a : ℝ) : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1 :=
  coordOneForm U₅₃ (fun y i ↦ if i = 1 then a * Real.exp (y 0) else if i = 3 then a else 0)
    (contDiffOn_eta53 a)

@[simp]
theorem evalOneForm_eta53_coordVec (a : ℝ) (x : U₅₃) (i : Fin 4) :
    evalOneForm (eta53 a) x (coordVec U₅₃ i x) =
      if i = 1 then a * Real.exp (x.1 0) else if i = 3 then a else 0 := by
  rw [eta53, evalOneForm_coordOneForm]

/-- The Ricci tensor has the rank-one quasi-Einstein form `S = -(1 / a^2) η ⊗ η`. -/
theorem paperRicci_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRicci (lc53 a ha) x u v =
      -(1 / a ^ 2) * (evalOneForm (eta53 a) x u * evalOneForm (eta53 a) x v) := by
  let Bη : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
    -(1 / a ^ 2) • ((oneFormToCovForm (eta53 a) x).toLinearMap.smulRight
      (oneFormToCovForm (eta53 a) x).toLinearMap)
  have hB : paperRicci (lc53 a ha) x = Bη := by
    refine bilinForm_ext_coordVec U₅₃ fun i j ↦ ?_
    change paperRicci (coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha)) x (coordVec U₅₃ i x) (coordVec U₅₃ j x) = Bη _ _
    rw [paperRicci_coordLC_coordVec, coordRicci_G53 ha]
    simp only [Bη, LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul, ricci53]
    rw [oneFormToCovForm_apply, oneFormToCovForm_apply, ← evalOneForm_def, ← evalOneForm_def,
      evalOneForm_eta53_coordVec, evalOneForm_eta53_coordVec]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, and_true, and_false,
        or_self, or_true, or_false, ↓reduceIte, exp_two_mul_eq] <;>
      try (simp; done)
    all_goals field_simp [ha]
  have hev := DFunLike.congr_fun (DFunLike.congr_fun hB u) v
  simp only [Bη, LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul] at hev
  rwa [oneFormToCovForm_apply, oneFormToCovForm_apply, ← evalOneForm_def, ← evalOneForm_def] at hev

/-- The Ricci operator `paperRicciOp (metric53 a ha) (lc53 a ha) x` has rank `1` everywhere. -/
theorem finrank_range_paperRicciOp_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃) :
    Module.finrank ℝ (LinearMap.range (paperRicciOp (metric53 a ha) (lc53 a ha) x)) = 1 := by
  let w₀ : TangentSpace 𝓘(ℝ, Eucl 4) x := formSharpVec (metric53 a ha) (eta53 a) x
  have hS_eq (u : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      paperRicciOp (metric53 a ha) (lc53 a ha) x u =
        (-(1 / a ^ 2) * evalOneForm (eta53 a) x u) • w₀ := by
    refine sub_eq_zero.mp (((metric53 a ha).nondegenerate x).1 _ fun v ↦ ?_)
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [map_sub, sub_apply, apply_paperRicciOp_apply, paperRicci_metric53 ha,
      map_smul, smul_apply, smul_eq_mul, apply_formSharpVec]
    ring
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have h3 : (metric53 a ha) x w₀ (coordVec U₅₃ 3 x) = a := by simp [w₀, apply_formSharpVec]
    rw [hw0, map_zero, zero_apply] at h3
    exact ha h3.symm
  have hrange : LinearMap.range (paperRicciOp (metric53 a ha) (lc53 a ha) x) =
      Submodule.span ℝ ({w₀} : Set (TangentSpace 𝓘(ℝ, Eucl 4) x)) := by
    refine le_antisymm (fun y hy ↦ ?_) ?_
    · rcases hy with ⟨u, rfl⟩; rw [hS_eq u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨(-a) • coordVec U₅₃ 3 x, ?_⟩
      have hev : evalOneForm (eta53 a) x ((-a) • coordVec U₅₃ 3 x) = -a * a := by
        rw [eta53, evalOneForm_coordOneForm_apply, Fin.sum_univ_four]; simp
      rw [hS_eq, hev, show -(1 / a ^ 2) * (-a * a) = 1 by field_simp [ha], one_smul]
  rw [hrange, finrank_span_singleton hw₀_ne]

/-- Constant scalar curvature `κ = -1 / a^2` of Gödel spacetime. -/
theorem paperScalar_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃) :
    paperScalar (metric53 a ha) (lc53 a ha) x = -1 / a ^ 2 := by
  have hexp : Real.exp (x.1 0) ≠ 0 := Real.exp_ne_zero _
  change paperScalar (coordMetric U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha))
    (coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a) (G53_mul_G53inv ha)) x = _
  rw [paperScalar_coordLC, coordScalar_def]
  simp only [Fin.sum_univ_four, G53inv_apply, coordRicci_G53 ha, ricci53, Fin.isValue,
    Fin.reduceEq, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
    exp_two_mul_eq, exp_neg_two_mul_eq, exp_neg_eq]
  field_simp [ha, hexp]; ring

end ExplicitCurvature

/-! ### 3. Diagonal Frame, Non-Conformally Flatness, Weyl & Ricci-Gen Pseudosymmetry -/

section PseudosymmetryIdentities

private theorem vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private def frameVec (x : U₅₃) (i : Fin 4) : TangentSpace 𝓘(ℝ, Eucl 4) x :=
  if i = 0 then coordVec U₅₃ 0 x
  else if i = 1 then Real.exp (-x.1 0) • coordVec U₅₃ 1 x - coordVec U₅₃ 3 x
  else if i = 2 then coordVec U₅₃ 2 x
  else coordVec U₅₃ 3 x

private def frameProj (x : U₅₃) (i : Fin 4) : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ :=
  if i = 0 then coordProj U₅₃ 0 x
  else if i = 1 then Real.exp (x.1 0) • coordProj U₅₃ 1 x
  else if i = 2 then coordProj U₅₃ 2 x
  else coordProj U₅₃ 3 x + Real.exp (x.1 0) • coordProj U₅₃ 1 x

private theorem frameProj_frameVec (x : U₅₃) (i j : Fin 4) :
    frameProj x i (frameVec x j) = if i = j then 1 else 0 := by
  have hexp : Real.exp (x.1 0) * Real.exp (-x.1 0) = 1 :=
    exp_neg_eq (x.1 0) ▸ mul_inv_cancel₀ (Real.exp_ne_zero _)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [frameProj, frameVec, hexp]

private theorem sum_frameProj_smul_frameVec (x : U₅₃) (v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    ∑ i : Fin 4, frameProj x i v • frameVec x i = v := by
  refine tangentVec_ext_coordProj U₅₃ fun k ↦ ?_
  have hexp : Real.exp (x.1 0) * Real.exp (-x.1 0) = 1 :=
    exp_neg_eq (x.1 0) ▸ mul_inv_cancel₀ (Real.exp_ne_zero _)
  rw [map_sum, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [frameProj, frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      map_smul, map_sub, add_apply, smul_apply, smul_eq_mul, coordProj_coordVec,
      mul_one, mul_zero, add_zero, zero_add, sub_zero, sub_self]
  · rw [mul_right_comm, hexp, one_mul]
  · ring

private theorem metric53_apply_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    metric53 a ha x u v =
      a ^ 2 * (-frameProj x 0 u * frameProj x 0 v -
        (1 / 2 : ℝ) * frameProj x 1 u * frameProj x 1 v -
        frameProj x 2 u * frameProj x 2 v + frameProj x 3 u * frameProj x 3 v) := by
  rw [metric53, coordMetric_apply, coordBilin_apply]
  simp only [Fin.sum_univ_four, G53_apply, frameProj, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    add_apply, smul_apply, smul_eq_mul, and_true, and_false,
    or_self, or_true, or_false, exp_two_mul_eq]
  ring

private theorem paperRicci_apply_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRicci (lc53 a ha) x u v = -(frameProj x 3 u * frameProj x 3 v) := by
  rw [paperRicci_metric53 ha]
  have heta (w : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      evalOneForm (eta53 a) x w = a * frameProj x 3 w := by
    rw [eta53, evalOneForm_coordOneForm_apply, Fin.sum_univ_four]
    simp only [frameProj, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_apply, smul_apply,
      smul_eq_mul]
    ring
  rw [heta u, heta v]; field_simp [ha]

private def projSq (x : U₅₃) (i : Fin 4) : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
  (frameProj x i).toLinearMap.smulRight (frameProj x i).toLinearMap

@[simp]
private theorem projSq_apply (x : U₅₃) (i : Fin 4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    projSq x i u v = frameProj x i u * frameProj x i v := rfl

private theorem paperRiemann04_apply_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x w =
      a ^ 2 * (
        (1 / 4 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 1) (w 0) (w 1) (w 2) (w 3) +
        (1 / 2 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
        (1 / 4 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3)) := by
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    a ^ 2 • ((1 / 4 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 1)) +
      (1 / 2 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 3)) +
      (1 / 4 : ℝ) • quadToML (kulkarniNomizu (projSq x 1) (projSq x 3)))
  have hM : paperRiemann04 (metric53 a ha) (lc53 a ha) x = M := by
    refine multilinearMap_fin4_ext_coordVec U₅₃ fun i j k l ↦ ?_
    change paperRiemann04 (coordMetric U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
        (G53_mul_G53inv ha))
      (coordLC U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
        (G53_mul_G53inv ha)) x _ = _
    rw [paperRiemann04_coordLC_coordVec, coordRiemann04_G53 ha]
    simp only [M, _root_.smul_apply, _root_.add_apply, quadToML_apply, kulkarniNomizu_apply,
      projSq_apply, smul_eq_mul, riemann04_53, signPair, frameProj, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, add_apply, smul_apply, vec4_0, vec4_1, vec4_2, vec4_3, coordProj_coordVec]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    all_goals
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte,
        exp_two_mul_eq] <;> ring
  refine (DFunLike.congr_fun hM w).trans ?_
  simp only [M, _root_.smul_apply, _root_.add_apply, quadToML_apply, smul_eq_mul]

private theorem weyl04_apply_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    weyl04 (metric53 a ha) (lc53 a ha) x w =
      a ^ 2 * (
        (1 / 6 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 1) (w 0) (w 1) (w 2) (w 3) -
        (1 / 6 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 2) (w 0) (w 1) (w 2) (w 3) +
        (1 / 6 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) -
        (1 / 12 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 2) (w 0) (w 1) (w 2) (w 3) +
        (1 / 12 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3) -
        (1 / 3 : ℝ) * kulkarniNomizu (projSq x 2) (projSq x 3) (w 0) (w 1) (w 2) (w 3)) := by
  refine (weyl04_apply (metric53 a ha) (lc53 a ha) x w).trans ?_
  have hR := paperRiemann04_apply_frame ha x w
  have hSc := paperScalar_metric53 ha x
  have hdim : (Module.finrank ℝ (Eucl 4) : ℝ) = 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hkGS :
      kulkarniNomizu (metric53 a ha x).toBilinForm (paperRicci (lc53 a ha) x)
        (w 0) (w 1) (w 2) (w 3) =
      a ^ 2 * (kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
        (1 / 2 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
        kulkarniNomizu (projSq x 2) (projSq x 3) (w 0) (w 1) (w 2) (w 3)) := by
    simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
      metric53_apply_frame ha, paperRicci_apply_frame ha, projSq_apply]
    ring
  have hkGG :
      kulkarniNomizu (metric53 a ha x).toBilinForm (metric53 a ha x).toBilinForm
        (w 0) (w 1) (w 2) (w 3) =
      a ^ 4 * (
        kulkarniNomizu (projSq x 0) (projSq x 1) (w 0) (w 1) (w 2) (w 3) +
        2 * kulkarniNomizu (projSq x 0) (projSq x 2) (w 0) (w 1) (w 2) (w 3) -
        2 * kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
        kulkarniNomizu (projSq x 1) (projSq x 2) (w 0) (w 1) (w 2) (w 3) -
        kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3) -
        2 * kulkarniNomizu (projSq x 2) (projSq x 3) (w 0) (w 1) (w 2) (w 3)) := by
    simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
      metric53_apply_frame ha, projSq_apply]
    ring
  have h1 : (1 / ((Module.finrank ℝ (Eucl 4) : ℝ) - 2)) = (1 / 2 : ℝ) := by
    rw [hdim]; norm_num
  have h2 : paperScalar (metric53 a ha) (lc53 a ha) x /
      (2 * ((Module.finrank ℝ (Eucl 4) : ℝ) - 1) *
        ((Module.finrank ℝ (Eucl 4) : ℝ) - 2)) = -(1 / (12 * a ^ 2)) := by
    rw [hSc, hdim]; ring
  calc paperRiemann04 (metric53 a ha) (lc53 a ha) x w -
          (1 / ((Module.finrank ℝ (Eucl 4) : ℝ) - 2)) *
            kulkarniNomizu (metric53 a ha x).toBilinForm (paperRicci (lc53 a ha) x)
              (w 0) (w 1) (w 2) (w 3) +
          (paperScalar (metric53 a ha) (lc53 a ha) x /
            (2 * ((Module.finrank ℝ (Eucl 4) : ℝ) - 1) *
              ((Module.finrank ℝ (Eucl 4) : ℝ) - 2))) *
            kulkarniNomizu (metric53 a ha x).toBilinForm (metric53 a ha x).toBilinForm
              (w 0) (w 1) (w 2) (w 3)
      = (a ^ 2 * (
          (1 / 4 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 1) (w 0) (w 1) (w 2) (w 3) +
          (1 / 2 : ℝ) * kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
          (1 / 4 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3))) -
          (1 / 2 : ℝ) * (a ^ 2 * (
            kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
            (1 / 2 : ℝ) * kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
            kulkarniNomizu (projSq x 2) (projSq x 3) (w 0) (w 1) (w 2) (w 3))) +
          (-(1 / (12 * a ^ 2))) * (a ^ 4 * (
            kulkarniNomizu (projSq x 0) (projSq x 1) (w 0) (w 1) (w 2) (w 3) +
            2 * kulkarniNomizu (projSq x 0) (projSq x 2) (w 0) (w 1) (w 2) (w 3) -
            2 * kulkarniNomizu (projSq x 0) (projSq x 3) (w 0) (w 1) (w 2) (w 3) +
            kulkarniNomizu (projSq x 1) (projSq x 2) (w 0) (w 1) (w 2) (w 3) -
            kulkarniNomizu (projSq x 1) (projSq x 3) (w 0) (w 1) (w 2) (w 3) -
            2 * kulkarniNomizu (projSq x 2) (projSq x 3) (w 0) (w 1) (w 2) (w 3))) :=
          congrArg₂ (· + ·)
            (congrArg₂ (· - ·) hR (congrArg₂ (· * ·) h1 hkGS))
            (congrArg₂ (· * ·) h2 hkGG)
    _ = _ := by field_simp [ha]; ring

/-- Gödel spacetime is everywhere non-conformally flat: `weyl04 ≠ 0`. -/
theorem weyl04_ne_zero_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃) :
    weyl04 (metric53 a ha) (lc53 a ha) x ≠ 0 := by
  intro hw
  have hev := congrArg (fun M ↦ M ![coordVec U₅₃ 1 x, coordVec U₅₃ 2 x,
    coordVec U₅₃ 1 x, coordVec U₅₃ 2 x]) hw
  rw [weyl04_apply_frame ha] at hev
  change _ = (0 : ℝ) at hev
  simp only [kulkarniNomizu_apply, projSq_apply, frameProj, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    add_apply, smul_apply, smul_eq_mul, vec4_0, vec4_1, vec4_2, vec4_3, coordProj_coordVec] at hev
  have hval : (5 / 12 : ℝ) * a ^ 2 * Real.exp (x.1 0) ^ 2 = 0 := by linear_combination hev
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
    (pow_ne_zero 2 (Real.exp_ne_zero _)) hval

private theorem frameProj_of_lower13 {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (B : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x)
    (B04 : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ)
    (hB : ∀ w, metric53 a ha x (B (w 0) (w 1) (w 2)) (w 3) = B04 w)
    (p q : Fin 4) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x 0 (B (frameVec x p) (frameVec x q) z) =
      -(B04 ![frameVec x p, frameVec x q, z, frameVec x 0]) / a ^ 2 ∧
    frameProj x 1 (B (frameVec x p) (frameVec x q) z) =
      -2 * (B04 ![frameVec x p, frameVec x q, z, frameVec x 1]) / a ^ 2 ∧
    frameProj x 2 (B (frameVec x p) (frameVec x q) z) =
      -(B04 ![frameVec x p, frameVec x q, z, frameVec x 2]) / a ^ 2 ∧
    frameProj x 3 (B (frameVec x p) (frameVec x q) z) =
      (B04 ![frameVec x p, frameVec x q, z, frameVec x 3]) / a ^ 2 := by
  have hm (r : Fin 4) : metric53 a ha x (B (frameVec x p) (frameVec x q) z) (frameVec x r) =
      B04 ![frameVec x p, frameVec x q, z, frameVec x r] :=
    hB ![frameVec x p, frameVec x q, z, frameVec x r]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hm 0; rw [metric53_apply_frame ha] at h
    simp only [frameProj_frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    field_simp [ha]; linarith
  · have h := hm 1; rw [metric53_apply_frame ha] at h
    simp only [frameProj_frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    field_simp [ha]; linarith
  · have h := hm 2; rw [metric53_apply_frame ha] at h
    simp only [frameProj_frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    field_simp [ha]; linarith
  · have h := hm 3; rw [metric53_apply_frame ha] at h
    simp only [frameProj_frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
    field_simp [ha]; linarith

private theorem kulkarniNomizu_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B : BilinForm ℝ V) (u v w z : V) :
    kulkarniNomizu A B u v w z = -kulkarniNomizu A B v u w z := by
  simp only [kulkarniNomizu_apply]; ring

private theorem endoActML_quadToML_kulkarniNomizu {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B₁ B₂ : BilinForm ℝ V) :
    endoActML A (quadToML (kulkarniNomizu B₁ B₂)) =
      quadToML (kulkarniNomizu (endoDeriv02 A B₁) B₂ +
        kulkarniNomizu B₁ (endoDeriv02 A B₂)) := by
  ext w
  simp only [endoActML_apply, Fin.sum_univ_four, LinearMap.add_apply, quadToML_apply,
    kulkarniNomizu_apply, endoDeriv02_apply, Function.update_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  ring

private theorem curvatureActML_eq_smul_tachibana_of_frameVec (x : U₅₃)
    (B : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ)
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x)) (c : ℝ)
    (h : ∀ p q : Fin 4,
      curvatureActML B T (frameVec x p) (frameVec x q) =
        c • tachibanaML A T (frameVec x p) (frameVec x q))
    (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    curvatureActML B T X Y = c • tachibanaML A T X Y := by
  let F : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    LinearMap.mk₂ ℝ (fun U V ↦ curvatureActML B T U V)
      (fun U₁ U₂ V ↦ by simp only [curvatureActML_def, map_add, LinearMap.add_apply,
        endoActML_add_left])
      (fun r U V ↦ by simp only [curvatureActML_def, map_smul, LinearMap.smul_apply,
        endoActML_smul_left])
      (fun U V₁ V₂ ↦ by simp only [curvatureActML_def, map_add, endoActML_add_left])
      (fun r U V ↦ by simp only [curvatureActML_def, map_smul, endoActML_smul_left])
  let G : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    LinearMap.mk₂ ℝ (fun U V ↦ c • tachibanaML A T U V)
      (fun U₁ U₂ V ↦ by
        have hw : A.wedgeEndo (U₁ + U₂) V = A.wedgeEndo U₁ V + A.wedgeEndo U₂ V := by
          ext z; simp; module
        simp only [tachibanaML_def, hw, endoActML_add_left, smul_add])
      (fun r U V ↦ by
        have hw : A.wedgeEndo (r • U) V = r • A.wedgeEndo U V := by ext z; simp
        simp only [tachibanaML_def, hw, endoActML_smul_left]; rw [smul_comm])
      (fun U V₁ V₂ ↦ by
        have hw : A.wedgeEndo U (V₁ + V₂) = A.wedgeEndo U V₁ + A.wedgeEndo U V₂ := by
          ext z; simp; module
        simp only [tachibanaML_def, hw, endoActML_add_left, smul_add])
      (fun r U V ↦ by
        have hw : A.wedgeEndo U (r • V) = r • A.wedgeEndo U V := by ext z; simp
        simp only [tachibanaML_def, hw, endoActML_smul_left]; rw [smul_comm])
  change F X Y = G X Y
  rw [← sum_frameProj_smul_frameVec x X, ← sum_frameProj_smul_frameVec x Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (_ • ·) ?_
  exact Finset.sum_congr rfl fun q _ ↦ congrArg (_ • ·) (h q p)

private theorem curvatureActML_eq_smul_tachibana_of_frameVec_lt (x : U₅₃)
    (B : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x)
    (hB : ∀ u v z, B u v z = -B v u z)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ)
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x)) (c : ℝ)
    (h : ∀ p q : Fin 4, p < q →
      curvatureActML B T (frameVec x p) (frameVec x q) =
        c • tachibanaML A T (frameVec x p) (frameVec x q))
    (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    curvatureActML B T X Y = c • tachibanaML A T X Y := by
  refine curvatureActML_eq_smul_tachibana_of_frameVec x B T A c (fun p q ↦ ?_) X Y
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact h p q hpq
  · have hB0 (z : TangentSpace 𝓘(ℝ, Eucl 4) x) : B (frameVec x p) (frameVec x p) z = 0 := by
      have h2 : (2 : ℝ) • B (frameVec x p) (frameVec x p) z = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hB _ _ z)
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hC0 : curvatureActML B T (frameVec x p) (frameVec x p) = 0 := by
      ext w; simp [curvatureActML_apply, hB0]
    have hT0 : tachibanaML A T (frameVec x p) (frameVec x p) = 0 := by
      rw [tachibanaML_def, LinearMap.BilinForm.wedgeEndo_self, endoActML_zero_left]
    rw [hC0, hT0, smul_zero]
  · have hCswap : curvatureActML B T (frameVec x p) (frameVec x q) =
        -curvatureActML B T (frameVec x q) (frameVec x p) := by
      ext w
      simp only [curvatureActML_apply, _root_.neg_apply, hB (frameVec x p) (frameVec x q),
        MultilinearMap.map_update_neg, Finset.sum_neg_distrib, neg_neg]
    have hTswap : tachibanaML A T (frameVec x p) (frameVec x q) =
        -tachibanaML A T (frameVec x q) (frameVec x p) := by
      rw [tachibanaML_def, LinearMap.BilinForm.wedgeEndo_swap, endoActML_neg_left,
        ← tachibanaML_def]
    rw [hCswap, hTswap, h q p hqp, smul_neg]

private def weyl04Frame (x : U₅₃) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
  (1 / 6 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 1)) -
  (1 / 6 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 2)) +
  (1 / 6 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 3)) -
  (1 / 12 : ℝ) • quadToML (kulkarniNomizu (projSq x 1) (projSq x 2)) +
  (1 / 12 : ℝ) • quadToML (kulkarniNomizu (projSq x 1) (projSq x 3)) -
  (1 / 3 : ℝ) • quadToML (kulkarniNomizu (projSq x 2) (projSq x 3))

private theorem weyl04_eq_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃) :
    weyl04 (metric53 a ha) (lc53 a ha) x = a ^ 2 • weyl04Frame x := by
  ext w
  refine (weyl04_apply_frame ha x w).trans ?_
  simp only [weyl04Frame, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
    quadToML_apply, smul_eq_mul]

private theorem paperRiemann04_eq_frame {a : ℝ} (ha : a ≠ 0) (x : U₅₃) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x =
      a ^ 2 • (
        (1 / 4 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 1)) +
        (1 / 2 : ℝ) • quadToML (kulkarniNomizu (projSq x 0) (projSq x 3)) +
        (1 / 4 : ℝ) • quadToML (kulkarniNomizu (projSq x 1) (projSq x 3))) := by
  ext w
  refine (paperRiemann04_apply_frame ha x w).trans ?_
  simp only [_root_.smul_apply, _root_.add_apply, quadToML_apply, smul_eq_mul]

private theorem weyl13_skew {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u v z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    weyl13 (metric53 a ha) (lc53 a ha) x u v z =
      -weyl13 (metric53 a ha) (lc53 a ha) x v u z := by
  refine eq_neg_iff_add_eq_zero.mpr (((metric53 a ha).nondegenerate x).1 _ fun y ↦ ?_)
  have h1 : metric53 a ha x (weyl13 (metric53 a ha) (lc53 a ha) x u v z) y =
      weyl04 (metric53 a ha) (lc53 a ha) x ![u, v, z, y] := by
    have hw := lower13_weyl13 (metric53 a ha) (lc53 a ha) x ![u, v, z, y]
    rw [lower13_apply] at hw
    exact hw
  have h2 : metric53 a ha x (weyl13 (metric53 a ha) (lc53 a ha) x v u z) y =
      weyl04 (metric53 a ha) (lc53 a ha) x ![v, u, z, y] := by
    have hw := lower13_weyl13 (metric53 a ha) (lc53 a ha) x ![v, u, z, y]
    rw [lower13_apply] at hw
    exact hw
  calc (metric53 a ha x).toBilinForm
        (weyl13 (metric53 a ha) (lc53 a ha) x u v z +
          weyl13 (metric53 a ha) (lc53 a ha) x v u z) y
      = metric53 a ha x (weyl13 (metric53 a ha) (lc53 a ha) x u v z) y +
          metric53 a ha x (weyl13 (metric53 a ha) (lc53 a ha) x v u z) y := by
          simp only [ContinuousLinearMap.toBilinForm_apply, map_add, LinearMap.add_apply]
    _ = weyl04 (metric53 a ha) (lc53 a ha) x ![u, v, z, y] +
          weyl04 (metric53 a ha) (lc53 a ha) x ![v, u, z, y] := by rw [h1, h2]
    _ = 0 := by
          refine (congrArg₂ (· + ·) (weyl04_apply_frame ha x ![u, v, z, y])
            (weyl04_apply_frame ha x ![v, u, z, y])).trans ?_
          simp only [vec4_0, vec4_1, vec4_2, vec4_3, kulkarniNomizu_skew _ _ u v z y]
          ring

private theorem paperRiemann_skew {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u v z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRiemann (lc53 a ha) x u v z = -paperRiemann (lc53 a ha) x v u z := by
  simp only [paperRiemann_apply, (lc53 a ha).curvatureTensor_antisymm x u v, LinearMap.neg_apply,
    neg_neg]

private theorem frameProj_weyl13_frameVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (hpq : p < q) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r (weyl13 (metric53 a ha) (lc53 a ha) x (frameVec x p) (frameVec x q) z) =
      if p = 0 ∧ q = 1 then
        if r = 0 then -(1 / 6 : ℝ) * frameProj x 1 z
        else if r = 1 then (1 / 3 : ℝ) * frameProj x 0 z else 0
      else if p = 0 ∧ q = 2 then
        if r = 0 then (1 / 6 : ℝ) * frameProj x 2 z
        else if r = 2 then -(1 / 6 : ℝ) * frameProj x 0 z else 0
      else if p = 0 ∧ q = 3 then
        if r = 0 then -(1 / 6 : ℝ) * frameProj x 3 z
        else if r = 3 then -(1 / 6 : ℝ) * frameProj x 0 z else 0
      else if p = 1 ∧ q = 2 then
        if r = 1 then (1 / 6 : ℝ) * frameProj x 2 z
        else if r = 2 then -(1 / 12 : ℝ) * frameProj x 1 z else 0
      else if p = 1 ∧ q = 3 then
        if r = 1 then -(1 / 6 : ℝ) * frameProj x 3 z
        else if r = 3 then -(1 / 12 : ℝ) * frameProj x 1 z else 0
      else
        if r = 2 then (1 / 3 : ℝ) * frameProj x 3 z
        else if r = 3 then (1 / 3 : ℝ) * frameProj x 2 z else 0 := by
  have hB (u : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      metric53 a ha x (weyl13 (metric53 a ha) (lc53 a ha) x (u 0) (u 1) (u 2)) (u 3) =
        weyl04 (metric53 a ha) (lc53 a ha) x u := by
    have hw := lower13_weyl13 (metric53 a ha) (lc53 a ha) x u
    rw [lower13_apply] at hw
    exact hw
  rcases frameProj_of_lower13 ha x _ _ hB p q z with ⟨h0, h1, h2, h3⟩
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by decide)
    | (rcases fin4_cases r with rfl | rfl | rfl | rfl
       · rw [h0]
         simp only [weyl04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h1]
         simp only [weyl04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h2]
         simp only [weyl04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h3]
         simp only [weyl04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring)

private theorem frameProj_paperRiemann_frameVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (hpq : p < q) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r (paperRiemann (lc53 a ha) x (frameVec x p) (frameVec x q) z) =
      if p = 0 ∧ q = 1 then
        if r = 0 then -(1 / 4 : ℝ) * frameProj x 1 z
        else if r = 1 then (1 / 2 : ℝ) * frameProj x 0 z else 0
      else if p = 0 ∧ q = 3 then
        if r = 0 then -(1 / 2 : ℝ) * frameProj x 3 z
        else if r = 3 then -(1 / 2 : ℝ) * frameProj x 0 z else 0
      else if p = 1 ∧ q = 3 then
        if r = 1 then -(1 / 2 : ℝ) * frameProj x 3 z
        else if r = 3 then -(1 / 4 : ℝ) * frameProj x 1 z else 0
      else 0 := by
  have hB (u : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      metric53 a ha x (paperRiemann (lc53 a ha) x (u 0) (u 1) (u 2)) (u 3) =
        paperRiemann04 (metric53 a ha) (lc53 a ha) x u := by
    rw [paperRiemann04_apply]
  rcases frameProj_of_lower13 ha x _ _ hB p q z with ⟨h0, h1, h2, h3⟩
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by decide)
    | (rcases fin4_cases r with rfl | rfl | rfl | rfl
       · rw [h0]
         simp only [paperRiemann04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h1]
         simp only [paperRiemann04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h2]
         simp only [paperRiemann04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring
       · rw [h3]
         simp only [paperRiemann04_apply_frame ha, kulkarniNomizu_apply, projSq_apply,
           vec4_0, vec4_1, vec4_2, vec4_3, frameProj_frameVec, Fin.isValue, Fin.reduceEq,
           ↓reduceIte, and_true, and_false]
         field_simp [ha]; ring)

private theorem metric53_frameVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (q : Fin 4)
    (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    metric53 a ha x (frameVec x q) z =
      a ^ 2 * (if q = 0 then -frameProj x 0 z
        else if q = 1 then -(1 / 2 : ℝ) * frameProj x 1 z
        else if q = 2 then -frameProj x 2 z
        else frameProj x 3 z) := by
  rw [metric53_apply_frame ha]
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    simp only [frameProj_frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

private theorem frameProj_smul_wedgeEndo_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r
        (((-(1 / (6 * a ^ 2))) • (metric53 a ha x).toBilinForm).wedgeEndo
          (frameVec x p) (frameVec x q) z) =
      (-(1 / 6 : ℝ)) *
        ((if q = 0 then -frameProj x 0 z else if q = 1 then -(1 / 2 : ℝ) * frameProj x 1 z
          else if q = 2 then -frameProj x 2 z else frameProj x 3 z) *
            (if r = p then 1 else 0) -
         (if p = 0 then -frameProj x 0 z else if p = 1 then -(1 / 2 : ℝ) * frameProj x 1 z
          else if p = 2 then -frameProj x 2 z else frameProj x 3 z) *
            (if r = q then 1 else 0)) := by
  simp only [LinearMap.BilinForm.wedgeEndo_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, map_sub, map_smul, frameProj_frameVec,
    metric53_frameVec ha]
  field_simp [ha]; ring

private theorem frameProj_wedgeEndo_ricci53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r ((paperRicci (lc53 a ha) x).wedgeEndo (frameVec x p) (frameVec x q) z) =
      paperRicci (lc53 a ha) x (frameVec x q) z * (if r = p then 1 else 0) -
        paperRicci (lc53 a ha) x (frameVec x p) z * (if r = q then 1 else 0) := by
  simp only [LinearMap.BilinForm.wedgeEndo_apply, map_sub, map_smul, smul_eq_mul,
    frameProj_frameVec]

private def knDeriv (g₁ g₂ f₁ f₂ : Fin 4 → ℝ) : ℝ :=
  -(g₁ 0 * f₁ 3 + f₁ 0 * g₁ 3) * (f₂ 1 * f₂ 2) -
  (g₁ 1 * f₁ 2 + f₁ 1 * g₁ 2) * (f₂ 0 * f₂ 3) +
  (g₁ 0 * f₁ 2 + f₁ 0 * g₁ 2) * (f₂ 1 * f₂ 3) +
  (g₁ 1 * f₁ 3 + f₁ 1 * g₁ 3) * (f₂ 0 * f₂ 2) -
  (f₁ 0 * f₁ 3) * (g₂ 1 * f₂ 2 + f₂ 1 * g₂ 2) -
  (f₁ 1 * f₁ 2) * (g₂ 0 * f₂ 3 + f₂ 0 * g₂ 3) +
  (f₁ 0 * f₁ 2) * (g₂ 1 * f₂ 3 + f₂ 1 * g₂ 3) +
  (f₁ 1 * f₁ 3) * (g₂ 0 * f₂ 2 + f₂ 0 * g₂ 2)

private theorem kulkarniNomizu_endoDeriv02_projSq (x : U₅₃)
    (A : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x)
    (i j : Fin 4) (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    (kulkarniNomizu (endoDeriv02 A (projSq x i)) (projSq x j) +
        kulkarniNomizu (projSq x i) (endoDeriv02 A (projSq x j)))
        (w 0) (w 1) (w 2) (w 3) =
      knDeriv (fun s ↦ frameProj x i (A (w s))) (fun s ↦ frameProj x j (A (w s)))
        (fun s ↦ frameProj x i (w s)) (fun s ↦ frameProj x j (w s)) := by
  simp only [LinearMap.add_apply, kulkarniNomizu_apply, endoDeriv02_apply, projSq_apply, knDeriv]
  ring

private def weylFrameCoeff (p q r : Fin 4) (f : Fin 4 → ℝ) : ℝ :=
  if p = 0 ∧ q = 1 then
    if r = 0 then -(1 / 6 : ℝ) * f 1
    else if r = 1 then (1 / 3 : ℝ) * f 0 else 0
  else if p = 0 ∧ q = 2 then
    if r = 0 then (1 / 6 : ℝ) * f 2
    else if r = 2 then -(1 / 6 : ℝ) * f 0 else 0
  else if p = 0 ∧ q = 3 then
    if r = 0 then -(1 / 6 : ℝ) * f 3
    else if r = 3 then -(1 / 6 : ℝ) * f 0 else 0
  else if p = 1 ∧ q = 2 then
    if r = 1 then (1 / 6 : ℝ) * f 2
    else if r = 2 then -(1 / 12 : ℝ) * f 1 else 0
  else if p = 1 ∧ q = 3 then
    if r = 1 then -(1 / 6 : ℝ) * f 3
    else if r = 3 then -(1 / 12 : ℝ) * f 1 else 0
  else
    if r = 2 then (1 / 3 : ℝ) * f 3
    else if r = 3 then (1 / 3 : ℝ) * f 2 else 0

private def wedgeFrameCoeff (p q r : Fin 4) (f : Fin 4 → ℝ) : ℝ :=
  (-(1 / 6 : ℝ)) *
    ((if q = 0 then -f 0 else if q = 1 then -(1 / 2 : ℝ) * f 1
      else if q = 2 then -f 2 else f 3) * (if r = p then 1 else 0) -
     (if p = 0 then -f 0 else if p = 1 then -(1 / 2 : ℝ) * f 1
      else if p = 2 then -f 2 else f 3) * (if r = q then 1 else 0))

private theorem weyl_knDeriv_eq (p q : Fin 4) (hpq : p < q) (f : Fin 4 → Fin 4 → ℝ) :
    (1 / 6 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 0 (f s))
        (fun s ↦ weylFrameCoeff p q 1 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 1) -
      (1 / 6 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 0 (f s))
        (fun s ↦ weylFrameCoeff p q 2 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 2) +
      (1 / 6 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 0 (f s))
        (fun s ↦ weylFrameCoeff p q 3 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 3) -
      (1 / 12 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 1 (f s))
        (fun s ↦ weylFrameCoeff p q 2 (f s)) (fun s ↦ f s 1) (fun s ↦ f s 2) +
      (1 / 12 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 1 (f s))
        (fun s ↦ weylFrameCoeff p q 3 (f s)) (fun s ↦ f s 1) (fun s ↦ f s 3) -
      (1 / 3 : ℝ) * knDeriv (fun s ↦ weylFrameCoeff p q 2 (f s))
        (fun s ↦ weylFrameCoeff p q 3 (f s)) (fun s ↦ f s 2) (fun s ↦ f s 3) =
    (1 / 6 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 0 (f s))
        (fun s ↦ wedgeFrameCoeff p q 1 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 1) -
      (1 / 6 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 0 (f s))
        (fun s ↦ wedgeFrameCoeff p q 2 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 2) +
      (1 / 6 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 0 (f s))
        (fun s ↦ wedgeFrameCoeff p q 3 (f s)) (fun s ↦ f s 0) (fun s ↦ f s 3) -
      (1 / 12 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 1 (f s))
        (fun s ↦ wedgeFrameCoeff p q 2 (f s)) (fun s ↦ f s 1) (fun s ↦ f s 2) +
      (1 / 12 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 1 (f s))
        (fun s ↦ wedgeFrameCoeff p q 3 (f s)) (fun s ↦ f s 1) (fun s ↦ f s 3) -
      (1 / 3 : ℝ) * knDeriv (fun s ↦ wedgeFrameCoeff p q 2 (f s))
        (fun s ↦ wedgeFrameCoeff p q 3 (f s)) (fun s ↦ f s 2) (fun s ↦ f s 3) := by
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by decide)
    | (simp only [knDeriv, weylFrameCoeff, wedgeFrameCoeff, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        and_self, and_true, and_false, mul_zero, zero_mul, add_zero, sub_zero, zero_sub]
       ring)

private theorem frameProj_weyl13_eq_coeff {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (hpq : p < q) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r (weyl13 (metric53 a ha) (lc53 a ha) x (frameVec x p) (frameVec x q) z) =
      weylFrameCoeff p q r (fun k ↦ frameProj x k z) :=
  frameProj_weyl13_frameVec ha x p q r hpq z

private theorem frameProj_wedge_eq_coeff {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (p q r : Fin 4) (z : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    frameProj x r
        (((-1 / a ^ 2 / 6) • (metric53 a ha x).toBilinForm).wedgeEndo
          (frameVec x p) (frameVec x q) z) =
      wedgeFrameCoeff p q r (fun k ↦ frameProj x k z) := by
  rw [show (-1 / a ^ 2 / 6 : ℝ) = -(1 / (6 * a ^ 2)) by ring]
  exact frameProj_smul_wedgeEndo_metric53 ha x p q r z

private theorem endoActML_weyl04_eq_of_coeff (x : U₅₃)
    (A₁ A₂ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 4) x)
    (a : ℝ) (p q : Fin 4) (hpq : p < q)
    (h₁ : ∀ r z, frameProj x r (A₁ z) = weylFrameCoeff p q r (fun k ↦ frameProj x k z))
    (h₂ : ∀ r z, frameProj x r (A₂ z) = wedgeFrameCoeff p q r (fun k ↦ frameProj x k z)) :
    endoActML A₁ (a ^ 2 • weyl04Frame x) = endoActML A₂ (a ^ 2 • weyl04Frame x) := by
  rw [endoActML_smul_right, endoActML_smul_right]
  refine congrArg (a ^ 2 • ·) ?_
  simp only [weyl04Frame, endoActML_smul_right, endoActML_add_right, endoActML_sub_right,
    endoActML_quadToML_kulkarniNomizu]
  ext w
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply, quadToML_apply,
    kulkarniNomizu_endoDeriv02_projSq, smul_eq_mul]
  conv_lhs => simp only [h₁]
  conv_rhs => simp only [h₂]
  exact weyl_knDeriv_eq p q hpq (fun s r ↦ frameProj x r (w s))

/-- Gödel spacetime satisfies `C · C = (κ / 6) Q(g, C)` globally. -/
theorem weylCurvatureAct_eq_metric53 {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    curvatureActML (weyl13 (metric53 a ha) (lc53 a ha) x)
        (weyl04 (metric53 a ha) (lc53 a ha) x) X Y =
      (paperScalar (metric53 a ha) (lc53 a ha) x / 6) •
        tachibanaML (metric53 a ha x).toBilinForm (weyl04 (metric53 a ha) (lc53 a ha) x) X Y := by
  refine curvatureActML_eq_smul_tachibana_of_frameVec_lt x
    (weyl13 (metric53 a ha) (lc53 a ha) x) (weyl13_skew ha x)
    (weyl04 (metric53 a ha) (lc53 a ha) x) (metric53 a ha x).toBilinForm
    (paperScalar (metric53 a ha) (lc53 a ha) x / 6) (fun p q hpq ↦ ?_) X Y
  rw [curvatureActML_def, paperScalar_metric53 ha, ← tachibanaML_smul_left, tachibanaML_def,
    weyl04_eq_frame ha]
  exact endoActML_weyl04_eq_of_coeff x
    (weyl13 (metric53 a ha) (lc53 a ha) x (frameVec x p) (frameVec x q))
    (((-1 / a ^ 2 / 6) • (metric53 a ha x).toBilinForm).wedgeEndo (frameVec x p) (frameVec x q))
    a p q hpq
    (fun r z ↦ frameProj_weyl13_eq_coeff ha x p q r hpq z)
    (fun r z ↦ frameProj_wedge_eq_coeff ha x p q r z)

/-- Gödel spacetime is a manifold with pseudosymmetric Weyl tensor. -/
theorem isPseudosymmetricWeyl_metric53 {a : ℝ} (ha : a ≠ 0) :
    IsPseudosymmetricWeyl (metric53 a ha) (lc53 a ha) := by
  rw [isPseudosymmetricWeyl_iff]
  exact ⟨fun x ↦ paperScalar (metric53 a ha) (lc53 a ha) x / 6,
    fun x _ X Y ↦ weylCurvatureAct_eq_metric53 ha x X Y⟩

/-- Gödel spacetime satisfies `R · R = Q(S, R)` globally. -/
theorem isRicciGenPseudosymmetricWith_metric53 {a : ℝ} (ha : a ≠ 0) :
    IsRicciGenPseudosymmetricWith (lc53 a ha) (paperRiemann04 (metric53 a ha) (lc53 a ha))
      (fun _ ↦ 1) := by
  rw [isRicciGenPseudosymmetricWith_iff]
  intro x _ X Y
  refine curvatureActML_eq_smul_tachibana_of_frameVec_lt x _ (paperRiemann_skew ha x) _ _ 1
    (fun p q hpq ↦ ?_) X Y
  rw [curvatureActML_def, tachibanaML_def, one_smul, paperRiemann04_eq_frame ha]
  simp only [endoActML_smul_right, endoActML_add_right, endoActML_quadToML_kulkarniNomizu]
  ext w
  simp only [_root_.smul_apply, _root_.add_apply, quadToML_apply, LinearMap.add_apply,
    kulkarniNomizu_apply, endoDeriv02_apply, projSq_apply, smul_eq_mul]
  simp only [frameProj_paperRiemann_frameVec ha x p q _ hpq, frameProj_wedgeEndo_ricci53 ha x,
    paperRicci_apply_frame ha, frameProj_frameVec]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by decide)
    | (simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_true, and_false]
       ring)

/-- Gödel spacetime is Ricci-generalized pseudosymmetric. -/
theorem isRicciGenPseudosymmetric_metric53 {a : ℝ} (ha : a ≠ 0) :
    IsRicciGenPseudosymmetric (lc53 a ha) (paperRiemann04 (metric53 a ha) (lc53 a ha)) := by
  rw [isRicciGenPseudosymmetric_iff]
  exact ⟨fun _ ↦ 1, (isRicciGenPseudosymmetricWith_iff _ _ _).mp
    (isRicciGenPseudosymmetricWith_metric53 ha)⟩

end PseudosymmetryIdentities

end Papers.arxiv_1405_2181
