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
public import Papers.arxiv_1405_2181.MainIdentities

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1405_2181.WeakSymmetry

/-!
# Example 5.4 (`arXiv:1405.2181v2`)

Formalizes Example 5.4 (`main.tex`, lines 754–787) on any open
subset `U : TopologicalSpace.Opens (Eucl 4)` (with `U₅₄ = ⊤ = ℝ⁴` as concrete connected instance)
endowed with `g = (e^{x₀} + 1) dx₀² + e^{x₀} (dx₁² + dx₂² + dx₃²)`, under standard Lean axioms:

- Levi-Civita connection, Christoffel symbols, `(1, 3)` and `(0, 4)` Riemann tensors, Ricci
  tensor `S`, scalar curvature `κ = 3 (2 + e^{x₀}) / (2 (1 + e^{x₀})²)`, and conformal flatness.
- Chaki pseudosymmetry with closed `1`-form `φ = (-e^{x₀} / (2(e^{x₀} + 1)), 0, 0, 0)`, exact
  `H = φ ⊗ φ - ∇φ`, non-proportionality of `H` to `g` (globally on nonempty `U` and pointwise at
  `x₀ ≠ 0`) and to `S` (at every point), showing Corollary 4.4 hypotheses do not hold.
- Kulkarni–Nomizu representations `R = L₁ D₁ ∧ D₁` (`x₀ ≠ 0`) and `R = L₃ D₂ ∧ D₂` everywhere,
  yielding `R · R = (1 / (4(1 + e^{x₀})²)) Q(g, R) = Q(S, R)`, Deszcz and Ricci-generalized
  pseudosymmetry via Corollary 4.6 and Theorem 4.1, and failure of semisymmetry.
- Exact Roter-type family `R = N₁ g ∧ g + N₂ g ∧ S + N₃ S ∧ S` for arbitrary `N₃` (with the
  corrected coefficients `N₁, N₂`) and generalized Roter type.

(Conditions `(B1)–(B4)` for `R, P, K, conh(R), S` are formalized in `Example54Bianchi.lean`.)
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndo_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Domain, Metric, Inverse, and Levi-Civita Connection -/

/-- Canonical full-space connected open domain `U₅₄ = ℝ⁴` for Example 5.4. -/
def U₅₄ : TopologicalSpace.Opens (Eucl 4) := ⊤

/-- `U₅₄` is connected. -/
theorem isConnected_U₅₄ : IsConnected U₅₄.1 := isConnected_univ

/-- `U₅₄` is nonempty. -/
theorem nonempty_U₅₄ : U₅₄.1.Nonempty := isConnected_U₅₄.nonempty

/-- Metric matrix `G54 y = diag(e^{y₀} + 1, e^{y₀}, e^{y₀}, e^{y₀})` for Example 5.4. -/
def G54 (y : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.exp (y 0) + 1, Real.exp (y 0), Real.exp (y 0), Real.exp (y 0)]

/-- Definitional formula for `G54`. -/
theorem G54_def (y : Eucl 4) :
    G54 y =
      Matrix.diagonal ![Real.exp (y 0) + 1, Real.exp (y 0), Real.exp (y 0), Real.exp (y 0)] := by
  rfl

/-- Inverse metric matrix `G54inv y = diag((e^{y₀} + 1)⁻¹, e^{-y₀}, e^{-y₀}, e^{-y₀})`. -/
def G54inv (y : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![(Real.exp (y 0) + 1)⁻¹, Real.exp (-y 0), Real.exp (-y 0), Real.exp (-y 0)]

/-- Definitional formula for `G54inv`. -/
theorem G54inv_def (y : Eucl 4) :
    G54inv y =
      Matrix.diagonal
        ![(Real.exp (y 0) + 1)⁻¹, Real.exp (-y 0), Real.exp (-y 0), Real.exp (-y 0)] := by
  rfl

private def kd (a b : Fin 4) : ℝ := if a = b then 1 else 0

private theorem kd_symm (a b : Fin 4) : kd a b = kd b a := by simp only [kd, eq_comm]

private theorem kd_self (a : Fin 4) : kd a a = 1 := by simp [kd]

private theorem kd_of_ne {a b : Fin 4} (h : a ≠ b) : kd a b = 0 := by simp [kd, h]

private theorem kd_00 : kd (0 : Fin 4) 0 = 1 := by simp [kd]

private theorem kd_right_zero (a : Fin 4) : kd a 0 = if a = 0 then 1 else 0 := rfl

private theorem kd_left_zero (a : Fin 4) : kd 0 a = if a = 0 then 1 else 0 := by
  simp [kd, eq_comm]

private theorem kd_cases_zero (a : Fin 4) :
    (a = 0 ∧ kd a 0 = 1 ∧ kd 0 a = 1) ∨ (a ≠ 0 ∧ kd a 0 = 0 ∧ kd 0 a = 0) := by
  by_cases ha : a = 0
  · subst ha; exact Or.inl ⟨rfl, kd_00, kd_00⟩
  · exact Or.inr ⟨ha, kd_of_ne ha, kd_of_ne (Ne.symm ha)⟩

private theorem sum_kd_mul_left (a : Fin 4) (f : Fin 4 → ℝ) :
    ∑ m : Fin 4, kd a m * f m = f a := by simp [kd]

private theorem sum_kd_mul_right (a : Fin 4) (f : Fin 4 → ℝ) :
    ∑ m : Fin 4, f m * kd m a = f a := by simp [kd]

private theorem exp_add_one_pos (u : ℝ) : 0 < Real.exp u + 1 :=
  add_pos (Real.exp_pos u) one_pos

private theorem exp_add_one_ne_zero (u : ℝ) : Real.exp u + 1 ≠ 0 :=
  (exp_add_one_pos u).ne'

private theorem one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := by
  rw [add_comm]; exact exp_add_one_ne_zero u

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ y 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ).contDiff

private theorem contDiff_exp0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (y 0)) :=
  Real.contDiff_exp.comp contDiff_coord0

private theorem coordDeriv_comp_coord0 {g : Eucl 4 → ℝ} {h : ℝ → ℝ} {x : Eucl 4} {h' : ℝ}
    (hfun : g = fun y : Eucl 4 ↦ h (y 0)) (hd : HasDerivAt h h' (x 0)) (i : Fin 4) :
    coordDeriv g i x = h' * kd i 0 := by
  let L : Eucl 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcomp : g = h ∘ L := by rw [hfun]; rfl
  rw [hcomp, coordDeriv_def, (hd.comp_hasFDerivAt x L.hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul]
  change h' * (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)) = h' * kd i 0
  simp [kd, eq_comm]

private def g54d (t : ℝ) (a : Fin 4) : ℝ := t + kd a 0

private def w54 (t : ℝ) (a : Fin 4) : ℝ := t + (1 - t) * kd a 0

private def s54d (t : ℝ) (a : Fin 4) : ℝ :=
  kd a 0 * (3 / (4 * (t + 1))) + (1 - kd a 0) * (t * (2 * t + 3) / (4 * (t + 1) ^ 2))

private theorem g54d_eq_if (t : ℝ) (a : Fin 4) :
    g54d t a = if a = 0 then t + 1 else t := by
  by_cases ha : a = 0 <;> simp [g54d, kd, ha]

private theorem w54_eq_if (t : ℝ) (a : Fin 4) :
    w54 t a = if a = 0 then 1 else t := by
  by_cases ha : a = 0 <;> simp [w54, kd, ha]

private theorem G54_apply_kd (y : Eucl 4) (a b : Fin 4) :
    G54 y a b = g54d (Real.exp (y 0)) a * kd a b := by
  fin_cases a <;> fin_cases b <;> simp [G54, g54d, kd]

/-- Component evaluation of `G54 y`. -/
@[simp]
theorem G54_apply (y : Eucl 4) (a b : Fin 4) :
    G54 y a b = if a = b then (if a = 0 then Real.exp (y 0) + 1 else Real.exp (y 0)) else 0 := by
  rw [G54_apply_kd, g54d_eq_if]; by_cases h : a = b <;> simp [kd, h]

private theorem G54inv_apply_kd (y : Eucl 4) (a b : Fin 4) :
    G54inv y a b =
      (kd a 0 * (Real.exp (y 0) + 1)⁻¹ + (1 - kd a 0) * (Real.exp (y 0))⁻¹) * kd a b := by
  fin_cases a <;> fin_cases b <;> simp [G54inv, kd, Real.exp_neg]

/-- Component evaluation of `G54inv y`. -/
@[simp]
theorem G54inv_apply (y : Eucl 4) (a b : Fin 4) :
    G54inv y a b =
      if a = b then (if a = 0 then (Real.exp (y 0) + 1)⁻¹ else Real.exp (-y 0)) else 0 := by
  rw [G54inv_apply_kd, Real.exp_neg]
  by_cases h : a = b
  · subst h; by_cases ha : a = 0 <;> simp [kd, ha]
  · simp [kd, h]

/-- Smoothness of all entries of `G54` on any open set `U ⊆ ℝ⁴`. -/
theorem contDiffOn_G54 (U : TopologicalSpace.Opens (Eucl 4)) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ G54 y i j) U.1 := by
  have hfun : (fun y ↦ G54 y i j) =
      fun y : Eucl 4 ↦ g54d (Real.exp (y 0)) i * kd i j :=
    funext fun y ↦ G54_apply_kd y i j
  rw [hfun]
  exact ((contDiff_exp0.add contDiff_const).mul contDiff_const).contDiffOn

/-- Symmetry of `G54 y` for every `y : Eucl 4`. -/
theorem isSymm_G54 (y : Eucl 4) : (G54 y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, G54_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Matrix inverse relation `G54 y * G54inv y = 1` for every `y : Eucl 4`. -/
theorem mul_G54_G54inv (y : Eucl 4) : G54 y * G54inv y = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have h0 := exp_add_one_ne_zero (y 0)
  have h1 := (Real.exp_pos (y 0)).ne'
  fin_cases i <;> fin_cases j <;>
    simp [G54_apply, G54inv_apply, Real.exp_neg, h0, h1]

/-- Smooth nondegenerate metric `g` of Example 5.4 on `U`. -/
def metric54 (U : TopologicalSpace.Opens (Eucl 4)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 4)) (M := U) :=
  coordMetric U G54 G54inv (contDiffOn_G54 U) (fun y _ ↦ isSymm_G54 y)
    (fun y _ ↦ mul_G54_G54inv y)

/-- Definitional formula for `metric54`. -/
theorem metric54_def (U : TopologicalSpace.Opens (Eucl 4)) :
    metric54 U =
      coordMetric U G54 G54inv (contDiffOn_G54 U) (fun y _ ↦ isSymm_G54 y)
        (fun y _ ↦ mul_G54_G54inv y) := by
  rfl

private theorem metric54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    metric54 U x (coordVec U i x) (coordVec U j x) = g54d (Real.exp (x.1 0)) i * kd i j := by
  rw [metric54_def, coordMetric_apply_coordVec, G54_apply_kd]

/-- `metric54 U` is positive definite everywhere on `U`. -/
theorem metric54_pos (U : TopologicalSpace.Opens (Eucl 4)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Eucl 4) x) (hv : v ≠ 0) :
    0 < metric54 U x v v := by
  have hsum : metric54 U x v v =
      ∑ i : Fin 4, g54d (Real.exp (x.1 0)) i * (coordProj U i x v) ^ 2 := by
    conv_lhs => rw [← sum_coordProj_smul_coordVec U x v]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply,
      smul_eq_mul, metric54_kd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm (j : Fin 4) :
        coordProj U j x v * (g54d (Real.exp (x.1 0)) j * kd j i) =
          (coordProj U j x v * g54d (Real.exp (x.1 0)) j) * kd j i := by
      ring
    simp_rw [hterm, sum_kd_mul_right]
    ring
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ g54d (Real.exp (x.1 0)) i * (coordProj U i x v) ^ 2 :=
    fun i _ ↦ by
      rw [g54d_eq_if]
      split_ifs
      · exact mul_nonneg (exp_add_one_pos _).le (sq_nonneg _)
      · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hne : ∃ i : Fin 4, coordProj U i x v ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (tangentVec_ext_coordProj U fun i ↦ by rw [h0 i, map_zero])
  rcases hne with ⟨i₀, hi₀⟩
  have hpos : 0 < g54d (Real.exp (x.1 0)) i₀ * (coordProj U i₀ x v) ^ 2 := by
    rw [g54d_eq_if]
    split_ifs
    · exact mul_pos (exp_add_one_pos _) (sq_pos_of_ne_zero hi₀)
    · exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi₀)
  rw [hsum]
  exact Finset.sum_pos' hnn ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- Levi-Civita connection `∇` of `metric54 U` on `U`. -/
def lc54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U → Type _) :=
  coordLC U G54 G54inv (contDiffOn_G54 U) (fun y _ ↦ isSymm_G54 y)
    (fun y _ ↦ mul_G54_G54inv y)

/-- Definitional formula for `lc54`. -/
theorem lc54_def (U : TopologicalSpace.Opens (Eucl 4)) :
    lc54 U =
      coordLC U G54 G54inv (contDiffOn_G54 U) (fun y _ ↦ isSymm_G54 y)
        (fun y _ ↦ mul_G54_G54inv y) := by
  rfl

/-- Smoothness instance for `lc54`. -/
instance instContMDiffCovariantDerivativeLc54 {U : TopologicalSpace.Opens (Eucl 4)} :
    ContMDiffCovariantDerivative (lc54 U) ∞ :=
  instContMDiffCovariantDerivativeCoordLC U G54 G54inv (contDiffOn_G54 U)
    (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y)

/-- `lc54 U` is the Levi-Civita connection of `metric54 U`. -/
theorem isLeviCivitaConnection_lc54 (U : TopologicalSpace.Opens (Eucl 4)) :
    (metric54 U).IsLeviCivitaConnection (lc54 U) := by
  rw [metric54_def, lc54_def]
  exact isLeviCivitaConnection_coordLC U G54 G54inv (contDiffOn_G54 U)
    (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y)

/-! ### 2. Christoffel Symbols, Curvature, Ricci, and Scalar Curvature -/

private theorem coordDeriv_G54 (a b i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y ↦ G54 y a b) i x = Real.exp (x 0) * kd a b * kd i 0 := by
  refine coordDeriv_comp_coord0
    (h := fun u ↦ (Real.exp u + kd a 0) * kd a b)
    (funext fun y ↦ G54_apply_kd y a b) ?_ i
  exact ((Real.hasDerivAt_exp (x 0)).add_const _).mul_const _

private theorem coordChristoffel_54_kd (x : Eucl 4) (i j k : Fin 4) :
    coordChristoffel G54 G54inv x i j k =
      (1 / 2 : ℝ) *
        (kd k 0 * (Real.exp (x 0) / (Real.exp (x 0) + 1)) * (2 * kd i 0 * kd j 0 - kd i j) +
          (1 - kd k 0) * (kd i 0 * kd j k + kd j 0 * kd i k)) := by
  have ht := (Real.exp_pos (x 0)).ne'
  have ht1 := exp_add_one_ne_zero (x 0)
  rw [coordChristoffel_def]
  simp_rw [G54inv_apply_kd, coordDeriv_G54, mul_assoc]
  rw [← Finset.mul_sum, sum_kd_mul_left k]
  congr 1
  by_cases hk : k = 0
  · subst hk
    simp only [kd_right_zero, ↓reduceIte]
    field_simp [ht1]; ring
  · rw [kd_of_ne hk]
    simp only [zero_mul, sub_zero, one_mul, zero_add, mul_zero]
    field_simp [ht]

/-- Explicit closed form for the Christoffel symbols of `G54`. -/
theorem coordChristoffel_54 (x : Eucl 4) (i j k : Fin 4) :
    coordChristoffel G54 G54inv x i j k =
      (1 / 2 : ℝ) *
        (if k = 0 then
          (Real.exp (x 0) / (Real.exp (x 0) + 1)) *
            (2 * (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) -
              (if i = j then 1 else 0))
         else
          (if i = 0 then 1 else 0) * (if j = k then 1 else 0) +
            (if j = 0 then 1 else 0) * (if i = k then 1 else 0)) := by
  rw [coordChristoffel_54_kd]
  by_cases hk : k = 0 <;> simp [kd, hk]

private theorem sum_christoffel54_mul (x : Eucl 4) (h a : Fin 4) (F : Fin 4 → ℝ) :
    ∑ m : Fin 4, coordChristoffel G54 G54inv x h a m * F m =
      (Real.exp (x 0) / (2 * (Real.exp (x 0) + 1))) * (2 * kd h 0 * kd a 0 - kd h a) * F 0 +
        (1 / 2 : ℝ) * (kd h 0 * (F a - kd a 0 * F 0) + kd a 0 * (F h - kd h 0 * F 0)) := by
  rw [Fin.sum_univ_four]
  have hc (m : Fin 4) : coordChristoffel G54 G54inv x h a m =
      (if m = 0 then (Real.exp (x 0) / (2 * (Real.exp (x 0) + 1))) *
          (2 * kd h 0 * kd a 0 - kd h a)
        else (1 / 2 : ℝ) * (kd h 0 * kd a m + kd a 0 * kd h m)) := by
    have ht1 := exp_add_one_ne_zero (x 0)
    rw [coordChristoffel_54_kd]
    by_cases hm : m = 0
    · subst hm; simp only [kd_00, ↓reduceIte]; field_simp [ht1]; ring
    · simp [kd, hm]
  simp_rw [hc]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  fin_cases h <;> fin_cases a <;> simp [kd]

private def R54num (t : ℝ) (i j k l : Fin 4) : ℝ :=
  (1 / (4 * (t + 1))) * w54 t i * w54 t j * (kd i l * kd j k - kd i k * kd j l)

private theorem coordRiemann13_54_kd (x : Eucl 4) (i j k l : Fin 4) :
    coordRiemann13 G54 G54inv x i j k l =
      R54num (Real.exp (x 0)) i j k l *
        (kd l 0 * (Real.exp (x 0) + 1)⁻¹ + (1 - kd l 0) * (Real.exp (x 0))⁻¹) := by
  have ht := (Real.exp_pos (x 0)).ne'
  have ht1 := exp_add_one_ne_zero (x 0)
  have hd_frac (u : ℝ) :
      HasDerivAt (fun s ↦ Real.exp s / (Real.exp s + 1))
        (Real.exp u / (Real.exp u + 1) ^ 2) u := by
    refine ((Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).add_const 1)
      (exp_add_one_ne_zero u)).congr_deriv ?_
    field_simp [exp_add_one_ne_zero u]; ring
  have hd (a b : Fin 4) :
      coordDeriv (fun y ↦ coordChristoffel G54 G54inv y b k l) a x =
        (1 / 2 : ℝ) * (kd l 0 * (Real.exp (x 0) / (Real.exp (x 0) + 1) ^ 2) *
          (2 * kd b 0 * kd k 0 - kd b k)) * kd a 0 := by
    refine coordDeriv_comp_coord0
      (h := fun s ↦ (1 / 2 : ℝ) * (kd l 0 * (Real.exp s / (Real.exp s + 1)) *
        (2 * kd b 0 * kd k 0 - kd b k) + (1 - kd l 0) * (kd b 0 * kd k l + kd k 0 * kd b l)))
      (funext fun y ↦ coordChristoffel_54_kd y b k l) ?_ a
    have h1 := ((hd_frac (x 0)).const_mul (kd l 0)).mul_const (2 * kd b 0 * kd k 0 - kd b k)
    have h2 := (h1.add_const
      ((1 - kd l 0) * (kd b 0 * kd k l + kd k 0 * kd b l))).const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_; ring
  have hsum (a b : Fin 4) :
      ∑ m : Fin 4, coordChristoffel G54 G54inv x a k m * coordChristoffel G54 G54inv x b m l =
        (Real.exp (x 0) / (2 * (Real.exp (x 0) + 1))) * (2 * kd a 0 * kd k 0 - kd a k) *
            coordChristoffel G54 G54inv x b 0 l +
          (1 / 2 : ℝ) *
            (kd a 0 * (coordChristoffel G54 G54inv x b k l -
              kd k 0 * coordChristoffel G54 G54inv x b 0 l) +
             kd k 0 * (coordChristoffel G54 G54inv x b a l -
              kd a 0 * coordChristoffel G54 G54inv x b 0 l)) :=
    sum_christoffel54_mul x a k (fun m ↦ coordChristoffel G54 G54inv x b m l)
  rw [coordRiemann13_def, hd i j, hd j i, Finset.sum_sub_distrib, hsum j i, hsum i j]
  simp_rw [coordChristoffel_54_kd, R54num, w54]
  field_simp [ht, ht1]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    by_cases hk : k = 0 <;> by_cases hl : l = 0
  all_goals simp only [hi, hj, hk, hl, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals try rw [kd_symm j i]
  all_goals ring

/-- Explicit closed form for the `(1, 3)` Riemann tensor of `G54`. -/
theorem coordRiemann13_54 (x : Eucl 4) (i j k l : Fin 4) :
    coordRiemann13 G54 G54inv x i j k l =
      (1 / (4 * (Real.exp (x 0) + 1))) *
        (if i = 0 then 1 else Real.exp (x 0)) * (if j = 0 then 1 else Real.exp (x 0)) *
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0)) *
        (if l = 0 then (Real.exp (x 0) + 1)⁻¹ else Real.exp (-x 0)) := by
  rw [coordRiemann13_54_kd, R54num, w54_eq_if, w54_eq_if, Real.exp_neg]
  by_cases hl : l = 0 <;> simp [kd, hl]

private theorem coordRiemann04_54_kd (x : Eucl 4) (i j k l : Fin 4) :
    coordRiemann04 G54 G54inv x i j k l = R54num (Real.exp (x 0)) i j k l := by
  have ht := (Real.exp_pos (x 0)).ne'
  have ht1 := exp_add_one_ne_zero (x 0)
  have hterm' (m : Fin 4) :
      R54num (Real.exp (x 0)) i j k m *
          ((kd m 0 * (Real.exp (x 0) + 1)⁻¹ + (1 - kd m 0) * (Real.exp (x 0))⁻¹) *
            (g54d (Real.exp (x 0)) m * kd m l)) =
        R54num (Real.exp (x 0)) i j k m * kd m l := by
    rw [g54d]
    by_cases hm : m = 0
    · subst hm; simp only [kd_00, one_mul, sub_self, zero_mul, add_zero]
      field_simp [ht1]
    · simp only [kd_of_ne hm, zero_mul, sub_zero, one_mul, zero_add, add_zero]
      field_simp [ht]
  rw [coordRiemann04_def]
  simp_rw [coordRiemann13_54_kd, G54_apply_kd, mul_assoc, hterm']
  exact sum_kd_mul_right l _

/-- Explicit closed form for the `(0, 4)` Riemann tensor of `G54`. -/
theorem coordRiemann04_54 (x : Eucl 4) (i j k l : Fin 4) :
    coordRiemann04 G54 G54inv x i j k l =
      (1 / (4 * (Real.exp (x 0) + 1))) *
        (if i = 0 then 1 else Real.exp (x 0)) * (if j = 0 then 1 else Real.exp (x 0)) *
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  rw [coordRiemann04_54_kd, R54num, w54_eq_if, w54_eq_if]; rfl

private theorem paperRiemann04_54_kd (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (i j k l : Fin 4) :
    paperRiemann04 (metric54 U) (lc54 U) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      R54num (Real.exp (x.1 0)) i j k l := by
  simpa only [metric54_def, lc54_def] using
    (paperRiemann04_coordLC_coordVec U G54 G54inv (contDiffOn_G54 U)
      (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) x i j k l).trans
      (coordRiemann04_54_kd x.1 i j k l)

/-- Explicit evaluation of `paperRiemann04 (metric54 U) (lc54 U)` on coordinate vectors. -/
theorem paperRiemann04_54_coordVec (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (i j k l : Fin 4) :
    paperRiemann04 (metric54 U) (lc54 U) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      (1 / (4 * (Real.exp (x.1 0) + 1))) *
        (if i = 0 then 1 else Real.exp (x.1 0)) * (if j = 0 then 1 else Real.exp (x.1 0)) *
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  rw [paperRiemann04_54_kd, R54num, w54_eq_if, w54_eq_if]; rfl

private theorem coordRicci_54_kd (x : Eucl 4) (j k : Fin 4) :
    coordRicci G54 G54inv x j k = s54d (Real.exp (x 0)) j * kd j k := by
  have ht := (Real.exp_pos (x 0)).ne'
  have ht1 := exp_add_one_ne_zero (x 0)
  rw [coordRicci_def, Fin.sum_univ_four]
  simp_rw [coordRiemann13_54_kd, R54num, w54, s54d]
  fin_cases j <;> fin_cases k <;> simp [kd] <;> field_simp [ht, ht1] <;> ring

/-- Explicit closed form for the Ricci tensor `coordRicci G54 G54inv`. -/
theorem coordRicci_54 (x : Eucl 4) (j k : Fin 4) :
    coordRicci G54 G54inv x j k =
      if j = k then
        if j = 0 then 3 / (4 * (1 + Real.exp (x 0)))
        else Real.exp (x 0) * (2 * Real.exp (x 0) + 3) / (4 * (1 + Real.exp (x 0)) ^ 2)
      else 0 := by
  rw [coordRicci_54_kd, s54d]
  by_cases hjk : j = k
  · subst hjk; by_cases hj : j = 0 <;> simp [kd, hj] <;> ring
  · simp [kd, hjk]

/-- Diagonal Ricci formula on coordinate basis vectors for Example 5.4. -/
theorem paperRicci_54_coordVec (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (j k : Fin 4) :
    paperRicci (lc54 U) x (coordVec U j x) (coordVec U k x) =
      if j = k then
        if j = 0 then 3 / (4 * (1 + Real.exp (x.1 0)))
        else Real.exp (x.1 0) * (2 * Real.exp (x.1 0) + 3) / (4 * (1 + Real.exp (x.1 0)) ^ 2)
      else 0 := by
  simpa only [lc54_def] using
    (paperRicci_coordLC_coordVec U G54 G54inv (contDiffOn_G54 U)
      (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) x j k).trans
      (coordRicci_54 x.1 j k)

private theorem paperRicci_54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (j k : Fin 4) :
    paperRicci (lc54 U) x (coordVec U j x) (coordVec U k x) =
      s54d (Real.exp (x.1 0)) j * kd j k := by
  simpa only [lc54_def] using
    (paperRicci_coordLC_coordVec U G54 G54inv (contDiffOn_G54 U)
      (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) x j k).trans
      (coordRicci_54_kd x.1 j k)

/-- Explicit scalar curvature `κ = 3(2 + e^{x₀}) / (2(1 + e^{x₀})²)` for `G54`. -/
theorem coordScalar_54 (x : Eucl 4) :
    coordScalar G54 G54inv x = 3 * (2 + Real.exp (x 0)) / (2 * (1 + Real.exp (x 0)) ^ 2) := by
  have ht := (Real.exp_pos (x 0)).ne'
  have ht1 := exp_add_one_ne_zero (x 0)
  rw [coordScalar_def, Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_four, G54inv_apply_kd, coordRicci_54_kd, s54d, kd]
  norm_num; field_simp [ht, ht1]; ring

/-- Explicit scalar curvature `κ = 3(2 + e^{x₀}) / (2(1 + e^{x₀})²)` for Example 5.4. -/
theorem paperScalar_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    paperScalar (metric54 U) (lc54 U) x =
      3 * (2 + Real.exp (x.1 0)) / (2 * (1 + Real.exp (x.1 0)) ^ 2) := by
  have hsc : paperScalar (metric54 U) (lc54 U) x = coordScalar G54 G54inv x.1 := by
    simpa only [metric54_def, lc54_def] using
      paperScalar_coordLC U G54 G54inv (contDiffOn_G54 U) (fun y _ ↦ isSymm_G54 y)
        (fun y _ ↦ mul_G54_G54inv y) x
  rw [hsc, coordScalar_54]

/-! ### 3. Conformal Flatness, Roter Type, and Generalized Roter Type -/

/-- The Weyl conformal curvature tensor `weyl04` vanishes everywhere on `U`. -/
theorem weyl04_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    weyl04 (metric54 U) (lc54 U) x = 0 := by
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have ht1 := exp_add_one_ne_zero (x.1 0)
  simp only [weyl04_apply, zero_apply, finrank_euclideanSpace_fin, paperScalar_54,
    paperRiemann04_54_kd, Nat.cast_ofNat, kulkarniNomizu_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ContinuousLinearMap.toBilinForm_apply, paperRicci_54_kd, metric54_kd,
    R54num, g54d, s54d, w54]
  rcases kd_cases_zero i with ⟨rfl, -, -⟩ | ⟨-, hi0, -⟩ <;>
    rcases kd_cases_zero j with ⟨rfl, -, -⟩ | ⟨-, hj0, -⟩
  · simp only [kd_00, one_mul]; field_simp [ht1]; ring
  · simp only [kd_00, hj0]; field_simp [ht1]; ring
  · simp only [hi0, kd_00]; field_simp [ht1]; ring
  · simp only [hi0, hj0]; field_simp [ht1]; ring

/-- First Roter coefficient `N₁(x)` as a function of `N₃(x)`. -/
def N1_54 (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) : ℝ :=
  -(2 + Real.exp (x.1 0)) / (8 * (1 + Real.exp (x.1 0)) ^ 2) +
    (3 + 2 * Real.exp (x.1 0)) ^ 2 / (16 * (1 + Real.exp (x.1 0)) ^ 4) * N₃ x

/-- Definitional formula for `N1_54`. -/
theorem N1_54_def (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) :
    N1_54 U N₃ x =
      -(2 + Real.exp (x.1 0)) / (8 * (1 + Real.exp (x.1 0)) ^ 2) +
        (3 + 2 * Real.exp (x.1 0)) ^ 2 / (16 * (1 + Real.exp (x.1 0)) ^ 4) * N₃ x := by
  rfl

/-- Second Roter coefficient `N₂(x)` as a function of `N₃(x)`. -/
def N2_54 (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) : ℝ :=
  1 / 2 - (3 + 2 * Real.exp (x.1 0)) / (2 * (1 + Real.exp (x.1 0)) ^ 2) * N₃ x

/-- Definitional formula for `N2_54`. -/
theorem N2_54_def (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) :
    N2_54 U N₃ x =
      1 / 2 - (3 + 2 * Real.exp (x.1 0)) / (2 * (1 + Real.exp (x.1 0)) ^ 2) * N₃ x := by
  rfl

private theorem roter_identity_54_ml (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U) :
    paperRiemann04 (metric54 U) (lc54 U) x =
      N1_54 U N₃ x •
        quadToML (kulkarniNomizu (metric54 U x).toBilinForm (metric54 U x).toBilinForm) +
      N2_54 U N₃ x •
        quadToML (kulkarniNomizu (metric54 U x).toBilinForm (paperRicci (lc54 U) x)) +
      N₃ x •
        quadToML (kulkarniNomizu (paperRicci (lc54 U) x) (paperRicci (lc54 U) x)) := by
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have ht1 := one_add_exp_ne_zero (x.1 0)
  simp only [_root_.add_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, ContinuousLinearMap.toBilinForm_apply,
    kulkarniNomizu_apply, paperRiemann04_54_kd, paperRicci_54_kd, metric54_kd,
    N1_54_def, N2_54_def, R54num, g54d, s54d, w54]
  rcases kd_cases_zero i with ⟨rfl, -, -⟩ | ⟨-, hi0, -⟩ <;>
    rcases kd_cases_zero j with ⟨rfl, -, -⟩ | ⟨-, hj0, -⟩
  · simp only [kd_00, one_mul]; field_simp [ht1]; ring
  · simp only [kd_00, hj0]; field_simp [ht1]; ring
  · simp only [hi0, kd_00]; field_simp [ht1]; ring
  · simp only [hi0, hj0]; field_simp [ht1]; ring

/-- Exact Roter-type decomposition of `R` for any function `N₃ : U → ℝ` (`main.tex` L783–786 with
corrected signs/coefficients). -/
theorem roter_identity_54 (U : TopologicalSpace.Opens (Eucl 4)) (N₃ : U → ℝ) (x : U)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRiemann04 (metric54 U) (lc54 U) x w =
      N1_54 U N₃ x *
        kulkarniNomizu (metric54 U x).toBilinForm (metric54 U x).toBilinForm
          (w 0) (w 1) (w 2) (w 3) +
      N2_54 U N₃ x *
        kulkarniNomizu (metric54 U x).toBilinForm (paperRicci (lc54 U) x)
          (w 0) (w 1) (w 2) (w 3) +
      N₃ x *
        kulkarniNomizu (paperRicci (lc54 U) x) (paperRicci (lc54 U) x)
          (w 0) (w 1) (w 2) (w 3) :=
  by simpa only [_root_.add_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul] using
    DFunLike.congr_fun (roter_identity_54_ml U N₃ x) w

/-- Any smooth choice of `N₃` gives an explicit `IsRoterType` witness via `roter_identity_54`. -/
theorem isRoterType_54_of_contMDiff (U : TopologicalSpace.Opens (Eucl 4))
    {N₃ : U → ℝ} (hN₃ : ContMDiff 𝓘(ℝ, Eucl 4) 𝓘(ℝ) ∞ N₃) :
    IsRoterType (metric54 U) (lc54 U) := by
  rw [isRoterType_iff]
  have hc1_cd : ContDiff ℝ ∞
      (fun y : Eucl 4 ↦ -(2 + Real.exp (y 0)) / (8 * (1 + Real.exp (y 0)) ^ 2)) :=
    ((contDiff_const.add contDiff_exp0).neg).div
      (contDiff_const.mul ((contDiff_const.add contDiff_exp0).pow 2))
      fun y ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_add_exp_ne_zero (y 0)))
  have hc2_cd : ContDiff ℝ ∞
      (fun y : Eucl 4 ↦ (3 + 2 * Real.exp (y 0)) ^ 2 / (16 * (1 + Real.exp (y 0)) ^ 4)) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_exp0)).pow 2).div
      (contDiff_const.mul ((contDiff_const.add contDiff_exp0).pow 4))
      fun y ↦ mul_ne_zero (by norm_num) (pow_ne_zero 4 (one_add_exp_ne_zero (y 0)))
  have hc3_cd : ContDiff ℝ ∞
      (fun y : Eucl 4 ↦ (3 + 2 * Real.exp (y 0)) / (2 * (1 + Real.exp (y 0)) ^ 2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_exp0)).div
      (contDiff_const.mul ((contDiff_const.add contDiff_exp0).pow 2))
      fun y ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (one_add_exp_ne_zero (y 0)))
  refine ⟨N1_54 U N₃, N2_54 U N₃, N₃, ?_, ?_, hN₃, fun x w ↦ roter_identity_54 U N₃ x w⟩
  · rw [funext (N1_54_def U N₃)]
    exact (contMDiff_restrict_opens U hc1_cd.contDiffOn).add
      ((contMDiff_restrict_opens U hc2_cd.contDiffOn).mul hN₃)
  · rw [funext (N2_54_def U N₃)]
    exact contMDiff_const.sub ((contMDiff_restrict_opens U hc3_cd.contDiffOn).mul hN₃)

/-- `(U, metric54 U)` is a Roter-type manifold (`eqr`). -/
theorem isRoterType_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsRoterType (metric54 U) (lc54 U) :=
  isRoterType_of_weyl04_eq_zero (weyl04_54 U)

/-- `(U, metric54 U)` is also a generalized Roter-type manifold (`eqgr`). -/
theorem isGenRoterType_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsGenRoterType (metric54 U) (lc54 U) :=
  (isRoterType_54 U).isGenRoterType

/-! ### 4. Chaki Pseudosymmetry, `H = φ ⊗ φ - ∇φ`, and Failure of Corollary 4.4 Hypotheses -/

/-- Smooth `1`-form `φ = (-e^{x₀} / (2(e^{x₀} + 1)), 0, 0, 0)` for Example 5.4. -/
def phi54 (U : TopologicalSpace.Opens (Eucl 4)) : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1 :=
  coordOneForm U
    (fun y i ↦ if i = 0 then -(Real.exp (y 0) / (2 * (Real.exp (y 0) + 1))) else 0)
    fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact ((contDiff_exp0.div (contDiff_const.mul (contDiff_exp0.add contDiff_const))
          fun y ↦ mul_ne_zero two_ne_zero (exp_add_one_ne_zero (y 0))).neg).contDiffOn
      · simp only [hi, ↓reduceIte]; exact contDiffOn_const

/-- Coordinate evaluation of `phi54 U` on `coordVec U i x`. -/
@[simp]
theorem evalOneForm_phi54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i : Fin 4) :
    evalOneForm (phi54 U) x (coordVec U i x) =
      if i = 0 then -(Real.exp (x.1 0) / (2 * (Real.exp (x.1 0) + 1))) else 0 := by
  rw [phi54, evalOneForm_coordOneForm]

private theorem evalOneForm_phi54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i : Fin 4) :
    evalOneForm (phi54 U) x (coordVec U i x) =
      -(Real.exp (x.1 0) / (2 * (Real.exp (x.1 0) + 1))) * kd i 0 := by
  rw [evalOneForm_phi54]; by_cases h : i = 0 <;> simp [kd, h]

/-- The `1`-form `phi54 U` is closed on `U`. -/
theorem isClosed_phi54 (U : TopologicalSpace.Opens (Eucl 4)) : (phi54 U).IsClosed := by
  rw [phi54, isClosed_coordOneForm_iff]
  intro y _ i j
  have hd (a b : Fin 4) :
      coordDeriv
          (fun z ↦ if a = 0 then -(Real.exp (z 0) / (2 * (Real.exp (z 0) + 1))) else 0)
          b y =
        -(Real.exp (y 0) / (2 * (Real.exp (y 0) + 1) ^ 2)) * kd a 0 * kd b 0 := by
    by_cases ha : a = 0
    · subst ha
      have ht1 := exp_add_one_ne_zero (y 0)
      have hd0 : HasDerivAt (fun s ↦ -(Real.exp s / (2 * (Real.exp s + 1))))
          (-(Real.exp (y 0) / (2 * (Real.exp (y 0) + 1) ^ 2))) (y 0) := by
        refine (((Real.hasDerivAt_exp (y 0)).div
          (((Real.hasDerivAt_exp (y 0)).add_const 1).const_mul 2)
          (mul_ne_zero two_ne_zero ht1)).neg).congr_deriv ?_
        field_simp [ht1]; ring
      refine (coordDeriv_comp_coord0
        (h := fun s ↦ -(Real.exp s / (2 * (Real.exp s + 1))))
        (funext fun z ↦ by simp) hd0 b).trans ?_
      rw [kd_00, mul_one]
    · simp [ha, coordDeriv_def, kd]
  rw [hd j i, hd i j]; ring

private def R54comp (z : Eucl 4) (i j k l : Fin 4) : ℝ :=
  R54num (Real.exp (z 0)) i j k l

private theorem contDiffOn_R54comp (U : TopologicalSpace.Opens (Eucl 4)) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ R54comp z i j k l) U.1 := by
  have hc : ContDiff ℝ ∞ (fun z : Eucl 4 ↦ (4 * (Real.exp (z 0) + 1))⁻¹) :=
    (contDiff_const.mul (contDiff_exp0.add contDiff_const)).inv
      fun z ↦ mul_ne_zero (by norm_num) (exp_add_one_ne_zero (z 0))
  have hw (a : Fin 4) : ContDiff ℝ ∞ (fun z : Eucl 4 ↦ w54 (Real.exp (z 0)) a) :=
    contDiff_exp0.add ((contDiff_const.sub contDiff_exp0).mul contDiff_const)
  have hfun : (fun z ↦ R54comp z i j k l) =
      fun z : Eucl 4 ↦ (4 * (Real.exp (z 0) + 1))⁻¹ *
        w54 (Real.exp (z 0)) i * w54 (Real.exp (z 0)) j * (kd i l * kd j k - kd i k * kd j l) :=
    funext fun z ↦ by simp [R54comp, R54num, div_eq_mul_inv]
  rw [hfun]
  exact (((hc.mul (hw i)).mul (hw j)).mul contDiff_const).contDiffOn

private theorem coordDeriv_R54comp (x : Eucl 4) (h i j k l : Fin 4) :
    coordDeriv (fun z ↦ R54comp z i j k l) h x =
      (-(Real.exp (x 0) / (4 * (Real.exp (x 0) + 1) ^ 2)) *
          w54 (Real.exp (x 0)) i * w54 (Real.exp (x 0)) j +
        (1 / (4 * (Real.exp (x 0) + 1))) * ((1 - kd i 0) * Real.exp (x 0)) *
          w54 (Real.exp (x 0)) j +
        (1 / (4 * (Real.exp (x 0) + 1))) * w54 (Real.exp (x 0)) i *
          ((1 - kd j 0) * Real.exp (x 0))) *
        (kd i l * kd j k - kd i k * kd j l) * kd h 0 := by
  refine coordDeriv_comp_coord0
    (h := fun s ↦ R54num (Real.exp s) i j k l)
    (funext fun z ↦ rfl) ?_ h
  have ht1 := exp_add_one_ne_zero (x 0)
  have hf1 : HasDerivAt (fun s ↦ 1 / (4 * (Real.exp s + 1)))
      (-(Real.exp (x 0) / (4 * (Real.exp (x 0) + 1) ^ 2))) (x 0) := by
    refine ((hasDerivAt_const (x 0) (1 : ℝ)).div
      (((Real.hasDerivAt_exp (x 0)).add_const 1).const_mul 4)
      (mul_ne_zero (by norm_num) ht1)).congr_deriv ?_
    field_simp [ht1]; ring
  have hfw (a : Fin 4) :
      HasDerivAt (fun s ↦ w54 (Real.exp s) a) ((1 - kd a 0) * Real.exp (x 0)) (x 0) := by
    have h1 := (Real.hasDerivAt_exp (x 0)).add
      (((hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_exp (x 0))).mul_const (kd a 0))
    refine h1.congr_deriv ?_; ring
  exact (((hf1.mul (hfw i)).mul (hfw j)).mul_const _).congr_deriv
    (by simp only [Pi.mul_apply]; ring)

private theorem paperRiemann04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    paperRiemann04CovForm (metric54 U) (lc54 U) = coordTensor04 U R54comp := by
  funext x; refine covForm_ext_coordVec U 3 fun idx ↦ ?_
  have hvec : (fun s : Fin 4 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x,
        coordVec U (idx 2) x, coordVec U (idx 3) x] := by ext s; fin_cases s <;> rfl
  rw [hvec, evalCov_paperRiemann04CovForm, evalCov_coordTensor04_coordVec,
    paperRiemann04_54_kd, R54comp]

private theorem covDeriv0k_paperRiemann04_54 (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (h i j k l : Fin 4) :
    covDeriv0k (lc54 U) 3 (paperRiemann04CovForm (metric54 U) (lc54 U)) x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordDeriv (fun z ↦ R54comp z i j k l) h x.1 -
        ∑ m : Fin 4,
          (coordChristoffel G54 G54inv x.1 h i m * R54comp x.1 m j k l +
            coordChristoffel G54 G54inv x.1 h j m * R54comp x.1 i m k l +
            coordChristoffel G54 G54inv x.1 h k m * R54comp x.1 i j m l +
            coordChristoffel G54 G54inv x.1 h l m * R54comp x.1 i j k m) := by
  rw [paperRiemann04CovForm_eq_54, lc54_def]
  exact covDeriv0k_coordTensor04 U G54 G54inv (contDiffOn_G54 U)
    (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y)
    (fun a b c d ↦ contDiffOn_R54comp U a b c d) x h i j k l

private def chakiLHS54 (t : ℝ) (h i j k l : Fin 4) : ℝ :=
  (-(t / (4 * (t + 1) ^ 2)) * w54 t i * w54 t j +
    1 / (4 * (t + 1)) * ((1 - kd i 0) * t) * w54 t j +
    1 / (4 * (t + 1)) * w54 t i * ((1 - kd j 0) * t)) *
      (kd i l * kd j k - kd i k * kd j l) * kd h 0 -
  (((t / (2 * (t + 1))) * (2 * kd h 0 * kd i 0 - kd h i) * R54num t 0 j k l +
      (1 / 2 : ℝ) * (kd h 0 * (R54num t i j k l - kd i 0 * R54num t 0 j k l) +
        kd i 0 * (R54num t h j k l - kd h 0 * R54num t 0 j k l))) +
    ((t / (2 * (t + 1))) * (2 * kd h 0 * kd j 0 - kd h j) * R54num t i 0 k l +
      (1 / 2 : ℝ) * (kd h 0 * (R54num t i j k l - kd j 0 * R54num t i 0 k l) +
        kd j 0 * (R54num t i h k l - kd h 0 * R54num t i 0 k l))) +
    ((t / (2 * (t + 1))) * (2 * kd h 0 * kd k 0 - kd h k) * R54num t i j 0 l +
      (1 / 2 : ℝ) * (kd h 0 * (R54num t i j k l - kd k 0 * R54num t i j 0 l) +
        kd k 0 * (R54num t i j h l - kd h 0 * R54num t i j 0 l))) +
    ((t / (2 * (t + 1))) * (2 * kd h 0 * kd l 0 - kd h l) * R54num t i j k 0 +
      (1 / 2 : ℝ) * (kd h 0 * (R54num t i j k l - kd l 0 * R54num t i j k 0) +
        kd l 0 * (R54num t i j k h - kd h 0 * R54num t i j k 0))))

private def chakiRHS54 (t : ℝ) (h i j k l : Fin 4) : ℝ :=
  2 * (-(t / (2 * (t + 1))) * kd h 0) * R54num t i j k l -
  (-((-(t / (2 * (t + 1))) * kd i 0) * R54num t h j k l +
     (-(t / (2 * (t + 1))) * kd j 0) * R54num t i h k l +
     (-(t / (2 * (t + 1))) * kd k 0) * R54num t i j h l +
     (-(t / (2 * (t + 1))) * kd l 0) * R54num t i j k h))

private theorem chaki_R54_alg (t : ℝ) (ht1 : t + 1 ≠ 0) (h i j k l : Fin 4) :
    chakiLHS54 t h i j k l = chakiRHS54 t h i j k l := by
  simp only [chakiLHS54, chakiRHS54, R54num, w54]
  field_simp [ht1]
  by_cases hh : h = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    by_cases hk : k = 0 <;> by_cases hl : l = 0
  all_goals simp only [hh, hi, hj, hk, hl, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals (try rw [kd_symm i h]); (try rw [kd_symm j h]); ring

private theorem covectorActML_fin4_coordVec {U : TopologicalSpace.Opens (Eucl 4)} {x : U}
    (μ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ] ℝ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (3 + 1) ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ)
    (h i j k l : Fin 4) :
    covectorActML μ (coordVec U h x) T
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      -(μ (coordVec U i x) *
          T ![coordVec U h x, coordVec U j x, coordVec U k x, coordVec U l x] +
        μ (coordVec U j x) *
          T ![coordVec U i x, coordVec U h x, coordVec U k x, coordVec U l x] +
        μ (coordVec U k x) *
          T ![coordVec U i x, coordVec U j x, coordVec U h x, coordVec U l x] +
        μ (coordVec U l x) *
          T ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U h x]) := by
  rw [covectorActML_apply]
  change -(∑ s : Fin 4,
    μ (![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] s) *
      T (Function.update ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x]
        s (coordVec U h x))) = _
  rw [Fin.sum_univ_four]
  have hu (r : Fin 4) (v : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x)
      (hv : ∀ s, Function.update
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] r (coordVec U h x) s =
        v s) :
      Function.update ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x]
        r (coordVec U h x) = v := funext hv
  have h0 := hu 0 ![coordVec U h x, coordVec U j x, coordVec U k x, coordVec U l x]
    (fun s ↦ by fin_cases s <;> rfl)
  have h1 := hu 1 ![coordVec U i x, coordVec U h x, coordVec U k x, coordVec U l x]
    (fun s ↦ by fin_cases s <;> rfl)
  have h2 := hu 2 ![coordVec U i x, coordVec U j x, coordVec U h x, coordVec U l x]
    (fun s ↦ by fin_cases s <;> rfl)
  have h3 := hu 3 ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U h x]
    (fun s ↦ by fin_cases s <;> rfl)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3]

/-- `(U, metric54 U)` is globally Chaki `R`-pseudosymmetric with `1`-form `phi54 U`. -/
theorem isChakiPseudosymmetricWith_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsChakiPseudosymmetricWith (lc54 U) 3
      (paperRiemann04CovForm (metric54 U) (lc54 U)) (phi54 U) := by
  rw [isChakiPseudosymmetricWith_iff]
  intro x
  rw [isChakiPseudosymmetricAt_iff, isWeaklyTSymmetricIIIAt_iff]
  intro X w
  let Rml := toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)
  let L₁ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    { toFun := fun Z ↦ toMultilinear 𝓘(ℝ, Eucl 4) U 3
        (covFormConnOfCov 𝓘(ℝ, Eucl 4) U (lc54 U) 3
          (paperRiemann04CovForm (metric54 U) (lc54 U)) x Z)
      map_add' := fun Z₁ Z₂ ↦ by
        ext u; rw [toMultilinear_apply, map_add, evalCov_add, _root_.add_apply,
          toMultilinear_apply, toMultilinear_apply]
      map_smul' := fun c Z ↦ by
        ext u; rw [toMultilinear_apply, map_smul, evalCov_smul, RingHom.id_apply, _root_.smul_apply,
          smul_eq_mul, toMultilinear_apply] }
  let L₂ : TangentSpace 𝓘(ℝ, Eucl 4) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    { toFun := fun Z ↦ evalOneForm ((2 : ℝ) • phi54 U) x Z • Rml -
        covectorActML (oneFormToCovForm (phi54 U) x).toLinearMap Z Rml
      map_add' := fun Z₁ Z₂ ↦ by
        have h1 : evalOneForm ((2 : ℝ) • phi54 U) x (Z₁ + Z₂) =
            evalOneForm ((2 : ℝ) • phi54 U) x Z₁ + evalOneForm ((2 : ℝ) • phi54 U) x Z₂ := by
          simp only [evalOneForm_def, ← oneFormToCovForm_apply, map_add]
        have h2 : (oneFormToCovForm (phi54 U) x).toLinearMap.smulRight (Z₁ + Z₂) =
            (oneFormToCovForm (phi54 U) x).toLinearMap.smulRight Z₁ +
            (oneFormToCovForm (phi54 U) x).toLinearMap.smulRight Z₂ := by
          ext v; simp [smul_add]
        rw [covectorActML_def, covectorActML_def, covectorActML_def, h1, h2, add_smul,
          endoActML_add_left]; module
      map_smul' := fun c Z ↦ by
        have h1 : evalOneForm ((2 : ℝ) • phi54 U) x (c • Z) =
            c * evalOneForm ((2 : ℝ) • phi54 U) x Z := by
          simp only [evalOneForm_def, ← oneFormToCovForm_apply, map_smul, smul_eq_mul]
        have h2 : (oneFormToCovForm (phi54 U) x).toLinearMap.smulRight (c • Z) =
            c • (oneFormToCovForm (phi54 U) x).toLinearMap.smulRight Z := by
          ext v; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]; rw [smul_comm]
        rw [covectorActML_def, covectorActML_def, h1, h2, mul_smul, endoActML_smul_left]
        simp only [RingHom.id_apply]; module }
  have hphi (u : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      (oneFormToCovForm (phi54 U) x).toLinearMap u = evalOneForm (phi54 U) x u := by
    rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def]
  have hL : L₁ = L₂ := linearMap_ext_coordVec U fun h ↦
    multilinearMap_fin4_ext_coordVec U fun i j k l ↦ by
      simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, _root_.sub_apply, _root_.smul_apply,
        smul_eq_mul]
      rw [toMultilinear_apply, ← covDeriv0k_def, covDeriv0k_paperRiemann04_54, evalOneForm_smul,
        covectorActML_fin4_coordVec, hphi, hphi, hphi, hphi]
      simp only [Rml, toMultilinear_apply, evalCov_paperRiemann04CovForm, paperRiemann04_54_kd,
        Finset.sum_add_distrib]
      simp_rw [sum_christoffel54_mul, coordDeriv_R54comp, evalOneForm_phi54_kd, R54comp]
      exact chaki_R54_alg (Real.exp (x.1 0)) (exp_add_one_ne_zero (x.1 0)) h i j k l
  have hev := DFunLike.congr_fun (DFunLike.congr_fun hL X) w
  change toMultilinear 𝓘(ℝ, Eucl 4) U 3
        (covFormConnOfCov 𝓘(ℝ, Eucl 4) U (lc54 U) 3
          (paperRiemann04CovForm (metric54 U) (lc54 U)) x X) w =
      (evalOneForm ((2 : ℝ) • phi54 U) x X • Rml -
        covectorActML (oneFormToCovForm (phi54 U) x).toLinearMap X Rml) w at hev
  rwa [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, toMultilinear_apply,
    toMultilinear_apply, ← covDeriv0k_def] at hev

/-- `(U, metric54 U)` is a Chaki `R`-pseudosymmetric manifold. -/
theorem isChakiPseudosymmetric_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsChakiPseudosymmetric (lc54 U) 3 (paperRiemann04CovForm (metric54 U) (lc54 U)) :=
  (isChakiPseudosymmetric_iff _ _ _).mpr
    ⟨phi54 U, fun x _ ↦ (isChakiPseudosymmetricWith_iff _ _ _ _).mp
      (isChakiPseudosymmetricWith_54 U) x⟩

private theorem assocJ_phi54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    assocJ (lc54 U) (phi54 U) x (coordVec U i x) (coordVec U j x) =
      (Real.exp (x.1 0) / (4 * (1 + Real.exp (x.1 0)) ^ 2)) *
        (Real.exp (x.1 0) * kd i j + (2 - Real.exp (x.1 0)) * kd i 0 * kd j 0) := by
  have ht1 := exp_add_one_ne_zero (x.1 0)
  rw [assocJ_apply, evalOneForm_phi54_kd, evalOneForm_phi54_kd]
  have hcov :
      covDeriv0k (lc54 U) 0 (oneFormToCovForm (phi54 U)) x (coordVec U i x) ![coordVec U j x] =
        coordDeriv (fun z ↦ -(Real.exp (z 0) / (2 * (Real.exp (z 0) + 1))) * kd j 0) i x.1 -
          ∑ m : Fin 4, coordChristoffel G54 G54inv x.1 i j m *
            (-(Real.exp (x.1 0) / (2 * (Real.exp (x.1 0) + 1))) * kd m 0) := by
    have hphi : phi54 U = coordOneForm U
        (fun z a ↦ -(Real.exp (z 0) / (2 * (Real.exp (z 0) + 1))) * kd a 0) fun a ↦ by
          exact (((contDiff_exp0.div (contDiff_const.mul (contDiff_exp0.add contDiff_const))
            fun z ↦ mul_ne_zero two_ne_zero (exp_add_one_ne_zero (z 0))).neg).mul
            contDiff_const).contDiffOn := by
      rw [phi54]; congr 1; funext z a; by_cases h : a = 0 <;> simp [kd, h]
    rw [hphi, lc54_def]
    exact covDeriv0k_coordOneForm U G54 G54inv (contDiffOn_G54 U)
      (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) _ _ x i j
  have hd :
      coordDeriv (fun z ↦ -(Real.exp (z 0) / (2 * (Real.exp (z 0) + 1))) * kd j 0) i x.1 =
        -(Real.exp (x.1 0) / (2 * (Real.exp (x.1 0) + 1) ^ 2)) * kd j 0 * kd i 0 := by
    refine coordDeriv_comp_coord0
      (h := fun s ↦ -(Real.exp s / (2 * (Real.exp s + 1))) * kd j 0)
      (funext fun z ↦ rfl) ?_ i
    refine ((((Real.hasDerivAt_exp (x.1 0)).div
      (((Real.hasDerivAt_exp (x.1 0)).add_const 1).const_mul 2)
      (mul_ne_zero two_ne_zero ht1)).neg).mul_const (kd j 0)).congr_deriv ?_
    field_simp [ht1]; ring
  rw [hcov, hd, sum_christoffel54_mul]
  simp only [kd_00]
  field_simp [ht1]; ring

/-- Closed-form matrix components of `H = φ ⊗ φ - ∇φ` on coordinate basis vectors. -/
theorem assocJ_phi54_coordVec (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    assocJ (lc54 U) (phi54 U) x (coordVec U i x) (coordVec U j x) =
      if i = j then
        if i = 0 then Real.exp (x.1 0) / (2 * (1 + Real.exp (x.1 0)) ^ 2)
        else Real.exp (2 * x.1 0) / (4 * (1 + Real.exp (x.1 0)) ^ 2)
      else 0 := by
  rw [assocJ_phi54_kd, show Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 by
    rw [two_mul, Real.exp_add, sq]]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi; simp [kd]; field_simp [one_add_exp_ne_zero (x.1 0)]; ring
    · simp [kd, hi]; ring
  · simp only [hij, ↓reduceIte, kd_of_ne hij, mul_zero, zero_add]
    rcases kd_cases_zero i with ⟨rfl, hi1, -⟩ | ⟨hi, hi0, -⟩
    · simp [hi1, kd_of_ne (Ne.symm hij)]
    · simp [hi0]

/-- At every point `x : U`, `H_x` is not proportional to the Ricci tensor `S_x`. -/
theorem assocJ_phi54_ne_smul_ricci (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (c : ℝ) :
    assocJ (lc54 U) (phi54 U) x ≠ c • paperRicci (lc54 U) x := by
  intro heq
  have h0 := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) ↦
    B (coordVec U 0 x) (coordVec U 0 x)) heq
  have h1 := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) ↦
    B (coordVec U 1 x) (coordVec U 1 x)) heq
  simp only [LinearMap.smul_apply, smul_eq_mul, assocJ_phi54_coordVec, paperRicci_54_coordVec,
    ↓reduceIte, Fin.reduceEq, show Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 by
      rw [two_mul, Real.exp_add, sq]] at h0 h1
  have ht1 := one_add_exp_ne_zero (x.1 0)
  have hbad : (Real.exp (x.1 0) + 3) * Real.exp (x.1 0) = 0 := by
    have h0' : 3 * c * (1 + Real.exp (x.1 0)) = 2 * Real.exp (x.1 0) := by
      field_simp [ht1] at h0; linarith
    have h1' : c * (2 * Real.exp (x.1 0) + 3) = Real.exp (x.1 0) := by
      field_simp [ht1] at h1; linarith
    linear_combination 3 * (1 + Real.exp (x.1 0)) * h1' -
      (2 * Real.exp (x.1 0) + 3) * h0'
  have hpos : 0 < (Real.exp (x.1 0) + 3) * Real.exp (x.1 0) :=
    mul_pos (add_pos (Real.exp_pos _) (by norm_num)) (Real.exp_pos _)
  linarith

/-- On any nonempty open set `U`, `H = φ ⊗ φ - ∇φ` is not globally proportional to `S`. -/
theorem not_exists_assocJ_phi54_eq_smul_ricci (U : TopologicalSpace.Opens (Eucl 4))
    (hU : U.1.Nonempty) :
    ¬ ∃ L : U → ℝ, ∀ x : U, assocJ (lc54 U) (phi54 U) x = L x • paperRicci (lc54 U) x := by
  rintro ⟨L, hL⟩
  rcases hU with ⟨x₀, hx₀⟩
  exact assocJ_phi54_ne_smul_ricci U ⟨x₀, hx₀⟩ (L ⟨x₀, hx₀⟩) (hL ⟨x₀, hx₀⟩)

/-- Exact characterization of when `H_x = c • g_x`: this occurs iff `x₀ = 0` and `c = 1 / 16`. -/
theorem assocJ_phi54_eq_smul_metric_iff (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (c : ℝ) :
    assocJ (lc54 U) (phi54 U) x = c • (metric54 U x).toBilinForm ↔
      x.1 0 = 0 ∧ c = 1 / 16 := by
  constructor
  · intro heq
    have h0 := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) ↦
      B (coordVec U 0 x) (coordVec U 0 x)) heq
    have h1 := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) ↦
      B (coordVec U 1 x) (coordVec U 1 x)) heq
    simp only [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply,
      assocJ_phi54_coordVec, metric54_kd, g54d, kd, ↓reduceIte, Fin.reduceEq,
      show Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 by
        rw [two_mul, Real.exp_add, sq]] at h0 h1
    have ht := (Real.exp_pos (x.1 0)).ne'
    have ht1 := one_add_exp_ne_zero (x.1 0)
    have h1' : 4 * c * (1 + Real.exp (x.1 0)) ^ 2 = Real.exp (x.1 0) := by
      field_simp [ht1] at h1
      exact mul_left_cancel₀ ht (by linear_combination -h1)
    have h0' : 2 * c * (1 + Real.exp (x.1 0)) ^ 3 = Real.exp (x.1 0) := by
      field_simp [ht1] at h0; linear_combination -h0
    have hexp1 : Real.exp (x.1 0) = 1 := by
      have hm : Real.exp (x.1 0) * (1 - Real.exp (x.1 0)) = 0 := by
        linear_combination (1 + Real.exp (x.1 0)) * h1' - 2 * h0'
      have h1e : 1 - Real.exp (x.1 0) = 0 := (mul_eq_zero.mp hm).resolve_left ht
      linarith
    have hx0 : x.1 0 = 0 := (Real.exp_eq_one_iff (x.1 0)).mp hexp1
    refine ⟨hx0, ?_⟩
    rw [hexp1] at h1'
    linarith
  · rintro ⟨hx0, rfl⟩
    refine bilinForm_ext_coordVec U fun i j ↦ ?_
    change assocJ (lc54 U) (phi54 U) x (coordVec U i x) (coordVec U j x) =
      (1 / 16 : ℝ) * metric54 U x (coordVec U i x) (coordVec U j x)
    rw [assocJ_phi54_coordVec, metric54_kd, g54d, hx0, mul_zero, Real.exp_zero]
    by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [kd, hi] <;> norm_num
    · simp [kd, hij]

/-- At every point `x : U` with `x₀ ≠ 0`, `H_x` is not proportional to `g_x`. -/
theorem assocJ_phi54_ne_smul_metric_of_ne_zero (U : TopologicalSpace.Opens (Eucl 4))
    {x : U} (hx0 : x.1 0 ≠ 0) (c : ℝ) :
    assocJ (lc54 U) (phi54 U) x ≠ c • (metric54 U x).toBilinForm := by
  intro heq
  exact hx0 ((assocJ_phi54_eq_smul_metric_iff U x c).mp heq).1

/-- On any nonempty open set `U`, `H = φ ⊗ φ - ∇φ` is not globally proportional to `g` (so
Corollary 4.4's hypotheses do not hold). -/
theorem not_exists_assocJ_phi54_eq_smul_metric (U : TopologicalSpace.Opens (Eucl 4))
    (hU : U.1.Nonempty) :
    ¬ ∃ L : U → ℝ, ∀ x : U, assocJ (lc54 U) (phi54 U) x = L x • (metric54 U x).toBilinForm := by
  rintro ⟨L, hL⟩
  rcases hU with ⟨x₀, hx₀⟩
  have hex : ∃ y : U, y.1 0 ≠ 0 := by
    by_cases h0 : x₀ 0 = 0
    · have hcont : Continuous (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : (fun t : ℝ ↦ x₀ + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ⁻¹' U.1 ∈
          𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using U.2.mem_nhds hx₀)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      have hmem : x₀ + (r / 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ U.1 :=
        hball (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
          linarith)
      refine ⟨⟨_, hmem⟩, ?_⟩
      change (x₀ + (r / 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 ≠ 0
      simp [h0, (by linarith : r / 2 ≠ 0)]
    · exact ⟨⟨x₀, hx₀⟩, h0⟩
  rcases hex with ⟨y, hy⟩
  exact assocJ_phi54_ne_smul_metric_of_ne_zero U hy (L y) (hL y)

/-! ### 5. Kulkarni–Nomizu Decompositions `D₁`, `D₂` and Pseudosymmetry via Corollary 4.6 -/

/-- First auxiliary symmetric bilinear form `D₁ = (1 / (4(1 + e^{x₀})²)) g - H`. -/
def D1_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
  (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) • (metric54 U x).toBilinForm -
    assocJ (lc54 U) (phi54 U) x

/-- Definitional formula for `D1_54`. -/
theorem D1_54_def (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    D1_54 U x =
      (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) • (metric54 U x).toBilinForm -
        assocJ (lc54 U) (phi54 U) x := by rfl

/-- Second auxiliary symmetric bilinear form `D₂ = S - H`. -/
def D2_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
  paperRicci (lc54 U) x - assocJ (lc54 U) (phi54 U) x

/-- Definitional formula for `D2_54`. -/
theorem D2_54_def (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    D2_54 U x = paperRicci (lc54 U) x - assocJ (lc54 U) (phi54 U) x := by rfl

private theorem D1_54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    D1_54 U x (coordVec U i x) (coordVec U j x) =
      ((1 - Real.exp (x.1 0)) / (4 * (1 + Real.exp (x.1 0)) ^ 2)) *
        w54 (Real.exp (x.1 0)) i * kd i j := by
  have ht1 := one_add_exp_ne_zero (x.1 0)
  change (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) * metric54 U x (coordVec U i x) (coordVec U j x) -
    assocJ (lc54 U) (phi54 U) x (coordVec U i x) (coordVec U j x) = _
  rw [metric54_kd, assocJ_phi54_kd, g54d, w54]
  by_cases hij : i = j
  · subst hij
    rcases kd_cases_zero i with ⟨-, hi1, -⟩ | ⟨-, hi0, -⟩
    · simp only [kd_self, hi1, mul_one]; field_simp [ht1]; ring
    · simp only [kd_self, hi0, mul_one, mul_zero, add_zero]; field_simp [ht1]
  · simp only [kd_of_ne hij, mul_zero, zero_add]
    rcases kd_cases_zero i with ⟨rfl, hi1, -⟩ | ⟨hi, hi0, -⟩
    · simp [hi1, kd_of_ne (Ne.symm hij)]
    · simp [hi0]

private theorem D2_54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    D2_54 U x (coordVec U i x) (coordVec U j x) =
      ((3 + Real.exp (x.1 0)) / (4 * (1 + Real.exp (x.1 0)) ^ 2)) *
        w54 (Real.exp (x.1 0)) i * kd i j := by
  have ht1 := one_add_exp_ne_zero (x.1 0)
  change paperRicci (lc54 U) x (coordVec U i x) (coordVec U j x) -
    assocJ (lc54 U) (phi54 U) x (coordVec U i x) (coordVec U j x) = _
  rw [paperRicci_54_kd, assocJ_phi54_kd, s54d, w54]
  by_cases hij : i = j
  · subst hij
    rcases kd_cases_zero i with ⟨-, hi1, -⟩ | ⟨-, hi0, -⟩
    · simp only [kd_self, hi1, mul_one]; field_simp [ht1]; ring
    · simp only [kd_self, hi0, mul_one, mul_zero, add_zero, sub_zero]
      field_simp [ht1]; ring
  · simp only [kd_of_ne hij, mul_zero, zero_add]
    rcases kd_cases_zero i with ⟨rfl, hi1, -⟩ | ⟨hi, hi0, -⟩
    · simp [hi1, kd_of_ne (Ne.symm hij)]
    · simp [hi0]

/-- On `{x ∈ U | x₀ ≠ 0}`, `R = (2(e^{x₀}+1)³ / (e^{x₀}-1)²) D₁ ∧ D₁`. -/
theorem paperRiemann04_eq_kulkarni_D1_54 (U : TopologicalSpace.Opens (Eucl 4))
    {x : U} (hx0 : x.1 0 ≠ 0) :
    paperRiemann04 (metric54 U) (lc54 U) x =
      (2 * (Real.exp (x.1 0) + 1) ^ 3 / (Real.exp (x.1 0) - 1) ^ 2) •
        quadToML (kulkarniNomizu (D1_54 U x) (D1_54 U x)) := by
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have hne : Real.exp (x.1 0) - 1 ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.exp_eq_one_iff (x.1 0)).mp hx0)
  have ht1 := one_add_exp_ne_zero (x.1 0)
  simp only [paperRiemann04_54_kd, _root_.smul_apply, quadToML_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, kulkarniNomizu_apply, D1_54_kd, R54num, w54]
  field_simp [hne, ht1]; ring

/-- Everywhere on `U`, `R = (2(e^{x₀}+1)³ / (3 + e^{x₀})²) D₂ ∧ D₂`. -/
theorem paperRiemann04_eq_kulkarni_D2_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    paperRiemann04 (metric54 U) (lc54 U) x =
      (2 * (Real.exp (x.1 0) + 1) ^ 3 / (3 + Real.exp (x.1 0)) ^ 2) •
        quadToML (kulkarniNomizu (D2_54 U x) (D2_54 U x)) := by
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have h3t : 3 + Real.exp (x.1 0) ≠ 0 := (add_pos (by norm_num) (Real.exp_pos _)).ne'
  have ht1 := one_add_exp_ne_zero (x.1 0)
  simp only [paperRiemann04_54_kd, _root_.smul_apply, quadToML_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, kulkarniNomizu_apply, D2_54_kd, R54num, w54]
  field_simp [h3t, ht1]; ring

/-- Global curvature derivation equality `R · R = Q(S, R)` on `U`, deduced from Corollary 4.6
(`chakiBPseudosymmetric_isRicciGenPseudosymmetric_of_kulkarniNomizu_sub`). -/
theorem curvatureActML_eq_ricciTachibanaML_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    curvatureActML (paperRiemann (lc54 U) x) (paperRiemann04 (metric54 U) (lc54 U) x) =
      tachibanaML (paperRicci (lc54 U) x) (paperRiemann04 (metric54 U) (lc54 U) x) := by
  have hcov := isLeviCivitaConnection_lc54 U
  have hB : IsGenCurvTensor (metric54 U) (paperRiemann (lc54 U)) :=
    isGenCurvTensor_paperRiemann (metric54 U) (lc54 U) hcov
  have hlow (y : U) :
      lower13 (metric54 U) (paperRiemann (lc54 U)) y = paperRiemann04 (metric54 U) (lc54 U) y := by
    ext w; simp only [lower13_apply, paperRiemann04_apply]
  have hcov_eq :
      (fun y : U ↦ mlToCovForm 3 (lower13 (metric54 U) (paperRiemann (lc54 U)) y)) =
        paperRiemann04CovForm (metric54 U) (lc54 U) := by
    funext y; refine covForm_ext 𝓘(ℝ, Eucl 4) U 3 fun w ↦ ?_
    simp only [evalCov_mlToCovForm, evalCov_paperRiemann04CovForm, hlow]
  have hBsm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 3
      (fun y : U ↦ mlToCovForm 3 (lower13 (metric54 U) (paperRiemann (lc54 U)) y)) := by
    simpa only [hcov_eq] using smoothCovForm_paperRiemann04CovForm (metric54 U) (lc54 U)
  have hchaki : IsChakiPseudosymmetricWith (lc54 U) 3
      (fun y : U ↦ mlToCovForm 3 (lower13 (metric54 U) (paperRiemann (lc54 U)) y)) (phi54 U) := by
    simpa only [hcov_eq] using isChakiPseudosymmetricWith_54 U
  have hB_eq : ∀ y : U, lower13 (metric54 U) (paperRiemann (lc54 U)) y =
      (2 * (Real.exp (y.1 0) + 1) ^ 3 / (3 + Real.exp (y.1 0)) ^ 2) •
        quadToML (kulkarniNomizu ((1 : ℝ) • paperRicci (lc54 U) y - assocJ (lc54 U) (phi54 U) y)
          ((1 : ℝ) • paperRicci (lc54 U) y - assocJ (lc54 U) (phi54 U) y)) := by
    intro y
    have hD2 : (1 : ℝ) • paperRicci (lc54 U) y - assocJ (lc54 U) (phi54 U) y = D2_54 U y := by
      simp only [one_smul, D2_54_def]
    simp only [hlow y, hD2]
    exact paperRiemann04_eq_kulkarni_D2_54 U y
  have hcor := chakiBPseudosymmetric_isRicciGenPseudosymmetric_of_kulkarniNomizu_sub
    (metric54 U) (lc54 U) hcov (B := paperRiemann (lc54 U)) hB hBsm hchaki (isClosed_phi54 U)
    (fun y ↦ 2 * (Real.exp (y.1 0) + 1) ^ 3 / (3 + Real.exp (y.1 0)) ^ 2) (fun _ ↦ 1) hB_eq
  ext X Y w
  have hXY := hcor.1 x X Y
  simp only [one_smul, hlow] at hXY
  rw [hXY]

/-- Global curvature derivation equality `R · R = (1 / (4(1 + e^{x₀})²)) Q(g, R)` on `U`. -/
theorem curvatureActML_eq_tachibanaML_54 (U : TopologicalSpace.Opens (Eucl 4)) (x : U) :
    curvatureActML (paperRiemann (lc54 U) x) (paperRiemann04 (metric54 U) (lc54 U) x) =
      (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) •
        tachibanaML (metric54 U x).toBilinForm (paperRiemann04 (metric54 U) (lc54 U) x) := by
  have hmaster (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      curvatureActML (paperRiemann (lc54 U) x) (paperRiemann04 (metric54 U) (lc54 U) x) X Y w =
        tachibanaML (assocJ (lc54 U) (phi54 U) x)
          (paperRiemann04 (metric54 U) (lc54 U) x) X Y w := by
    have hm := master_curvatureAct_chakiPseudosymmetric (metric54 U) (lc54 U)
      (isLeviCivitaConnection_lc54 U)
      (smoothCovForm_paperRiemann04CovForm (metric54 U) (lc54 U))
      (isChakiPseudosymmetricWith_54 U) x X Y w
    have hcl := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero (phi54 U)).mp
      (isClosed_phi54 U) x
    rw [hcl, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, zero_mul, zero_add] at hm
    have hml :
        toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x) =
          paperRiemann04 (metric54 U) (lc54 U) x := by
      ext u; rw [toMultilinear_apply, evalCov_paperRiemann04CovForm]
    rwa [hml] at hm
  ext X Y w
  rw [Pi.smul_apply, Pi.smul_apply, _root_.smul_apply, hmaster X Y w]
  by_cases hx0 : x.1 0 = 0
  · have hH : assocJ (lc54 U) (phi54 U) x = (1 / 16 : ℝ) • (metric54 U x).toBilinForm :=
      (assocJ_phi54_eq_smul_metric_iff U x (1 / 16)).mpr ⟨hx0, rfl⟩
    rw [hH, tachibanaML_smul_left, _root_.smul_apply, hx0, Real.exp_zero]
    norm_num
  · let D₁ := D1_54 U x
    have hDsymm : D₁.IsSymm := ⟨fun u v ↦ by
      have hJsymm := (isClosed_iff_forall_isSymm_assocJ (lc54 U)
        (isLeviCivitaConnection_lc54 U).torsion (phi54 U)).mp (isClosed_phi54 U) x
      simp only [D₁, D1_54_def, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply, (metric54 U).apply_comm x u v, hJsymm.eq u v]⟩
    have hQ0 : tachibanaML D₁ (paperRiemann04 (metric54 U) (lc54 U) x) X Y = 0 := by
      rw [paperRiemann04_eq_kulkarni_D1_54 U hx0, tachibanaML_smul_right,
        tachibanaML_kulkarniNomizu_self hDsymm, smul_zero]
    rw [show D₁ = (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) • (metric54 U x).toBilinForm -
        assocJ (lc54 U) (phi54 U) x from rfl,
      tachibanaML_sub_left, tachibanaML_smul_left, sub_eq_zero] at hQ0
    rw [← hQ0, _root_.smul_apply]

private theorem tachibanaML_fin4_coordVec {U : TopologicalSpace.Opens (Eucl 4)} {x : U}
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ)
    (a b i j k l : Fin 4) :
    tachibanaML A T (coordVec U a x) (coordVec U b x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      -(A (coordVec U b x) (coordVec U i x) *
          T ![coordVec U a x, coordVec U j x, coordVec U k x, coordVec U l x] -
        A (coordVec U a x) (coordVec U i x) *
          T ![coordVec U b x, coordVec U j x, coordVec U k x, coordVec U l x] +
        (A (coordVec U b x) (coordVec U j x) *
          T ![coordVec U i x, coordVec U a x, coordVec U k x, coordVec U l x] -
        A (coordVec U a x) (coordVec U j x) *
          T ![coordVec U i x, coordVec U b x, coordVec U k x, coordVec U l x]) +
        (A (coordVec U b x) (coordVec U k x) *
          T ![coordVec U i x, coordVec U j x, coordVec U a x, coordVec U l x] -
        A (coordVec U a x) (coordVec U k x) *
          T ![coordVec U i x, coordVec U j x, coordVec U b x, coordVec U l x]) +
        (A (coordVec U b x) (coordVec U l x) *
          T ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U a x] -
        A (coordVec U a x) (coordVec U l x) *
          T ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U b x])) := by
  have hvec : ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      fun s ↦ coordVec U (![i, j, k, l] s) x := by ext s; fin_cases s <;> rfl
  rw [hvec, tachibanaML_coordVec, Fin.sum_univ_four]
  have hu (r c : Fin 4) (v : Fin 4 → Fin 4)
      (hv : ∀ s, Function.update ![i, j, k, l] r c s = v s) :
      (fun s ↦ coordVec U (Function.update ![i, j, k, l] r c s) x) =
        ![coordVec U (v 0) x, coordVec U (v 1) x, coordVec U (v 2) x, coordVec U (v 3) x] := by
    ext s; fin_cases s <;> simp [hv]
  have h0 (c : Fin 4) := hu 0 c ![c, j, k, l] (fun s ↦ by fin_cases s <;> rfl)
  have h1 (c : Fin 4) := hu 1 c ![i, c, k, l] (fun s ↦ by fin_cases s <;> rfl)
  have h2 (c : Fin 4) := hu 2 c ![i, j, c, l] (fun s ↦ by fin_cases s <;> rfl)
  have h3 (c : Fin 4) := hu 3 c ![i, j, k, c] (fun s ↦ by fin_cases s <;> rfl)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2, h3]

/-- Every point of `U` belongs to the Deszcz locus `U_R`. -/
theorem deszczLocus_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    DeszczLocus (metric54 U) (paperRiemann04 (metric54 U) (lc54 U)) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [mem_deszczLocus_iff]
  refine ⟨coordVec U 0 x, coordVec U 1 x, fun h0 ↦ ?_⟩
  have hv := DFunLike.congr_fun h0
    ![coordVec U 0 x, coordVec U 2 x, coordVec U 1 x, coordVec U 2 x]
  rw [tachibanaML_fin4_coordVec, _root_.zero_apply] at hv
  simp only [ContinuousLinearMap.toBilinForm_apply, metric54_kd, paperRiemann04_54_kd,
    R54num, g54d, w54, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hv
  have hpos : 0 < Real.exp (x.1 0) ^ 3 / (4 * (Real.exp (x.1 0) + 1)) :=
    div_pos (pow_pos (Real.exp_pos _) 3) (mul_pos (by norm_num) (exp_add_one_pos _))
  have ht1 := exp_add_one_ne_zero (x.1 0)
  have hval : -(Real.exp (x.1 0) ^ 3 / (4 * (Real.exp (x.1 0) + 1))) = 0 := by
    norm_num at hv; field_simp [ht1] at hv ⊢; linear_combination hv
  linarith

/-- Every point of `U` belongs to the Ricci-generalized pseudosymmetry locus `U_G`. -/
theorem ricciGenLocus_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    RicciGenLocus (lc54 U) (paperRiemann04 (metric54 U) (lc54 U)) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rcases (mem_deszczLocus_iff _ _ _).mp (deszczLocus_54 U ▸ Set.mem_univ x) with ⟨X, Y, hne⟩
  refine (mem_ricciGenLocus_iff _ _ _).mpr ⟨X, Y, ?_⟩
  have heq :
      tachibanaML (paperRicci (lc54 U) x) (paperRiemann04 (metric54 U) (lc54 U) x) X Y =
        (1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) •
          tachibanaML (metric54 U x).toBilinForm (paperRiemann04 (metric54 U) (lc54 U) x) X Y :=
    (congrArg (fun M ↦ M Y) (congrFun (curvatureActML_eq_ricciTachibanaML_54 U x) X)).symm.trans
      (congrArg (fun M ↦ M Y) (congrFun (curvatureActML_eq_tachibanaML_54 U x) X))
  rw [heq]
  exact smul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (one_add_exp_ne_zero (x.1 0))))) hne

/-- `(U, metric54 U)` is Deszcz pseudosymmetric with function `1 / (4 (1 + e^{x₀})²)`. -/
theorem isDeszczPseudosymmetricWith_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsDeszczPseudosymmetricWith (metric54 U) (lc54 U) (paperRiemann04 (metric54 U) (lc54 U))
      (fun x ↦ 1 / (4 * (1 + Real.exp (x.1 0)) ^ 2)) :=
  (isDeszczPseudosymmetricWith_iff _ _ _ _).mpr fun x _ X Y ↦
    congrArg (fun f ↦ f Y) (congrFun (curvatureActML_eq_tachibanaML_54 U x) X)

/-- `(U, metric54 U)` is Deszcz pseudosymmetric. -/
theorem isDeszczPseudosymmetric_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsDeszczPseudosymmetric (metric54 U) (lc54 U) (paperRiemann04 (metric54 U) (lc54 U)) :=
  (isDeszczPseudosymmetric_iff _ _ _).mpr
    ⟨_, (isDeszczPseudosymmetricWith_iff _ _ _ _).mp (isDeszczPseudosymmetricWith_54 U)⟩

/-- `(U, metric54 U)` is Ricci-generalized pseudosymmetric with function `1`. -/
theorem isRicciGenPseudosymmetricWith_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsRicciGenPseudosymmetricWith (lc54 U) (paperRiemann04 (metric54 U) (lc54 U)) (fun _ ↦ 1) :=
  (isRicciGenPseudosymmetricWith_iff _ _ _).mpr fun x _ X Y ↦ by
    rw [one_smul]
    exact congrArg (fun f ↦ f Y) (congrFun (curvatureActML_eq_ricciTachibanaML_54 U x) X)

/-- `(U, metric54 U)` is Ricci-generalized pseudosymmetric. -/
theorem isRicciGenPseudosymmetric_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    IsRicciGenPseudosymmetric (lc54 U) (paperRiemann04 (metric54 U) (lc54 U)) :=
  (isRicciGenPseudosymmetric_iff _ _).mpr
    ⟨_, (isRicciGenPseudosymmetricWith_iff _ _ _).mp (isRicciGenPseudosymmetricWith_54 U)⟩

/-- On any nonempty open set `U`, `(U, metric54 U)` is not curvature semisymmetric (`R · R ≠ 0`). -/
theorem not_isTSemisymmetric_54 (U : TopologicalSpace.Opens (Eucl 4)) (hU : U.1.Nonempty) :
    ¬ IsTSemisymmetric (lc54 U) (paperRiemann04 (metric54 U) (lc54 U)) := by
  rw [isTSemisymmetric_iff]; intro h0; rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  rcases (mem_deszczLocus_iff _ _ _).mp (deszczLocus_54 U ▸ Set.mem_univ x) with ⟨X, Y, hne⟩
  have hR := congrArg (fun f ↦ f Y) (congrFun (curvatureActML_eq_tachibanaML_54 U x) X)
  rw [h0 x X Y] at hR
  exact hne ((smul_eq_zero.mp hR.symm).resolve_left (div_ne_zero one_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (one_add_exp_ne_zero (x.1 0))))))

/-- Verification of Theorem 4.1 linear-dependence conclusions for Example 5.4:
`(-2 dφ ⊗ R + Q(H, R))` is pointwise linearly dependent with both `Q(g, R)` and `Q(S, R)`. -/
theorem main3_linearlyDependent_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    (∀ x : U, LinearlyDependentPair
      ((-(2 : ℝ)) • twoFormTensorProd (mextDeriv (phi54 U).1 x)
          (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)) +
        tachibanaTensor (assocJ (lc54 U) (phi54 U) x)
          (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)))
      (tachibanaTensor (metric54 U x).toBilinForm
        (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)))) ∧
    (∀ x : U, LinearlyDependentPair
      ((-(2 : ℝ)) • twoFormTensorProd (mextDeriv (phi54 U).1 x)
          (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)) +
        tachibanaTensor (assocJ (lc54 U) (phi54 U) x)
          (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)))
      (tachibanaTensor (paperRicci (lc54 U) x)
        (toMultilinear 𝓘(ℝ, Eucl 4) U 3 (paperRiemann04CovForm (metric54 U) (lc54 U) x)))) := by
  have hcov := isLeviCivitaConnection_lc54 U
  have hsm := smoothCovForm_paperRiemann04CovForm (metric54 U) (lc54 U)
  have hch := isChakiPseudosymmetricWith_54 U
  have heq : (fun x : U ↦ toMultilinear 𝓘(ℝ, Eucl 4) U 3
      (paperRiemann04CovForm (metric54 U) (lc54 U) x)) =
      paperRiemann04 (metric54 U) (lc54 U) := by
    funext x; ext w; rw [toMultilinear_apply, evalCov_paperRiemann04CovForm]
  refine ⟨(chakiPseudosymmetric_isDeszczPseudosymmetric_iff
        (metric54 U) (lc54 U) hcov hsm hch).mp (by rw [heq]; exact isDeszczPseudosymmetric_54 U),
    (chakiPseudosymmetric_isRicciGenPseudosymmetric_iff
        (metric54 U) (lc54 U) hcov hsm hch).mp (by rw [heq]; exact isRicciGenPseudosymmetric_54 U)⟩

end Papers.arxiv_1405_2181
