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

public import Papers.arxiv_1405_2181.CoordMetrics
public import Papers.arxiv_1405_2181.MainIdentities

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Example 5.1 (`arXiv:1405.2181v1`)

Formalizes Example 5.1 (`main.tex`, lines 624–718) on any open
subset `U : TopologicalSpace.Opens (Eucl 5)` (with `U₅ = ⊤ = ℝ⁵` as concrete connected witness)
endowed with `g = diag(e^{x⁰}, e^{x⁰ + x⁴}, e^{x⁰}, e^{x⁰}, e^{x⁰})` under standard Lean axioms:
Levi-Civita connection, Christoffel symbols, curvature tensors, Ricci and squared Ricci tensors,
scalar curvature `κ = (7/2) e^{-x⁰}`, Chaki pseudosymmetry, and negations of Deszcz and
Ricci-generalized pseudosymmetry (continued in `Example51Bianchi.lean`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndo_apply)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Domain, Metric, Levi-Civita Connection, and `1`-Form Setup -/

/-- The underlying open connected subset `U₅ = ℝ⁵` for Example 5.1. -/
def U₅ : TopologicalSpace.Opens (Eucl 5) := ⊤

theorem isConnected_U₅ : IsConnected U₅.1 := isConnected_univ

theorem nonempty_U₅ : U₅.1.Nonempty := isConnected_U₅.nonempty

private theorem U₅_def : U₅ = ⊤ := by rfl

theorem mem_U₅ (x : Eucl 5) : x ∈ U₅.1 := by rw [U₅_def]; trivial

/-- Diagonal metric entries `(e^{x⁰}, e^{x⁰ + x⁴}, e^{x⁰}, e^{x⁰}, e^{x⁰})`. -/
def g51Diag (x : Eucl 5) : Fin 5 → ℝ :=
  ![Real.exp (x 0), Real.exp (x 0 + x 4), Real.exp (x 0), Real.exp (x 0), Real.exp (x 0)]

theorem g51Diag_def (x : Eucl 5) :
    g51Diag x =
      ![Real.exp (x 0), Real.exp (x 0 + x 4),
        Real.exp (x 0), Real.exp (x 0), Real.exp (x 0)] := by rfl

/-- Inverse diagonal metric entries `(e^{-x⁰}, e^{-x⁰ - x⁴}, e^{-x⁰}, e^{-x⁰}, e^{-x⁰})`. -/
def g51InvDiag (x : Eucl 5) : Fin 5 → ℝ :=
  ![Real.exp (-x 0), Real.exp (-x 0 - x 4), Real.exp (-x 0), Real.exp (-x 0), Real.exp (-x 0)]

theorem g51InvDiag_def (x : Eucl 5) :
    g51InvDiag x =
      ![Real.exp (-x 0), Real.exp (-x 0 - x 4),
        Real.exp (-x 0), Real.exp (-x 0), Real.exp (-x 0)] := by rfl

/-- Matrix representation `G51` of the Example 5.1 metric. -/
def G51 (x : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (g51Diag x)

theorem G51_def (x : Eucl 5) : G51 x = Matrix.diagonal (g51Diag x) := by rfl

/-- Inverse matrix representation `G51inv` of the Example 5.1 metric. -/
def G51inv (x : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (g51InvDiag x)

theorem G51inv_def (x : Eucl 5) : G51inv x = Matrix.diagonal (g51InvDiag x) := by rfl

private def kd (a b : Fin 5) : ℝ := if a = b then 1 else 0

private theorem kd_symm (a b : Fin 5) : kd a b = kd b a := by simp only [kd, eq_comm]

@[simp]
private theorem kd_self (a : Fin 5) : kd a a = 1 := by simp [kd]

private theorem sum_kd_mul_left (a : Fin 5) (f : Fin 5 → ℝ) :
    ∑ m : Fin 5, kd a m * f m = f a := by simp [kd]

private theorem sum_kd_right_mul (a : Fin 5) (f : Fin 5 → ℝ) :
    ∑ m : Fin 5, kd m a * f m = f a := by simp [kd]

private theorem sum_kd_mul_right (a : Fin 5) (f : Fin 5 → ℝ) :
    ∑ m : Fin 5, f m * kd m a = f a := by simp [kd]

private theorem kd_mul_left (a b : Fin 5) (f : Fin 5 → ℝ) :
    kd a b * f a = kd a b * f b := by by_cases h : a = b <;> simp [kd, h]

private theorem kd_mul_right (a b : Fin 5) (f : Fin 5 → ℝ) :
    kd a b * f b = kd a b * f a := by by_cases h : a = b <;> simp [kd, h]

private theorem mul_kd_left (a b : Fin 5) (f : Fin 5 → ℝ) :
    f a * kd a b = f b * kd a b := by by_cases h : a = b <;> simp [kd, h]

private def d51 (x : Eucl 5) (a : Fin 5) : ℝ := if a = 1 then Real.exp (x 4) else 1

private def d51inv (x : Eucl 5) (a : Fin 5) : ℝ := if a = 1 then Real.exp (-x 4) else 1

private theorem exp_neg_mul_exp (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem d51_mul_d51inv (x : Eucl 5) (a : Fin 5) : d51 x a * d51inv x a = 1 := by
  by_cases ha : a = 1 <;> simp [d51, d51inv, ha, ← Real.exp_add]

private theorem G51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    G51 x a b = Real.exp (x 0) * d51 x a * kd a b := by
  fin_cases a <;> fin_cases b <;> simp [G51, g51Diag, d51, kd, Real.exp_add]

private theorem G51inv_apply_kd (x : Eucl 5) (a b : Fin 5) :
    G51inv x a b = Real.exp (-x 0) * d51inv x a * kd a b := by
  fin_cases a <;> fin_cases b <;>
    simp [G51inv, g51InvDiag, d51inv, kd, ← Real.exp_add, sub_eq_add_neg]

private theorem contDiff_coord (m : Fin 5) : ContDiff ℝ ∞ (fun x : Eucl 5 ↦ x m) :=
  (EuclideanSpace.proj (𝕜 := ℝ) m : Eucl 5 →L[ℝ] ℝ).contDiff

theorem contDiffOn_G51 (U : TopologicalSpace.Opens (Eucl 5)) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x ↦ G51 x i j) U.1 := by
  by_cases hij : i = j
  · subst hij
    have heq : (fun x : Eucl 5 ↦ G51 x i i) =
        fun x ↦ if i = 1 then Real.exp (x 0 + x 4) else Real.exp (x 0) := by
      funext x; fin_cases i <;> simp [G51, g51Diag]
    rw [heq]; split_ifs
    · exact ((contDiff_coord 0).add (contDiff_coord 4)).exp.contDiffOn
    · exact (contDiff_coord 0).exp.contDiffOn
  · have heq : (fun x : Eucl 5 ↦ G51 x i j) = fun _ ↦ 0 := by
      funext x; simp [G51, hij]
    rw [heq]; exact contDiffOn_const

theorem isSymm_G51 (x : Eucl 5) : (G51 x).IsSymm :=
  Matrix.isSymm_diagonal _

theorem mul_G51_G51inv (x : Eucl 5) : G51 x * G51inv x = 1 := by
  rw [G51, G51inv, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    fin_cases i <;> simp [g51Diag, g51InvDiag, ← Real.exp_add]
  · simp [hij]

/-- Nondegenerate semi-Riemannian metric of Example 5.1 on `U`. -/
def metric51 (U : TopologicalSpace.Opens (Eucl 5)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 5)) (M := U) :=
  coordMetric U G51 G51inv (contDiffOn_G51 U) (fun x _ ↦ isSymm_G51 x)
    (fun x _ ↦ mul_G51_G51inv x)

theorem metric51_def (U : TopologicalSpace.Opens (Eucl 5)) :
    metric51 U =
      coordMetric U G51 G51inv (contDiffOn_G51 U) (fun x _ ↦ isSymm_G51 x)
        (fun x _ ↦ mul_G51_G51inv x) := by rfl

/-- Levi-Civita connection of `metric51 U`. -/
def lc51 (U : TopologicalSpace.Opens (Eucl 5)) :
    CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5)
      (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _) :=
  coordLC U G51 G51inv (contDiffOn_G51 U) (fun x _ ↦ isSymm_G51 x)
    (fun x _ ↦ mul_G51_G51inv x)

theorem lc51_def (U : TopologicalSpace.Opens (Eucl 5)) :
    lc51 U =
      coordLC U G51 G51inv (contDiffOn_G51 U) (fun x _ ↦ isSymm_G51 x)
        (fun x _ ↦ mul_G51_G51inv x) := by rfl

instance instContMDiffCovariantDerivativeLc51 {U : TopologicalSpace.Opens (Eucl 5)} :
    ContMDiffCovariantDerivative (lc51 U) ∞ :=
  instContMDiffCovariantDerivativeCoordLC U G51 G51inv (contDiffOn_G51 U)
    (fun x _ ↦ isSymm_G51 x) (fun x _ ↦ mul_G51_G51inv x)

theorem isLeviCivita_lc51 (U : TopologicalSpace.Opens (Eucl 5)) :
    (metric51 U).IsLeviCivitaConnection (lc51 U) := by
  rw [metric51_def, lc51_def]
  exact isLeviCivitaConnection_coordLC U G51 G51inv (contDiffOn_G51 U)
    (fun x _ ↦ isSymm_G51 x) (fun x _ ↦ mul_G51_G51inv x)

/-- Associated `1`-form `φ = (-1/2, 0, 0, 0, 0)` of Example 5.1. -/
def phi51 (U : TopologicalSpace.Opens (Eucl 5)) : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1 :=
  coordOneForm U (fun _ ↦ ![-(1 / 2 : ℝ), 0, 0, 0, 0]) fun i ↦ by
    fin_cases i <;> exact contDiffOn_const

@[simp]
theorem metric51_coordVec (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (i j : Fin 5) :
    metric51 U x (coordVec U i x) (coordVec U j x) = G51 x.1 i j := by
  rw [metric51_def, coordMetric_apply_coordVec]

@[simp]
theorem evalOneForm_phi51 (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (i : Fin 5) :
    evalOneForm (phi51 U) x (coordVec U i x) = if i = 0 then -(1 / 2 : ℝ) else 0 := by
  rw [phi51, evalOneForm_coordOneForm]; fin_cases i <;> simp

private theorem evalOneForm_phi51_kd (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (i : Fin 5) :
    evalOneForm (phi51 U) x (coordVec U i x) = -(1 / 2 : ℝ) * kd i 0 := by
  rw [evalOneForm_phi51]; by_cases hi : i = 0 <;> simp [kd, hi]

private theorem coordDeriv_const_fn (c : ℝ) (i : Fin 5) (x : Eucl 5) :
    coordDeriv (fun _ : Eucl 5 ↦ c) i x = 0 := by
  rw [coordDeriv_def]; simp

theorem isClosed_phi51 (U : TopologicalSpace.Opens (Eucl 5)) : (phi51 U).IsClosed := by
  rw [phi51, isClosed_coordOneForm_iff]
  intro x _ i j
  rw [coordDeriv_const_fn, coordDeriv_const_fn]

/-! ### 2. Partial Derivatives, Christoffel Symbols, Curvature, Ricci, and Scalar -/

private theorem coordDeriv_coord_fn (m i : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y : Eucl 5 ↦ y m) i x = kd m i := by
  have hclm : (fun y : Eucl 5 ↦ y m) = (EuclideanSpace.proj (𝕜 := ℝ) m : Eucl 5 →L[ℝ] ℝ) := rfl
  rw [coordDeriv_def, hclm, ContinuousLinearMap.fderiv]
  change (EuclideanSpace.proj (𝕜 := ℝ) m : Eucl 5 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = _
  simp [kd]

private theorem diffAt_coord (m : Fin 5) (x : Eucl 5) :
    DifferentiableAt ℝ (fun y : Eucl 5 ↦ y m) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) m : Eucl 5 →L[ℝ] ℝ).differentiableAt

private theorem coordDeriv_exp_fn {f : Eucl 5 → ℝ} {x : Eucl 5} (hf : DifferentiableAt ℝ f x)
    (i : Fin 5) :
    coordDeriv (fun y : Eucl 5 ↦ Real.exp (f y)) i x = Real.exp (f x) * coordDeriv f i x := by
  rw [coordDeriv_def, coordDeriv_def]
  have hc := ((Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change (fderiv ℝ (Real.exp ∘ f) x) (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hc]; simp [smul_eq_mul]

private theorem coordDeriv_add_fn {f g : Eucl 5 → ℝ} {i : Fin 5} {x : Eucl 5}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv (fun y ↦ f y + g y) i x = coordDeriv f i x + coordDeriv g i x := by
  rw [coordDeriv_def, coordDeriv_def, coordDeriv_def, fderiv_fun_add hf hg]; rfl

private theorem coordDeriv_const_mul_fn (c : ℝ) {f : Eucl 5 → ℝ} {i : Fin 5} {x : Eucl 5}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv (fun y ↦ c * f y) i x = c * coordDeriv f i x := by
  rw [coordDeriv_def, coordDeriv_def, fderiv_const_mul hf]; rfl

private theorem coordDeriv_exp0 (i : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y : Eucl 5 ↦ Real.exp (y 0)) i x = kd i 0 * Real.exp (x 0) := by
  rw [coordDeriv_exp_fn (diffAt_coord 0 x), coordDeriv_coord_fn, kd_symm, mul_comm]

private theorem coordDeriv_exp4 (i : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y : Eucl 5 ↦ Real.exp (y 4)) i x = kd i 4 * Real.exp (x 4) := by
  rw [coordDeriv_exp_fn (diffAt_coord 4 x), coordDeriv_coord_fn, kd_symm, mul_comm]

private theorem coordDeriv_exp04 (i : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y : Eucl 5 ↦ Real.exp (y 0 + y 4)) i x =
      (kd i 0 + kd i 4) * Real.exp (x 0 + x 4) := by
  have hd : DifferentiableAt ℝ (fun y : Eucl 5 ↦ y 0 + y 4) x :=
    (diffAt_coord 0 x).add (diffAt_coord 4 x)
  rw [coordDeriv_exp_fn hd, coordDeriv_add_fn (diffAt_coord 0 x) (diffAt_coord 4 x),
    coordDeriv_coord_fn, coordDeriv_coord_fn, kd_symm 0 i, kd_symm 4 i, mul_comm]

private theorem coordDeriv_G51 (a b c : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y ↦ G51 y a b) c x = (kd c 0 + kd c 4 * kd a 1) * G51 x a b := by
  have hfun : (fun y ↦ G51 y a b) = fun y ↦
      kd a b * (kd a 1 * Real.exp (y 0 + y 4) + (1 - kd a 1) * Real.exp (y 0)) := by
    funext y; fin_cases a <;> fin_cases b <;> simp [G51, g51Diag, kd]
  have hd04 : DifferentiableAt ℝ (fun y : Eucl 5 ↦ Real.exp (y 0 + y 4)) x :=
    ((diffAt_coord 0 x).add (diffAt_coord 4 x)).exp
  have hd : DifferentiableAt ℝ (fun y : Eucl 5 ↦ kd a 1 * Real.exp (y 0 + y 4)) x :=
    hd04.const_mul _
  have hd2 : DifferentiableAt ℝ (fun y : Eucl 5 ↦ (1 - kd a 1) * Real.exp (y 0)) x :=
    (diffAt_coord 0 x).exp.const_mul _
  have hd12 : DifferentiableAt ℝ (fun y : Eucl 5 ↦
      kd a 1 * Real.exp (y 0 + y 4) + (1 - kd a 1) * Real.exp (y 0)) x := hd.add hd2
  rw [hfun, coordDeriv_const_mul_fn (kd a b) hd12, coordDeriv_add_fn hd hd2,
    coordDeriv_const_mul_fn _ hd04, coordDeriv_const_mul_fn _ (diffAt_coord 0 x).exp,
    coordDeriv_exp04, coordDeriv_exp0, G51_apply_kd]
  by_cases hab : a = b
  · subst hab
    by_cases ha1 : a = 1 <;> simp [d51, kd, ha1, Real.exp_add]
  · simp [kd, hab]

/-- Explicit closed-form Christoffel symbols `Γ^k_{ij}` for Example 5.1. -/
def gamma51 (x : Eucl 5) (i j k : Fin 5) : ℝ :=
  (1 / 2 : ℝ) *
    (kd i 0 * kd j k + kd i 4 * kd j 1 * kd k 1 +
     kd j 0 * kd i k + kd j 4 * kd i 1 * kd k 1 -
     kd k 0 * kd i j * d51 x i - kd k 4 * kd i 1 * kd j 1 * Real.exp (x 4))

theorem gamma51_apply (x : Eucl 5) (i j k : Fin 5) :
    gamma51 x i j k =
      (1 / 2 : ℝ) *
        ((if i = 0 then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) +
         (if i = 4 then (1 : ℝ) else 0) * (if j = 1 then (1 : ℝ) else 0) *
           (if k = 1 then (1 : ℝ) else 0) +
         (if j = 0 then (1 : ℝ) else 0) * (if i = k then (1 : ℝ) else 0) +
         (if j = 4 then (1 : ℝ) else 0) * (if i = 1 then (1 : ℝ) else 0) *
           (if k = 1 then (1 : ℝ) else 0) -
         (if k = 0 then (1 : ℝ) else 0) * (if i = j then (1 : ℝ) else 0) *
           (if i = 1 then Real.exp (x 4) else 1) -
         (if k = 4 then (1 : ℝ) else 0) * (if i = 1 then (1 : ℝ) else 0) *
           (if j = 1 then (1 : ℝ) else 0) * Real.exp (x 4)) := by rfl

theorem coordChristoffel_G51 (x : Eucl 5) (i j k : Fin 5) :
    coordChristoffel G51 G51inv x i j k = gamma51 x i j k := by
  rw [coordChristoffel_def]
  simp_rw [G51inv_apply_kd, coordDeriv_G51, G51_apply_kd, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_kd_mul_left k]
  have h1 : Real.exp (-x 0) * (d51inv x k * ((kd i 0 + kd i 4 * kd j 1) *
      (Real.exp (x 0) * (d51 x j * kd j k)))) =
      (kd i 0 + kd i 4 * kd j 1) * kd j k := by
    rw [mul_kd_left j k (d51 x)]
    calc Real.exp (-x 0) * (d51inv x k * ((kd i 0 + kd i 4 * kd j 1) *
            (Real.exp (x 0) * (d51 x k * kd j k))))
        = (Real.exp (-x 0) * Real.exp (x 0)) * (d51 x k * d51inv x k) *
            ((kd i 0 + kd i 4 * kd j 1) * kd j k) := by ring
      _ = (kd i 0 + kd i 4 * kd j 1) * kd j k := by
            rw [exp_neg_mul_exp, d51_mul_d51inv, one_mul, one_mul]
  have h2 : Real.exp (-x 0) * (d51inv x k * ((kd j 0 + kd j 4 * kd i 1) *
      (Real.exp (x 0) * (d51 x i * kd i k)))) =
      (kd j 0 + kd j 4 * kd i 1) * kd i k := by
    rw [mul_kd_left i k (d51 x)]
    calc Real.exp (-x 0) * (d51inv x k * ((kd j 0 + kd j 4 * kd i 1) *
            (Real.exp (x 0) * (d51 x k * kd i k))))
        = (Real.exp (-x 0) * Real.exp (x 0)) * (d51 x k * d51inv x k) *
            ((kd j 0 + kd j 4 * kd i 1) * kd i k) := by ring
      _ = (kd j 0 + kd j 4 * kd i 1) * kd i k := by
            rw [exp_neg_mul_exp, d51_mul_d51inv, one_mul, one_mul]
  have h3 : Real.exp (-x 0) * (d51inv x k * ((kd k 0 + kd k 4 * kd i 1) *
      (Real.exp (x 0) * (d51 x i * kd i j)))) =
      kd k 0 * kd i j * d51 x i + kd k 4 * kd i 1 * kd j 1 * Real.exp (x 4) := by
    have hk0 : kd k 0 * d51inv x k = kd k 0 := by by_cases h : k = 0 <;> simp [kd, d51inv, h]
    have hk4 : kd k 4 * d51inv x k = kd k 4 := by by_cases h : k = 4 <;> simp [kd, d51inv, h]
    have hi1 : kd i 1 * d51 x i * kd i j = kd i 1 * kd j 1 * Real.exp (x 4) := by
      by_cases h1 : i = 1
      · subst h1; by_cases h2 : j = 1 <;> simp [kd, d51, h2, eq_comm]
      · simp [kd, h1]
    calc Real.exp (-x 0) * (d51inv x k * ((kd k 0 + kd k 4 * kd i 1) *
            (Real.exp (x 0) * (d51 x i * kd i j))))
        = (Real.exp (-x 0) * Real.exp (x 0)) *
            ((kd k 0 * d51inv x k) * kd i j * d51 x i +
              (kd k 4 * d51inv x k) * (kd i 1 * d51 x i * kd i j)) := by ring
      _ = kd k 0 * kd i j * d51 x i + kd k 4 * kd i 1 * kd j 1 * Real.exp (x 4) := by
            rw [exp_neg_mul_exp, one_mul, hk0, hk4, hi1]; ring
  rw [mul_sub (d51inv x k), mul_add (d51inv x k), mul_sub (Real.exp (-x 0)),
    mul_add (Real.exp (-x 0)), h1, h2, h3, gamma51]
  have h4 : kd i 4 * kd j 1 * kd j k = kd i 4 * kd j 1 * kd k 1 := by
    by_cases hj : j = 1
    · subst hj; by_cases hk : k = 1 <;> simp [kd, hk, eq_comm]
    · simp [kd, hj]
  have h5 : kd j 4 * kd i 1 * kd i k = kd j 4 * kd i 1 * kd k 1 := by
    by_cases hi : i = 1
    · subst hi; by_cases hk : k = 1 <;> simp [kd, hk, eq_comm]
    · simp [kd, hi]
  linear_combination (1 / 2 : ℝ) * h4 + (1 / 2 : ℝ) * h5

private theorem d51_eq (x : Eucl 5) (a : Fin 5) :
    d51 x a = (1 - kd a 1) + kd a 1 * Real.exp (x 4) := by
  by_cases ha : a = 1 <;> simp [d51, kd, ha]

private theorem coordDeriv_gamma51 (a b c d : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y ↦ gamma51 y a b c) d x =
      -(1 / 2 : ℝ) * kd d 4 * (kd c 0 + kd c 4) * kd a 1 * kd b 1 * Real.exp (x 4) := by
  let c₀ : ℝ := (1 / 2 : ℝ) * (kd a 0 * kd b c + kd a 4 * kd b 1 * kd c 1 +
    kd b 0 * kd a c + kd b 4 * kd a 1 * kd c 1 - kd c 0 * kd a b * (1 - kd a 1))
  let c₁ : ℝ := -(1 / 2 : ℝ) * (kd c 0 * kd a b * kd a 1 + kd c 4 * kd a 1 * kd b 1)
  have hfun : (fun y ↦ gamma51 y a b c) = fun y ↦ c₀ + c₁ * Real.exp (y 4) := by
    funext y; simp only [gamma51, c₀, c₁, d51_eq]; ring
  have hd : DifferentiableAt ℝ (fun y : Eucl 5 ↦ c₁ * Real.exp (y 4)) x :=
    (diffAt_coord 4 x).exp.const_mul _
  rw [hfun, coordDeriv_add_fn (differentiableAt_const c₀) hd, coordDeriv_const_fn, zero_add,
    coordDeriv_const_mul_fn _ (diffAt_coord 4 x).exp, coordDeriv_exp4]
  simp only [c₁]
  have hab : kd a b * kd a 1 = kd a 1 * kd b 1 := by
    by_cases h1 : a = 1
    · subst h1; by_cases h2 : b = 1 <;> simp [kd, h2, eq_comm]
    · simp [kd, h1]
  linear_combination -(1 / 2 : ℝ) * kd d 4 * kd c 0 * Real.exp (x 4) * hab

private theorem sum_gamma51_mul (x : Eucl 5) (h a : Fin 5) (F : Fin 5 → ℝ) :
    ∑ m : Fin 5, gamma51 x h a m * F m =
      (1 / 2 : ℝ) * (kd h 0 * F a + kd h 4 * kd a 1 * F 1 +
        kd a 0 * F h + kd a 4 * kd h 1 * F 1 -
        kd h a * d51 x h * F 0 - kd h 1 * kd a 1 * Real.exp (x 4) * F 4) := by
  simp_rw [gamma51]
  have hterm (m : Fin 5) :
      (1 / 2 : ℝ) * (kd h 0 * kd a m + kd h 4 * kd a 1 * kd m 1 + kd a 0 * kd h m +
          kd a 4 * kd h 1 * kd m 1 - kd m 0 * kd h a * d51 x h -
          kd m 4 * kd h 1 * kd a 1 * Real.exp (x 4)) * F m =
        (1 / 2 : ℝ) * (kd a m * (kd h 0 * F m) + kd h m * (kd a 0 * F m) +
          kd m 1 * ((kd h 4 * kd a 1 + kd a 4 * kd h 1) * F m) -
          kd m 0 * (kd h a * d51 x h * F m) -
          kd m 4 * (kd h 1 * kd a 1 * Real.exp (x 4) * F m)) := by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_kd_mul_left, sum_kd_right_mul]
  ring

/-- Curvature prefactor `α₅₁(a, b)` for Example 5.1:
`0` if `a = 0 ∨ b = 0 ∨ a = b`, `(1/2) e^{-x⁰}` for `{a, b} = {1, 4}`, and `(1/4) e^{-x⁰}`
otherwise. -/
def alpha51 (x : Eucl 5) (a b : Fin 5) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then (1 / 2 : ℝ) * Real.exp (-x 0)
  else (1 / 4 : ℝ) * Real.exp (-x 0)

theorem alpha51_def (x : Eucl 5) (a b : Fin 5) :
    alpha51 x a b =
      if a = 0 ∨ b = 0 ∨ a = b then 0
      else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then (1 / 2 : ℝ) * Real.exp (-x 0)
      else (1 / 4 : ℝ) * Real.exp (-x 0) := by rfl

private def alpha51C (a b : Fin 5) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then 1 / 2 else 1 / 4

private theorem alpha51_eq (x : Eucl 5) (a b : Fin 5) :
    alpha51 x a b = alpha51C a b * Real.exp (-x 0) := by
  simp only [alpha51, alpha51C]; split_ifs <;> ring

private def delta4 (i j k l : Fin 5) : ℝ := kd i l * kd j k - kd i k * kd j l

/-- Closed-form `(1, 3)` Riemann tensor components for Example 5.1. -/
def riemann13_51 (x : Eucl 5) (i j k l : Fin 5) : ℝ :=
  alpha51 x i j * ((if i = l then G51 x j k else 0) - (if j = l then G51 x i k else 0))

/-- Closed-form `(0, 4)` Riemann tensor components for Example 5.1. -/
def riemann04_51 (x : Eucl 5) (i j k l : Fin 5) : ℝ :=
  alpha51 x i j * (G51 x i l * G51 x j k - G51 x i k * G51 x j l)

theorem riemann13_51_def (x : Eucl 5) (i j k l : Fin 5) :
    riemann13_51 x i j k l =
      alpha51 x i j *
        ((if i = l then G51 x j k else 0) - (if j = l then G51 x i k else 0)) := by rfl

theorem riemann04_51_def (x : Eucl 5) (i j k l : Fin 5) :
    riemann04_51 x i j k l =
      alpha51 x i j * (G51 x i l * G51 x j k - G51 x i k * G51 x j l) := by rfl

private theorem riemann13_51_eq_kd (x : Eucl 5) (i j k l : Fin 5) :
    riemann13_51 x i j k l =
      alpha51C i j * (kd i l * kd j k * d51 x j - kd j l * kd i k * d51 x i) := by
  rw [riemann13_51, alpha51_eq, G51_apply_kd, G51_apply_kd]
  have he (a b : Fin 5) :
      Real.exp (-x 0) * (if a = l then Real.exp (x 0) * d51 x b * kd b k else 0) =
        kd a l * kd b k * d51 x b := by
    by_cases h : a = l
    · simp only [kd, h, ↓reduceIte]
      rw [← mul_assoc, ← mul_assoc, exp_neg_mul_exp, one_mul, one_mul]; ring
    · simp [kd, h]
  calc alpha51C i j * Real.exp (-x 0) *
          ((if i = l then Real.exp (x 0) * d51 x j * kd j k else 0) -
            (if j = l then Real.exp (x 0) * d51 x i * kd i k else 0))
      = alpha51C i j *
          (Real.exp (-x 0) * (if i = l then Real.exp (x 0) * d51 x j * kd j k else 0) -
           Real.exp (-x 0) * (if j = l then Real.exp (x 0) * d51 x i * kd i k else 0)) := by ring
    _ = _ := by rw [he i j, he j i]

private theorem riemann04_51_eq_kd (x : Eucl 5) (i j k l : Fin 5) :
    riemann04_51 x i j k l =
      Real.exp (x 0) * d51 x i * d51 x j * alpha51C i j * delta4 i j k l := by
  rw [riemann04_51, alpha51_eq, G51_apply_kd, G51_apply_kd, G51_apply_kd, G51_apply_kd, delta4]
  have h1 : Real.exp (-x 0) * Real.exp (x 0) = 1 := exp_neg_mul_exp (x 0)
  calc alpha51C i j * Real.exp (-x 0) *
          ((Real.exp (x 0) * d51 x i * kd i l) * (Real.exp (x 0) * d51 x j * kd j k) -
           (Real.exp (x 0) * d51 x i * kd i k) * (Real.exp (x 0) * d51 x j * kd j l))
      = (Real.exp (-x 0) * Real.exp (x 0)) * Real.exp (x 0) * d51 x i * d51 x j * alpha51C i j *
          (kd i l * kd j k - kd i k * kd j l) := by ring
    _ = _ := by rw [h1, one_mul]

private theorem gamma51_symm (x : Eucl 5) (a b c : Fin 5) :
    gamma51 x a b c = gamma51 x b a c := by
  rw [gamma51, gamma51, kd_symm b a]
  have h : kd a b * d51 x a = kd a b * d51 x b := kd_mul_left a b (d51 x)
  linear_combination -(1 / 2 : ℝ) * kd c 0 * h

private theorem gamma51_zero (x : Eucl 5) (a c : Fin 5) :
    gamma51 x a 0 c = (1 / 2 : ℝ) * kd a c := by
  have ha : kd a 0 * d51 x a = kd a 0 := by by_cases h : a = 0 <;> simp [kd, d51, h]
  simp only [gamma51, kd_symm 0 c]
  have h01 : kd 0 1 = 0 := by simp [kd]
  have h00 : kd 0 0 = 1 := by simp [kd]
  have h04 : kd 0 4 = 0 := by simp [kd]
  rw [h01, h00, h04]
  linear_combination -(1 / 2 : ℝ) * kd c 0 * ha

private theorem gamma51_one (x : Eucl 5) (a c : Fin 5) :
    gamma51 x a 1 c =
      (1 / 2 : ℝ) *
        ((kd a 0 + kd a 4) * kd c 1 - kd a 1 * (kd c 0 + kd c 4) * Real.exp (x 4)) := by
  have ha : kd a 1 * d51 x a = kd a 1 * Real.exp (x 4) := by
    by_cases h : a = 1 <;> simp [kd, d51, h]
  simp only [gamma51, kd_symm 1 c]
  have h10 : kd 1 0 = 0 := by simp [kd]
  have h14 : kd 1 4 = 0 := by simp [kd]
  have h11 : kd 1 1 = 1 := by simp [kd]
  rw [h10, h14, h11]
  linear_combination -(1 / 2 : ℝ) * kd c 0 * ha

private theorem gamma51_four (x : Eucl 5) (a c : Fin 5) :
    gamma51 x a 4 c =
      (1 / 2 : ℝ) * (kd a 0 * kd c 4 - kd a 4 * kd c 0 + kd a 1 * kd c 1) := by
  have ha : kd a 4 * d51 x a = kd a 4 := by by_cases h : a = 4 <;> simp [kd, d51, h]
  simp only [gamma51, kd_symm 4 c]
  have h41 : kd 4 1 = 0 := by simp [kd]
  have h40 : kd 4 0 = 0 := by simp [kd]
  have h44 : kd 4 4 = 1 := by simp [kd]
  rw [h41, h40, h44]
  linear_combination -(1 / 2 : ℝ) * kd c 0 * ha

theorem coordRiemann13_G51 (x : Eucl 5) (i j k l : Fin 5) :
    coordRiemann13 G51 G51inv x i j k l = riemann13_51 x i j k l := by
  by_cases hij : i = j
  · subst hij
    rw [coordRiemann13_def, sub_self, zero_add]
    simp_rw [sub_self, Finset.sum_const_zero, neg_zero]
    rw [riemann13_51_eq_kd]; simp [alpha51C]
  · rw [coordRiemann13_def]
    simp_rw [coordChristoffel_G51, coordDeriv_gamma51]
    rw [Finset.sum_sub_distrib, sum_gamma51_mul, sum_gamma51_mul, riemann13_51_eq_kd]
    rw [gamma51_symm x j i l, gamma51_zero, gamma51_zero, gamma51_one, gamma51_one,
      gamma51_four, gamma51_four]
    simp_rw [gamma51, kd_symm i k, kd_symm j k, kd_symm i l, kd_symm j l]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [alpha51C, d51, kd, -mul_ite, -ite_mul]; ring)

theorem paperRiemann_lc51_coordVec (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (i j : Fin 5) :
    paperRiemann (lc51 U) x (coordVec U i x) (coordVec U j x) =
      alpha51 x.1 i j •
        (metric51 U x).toBilinForm.wedgeEndo (coordVec U i x) (coordVec U j x) := by
  refine linearMap_ext_coordVec U fun k ↦ ?_
  change paperRiemann (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y)) x
      (coordVec U i x) (coordVec U j x) (coordVec U k x) =
    (alpha51 x.1 i j •
      (coordMetric U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
        (fun y _ ↦ mul_G51_G51inv y) x).toBilinForm.wedgeEndo
        (coordVec U i x) (coordVec U j x)) (coordVec U k x)
  rw [paperRiemann_coordLC_coordVec, LinearMap.smul_apply, wedgeEndo_apply,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    coordMetric_apply_coordVec, coordMetric_apply_coordVec, smul_sub, smul_smul, smul_smul]
  simp_rw [coordRiemann13_G51, riemann13_51_eq_kd, G51_apply_kd, alpha51_eq,
    mul_sub, sub_smul, Finset.sum_sub_distrib]
  have hsum (a : Fin 5) (c : ℝ) :
      ∑ l : Fin 5, (alpha51C i j * (kd a l * c)) • coordVec U l x =
        (alpha51C i j * c) • coordVec U a x := by
    simp [kd]
  have h1 : (∑ l : Fin 5, (alpha51C i j * (kd i l * kd j k * d51 x.1 j)) • coordVec U l x) =
      (alpha51C i j * (kd j k * d51 x.1 j)) • coordVec U i x := by
    simpa only [mul_assoc] using hsum i (kd j k * d51 x.1 j)
  have h2 : (∑ l : Fin 5, (alpha51C i j * (kd j l * kd i k * d51 x.1 i)) • coordVec U l x) =
      (alpha51C i j * (kd i k * d51 x.1 i)) • coordVec U j x := by
    simpa only [mul_assoc] using hsum j (kd i k * d51 x.1 i)
  rw [h1, h2]
  have hc (a : Fin 5) :
      alpha51C i j * Real.exp (-x.1 0) * (Real.exp (x.1 0) * d51 x.1 a * kd a k) =
        alpha51C i j * (kd a k * d51 x.1 a) := by
    calc alpha51C i j * Real.exp (-x.1 0) * (Real.exp (x.1 0) * d51 x.1 a * kd a k)
        = (Real.exp (-x.1 0) * Real.exp (x.1 0)) * (alpha51C i j * (kd a k * d51 x.1 a)) := by
            ring
      _ = _ := by rw [exp_neg_mul_exp, one_mul]
  rw [hc j, hc i]

theorem coordRiemann04_G51 (x : Eucl 5) (i j k l : Fin 5) :
    coordRiemann04 G51 G51inv x i j k l = riemann04_51 x i j k l := by
  rw [coordRiemann04_def]
  simp_rw [coordRiemann13_G51, riemann13_51_eq_kd, G51_apply_kd, riemann04_51_eq_kd, delta4]
  have hs1 : ∑ m : Fin 5, kd i m * kd j k * d51 x j * (Real.exp (x 0) * d51 x m) * kd m l =
      Real.exp (x 0) * d51 x i * d51 x j * (kd i l * kd j k) := by
    have hsum : ∑ m : Fin 5, kd i m * (d51 x m * kd m l) = d51 x i * kd i l :=
      sum_kd_mul_left i (fun m ↦ d51 x m * kd m l)
    calc ∑ m : Fin 5, kd i m * kd j k * d51 x j * (Real.exp (x 0) * d51 x m) * kd m l
        = Real.exp (x 0) * d51 x j * kd j k * ∑ m : Fin 5, kd i m * (d51 x m * kd m l) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = _ := by rw [hsum]; ring
  have hs2 : ∑ m : Fin 5, kd j m * kd i k * d51 x i * (Real.exp (x 0) * d51 x m) * kd m l =
      Real.exp (x 0) * d51 x i * d51 x j * (kd i k * kd j l) := by
    have hsum : ∑ m : Fin 5, kd j m * (d51 x m * kd m l) = d51 x j * kd j l :=
      sum_kd_mul_left j (fun m ↦ d51 x m * kd m l)
    calc ∑ m : Fin 5, kd j m * kd i k * d51 x i * (Real.exp (x 0) * d51 x m) * kd m l
        = Real.exp (x 0) * d51 x i * kd i k * ∑ m : Fin 5, kd j m * (d51 x m * kd m l) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = _ := by rw [hsum]; ring
  have hsplit : ∑ m : Fin 5,
        (alpha51C i j * (kd i m * kd j k * d51 x j - kd j m * kd i k * d51 x i) *
          (Real.exp (x 0) * d51 x m * kd m l)) =
      alpha51C i j *
        ((∑ m : Fin 5, kd i m * kd j k * d51 x j * (Real.exp (x 0) * d51 x m) * kd m l) -
         (∑ m : Fin 5, kd j m * kd i k * d51 x i * (Real.exp (x 0) * d51 x m) * kd m l)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hs1, hs2]; ring

theorem paperRiemann04_lc51_coordVec (U : TopologicalSpace.Opens (Eucl 5))
    (x : U) (i j k l : Fin 5) :
    paperRiemann04 (metric51 U) (lc51 U) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      riemann04_51 x.1 i j k l := by
  change paperRiemann04 (coordMetric U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y))
      (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y)) x _ = _
  rw [paperRiemann04_coordLC_coordVec, coordRiemann04_G51]

/-- Closed-form Ricci diagonal entries `(0, e^{x⁴}, 3/4, 3/4, 1)` for Example 5.1. -/
def ricci51Diag (x : Eucl 5) : Fin 5 → ℝ := ![0, Real.exp (x 4), 3 / 4, 3 / 4, 1]

theorem ricci51Diag_def (x : Eucl 5) :
    ricci51Diag x = ![0, Real.exp (x 4), 3 / 4, 3 / 4, 1] := by rfl

/-- Closed-form `(0, 2)` Ricci matrix for Example 5.1. -/
def S51 (x : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (ricci51Diag x)

theorem S51_def (x : Eucl 5) : S51 x = Matrix.diagonal (ricci51Diag x) := by rfl

private def lam51 : Fin 5 → ℝ := ![0, 1, 3 / 4, 3 / 4, 1]

private theorem S51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    S51 x a b = lam51 a * d51 x a * kd a b := by
  fin_cases a <;> fin_cases b <;> simp [S51, ricci51Diag, lam51, d51, kd]

theorem coordRicci_G51 (x : Eucl 5) (j k : Fin 5) :
    coordRicci G51 G51inv x j k = S51 x j k := by
  rw [coordRicci_def, Fin.sum_univ_five]
  simp_rw [coordRiemann13_G51, riemann13_51_eq_kd, S51_apply_kd]
  fin_cases j <;> fin_cases k <;> simp [alpha51C, d51, lam51, kd] <;> ring

theorem paperRicci_lc51_coordVec (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (j k : Fin 5) :
    paperRicci (lc51 U) x (coordVec U j x) (coordVec U k x) = S51 x.1 j k := by
  change paperRicci (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y)) x _ _ = _
  rw [paperRicci_coordLC_coordVec, coordRicci_G51]

theorem coordScalar_G51 (x : Eucl 5) :
    coordScalar G51 G51inv x = (7 / 2 : ℝ) * Real.exp (-x 0) := by
  rw [coordScalar_def, Fin.sum_univ_five]
  simp_rw [Fin.sum_univ_five, coordRicci_G51]
  simp [G51inv, g51InvDiag, S51, ricci51Diag, ← Real.exp_add]; ring

theorem paperScalar_51 (U : TopologicalSpace.Opens (Eucl 5)) (x : U) :
    paperScalar (metric51 U) (lc51 U) x = (7 / 2 : ℝ) * Real.exp (-x.1 0) := by
  change paperScalar (coordMetric U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y))
      (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y)) x = _
  rw [paperScalar_coordLC, coordScalar_G51]

/-- Closed-form squared Ricci diagonal entries
`(0, e^{-x⁰ + x⁴}, (9/16) e^{-x⁰}, (9/16) e^{-x⁰}, e^{-x⁰})` for Example 5.1. -/
def ricciSq51Diag (x : Eucl 5) : Fin 5 → ℝ :=
  ![0, Real.exp (-x 0 + x 4), (9 / 16 : ℝ) * Real.exp (-x 0),
    (9 / 16 : ℝ) * Real.exp (-x 0), Real.exp (-x 0)]

theorem ricciSq51Diag_def (x : Eucl 5) :
    ricciSq51Diag x =
      ![0, Real.exp (-x 0 + x 4), (9 / 16 : ℝ) * Real.exp (-x 0),
        (9 / 16 : ℝ) * Real.exp (-x 0), Real.exp (-x 0)] := by rfl

/-- Closed-form `(0, 2)` squared Ricci matrix for Example 5.1. -/
def S2_51 (x : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal (ricciSq51Diag x)

theorem S2_51_def (x : Eucl 5) : S2_51 x = Matrix.diagonal (ricciSq51Diag x) := by rfl

private theorem S2_51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    S2_51 x a b = Real.exp (-x 0) * (lam51 a) ^ 2 * d51 x a * kd a b := by
  fin_cases a <;> fin_cases b <;>
    simp [S2_51, ricciSq51Diag, lam51, d51, kd, Real.exp_add] <;> ring

theorem coordRicciSq_G51 (x : Eucl 5) (i j : Fin 5) :
    coordRicciSq G51 G51inv x i j = S2_51 x i j := by
  rw [coordRicciSq_def, Fin.sum_univ_five]
  simp_rw [Fin.sum_univ_five, coordRicci_G51]
  fin_cases i <;> fin_cases j <;>
    simp [S51, ricci51Diag, G51inv, g51InvDiag, S2_51, ricciSq51Diag, ← Real.exp_add] <;> ring

theorem paperRicciSq_51 (U : TopologicalSpace.Opens (Eucl 5)) (x : U) (i j : Fin 5) :
    paperRicciSq (metric51 U) (lc51 U) x (coordVec U i x) (coordVec U j x) = S2_51 x.1 i j := by
  change paperRicciSq (coordMetric U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y))
      (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y)) x _ _ = _
  rw [paperRicciSq_coordLC_coordVec, coordRicciSq_G51]

/-! ### 3. Chaki Pseudosymmetry -/

private theorem wedge_kill_one (x : Eucl 5) (F : Fin 5 → ℝ) (hF : F 1 = Real.exp (x 4) * F 4)
    (i j k l : Fin 5) :
    (kd i 4 * (F 1 * F j * delta4 1 j k l) -
      Real.exp (x 4) * kd i 1 * (F 4 * F j * delta4 4 j k l)) +
    (kd j 4 * (F i * F 1 * delta4 i 1 k l) -
      Real.exp (x 4) * kd j 1 * (F i * F 4 * delta4 i 4 k l)) +
    (kd k 4 * (F i * F j * delta4 i j 1 l) -
      Real.exp (x 4) * kd k 1 * (F i * F j * delta4 i j 4 l)) +
    (kd l 4 * (F i * F j * delta4 i j k 1) -
      Real.exp (x 4) * kd l 1 * (F i * F j * delta4 i j k 4)) = 0 := by
  simp only [delta4]
  rw [hF, kd_symm 1 l, kd_symm 1 k, kd_symm 4 l, kd_symm 4 k]
  have hi4 : kd i 4 * F i = kd i 4 * F 4 := kd_mul_left i 4 F
  have hi1 : kd i 1 * F i = kd i 1 * (Real.exp (x 4) * F 4) := by rw [kd_mul_left i 1 F, hF]
  have hj4 : kd j 4 * F j = kd j 4 * F 4 := kd_mul_left j 4 F
  have hj1 : kd j 1 * F j = kd j 1 * (Real.exp (x 4) * F 4) := by rw [kd_mul_left j 1 F, hF]
  linear_combination
    (F j * (kd l 4 * kd j k - kd k 4 * kd j l)) * hi1 +
    (Real.exp (x 4) * F j * (kd k 1 * kd j l - kd l 1 * kd j k)) * hi4 +
    (F i * (kd k 4 * kd i l - kd l 4 * kd i k)) * hj1 +
    (-Real.exp (x 4) * F i * (kd k 1 * kd i l - kd l 1 * kd i k)) * hj4

private theorem alpha51C_mul_delta4 (a b c d : Fin 5) :
    alpha51C a b * delta4 a b c d =
      (1 / 4 : ℝ) * ((1 - kd a 0) * (1 - kd b 0) + (kd a 1 + kd a 4) * (kd b 1 + kd b 4)) *
        delta4 a b c d := by
  by_cases hab : a = b
  · subst hab
    have hd : delta4 a a c d = 0 := by simp [delta4]; ring
    rw [hd, mul_zero, mul_zero]
  · suffices h : alpha51C a b =
        (1 / 4 : ℝ) * ((1 - kd a 0) * (1 - kd b 0) + (kd a 1 + kd a 4) * (kd b 1 + kd b 4)) by
      rw [h]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp [alpha51C, kd]; done)
      | (simp [alpha51C, kd]; norm_num)

private theorem riemann04_51_kill_one (x : Eucl 5) (i j k l : Fin 5) :
    (kd i 4 * riemann04_51 x 1 j k l -
      Real.exp (x 4) * kd i 1 * riemann04_51 x 4 j k l) +
    (kd j 4 * riemann04_51 x i 1 k l -
      Real.exp (x 4) * kd j 1 * riemann04_51 x i 4 k l) +
    (kd k 4 * riemann04_51 x i j 1 l -
      Real.exp (x 4) * kd k 1 * riemann04_51 x i j 4 l) +
    (kd l 4 * riemann04_51 x i j k 1 -
      Real.exp (x 4) * kd l 1 * riemann04_51 x i j k 4) = 0 := by
  let F1 (a : Fin 5) : ℝ := (1 - kd a 0) * Real.exp (x 0) * d51 x a
  let F2 (a : Fin 5) : ℝ := (kd a 1 + kd a 4) * Real.exp (x 0) * d51 x a
  have hdec (a b c d : Fin 5) : riemann04_51 x a b c d =
      ((1 / 4 : ℝ) * Real.exp (-x 0)) * (F1 a * F1 b * delta4 a b c d) +
      ((1 / 4 : ℝ) * Real.exp (-x 0)) * (F2 a * F2 b * delta4 a b c d) := by
    rw [riemann04_51_eq_kd]
    have hmul :
        Real.exp (x 0) * d51 x a * d51 x b * (alpha51C a b * delta4 a b c d) =
          Real.exp (x 0) * d51 x a * d51 x b *
            ((1 / 4 : ℝ) * ((1 - kd a 0) * (1 - kd b 0) +
              (kd a 1 + kd a 4) * (kd b 1 + kd b 4)) * delta4 a b c d) := by
      rw [alpha51C_mul_delta4]
    have hexp := exp_neg_mul_exp (x 0)
    calc Real.exp (x 0) * d51 x a * d51 x b * alpha51C a b * delta4 a b c d
        = Real.exp (x 0) * d51 x a * d51 x b * (alpha51C a b * delta4 a b c d) := by ring
      _ = Real.exp (x 0) * d51 x a * d51 x b *
            ((1 / 4 : ℝ) * ((1 - kd a 0) * (1 - kd b 0) +
              (kd a 1 + kd a 4) * (kd b 1 + kd b 4)) * delta4 a b c d) := hmul
      _ = (Real.exp (-x 0) * Real.exp (x 0)) * (Real.exp (x 0) * d51 x a * d51 x b *
            ((1 / 4 : ℝ) * ((1 - kd a 0) * (1 - kd b 0) +
              (kd a 1 + kd a 4) * (kd b 1 + kd b 4)) * delta4 a b c d)) := by rw [hexp, one_mul]
      _ = _ := by simp only [F1, F2]; ring
  have hF1 : F1 1 = Real.exp (x 4) * F1 4 := by simp [F1, d51, kd]; ring
  have hF2 : F2 1 = Real.exp (x 4) * F2 4 := by simp [F2, d51, kd]; ring
  have h1 := wedge_kill_one x F1 hF1 i j k l
  have h2 := wedge_kill_one x F2 hF2 i j k l
  rw [hdec 1 j k l, hdec 4 j k l, hdec i 1 k l, hdec i 4 k l,
    hdec i j 1 l, hdec i j 4 l, hdec i j k 1, hdec i j k 4]
  linear_combination ((1 / 4 : ℝ) * Real.exp (-x 0)) * h1 + ((1 / 4 : ℝ) * Real.exp (-x 0)) * h2

private theorem riemann04_51_eq_exp04 (x : Eucl 5) (i j k l : Fin 5) :
    riemann04_51 x i j k l = (alpha51C i j * delta4 i j k l) *
      (if i = 1 ∨ j = 1 then Real.exp (x 0 + x 4) else Real.exp (x 0)) := by
  rw [riemann04_51_eq_kd]
  by_cases hij : i = j
  · subst hij
    have hd : delta4 i i k l = 0 := by simp [delta4]; ring
    rw [hd, mul_zero, mul_zero, zero_mul]
  · by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
    · exfalso; exact hij (hi1.trans hj1.symm)
    · simp [d51, Real.exp_add, hi1, hj1]; ring
    · simp [d51, Real.exp_add, hi1, hj1]; ring
    · simp [d51, hi1, hj1]; ring

private theorem contDiffOn_riemann04_51 (U : TopologicalSpace.Opens (Eucl 5))
    (a b c d : Fin 5) :
    ContDiffOn ℝ ∞ (fun y ↦ riemann04_51 y a b c d) U.1 := by
  have hfun : (fun y ↦ riemann04_51 y a b c d) = fun y ↦ (alpha51C a b * delta4 a b c d) *
      (if a = 1 ∨ b = 1 then Real.exp (y 0 + y 4) else Real.exp (y 0)) :=
    funext fun y ↦ riemann04_51_eq_exp04 y a b c d
  rw [hfun]; split_ifs
  · exact (contDiff_const.mul ((contDiff_coord 0).add (contDiff_coord 4)).exp).contDiffOn
  · exact (contDiff_const.mul (contDiff_coord 0).exp).contDiffOn

private theorem diffAt_riemann04_51 (U : TopologicalSpace.Opens (Eucl 5))
    (x : U) (i j k l : Fin 5) :
    DifferentiableAt ℝ (fun y ↦ riemann04_51 y i j k l) x.1 :=
  ((contDiffOn_riemann04_51 U i j k l).contDiffAt (U.2.mem_nhds x.2)).differentiableAt (by simp)

private theorem coordDeriv_riemann04_51 (h i j k l : Fin 5) (x : Eucl 5) :
    coordDeriv (fun y ↦ riemann04_51 y i j k l) h x =
      (kd h 0 + kd h 4 * (kd i 1 + kd j 1)) * riemann04_51 x i j k l := by
  by_cases hij : i = j
  · subst hij
    have h0 : (fun y ↦ riemann04_51 y i i k l) = fun _ ↦ 0 := by
      funext y
      have hd : delta4 i i k l = 0 := by simp [delta4]; ring
      rw [riemann04_51_eq_kd, hd, mul_zero]
    rw [h0, coordDeriv_const_fn, congrFun h0 x, mul_zero]
  · have hc : (if i = 1 ∨ j = 1 then 1 else (0 : ℝ)) = kd i 1 + kd j 1 := by
      by_cases hi : i = 1 <;> by_cases hj : j = 1
      · exact absurd (hi.trans hj.symm) hij
      · simp [kd, hi, hj]
      · simp [kd, hi, hj]
      · simp [kd, hi, hj]
    have hfun : (fun y ↦ riemann04_51 y i j k l) = fun y ↦ (alpha51C i j * delta4 i j k l) *
        (if i = 1 ∨ j = 1 then Real.exp (y 0 + y 4) else Real.exp (y 0)) :=
      funext fun y ↦ riemann04_51_eq_exp04 y i j k l
    have hd04 : DifferentiableAt ℝ (fun y : Eucl 5 ↦ Real.exp (y 0 + y 4)) x :=
      ((diffAt_coord 0 x).add (diffAt_coord 4 x)).exp
    rw [hfun]; split_ifs with h1
    · rw [coordDeriv_const_mul_fn _ hd04, coordDeriv_exp04, riemann04_51_eq_exp04]
      simp [h1, ← hc]; ring
    · rw [coordDeriv_const_mul_fn _ (diffAt_coord 0 x).exp, coordDeriv_exp0, riemann04_51_eq_exp04]
      simp [h1, ← hc]; ring

private theorem riemann04_51_zero (x : Eucl 5) (i j k l : Fin 5)
    (h0 : i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0) : riemann04_51 x i j k l = 0 := by
  rw [riemann04_51_eq_kd]
  rcases h0 with rfl | rfl | rfl | rfl
  · simp [alpha51C]
  · simp [alpha51C]
  · by_cases hi : i = 0
    · subst hi; simp [alpha51C]
    · by_cases hj : j = 0
      · subst hj; simp [alpha51C]
      · rw [show delta4 i j 0 l = 0 by simp [delta4, kd, hi, hj], mul_zero]
  · by_cases hi : i = 0
    · subst hi; simp [alpha51C]
    · by_cases hj : j = 0
      · subst hj; simp [alpha51C]
      · rw [show delta4 i j k 0 = 0 by simp [delta4, kd, hi, hj], mul_zero]

private theorem riemann04_51_kill_four (x : Eucl 5) (i j k l : Fin 5) :
    (kd i 1 + kd j 1) * riemann04_51 x i j k l -
      (1 / 2 : ℝ) * (kd i 1 * riemann04_51 x 1 j k l + kd j 1 * riemann04_51 x i 1 k l +
        kd k 1 * riemann04_51 x i j 1 l + kd l 1 * riemann04_51 x i j k 1) = 0 := by
  simp_rw [riemann04_51_eq_kd, delta4]
  have hi : kd i 1 * d51 x i = kd i 1 * d51 x 1 := kd_mul_left i 1 (d51 x)
  have hj : kd j 1 * d51 x j = kd j 1 * d51 x 1 := kd_mul_left j 1 (d51 x)
  have ha1 : kd i 1 * alpha51C i j = kd i 1 * alpha51C 1 j :=
    kd_mul_left i 1 (fun a ↦ alpha51C a j)
  have ha2 : kd j 1 * alpha51C i j = kd j 1 * alpha51C i 1 :=
    kd_mul_left j 1 (fun a ↦ alpha51C i a)
  have hsum : (kd i 1 + kd j 1 - kd k 1 - kd l 1) *
      (alpha51C i j * d51 x i * d51 x j * (kd i l * kd j k - kd i k * kd j l)) = 0 := by
    by_cases h1 : kd i l * kd j k - kd i k * kd j l = 0
    · rw [h1, mul_zero, mul_zero]
    · have hc : kd i 1 + kd j 1 = kd k 1 + kd l 1 := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [kd] at h1 ⊢
      linear_combination (alpha51C i j * d51 x i * d51 x j *
        (kd i l * kd j k - kd i k * kd j l)) * hc
  have hd_eq : (kd i 1 + kd j 1) *
      (Real.exp (x 0) * d51 x i * d51 x j * alpha51C i j * (kd i l * kd j k - kd i k * kd j l)) -
      (1 / 2 : ℝ) *
        (kd i 1 * (Real.exp (x 0) * d51 x 1 * d51 x j * alpha51C 1 j *
            (kd 1 l * kd j k - kd 1 k * kd j l)) +
         kd j 1 * (Real.exp (x 0) * d51 x i * d51 x 1 * alpha51C i 1 *
            (kd i l * kd 1 k - kd i k * kd 1 l)) +
         kd k 1 * (Real.exp (x 0) * d51 x i * d51 x j * alpha51C i j *
            (kd i l * kd j 1 - kd i 1 * kd j l)) +
         kd l 1 * (Real.exp (x 0) * d51 x i * d51 x j * alpha51C i j *
            (kd i 1 * kd j k - kd i k * kd j 1))) =
      Real.exp (x 0) * (1 / 2 : ℝ) * ((kd i 1 + kd j 1 - kd k 1 - kd l 1) *
        (alpha51C i j * d51 x i * d51 x j * (kd i l * kd j k - kd i k * kd j l))) := by
    have e1 : kd i 1 * (d51 x 1 * d51 x j * alpha51C 1 j * (kd 1 l * kd j k - kd 1 k * kd j l)) =
        kd i 1 * (d51 x i * d51 x j * alpha51C i j * (kd i l * kd j k - kd i k * kd j l)) := by
      have hkd1 (c : Fin 5) : kd i 1 * kd 1 c = kd i 1 * kd i c := by
        by_cases h : i = 1 <;> simp [kd, h]
      linear_combination
        -(d51 x j * alpha51C 1 j * (kd 1 l * kd j k - kd 1 k * kd j l)) * hi +
        (d51 x i * d51 x j * (kd 1 l * kd j k - kd 1 k * kd j l)) * ha1.symm +
        (d51 x i * d51 x j * alpha51C i j * kd j k) * hkd1 l -
        (d51 x i * d51 x j * alpha51C i j * kd j l) * hkd1 k
    have e2 : kd j 1 * (d51 x i * d51 x 1 * alpha51C i 1 * (kd i l * kd 1 k - kd i k * kd 1 l)) =
        kd j 1 * (d51 x i * d51 x j * alpha51C i j * (kd i l * kd j k - kd i k * kd j l)) := by
      have hkd1 (c : Fin 5) : kd j 1 * kd 1 c = kd j 1 * kd j c := by
        by_cases h : j = 1 <;> simp [kd, h]
      linear_combination
        -(d51 x i * alpha51C i 1 * (kd i l * kd 1 k - kd i k * kd 1 l)) * hj +
        (d51 x i * d51 x j * (kd i l * kd 1 k - kd i k * kd 1 l)) * ha2.symm +
        (d51 x i * d51 x j * alpha51C i j * kd i l) * hkd1 k -
        (d51 x i * d51 x j * alpha51C i j * kd i k) * hkd1 l
    have e3 : kd k 1 * (kd i l * kd j 1 - kd i 1 * kd j l) =
        kd k 1 * (kd i l * kd j k - kd i k * kd j l) := by
      have hkd1 (c : Fin 5) : kd k 1 * kd c 1 = kd k 1 * kd c k := by
        by_cases h : k = 1 <;> simp [kd, h]
      linear_combination kd i l * hkd1 j - kd j l * hkd1 i
    have e4 : kd l 1 * (kd i 1 * kd j k - kd i k * kd j 1) =
        kd l 1 * (kd i l * kd j k - kd i k * kd j l) := by
      have hkd1 (c : Fin 5) : kd l 1 * kd c 1 = kd l 1 * kd c l := by
        by_cases h : l = 1 <;> simp [kd, h]
      linear_combination kd j k * hkd1 i - kd i k * hkd1 j
    linear_combination -Real.exp (x 0) * (1 / 2 : ℝ) *
      (e1 + e2 + d51 x i * d51 x j * alpha51C i j * (e3 + e4))
  rw [hd_eq, hsum, mul_zero]

private theorem smoothCovForm_riemann04_51 (U : TopologicalSpace.Opens (Eucl 5)) :
    SmoothCovForm (I := 𝓘(ℝ, Eucl 5)) 3 (paperRiemann04CovForm (metric51 U) (lc51 U)) := by
  have heq : paperRiemann04CovForm (metric51 U) (lc51 U) = coordTensor04 U riemann04_51 := by
    funext x; refine covForm_ext_coordVec U 3 fun idx ↦ ?_
    have ht : (fun s : Fin 4 ↦ coordVec U (idx s) x) =
        ![coordVec U (idx 0) x, coordVec U (idx 1) x,
          coordVec U (idx 2) x, coordVec U (idx 3) x] := by ext s; fin_cases s <;> rfl
    rw [ht, evalCov_paperRiemann04CovForm, evalCov_coordTensor04_coordVec,
      paperRiemann04_lc51_coordVec]
  rw [heq]
  exact smoothCovForm_coordTensor04 U (contDiffOn_riemann04_51 U)

private theorem covDeriv0k_riemann04_51 (U : TopologicalSpace.Opens (Eucl 5))
    (x : U) (h i j k l : Fin 5) :
    covDeriv0k (lc51 U) 3 (paperRiemann04CovForm (metric51 U) (lc51 U)) x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      -(kd h 0) * riemann04_51 x.1 i j k l -
      (1 / 2 : ℝ) * (kd i 0 * riemann04_51 x.1 h j k l + kd j 0 * riemann04_51 x.1 i h k l +
        kd k 0 * riemann04_51 x.1 i j h l + kd l 0 * riemann04_51 x.1 i j k h) := by
  have hcov : covDeriv0k (lc51 U) 3 (paperRiemann04CovForm (metric51 U) (lc51 U)) x
      (coordVec U h x)
      ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordDeriv (fun z ↦ riemann04_51 z i j k l) h x.1 -
        ∑ m : Fin 5,
          (coordChristoffel G51 G51inv x.1 h i m * riemann04_51 x.1 m j k l +
           coordChristoffel G51 G51inv x.1 h j m * riemann04_51 x.1 i m k l +
           coordChristoffel G51 G51inv x.1 h k m * riemann04_51 x.1 i j m l +
           coordChristoffel G51 G51inv x.1 h l m * riemann04_51 x.1 i j k m) := by
    change covDeriv0k (coordLC U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
        (fun y _ ↦ mul_G51_G51inv y)) 3
        (paperRiemann04CovForm (metric51 U) (lc51 U)) x _ _ = _
    exact covDeriv0k_p3_coordVec U G51 G51inv (contDiffOn_G51 U) (fun y _ ↦ isSymm_G51 y)
      (fun y _ ↦ mul_G51_G51inv y) (smoothCovForm_riemann04_51 U)
      (fun a b c d ↦ diffAt_riemann04_51 U x a b c d)
      (fun y a b c d ↦ by rw [evalCov_paperRiemann04CovForm, paperRiemann04_lc51_coordVec])
      h i j k l
  rw [hcov, coordDeriv_riemann04_51, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp_rw [coordChristoffel_G51, sum_gamma51_mul]
  rw [riemann04_51_zero x.1 0 j k l (Or.inl rfl),
    riemann04_51_zero x.1 i 0 k l (Or.inr (Or.inl rfl)),
    riemann04_51_zero x.1 i j 0 l (Or.inr (Or.inr (Or.inl rfl))),
    riemann04_51_zero x.1 i j k 0 (Or.inr (Or.inr (Or.inr rfl)))]
  have h1 := riemann04_51_kill_one x.1 i j k l
  have h4 := riemann04_51_kill_four x.1 i j k l
  linear_combination -(1 / 2 : ℝ) * kd h 1 * h1 + kd h 4 * h4

theorem isChakiPseudosymmetricWith_51 (U : TopologicalSpace.Opens (Eucl 5)) :
    IsChakiPseudosymmetricWith (lc51 U) 3
      (paperRiemann04CovForm (metric51 U) (lc51 U)) (phi51 U) := by
  rw [isChakiPseudosymmetricWith_iff]
  intro x
  rw [isChakiPseudosymmetricAt_iff, isWeaklyTSymmetricIIIAt_iff]
  intro X w
  let Rml := toMultilinear 𝓘(ℝ, Eucl 5) U 3 (paperRiemann04CovForm (metric51 U) (lc51 U) x)
  let L₁ : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ :=
    { toFun := fun Z ↦ toMultilinear 𝓘(ℝ, Eucl 5) U 3
        (covFormConnOfCov 𝓘(ℝ, Eucl 5) U (lc51 U) 3
          (paperRiemann04CovForm (metric51 U) (lc51 U)) x Z)
      map_add' := fun Z₁ Z₂ ↦ by
        ext u; rw [toMultilinear_apply, map_add, evalCov_add, _root_.add_apply,
          toMultilinear_apply, toMultilinear_apply]
      map_smul' := fun c Z ↦ by
        ext u; rw [toMultilinear_apply, map_smul, evalCov_smul, RingHom.id_apply, _root_.smul_apply,
          smul_eq_mul, toMultilinear_apply] }
  let L₂ : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ :=
    { toFun := fun Z ↦ evalOneForm ((2 : ℝ) • phi51 U) x Z • Rml -
        covectorActML (oneFormToCovForm (phi51 U) x).toLinearMap Z Rml
      map_add' := fun Z₁ Z₂ ↦ by
        have h1 : evalOneForm ((2 : ℝ) • phi51 U) x (Z₁ + Z₂) =
            evalOneForm ((2 : ℝ) • phi51 U) x Z₁ + evalOneForm ((2 : ℝ) • phi51 U) x Z₂ := by
          simp only [evalOneForm_def, ← oneFormToCovForm_apply, map_add]
        have h2 : (oneFormToCovForm (phi51 U) x).toLinearMap.smulRight (Z₁ + Z₂) =
            (oneFormToCovForm (phi51 U) x).toLinearMap.smulRight Z₁ +
            (oneFormToCovForm (phi51 U) x).toLinearMap.smulRight Z₂ := by
          ext v; simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add]
        rw [covectorActML_def, covectorActML_def, covectorActML_def, h1, h2, add_smul,
          endoActML_add_left]
        module
      map_smul' := fun c Z ↦ by
        have h1 : evalOneForm ((2 : ℝ) • phi51 U) x (c • Z) =
            c * evalOneForm ((2 : ℝ) • phi51 U) x Z := by
          simp only [evalOneForm_def, ← oneFormToCovForm_apply, map_smul, smul_eq_mul]
        have h2 : (oneFormToCovForm (phi51 U) x).toLinearMap.smulRight (c • Z) =
            c • (oneFormToCovForm (phi51 U) x).toLinearMap.smulRight Z := by
          ext v; simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]; rw [smul_comm]
        rw [covectorActML_def, covectorActML_def, h1, h2, mul_smul, endoActML_smul_left]
        simp only [RingHom.id_apply]
        module }
  have hL : L₁ = L₂ := linearMap_ext_coordVec U fun h ↦
    multilinearMap_fin4_ext_coordVec U fun i j k l ↦ by
      simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, _root_.sub_apply, _root_.smul_apply,
        smul_eq_mul]
      rw [toMultilinear_apply, ← covDeriv0k_def, covDeriv0k_riemann04_51, evalOneForm_smul,
        evalOneForm_phi51_kd]
      have hphi (a : Fin 5) :
          (oneFormToCovForm (phi51 U) x).toLinearMap (coordVec U a x) =
            -(1 / 2 : ℝ) * kd a 0 := by
        rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, ← evalOneForm_def,
          evalOneForm_phi51_kd]
      let v := ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x]
      have hv0 : Function.update v 0 (coordVec U h x) =
          ![coordVec U h x, coordVec U j x, coordVec U k x, coordVec U l x] := by
        ext r; fin_cases r <;> simp [v]
      have hv1 : Function.update v 1 (coordVec U h x) =
          ![coordVec U i x, coordVec U h x, coordVec U k x, coordVec U l x] := by
        ext r; fin_cases r <;> simp [v]
      have hv2 : Function.update v 2 (coordVec U h x) =
          ![coordVec U i x, coordVec U j x, coordVec U h x, coordVec U l x] := by
        ext r; fin_cases r <;> simp [v]
      have hv3 : Function.update v 3 (coordVec U h x) =
          ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U h x] := by
        ext r; fin_cases r <;> simp [v]
      have hw0 : v 0 = coordVec U i x := rfl
      have hw1 : v 1 = coordVec U j x := rfl
      have hw2 : v 2 = coordVec U k x := rfl
      have hw3 : v 3 = coordVec U l x := rfl
      change _ = _ * Rml v -
          covectorActML (oneFormToCovForm (phi51 U) x).toLinearMap (coordVec U h x) Rml v
      rw [covectorActML_apply, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3,
        hphi, hphi, hphi, hphi]
      dsimp only [v]
      simp only [Rml, toMultilinear_apply, evalCov_paperRiemann04CovForm,
        paperRiemann04_lc51_coordVec]
      ring
  have hL₁ : L₁ X = toMultilinear 𝓘(ℝ, Eucl 5) U 3
      (covFormConnOfCov 𝓘(ℝ, Eucl 5) U (lc51 U) 3
        (paperRiemann04CovForm (metric51 U) (lc51 U)) x X) := rfl
  have hL₂ : L₂ X = evalOneForm ((2 : ℝ) • phi51 U) x X • Rml -
      covectorActML (oneFormToCovForm (phi51 U) x).toLinearMap X Rml := rfl
  have hev := DFunLike.congr_fun (DFunLike.congr_fun hL X) w
  rw [hL₁, hL₂, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, toMultilinear_apply,
    toMultilinear_apply, ← covDeriv0k_def] at hev
  exact hev

theorem isChakiPseudosymmetric_51 (U : TopologicalSpace.Opens (Eucl 5)) :
    IsChakiPseudosymmetric (lc51 U) 3 (paperRiemann04CovForm (metric51 U) (lc51 U)) :=
  (isChakiPseudosymmetric_iff _ _ _).mpr
    ⟨phi51 U, fun x _ ↦
      (isChakiPseudosymmetricWith_iff _ _ _ _).mp (isChakiPseudosymmetricWith_51 U) x⟩

/-! ### 4. Negations of Deszcz and Ricci-Generalized Pseudosymmetry -/

private theorem tachibanaML_fin4_coordVec {U : TopologicalSpace.Opens (Eucl 5)} {x : U}
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ)
    (a b i j k l : Fin 5) :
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
  have hu0 (c : Fin 5) : (fun r ↦ coordVec U (Function.update ![i, j, k, l] 0 c r) x) =
      ![coordVec U c x, coordVec U j x, coordVec U k x, coordVec U l x] := by
    ext r; fin_cases r <;> rfl
  have hu1 (c : Fin 5) : (fun r ↦ coordVec U (Function.update ![i, j, k, l] 1 c r) x) =
      ![coordVec U i x, coordVec U c x, coordVec U k x, coordVec U l x] := by
    ext r; fin_cases r <;> rfl
  have hu2 (c : Fin 5) : (fun r ↦ coordVec U (Function.update ![i, j, k, l] 2 c r) x) =
      ![coordVec U i x, coordVec U j x, coordVec U c x, coordVec U l x] := by
    ext r; fin_cases r <;> rfl
  have hu3 (c : Fin 5) : (fun r ↦ coordVec U (Function.update ![i, j, k, l] 3 c r) x) =
      ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U c x] := by
    ext r; fin_cases r <;> rfl
  have hv0 : ![i, j, k, l] 0 = i := rfl
  have hv1 : ![i, j, k, l] 1 = j := rfl
  have hv2 : ![i, j, k, l] 2 = k := rfl
  have hv3 : ![i, j, k, l] 3 = l := rfl
  simp only [Fin.isValue, hv0, hv1, hv2, hv3, hu0, hu1, hu2, hu3]

theorem not_isDeszczPseudosymmetric_51 (U : TopologicalSpace.Opens (Eucl 5))
    (hU : U.1.Nonempty) :
    ¬ IsDeszczPseudosymmetric (metric51 U) (lc51 U)
      (paperRiemann04 (metric51 U) (lc51 U)) := by
  rw [isDeszczPseudosymmetric_iff]
  rintro ⟨L_R, hL⟩
  obtain ⟨pt, hpt⟩ := hU
  let x₀ : U := ⟨pt, hpt⟩
  have hQ0 : tachibanaML (metric51 U x₀).toBilinForm (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 0 x₀) (coordVec U 1 x₀)
      ![coordVec U 0 x₀, coordVec U 2 x₀, coordVec U 2 x₀, coordVec U 1 x₀] =
      (1 / 4 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * Real.exp (x₀.1 0) := by
    rw [tachibanaML_fin4_coordVec]
    simp only [ContinuousLinearMap.toBilinForm_apply, metric51_coordVec,
      paperRiemann04_lc51_coordVec]
    simp [G51, g51Diag, riemann04_51, alpha51]
    have hex := exp_neg_mul_exp (x₀.1 0)
    linear_combination (1 / 4 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * Real.exp (x₀.1 0) * hex
  have hQ0_pos : 0 < (1 / 4 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * Real.exp (x₀.1 0) := by
    positivity
  have hx₀ : x₀ ∈ DeszczLocus (metric51 U) (paperRiemann04 (metric51 U) (lc51 U)) := by
    rw [mem_deszczLocus_iff]
    refine ⟨coordVec U 0 x₀, coordVec U 1 x₀, fun h0 ↦ ?_⟩
    have hval := DFunLike.congr_fun h0
      ![coordVec U 0 x₀, coordVec U 2 x₀, coordVec U 2 x₀, coordVec U 1 x₀]
    rw [hQ0, _root_.zero_apply] at hval
    exact hQ0_pos.ne' hval
  have heq0 := DFunLike.congr_fun (hL x₀ hx₀ (coordVec U 0 x₀) (coordVec U 1 x₀))
    ![coordVec U 0 x₀, coordVec U 2 x₀, coordVec U 2 x₀, coordVec U 1 x₀]
  have hRR0 : curvatureActML (paperRiemann (lc51 U) x₀)
      (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 0 x₀) (coordVec U 1 x₀)
      ![coordVec U 0 x₀, coordVec U 2 x₀, coordVec U 2 x₀, coordVec U 1 x₀] = 0 := by
    rw [curvatureActML_apply, paperRiemann_lc51_coordVec]
    simp [alpha51]
  rw [hRR0, _root_.smul_apply, smul_eq_mul, hQ0] at heq0
  have hL0 : L_R x₀ = 0 := (mul_eq_zero.mp heq0.symm).resolve_right hQ0_pos.ne'
  have heq1 := DFunLike.congr_fun (hL x₀ hx₀ (coordVec U 2 x₀) (coordVec U 1 x₀))
    ![coordVec U 4 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 4 x₀]
  have hQ1 : tachibanaML (metric51 U x₀).toBilinForm (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 2 x₀) (coordVec U 1 x₀)
      ![coordVec U 4 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 4 x₀] =
      (1 / 4 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * Real.exp (x₀.1 0) := by
    rw [tachibanaML_fin4_coordVec]
    simp only [ContinuousLinearMap.toBilinForm_apply, metric51_coordVec,
      paperRiemann04_lc51_coordVec]
    simp [G51, g51Diag, riemann04_51, alpha51]
    have hex := exp_neg_mul_exp (x₀.1 0)
    linear_combination (1 / 4 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * Real.exp (x₀.1 0) * hex
  have hRR1 : curvatureActML (paperRiemann (lc51 U) x₀)
      (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 2 x₀) (coordVec U 1 x₀)
      ![coordVec U 4 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 4 x₀] =
      (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) := by
    have hact : curvatureActML (paperRiemann (lc51 U) x₀)
        (paperRiemann04 (metric51 U) (lc51 U) x₀)
        (coordVec U 2 x₀) (coordVec U 1 x₀) =
        alpha51 x₀.1 2 1 • tachibanaML (metric51 U x₀).toBilinForm
          (paperRiemann04 (metric51 U) (lc51 U) x₀) (coordVec U 2 x₀) (coordVec U 1 x₀) := by
      rw [curvatureActML_def, paperRiemann_lc51_coordVec, endoActML_smul_left, tachibanaML_def]
    rw [hact, _root_.smul_apply, smul_eq_mul, hQ1]
    simp only [alpha51, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, and_self, false_and]
    have hex := exp_neg_mul_exp (x₀.1 0)
    linear_combination (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) * hex
  rw [hRR1, _root_.smul_apply, smul_eq_mul, hL0, zero_mul] at heq1
  exact (by positivity : (0 : ℝ) < (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4)).ne' heq1

theorem not_isRicciGenPseudosymmetric_51 (U : TopologicalSpace.Opens (Eucl 5))
    (hU : U.1.Nonempty) :
    ¬ IsRicciGenPseudosymmetric (lc51 U) (paperRiemann04 (metric51 U) (lc51 U)) := by
  rw [isRicciGenPseudosymmetric_iff]
  rintro ⟨L_G, hL⟩
  obtain ⟨pt, hpt⟩ := hU
  let x₀ : U := ⟨pt, hpt⟩
  have hQ0 : tachibanaML (paperRicci (lc51 U) x₀) (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 4 x₀) (coordVec U 3 x₀)
      ![coordVec U 3 x₀, coordVec U 2 x₀, coordVec U 4 x₀, coordVec U 2 x₀] =
      -((1 / 16 : ℝ) * Real.exp (x₀.1 0)) := by
    rw [tachibanaML_fin4_coordVec]
    simp only [paperRicci_lc51_coordVec, paperRiemann04_lc51_coordVec]
    simp [S51, ricci51Diag, riemann04_51, alpha51, G51, g51Diag]
    have hex := exp_neg_mul_exp (x₀.1 0)
    linear_combination -(1 / 16 : ℝ) * Real.exp (x₀.1 0) * hex
  have hQ0_ne : -((1 / 16 : ℝ) * Real.exp (x₀.1 0)) ≠ 0 :=
    neg_ne_zero.mpr (by positivity : (0 : ℝ) < (1 / 16 : ℝ) * Real.exp (x₀.1 0)).ne'
  have hx₀ : x₀ ∈ RicciGenLocus (lc51 U) (paperRiemann04 (metric51 U) (lc51 U)) := by
    rw [mem_ricciGenLocus_iff]
    refine ⟨coordVec U 4 x₀, coordVec U 3 x₀, fun h0 ↦ ?_⟩
    have hval := DFunLike.congr_fun h0
      ![coordVec U 3 x₀, coordVec U 2 x₀, coordVec U 4 x₀, coordVec U 2 x₀]
    rw [hQ0, _root_.zero_apply] at hval
    exact hQ0_ne hval
  have hRR0 : curvatureActML (paperRiemann (lc51 U) x₀)
      (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 4 x₀) (coordVec U 3 x₀)
      ![coordVec U 3 x₀, coordVec U 2 x₀, coordVec U 4 x₀, coordVec U 2 x₀] = 0 := by
    have hact : curvatureActML (paperRiemann (lc51 U) x₀)
        (paperRiemann04 (metric51 U) (lc51 U) x₀)
        (coordVec U 4 x₀) (coordVec U 3 x₀) =
        alpha51 x₀.1 4 3 • tachibanaML (metric51 U x₀).toBilinForm
          (paperRiemann04 (metric51 U) (lc51 U) x₀) (coordVec U 4 x₀) (coordVec U 3 x₀) := by
      rw [curvatureActML_def, paperRiemann_lc51_coordVec, endoActML_smul_left, tachibanaML_def]
    rw [hact, _root_.smul_apply, smul_eq_mul, tachibanaML_fin4_coordVec]
    simp only [ContinuousLinearMap.toBilinForm_apply, metric51_coordVec,
      paperRiemann04_lc51_coordVec]
    simp [G51, g51Diag, riemann04_51, alpha51]
  have heq0 := DFunLike.congr_fun (hL x₀ hx₀ (coordVec U 4 x₀) (coordVec U 3 x₀))
    ![coordVec U 3 x₀, coordVec U 2 x₀, coordVec U 4 x₀, coordVec U 2 x₀]
  rw [hRR0, _root_.smul_apply, smul_eq_mul, hQ0] at heq0
  have hL0 : L_G x₀ = 0 := (mul_eq_zero.mp heq0.symm).resolve_right hQ0_ne
  have hRR1 : curvatureActML (paperRiemann (lc51 U) x₀)
      (paperRiemann04 (metric51 U) (lc51 U) x₀)
      (coordVec U 2 x₀) (coordVec U 1 x₀)
      ![coordVec U 4 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 4 x₀] =
      (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) := by
    have hact : curvatureActML (paperRiemann (lc51 U) x₀)
        (paperRiemann04 (metric51 U) (lc51 U) x₀)
        (coordVec U 2 x₀) (coordVec U 1 x₀) =
        alpha51 x₀.1 2 1 • tachibanaML (metric51 U x₀).toBilinForm
          (paperRiemann04 (metric51 U) (lc51 U) x₀) (coordVec U 2 x₀) (coordVec U 1 x₀) := by
      rw [curvatureActML_def, paperRiemann_lc51_coordVec, endoActML_smul_left, tachibanaML_def]
    rw [hact, _root_.smul_apply, smul_eq_mul, tachibanaML_fin4_coordVec]
    simp only [ContinuousLinearMap.toBilinForm_apply, metric51_coordVec,
      paperRiemann04_lc51_coordVec]
    simp [G51, g51Diag, riemann04_51, alpha51]
    have hex := exp_neg_mul_exp (x₀.1 0)
    linear_combination (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4) *
      (Real.exp (-x₀.1 0) * Real.exp (x₀.1 0) + 1) * hex
  have heq1 := DFunLike.congr_fun (hL x₀ hx₀ (coordVec U 2 x₀) (coordVec U 1 x₀))
    ![coordVec U 4 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 4 x₀]
  rw [hRR1, _root_.smul_apply, smul_eq_mul, hL0, zero_mul] at heq1
  exact (by positivity : (0 : ℝ) < (1 / 16 : ℝ) * Real.exp (x₀.1 0 + x₀.1 4)).ne' heq1

end Papers.arxiv_1405_2181
