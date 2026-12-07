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
public import Papers.arxiv_1405_2181.CoordFrames

/-!
# Example 5.2 of `arXiv:1405.2181v2`

Formalizes Example 5.2 (`main.tex` lines 719–733) on any open subset
`U : TopologicalSpace.Opens (Eucl 4)` with `∀ x ∈ U.1, 0 < x 0` (and `U52 = {x ∈ ℝ⁴ | 0 < x₀}`
as concrete connected witness) endowed with `g = x₀ (dx₀² + dx₁² + dx₂² + dx₃²)`, verifying
explicit curvature tensors, Roter type, Deszcz and Ricci-generalized pseudosymmetry, failure of
Chaki pseudosymmetry (on nonempty `U`), vanishing of `S ∧ S`, `S ∧ S²`, `S² ∧ S²`, and the exact
status of conditions `(B1)–(B4)` for `R, K, conh(R), P, S` under standard Lean axioms.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Domain, Metric, Connection, and Witness Point -/

/-- Open half-space `U52 = {x ∈ ℝ⁴ | 0 < x₀}` for Example 5.2. -/
def U52 : TopologicalSpace.Opens (Eucl 4) :=
  ⟨{x : Eucl 4 | 0 < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩

/-- Definitional membership predicate for `U52`. -/
@[simp]
theorem mem_U52_iff (x : Eucl 4) : x ∈ U52 ↔ 0 < x 0 := Iff.rfl

/-- Every point of `U52` has positive first coordinate. -/
theorem hU52_pos : ∀ x ∈ U52.1, 0 < x 0 := fun _ hx ↦ hx

/-- Basepoint witness `pt52 = (1, 0, 0, 0) ∈ U52`. -/
def pt52 : U52 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    change 0 < (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ)
      (EuclideanSpace.single 0 (1 : ℝ))
    simp⟩

/-- `pt52` has first coordinate `1` and remaining coordinates `0`. -/
@[simp]
theorem pt52_coord (i : Fin 4) : pt52.1.1 i = if i = 0 then 1 else 0 := by
  change (EuclideanSpace.proj (𝕜 := ℝ) i : Eucl 4 →L[ℝ] ℝ)
      (EuclideanSpace.single 0 (1 : ℝ)) = _
  simp

/-- The open half-space `U52` is nonempty and connected. -/
theorem isConnected_U52 : IsConnected (U52 : Set (Eucl 4)) := by
  refine ⟨⟨pt52.1, pt52.2⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x 0 at hx; change 0 < y 0 at hy; change 0 < (a • x + b • y) 0
  have hxy : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  rw [hxy]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))

/-- The open half-space `U52` is nonempty. -/
theorem nonempty_U52 : U52.1.Nonempty := isConnected_U52.nonempty

/-- Metric matrix `G52 x = x₀ • I₄` for Example 5.2. -/
def G52 (x : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  x 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Inverse metric matrix `G52inv x = x₀⁻¹ • I₄` for Example 5.2. -/
def G52inv (x : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (x 0)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ)

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun x : Eucl 4 ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ).contDiff

/-- Smoothness of all entries of `G52` on `U`. -/
theorem hG52 (U : TopologicalSpace.Opens (Eucl 4)) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ G52 x i j) U.1 := by
  have hfun : (fun x ↦ G52 x i j) = if i = j then (fun x : Eucl 4 ↦ x 0) else fun _ ↦ 0 := by
    funext x; by_cases h : i = j <;> simp [G52, h]
  rw [hfun]; split_ifs
  · exact contDiff_coord0.contDiffOn
  · exact contDiffOn_const

/-- Symmetry of `G52 x` for every `x : Eucl 4`. -/
theorem hSymm52 (x : Eucl 4) : (G52 x).IsSymm := by
  ext i j; simp [G52, Matrix.one_apply, eq_comm]

/-- Matrix inverse relation `G52 x * G52inv x = 1` on `U`. -/
theorem hInv52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0)
    {x : Eucl 4} (hx : x ∈ U.1) : G52 x * G52inv x = 1 := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  simp [G52, G52inv, smul_smul, hx0]

/-- Smooth nondegenerate metric `g` of Example 5.2 on `U`. -/
def metric52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 4)) (M := U) :=
  coordMetric U G52 G52inv (hG52 U) (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx)

/-- Definitional formula for `metric52`. -/
theorem metric52_def (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    metric52 U hU_pos =
      coordMetric U G52 G52inv (hG52 U) (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx) := by
  rfl

/-- Levi-Civita connection `∇` of `metric52 U hU_pos` on `U`. -/
def lc52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U → Type _) :=
  coordLC U G52 G52inv (hG52 U) (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx)

/-- Definitional formula for `lc52`. -/
theorem lc52_def (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    lc52 U hU_pos =
      coordLC U G52 G52inv (hG52 U) (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx) := by
  rfl

/-- Smoothness instance for `lc52`. -/
instance instContMDiffCovariantDerivativeLc52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) : ContMDiffCovariantDerivative (lc52 U hU_pos) ∞ :=
  instContMDiffCovariantDerivativeCoordLC U G52 G52inv (hG52 U)
    (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx)

/-- `lc52 U hU_pos` is the Levi-Civita connection of `metric52 U hU_pos`. -/
theorem isLeviCivitaConnection_lc52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    (metric52 U hU_pos).IsLeviCivitaConnection (lc52 U hU_pos) := by
  rw [metric52_def, lc52_def]
  exact isLeviCivitaConnection_coordLC U G52 G52inv (hG52 U)
    (fun x _ ↦ hSymm52 x) (fun _ hx ↦ hInv52 U hU_pos hx)

/-! ### 2. Kronecker Delta and Partial Derivative Helpers -/

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private def kd (a b : Fin 4) : ℝ := if a = b then 1 else 0

private theorem kd_eq (a b : Fin 4) : (if a = b then (1 : ℝ) else 0) = kd a b := rfl

private theorem kd_symm (a b : Fin 4) : kd a b = kd b a := by simp only [kd, eq_comm]

private theorem kd_00 : kd (0 : Fin 4) 0 = 1 := by simp [kd]

private theorem kd_0_left (a : Fin 4) : kd 0 a = kd a 0 := kd_symm 0 a

private theorem sum_kd_mul_left (a : Fin 4) (f : Fin 4 → ℝ) :
    ∑ m : Fin 4, kd a m * f m = f a := by simp [kd]

private theorem sum_kd_mul_right (a : Fin 4) (f : Fin 4 → ℝ) :
    ∑ m : Fin 4, f m * kd m a = f a := by simp [kd]

private theorem contDiffOn_const_mul_inv_pow (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (c : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x : Eucl 4 ↦ c * ((x 0) ^ k)⁻¹) U.1 :=
  contDiffOn_const.mul
    ((contDiff_coord0.contDiffOn.pow k).inv fun x hx ↦
      pow_ne_zero k (ne_of_gt (hU_pos x hx)))

private theorem coordDeriv_G52 (a b i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun y ↦ G52 y a b) i x = kd a b * kd i 0 := by
  let L : Eucl 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfun : (fun y ↦ G52 y a b) = fun y : Eucl 4 ↦ kd a b * L y := by
    funext y; by_cases h : a = b <;> simp [G52, kd, L, h]
  rw [hfun, coordDeriv_def, fderiv_const_mul L.differentiableAt, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change kd a b * (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ)) = kd a b * kd i 0
  simp [kd, eq_comm]

private theorem coordDeriv_const_mul_inv_pow (c : ℝ) (k : ℕ) (hk : k ≠ 0) {x : Eucl 4}
    (hx : x 0 ≠ 0) (i : Fin 4) :
    coordDeriv (fun y : Eucl 4 ↦ c * ((y 0) ^ k)⁻¹) i x =
      c * (-(k : ℝ) * ((x 0) ^ (k + 1))⁻¹ * kd i 0) := by
  let L : Eucl 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hmul : HasFDerivAt (fun y : Eucl 4 ↦ c * ((L y) ^ k)⁻¹)
      (c • (-((L x ^ k) ^ 2)⁻¹ • ((k • L x ^ (k - 1)) • L))) x :=
    ((hasDerivAt_inv (pow_ne_zero k hx)).comp_hasFDerivAt x (L.hasFDerivAt.pow k)).const_mul c
  rw [coordDeriv_def, show (fun y : Eucl 4 ↦ c * (y 0 ^ k)⁻¹) =
    fun y : Eucl 4 ↦ c * (L y ^ k)⁻¹ from rfl, hmul.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hL : L (EuclideanSpace.single i (1 : ℝ)) = kd i 0 := by
    change (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 4 →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)) = kd i 0
    simp [kd, eq_comm]
  rw [hL]; change c * (-((x 0 ^ k) ^ 2)⁻¹ * (↑k * x 0 ^ (k - 1) * kd i 0)) = _
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_sub_one, pow_succ]; field_simp [hx]

/-! ### 3. Explicit Christoffel, Curvature, Ricci, Scalar, and Squared-Ricci Formulas -/

private theorem coordChristoffel_52_kd (x : Eucl 4) (i j k : Fin 4) :
    coordChristoffel G52 G52inv x i j k =
      (1 / 2 : ℝ) * (x 0)⁻¹ * (kd j k * kd i 0 + kd i k * kd j 0 - kd i j * kd k 0) := by
  rw [coordChristoffel_def]
  have hinv (l : Fin 4) : G52inv x k l = (x 0)⁻¹ * kd k l := by
    by_cases h : k = l <;> simp [G52inv, kd, h]
  simp_rw [hinv, coordDeriv_G52, mul_assoc]; rw [← Finset.mul_sum, sum_kd_mul_left k]

/-- Explicit closed form for the Christoffel symbols of `G52`. -/
theorem coordChristoffel_52 (x : Eucl 4) (i j k : Fin 4) :
    coordChristoffel G52 G52inv x i j k =
      (1 / 2 : ℝ) * (x 0)⁻¹ *
        ((if j = k then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) +
         (if i = k then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) -
         (if i = j then (1 : ℝ) else 0) * (if k = 0 then (1 : ℝ) else 0)) := by
  simpa only [kd_eq] using coordChristoffel_52_kd x i j k

private theorem sum_christoffel52_mul (x : Eucl 4) (h a : Fin 4) (F : Fin 4 → ℝ) :
    ∑ m : Fin 4, coordChristoffel G52 G52inv x h a m * F m =
      (1 / (2 * x 0)) * (kd h 0 * F a + kd a 0 * F h - kd h a * F 0) := by
  simp_rw [coordChristoffel_52_kd]
  have hterm (m : Fin 4) :
      (1 / 2 : ℝ) * (x 0)⁻¹ * (kd a m * kd h 0 + kd h m * kd a 0 - kd h a * kd m 0) * F m =
        (1 / (2 * x 0)) * (kd a m * (kd h 0 * F m) + kd h m * (kd a 0 * F m) -
          (kd h a * F m) * kd m 0) := by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_kd_mul_left, sum_kd_mul_right]

private def R52num (i j k l : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * (kd j k * kd i l - kd i k * kd j l -
    3 * (kd i l * kd j 0 * kd k 0 + kd j k * kd i 0 * kd l 0 -
      kd i k * kd j 0 * kd l 0 - kd j l * kd i 0 * kd k 0))

private theorem coordRiemann13_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (i j k l : Fin 4) :
    coordRiemann13 G52 G52inv x i j k l = (x 0)⁻¹ * (x 0)⁻¹ * R52num i j k l := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  have hd (a b : Fin 4) :
      coordDeriv (fun y ↦ coordChristoffel G52 G52inv y b k l) a x =
        -(1 / (2 * (x 0) ^ 2)) * kd a 0 *
          (kd k l * kd b 0 + kd b l * kd k 0 - kd b k * kd l 0) := by
    let c : ℝ := (1 / 2 : ℝ) * (kd k l * kd b 0 + kd b l * kd k 0 - kd b k * kd l 0)
    have hfun :
        (fun y ↦ coordChristoffel G52 G52inv y b k l) = fun y : Eucl 4 ↦ c * (y 0 ^ 1)⁻¹ := by
      funext y; rw [coordChristoffel_52_kd]; simp only [c, pow_one]; ring
    rw [hfun, coordDeriv_const_mul_inv_pow c 1 one_ne_zero hx0 a]
    simp only [c, Nat.cast_one, Nat.reduceAdd]; ring
  have hsum (a b : Fin 4) :
      ∑ m : Fin 4, coordChristoffel G52 G52inv x a k m * coordChristoffel G52 G52inv x b m l =
        (1 / (4 * (x 0) ^ 2)) *
          (kd k 0 * (kd a l * kd b 0 + kd b l * kd a 0 - kd b a * kd l 0) +
           kd a 0 * (kd k l * kd b 0 + kd b l * kd k 0 - kd b k * kd l 0) -
           kd a k * (kd 0 l * kd b 0 + kd b l * kd 0 0 - kd b 0 * kd l 0)) := by
    rw [sum_christoffel52_mul x a k (fun m ↦ coordChristoffel G52 G52inv x b m l)]
    simp_rw [coordChristoffel_52_kd]; ring
  rw [coordRiemann13_def, hd i j, hd j i, Finset.sum_sub_distrib, hsum j i, hsum i j, kd_00,
    kd_symm i j, kd_symm 0 l]
  simp only [R52num]; field_simp [hx0]; ring

/-- Explicit closed form for the `(1, 3)` Riemann tensor of `G52` on `U`. -/
theorem coordRiemann13_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (i j k l : Fin 4) :
    coordRiemann13 G52 G52inv x i j k l =
      (1 / (4 * (x 0) ^ 2)) *
        ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0) -
         (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) -
         3 * ((if i = l then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0) +
              (if j = k then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if i = k then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0))) := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  rw [coordRiemann13_52_kd U hU_pos hx]; simp only [R52num, kd_eq]; field_simp [hx0]

private theorem coordRiemann04_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (i j k l : Fin 4) :
    coordRiemann04 G52 G52inv x i j k l = (x 0)⁻¹ * R52num i j k l := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  have hG (m : Fin 4) : G52 x m l = kd m l * x 0 := by by_cases h : m = l <;> simp [G52, kd, h]
  rw [coordRiemann04_def]
  simp_rw [hG, ← mul_assoc, ← Finset.sum_mul, sum_kd_mul_right, coordRiemann13_52_kd U hU_pos hx]
  field_simp [hx0]

/-- Explicit closed form for the `(0, 4)` Riemann tensor of `G52` on `U`. -/
theorem coordRiemann04_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (i j k l : Fin 4) :
    coordRiemann04 G52 G52inv x i j k l =
      (1 / (4 * x 0)) *
        ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0) -
         (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) -
         3 * ((if i = l then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0) +
              (if j = k then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if i = k then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0))) := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  rw [coordRiemann04_52_kd U hU_pos hx]; simp only [R52num, kd_eq]; field_simp [hx0]

private theorem paperRiemann04_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (i j k l : Fin 4) :
    paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      (x.1 0)⁻¹ * R52num i j k l := by
  simpa only [metric52_def, lc52_def] using
    (paperRiemann04_coordLC_coordVec U G52 G52inv (hG52 U)
      (fun y _ ↦ hSymm52 y) (fun _ hy ↦ hInv52 U hU_pos hy) x i j k l).trans
      (coordRiemann04_52_kd U hU_pos x.2 i j k l)

private theorem paperRiemann04_52_vec (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (idx : Fin 4 → Fin 4) :
    paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x (fun r ↦ coordVec U (idx r) x) =
      (x.1 0)⁻¹ * R52num (idx 0) (idx 1) (idx 2) (idx 3) := by
  rw [← paperRiemann04_52_kd U hU_pos x (idx 0) (idx 1) (idx 2) (idx 3)]
  congr 1; ext s; fin_cases s <;> rfl

/-- Explicit evaluation of `paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)` on coordinate
vectors. -/
theorem paperRiemann04_52_coordVec (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (i j k l : Fin 4) :
    paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      (1 / (4 * x.1 0)) *
        ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0) -
         (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) -
         3 * ((if i = l then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0) +
              (if j = k then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if i = k then (1 : ℝ) else 0) * (if j = 0 then (1 : ℝ) else 0) *
              (if l = 0 then (1 : ℝ) else 0) -
              (if j = l then (1 : ℝ) else 0) * (if i = 0 then (1 : ℝ) else 0) *
              (if k = 0 then (1 : ℝ) else 0))) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  rw [paperRiemann04_52_kd]; simp only [R52num, kd_eq]; field_simp [hx0]

private theorem coordRicci_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (j k : Fin 4) :
    coordRicci G52 G52inv x j k = -(3 / (2 * (x 0) ^ 2)) * kd j 0 * kd k 0 := by
  have hx0 : x 0 ≠ 0 := ne_of_gt (hU_pos x hx)
  rw [coordRicci_def]; simp_rw [coordRiemann13_52_kd U hU_pos hx, R52num]; rw [Fin.sum_univ_four]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp [kd] <;> field_simp [hx0] <;> ring

/-- Explicit closed form for the Ricci tensor `coordRicci G52 G52inv` on `U`. -/
theorem coordRicci_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {x : Eucl 4} (hx : x ∈ U.1) (j k : Fin 4) :
    coordRicci G52 G52inv x j k = if j = 0 ∧ k = 0 then -(3 / (2 * (x 0) ^ 2)) else 0 := by
  rw [coordRicci_52_kd U hU_pos hx]
  by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [kd, hj, hk]

/-- Diagonal form `S = diag(-3 / (2 x₀²), 0, 0, 0)` on coordinate basis vectors. -/
theorem paperRicci_52_coordVec (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (j k : Fin 4) :
    paperRicci (lc52 U hU_pos) x (coordVec U j x) (coordVec U k x) =
      if j = 0 ∧ k = 0 then -(3 / (2 * (x.1 0) ^ 2)) else 0 := by
  simpa only [lc52_def] using
    (paperRicci_coordLC_coordVec U G52 G52inv (hG52 U)
      (fun y _ ↦ hSymm52 y) (fun _ hy ↦ hInv52 U hU_pos hy) x j k).trans
      (coordRicci_52 U hU_pos x.2 j k)

private theorem paperRicci_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (j k : Fin 4) :
    paperRicci (lc52 U hU_pos) x (coordVec U j x) (coordVec U k x) =
      -(3 / (2 * (x.1 0) ^ 2)) * kd j 0 * kd k 0 := by
  simpa only [lc52_def] using
    (paperRicci_coordLC_coordVec U G52 G52inv (hG52 U)
      (fun y _ ↦ hSymm52 y) (fun _ hy ↦ hInv52 U hU_pos hy) x j k).trans
      (coordRicci_52_kd U hU_pos x.2 j k)

/-- Explicit scalar curvature `κ = -3 / (2 x₀³)` for Example 5.2. -/
theorem paperScalar_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    paperScalar (metric52 U hU_pos) (lc52 U hU_pos) x = -3 / (2 * (x.1 0) ^ 3) := by
  have hsc : paperScalar (metric52 U hU_pos) (lc52 U hU_pos) x = coordScalar G52 G52inv x.1 := by
    simpa only [metric52_def, lc52_def] using
      paperScalar_coordLC U G52 G52inv (hG52 U) (fun y _ ↦ hSymm52 y)
        (fun _ hy ↦ hInv52 U hU_pos hy) x
  have hinv (j k : Fin 4) : G52inv x.1 j k = (x.1 0)⁻¹ * kd j k := by
    by_cases h : j = k <;> simp [G52inv, kd, h]
  rw [hsc, coordScalar_def]
  simp_rw [hinv, coordRicci_52_kd U hU_pos x.2, mul_assoc, ← Finset.mul_sum, sum_kd_mul_left]
  simp [kd]; ring

/-- Diagonal form `S² = diag(9 / (4 x₀⁵), 0, 0, 0)` on coordinate basis vectors. -/
theorem paperRicciSq_52_coordVec (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (i j : Fin 4) :
    paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x (coordVec U i x) (coordVec U j x) =
      if i = 0 ∧ j = 0 then 9 / (4 * (x.1 0) ^ 5) else 0 := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  have hsq :
      paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x (coordVec U i x) (coordVec U j x) =
        coordRicciSq G52 G52inv x.1 i j := by
    simpa only [metric52_def, lc52_def] using
      paperRicciSq_coordLC_coordVec U G52 G52inv (hG52 U)
        (fun y _ ↦ hSymm52 y) (fun _ hy ↦ hInv52 U hU_pos hy) x i j
  have hinv (a b : Fin 4) : G52inv x.1 a b = (x.1 0)⁻¹ * kd a b := by
    by_cases h : a = b <;> simp [G52inv, kd, h]
  have hinner (a : Fin 4) :
      ∑ b : Fin 4, coordRicci G52 G52inv x.1 i a * G52inv x.1 a b *
          coordRicci G52 G52inv x.1 b j =
        (9 / (4 * (x.1 0) ^ 5)) * kd i 0 * kd j 0 * kd a 0 := by
    have hterm (b : Fin 4) :
        coordRicci G52 G52inv x.1 i a * G52inv x.1 a b * coordRicci G52 G52inv x.1 b j =
          (9 / (4 * (x.1 0) ^ 5)) * kd i 0 * kd j 0 * (kd a 0 * (kd a b * kd b 0)) := by
      rw [coordRicci_52_kd U hU_pos x.2, coordRicci_52_kd U hU_pos x.2, hinv]
      field_simp [hx0]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_kd_mul_left]
    have haa : kd a 0 * kd a 0 = kd a 0 := by by_cases h : a = 0 <;> simp [kd, h]
    rw [haa]
  rw [hsq, coordRicciSq_def]
  simp_rw [hinner, ← Finset.mul_sum]
  have hsum : ∑ a : Fin 4, kd a 0 = 1 := by simp [kd]
  rw [hsum, mul_one]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [kd, hi, hj]

/-! ### 4. Conformal Flatness, Roter Type, and Kulkarni–Nomizu Identities -/

private theorem metric52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (i j : Fin 4) :
    metric52 U hU_pos x (coordVec U i x) (coordVec U j x) = x.1 0 * kd i j := by
  rw [metric52_def, coordMetric_apply_coordVec]
  by_cases h : i = j <;> simp [G52, kd, h]

/-- The Weyl conformal curvature tensor `weyl04` vanishes everywhere on `U`. -/
theorem weyl04_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    weyl04 (metric52 U hU_pos) (lc52 U hU_pos) x = 0 := by
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  simp only [weyl04_apply, zero_apply, finrank_euclideanSpace_fin, paperScalar_52,
    paperRiemann04_52_kd, Nat.cast_ofNat, kulkarniNomizu_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ContinuousLinearMap.toBilinForm_apply, paperRicci_52_kd, metric52_kd, R52num]
  field_simp [hx0]; ring

/-- `(U, metric52 U hU_pos)` is a Roter-type manifold (`eqr`). -/
theorem isRoterType_52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsRoterType (metric52 U hU_pos) (lc52 U hU_pos) :=
  isRoterType_of_weyl04_eq_zero (weyl04_52 U hU_pos)

/-- `(U, metric52 U hU_pos)` is also a generalized Roter-type manifold (`eqgr`). -/
theorem isGenRoterType_52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsGenRoterType (metric52 U hU_pos) (lc52 U hU_pos) :=
  (isRoterType_52 U hU_pos).isGenRoterType

private theorem kulkarniNomizu_rankOne_eq_zero (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (c₁ c₂ : ℝ) (A B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x))
    (hA : ∀ i j : Fin 4, A (coordVec U i x) (coordVec U j x) = c₁ * kd i 0 * kd j 0)
    (hB : ∀ i j : Fin 4, B (coordVec U i x) (coordVec U j x) = c₂ * kd i 0 * kd j 0) :
    kulkarniNomizu A B = 0 := by
  have hev (C : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x)) (c : ℝ)
      (hC : ∀ i j : Fin 4, C (coordVec U i x) (coordVec U j x) = c * kd i 0 * kd j 0)
      (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      C u v = c * coordProj U 0 x u * coordProj U 0 x v := by
    conv_lhs => rw [← sum_coordProj_smul_coordVec U x u, ← sum_coordProj_smul_coordVec U x v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hC]
    simp [kd]; ring
  ext u v w z; simp only [kulkarniNomizu_apply, LinearMap.zero_apply, hev A c₁ hA, hev B c₂ hB]
  ring

private theorem paperRicciSq_52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (i j : Fin 4) :
    paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x (coordVec U i x) (coordVec U j x) =
      (9 / (4 * (x.1 0) ^ 5)) * kd i 0 * kd j 0 := by
  rw [paperRicciSq_52_coordVec]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [kd, hi, hj]

/-- In Example 5.2, `S ∧ S = 0` everywhere on `U`. -/
theorem kulkarniNomizu_ricci_ricci_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    kulkarniNomizu (paperRicci (lc52 U hU_pos) x) (paperRicci (lc52 U hU_pos) x) = 0 :=
  kulkarniNomizu_rankOne_eq_zero U x _ _ _ _
    (paperRicci_52_kd U hU_pos x) (paperRicci_52_kd U hU_pos x)

/-- In Example 5.2, `S ∧ S² = 0` everywhere on `U`. -/
theorem kulkarniNomizu_ricci_ricciSq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    kulkarniNomizu (paperRicci (lc52 U hU_pos) x)
      (paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x) = 0 :=
  kulkarniNomizu_rankOne_eq_zero U x _ _ _ _
    (paperRicci_52_kd U hU_pos x) (paperRicciSq_52_kd U hU_pos x)

/-- In Example 5.2, `S² ∧ S² = 0` everywhere on `U`. -/
theorem kulkarniNomizu_ricciSq_ricciSq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    kulkarniNomizu (paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x)
      (paperRicciSq (metric52 U hU_pos) (lc52 U hU_pos) x) = 0 :=
  kulkarniNomizu_rankOne_eq_zero U x _ _ _ _
    (paperRicciSq_52_kd U hU_pos x) (paperRicciSq_52_kd U hU_pos x)

/-! ### 5. Deszcz and Ricci-Generalized Pseudosymmetry (`R · R = -1/(2 x₀³) Q(g, R) = Q(S, R)`) -/

private theorem endoActML_kulkarniNomizu_self_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : BilinForm ℝ V) (E₁ E₂ : V →ₗ[ℝ] V)
    (h : ∀ u v : V, D (E₁ u) v + D u (E₁ v) = D (E₂ u) v + D u (E₂ v)) :
    endoActML E₁ (quadToML (kulkarniNomizu D D)) =
      endoActML E₂ (quadToML (kulkarniNomizu D D)) := by
  ext w
  simp only [endoActML_apply, Fin.sum_univ_four, quadToML_apply, kulkarniNomizu_apply,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  linear_combination
    (-2 * D (w 1) (w 2)) * h (w 0) (w 3) + (-2 * D (w 0) (w 3)) * h (w 1) (w 2) +
    (2 * D (w 1) (w 3)) * h (w 0) (w 2) + (2 * D (w 0) (w 2)) * h (w 1) (w 3)

private theorem D52_coord (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (a b : Fin 4) :
    (paperRicci (lc52 U hU_pos) x -
        (-1 / (2 * (x.1 0) ^ 3)) • (metric52 U hU_pos x).toBilinForm)
        (coordVec U a x) (coordVec U b x) =
      (1 / (2 * (x.1 0) ^ 2)) * (kd a b - 3 * kd a 0 * kd b 0) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  change paperRicci (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) -
    (-1 / (2 * (x.1 0) ^ 3)) * metric52 U hU_pos x (coordVec U a x) (coordVec U b x) = _
  rw [paperRicci_52_kd, metric52_kd]; field_simp [hx0]; ring

private theorem D52_symm (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    let D : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
      paperRicci (lc52 U hU_pos) x - (-1 / (2 * (x.1 0) ^ 3)) • (metric52 U hU_pos x).toBilinForm
    D u v = D v u := by
  intro D
  have heq : D = D.flip := bilinForm_ext_coordVec U fun i j ↦ by
    change D (coordVec U i x) (coordVec U j x) = D (coordVec U j x) (coordVec U i x)
    rw [D52_coord, D52_coord, kd_symm i j]; ring
  exact DFunLike.congr_fun (DFunLike.congr_fun heq u) v

private theorem paperRiemann04_eq_kulkarni_D52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    let D : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
      paperRicci (lc52 U hU_pos) x - (-1 / (2 * (x.1 0) ^ 3)) • (metric52 U hU_pos x).toBilinForm
    paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x =
      ((x.1 0) ^ 3 / 2) • quadToML (kulkarniNomizu D D) := by
  intro D
  refine multilinearMap_fin4_ext_coordVec U fun i j k l ↦ ?_
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  rw [_root_.smul_apply, quadToML_apply, smul_eq_mul, kulkarniNomizu_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [paperRiemann04_52_kd, D52_coord U hU_pos x i l, D52_coord U hU_pos x j k,
    D52_coord U hU_pos x i k, D52_coord U hU_pos x j l]
  simp only [R52num]; field_simp [hx0]; ring

/-- Global curvature derivation equality `R · R = (-1 / (2 x₀³)) Q(g, R)` on `U`. -/
theorem curvatureActML_eq_tachibanaML_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    curvatureActML (paperRiemann (lc52 U hU_pos) x)
        (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) =
      (-1 / (2 * (x.1 0) ^ 3)) •
        tachibanaML (metric52 U hU_pos x).toBilinForm
          (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  let L : ℝ := -1 / (2 * (x.1 0) ^ 3)
  let D : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
    paperRicci (lc52 U hU_pos) x - L • (metric52 U hU_pos x).toBilinForm
  have hR := paperRiemann04_eq_kulkarni_D52 U hU_pos x; dsimp only at hR
  ext X Y w
  rw [Pi.smul_apply, Pi.smul_apply, curvatureActML_def, tachibanaML_def]
  rw [← endoActML_smul_left L]
  rw [hR]
  simp only [endoActML_smul_right, _root_.smul_apply, smul_eq_mul]
  congr 1
  refine DFunLike.congr_fun (endoActML_kulkarniNomizu_self_congr D _ _ fun u v ↦ ?_) w
  have hD_coord (a b : Fin 4) :
      D (coordVec U a x) (coordVec U b x) =
        (1 / (2 * (x.1 0) ^ 2)) * (kd a b - 3 * kd a 0 * kd b 0) :=
    D52_coord U hU_pos x a b
  have hR1 (p q r s : Fin 4) :
      D (paperRiemann (lc52 U hU_pos) x (coordVec U p x) (coordVec U q x) (coordVec U r x))
          (coordVec U s x) =
        (1 / (2 * (x.1 0) ^ 2)) * (coordRiemann13 G52 G52inv x.1 p q r s -
          3 * coordRiemann13 G52 G52inv x.1 p q r 0 * kd s 0) := by
    have hpr :
        paperRiemann (lc52 U hU_pos) x (coordVec U p x) (coordVec U q x) (coordVec U r x) =
          ∑ m : Fin 4, coordRiemann13 G52 G52inv x.1 p q r m • coordVec U m x := by
      simpa only [lc52_def] using paperRiemann_coordLC_coordVec U G52 G52inv (hG52 U)
        (fun y _ ↦ hSymm52 y) (fun _ hy ↦ hInv52 U hU_pos hy) x p q r
    rw [hpr, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hD_coord,
      show ∀ m, coordRiemann13 G52 G52inv x.1 p q r m *
        ((1 / (2 * x.1 0 ^ 2)) * (kd m s - 3 * kd m 0 * kd s 0)) =
        (1 / (2 * x.1 0 ^ 2)) * (coordRiemann13 G52 G52inv x.1 p q r m * kd m s -
          coordRiemann13 G52 G52inv x.1 p q r m * kd m 0 * (3 * kd s 0)) from fun _ ↦ by ring,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_kd_mul_right]
    ring
  have hbasis (a b i j : Fin 4) :
      D (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) (coordVec U i x))
          (coordVec U j x) +
        D (coordVec U i x)
          (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) (coordVec U j x)) =
      L * (D ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) (coordVec U b x)
            (coordVec U i x)) (coordVec U j x) +
          D (coordVec U i x)
            ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) (coordVec U b x)
              (coordVec U j x))) := by
    rw [D52_symm U hU_pos x (coordVec U i x), hR1 a b i j, hR1 a b j i]
    simp only [coordRiemann13_52_kd U hU_pos x.2, LinearMap.BilinForm.wedgeEndo_apply, map_sub,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, metric52_kd, hD_coord, R52num, kd_00, kd_0_left]
    rw [kd_symm i a, kd_symm i b]
    simp only [L]; field_simp [hx0]; ring
  have hv (a b i : Fin 4) (v' : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      D (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) (coordVec U i x)) v' +
        D (coordVec U i x)
          (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) v') =
      L * (D ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) (coordVec U b x)
            (coordVec U i x)) v' +
          D (coordVec U i x)
            ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) (coordVec U b x) v'))
              := by
    rw [← sum_coordProj_smul_coordVec U x v']
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination coordProj U j x v' * hbasis a b i j
  have hu (a b : Fin 4) (u' v' : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      D (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) u') v' +
        D u' (paperRiemann (lc52 U hU_pos) x (coordVec U a x) (coordVec U b x) v') =
      L * (D ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) (coordVec U b x) u') v' +
          D u' ((metric52 U hU_pos x).toBilinForm.wedgeEndo
            (coordVec U a x) (coordVec U b x) v')) := by
    rw [← sum_coordProj_smul_coordVec U x u']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination coordProj U i x u' * hv a b i v'
  have hY (a : Fin 4) (Y' u' v' : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      D (paperRiemann (lc52 U hU_pos) x (coordVec U a x) Y' u') v' +
        D u' (paperRiemann (lc52 U hU_pos) x (coordVec U a x) Y' v') =
      L * (D ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) Y' u') v' +
          D u' ((metric52 U hU_pos x).toBilinForm.wedgeEndo (coordVec U a x) Y' v')) := by
    rw [← sum_coordProj_smul_coordVec U x Y']
    simp only [← LinearMap.BilinForm.wedgeEndoBilin_apply]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [LinearMap.BilinForm.wedgeEndoBilin_apply]
    linear_combination coordProj U b x Y' * hu a b u' v'
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_add,
    ← LinearMap.BilinForm.wedgeEndoBilin_apply]
  rw [← sum_coordProj_smul_coordVec U x X]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.BilinForm.wedgeEndoBilin_apply]
  linear_combination coordProj U a x X * hY a Y u v

/-- Global curvature derivation equality `R · R = Q(S, R)` on `U`. -/
theorem curvatureActML_eq_ricciTachibanaML_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) :
    curvatureActML (paperRiemann (lc52 U hU_pos) x)
        (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) =
      tachibanaML (paperRicci (lc52 U hU_pos) x)
        (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) := by
  let L : ℝ := -1 / (2 * (x.1 0) ^ 3)
  let D : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
    paperRicci (lc52 U hU_pos) x - L • (metric52 U hU_pos x).toBilinForm
  have hsymm (a b : TangentSpace 𝓘(ℝ, Eucl 4) x) : D a b = D b a := D52_symm U hU_pos x a b
  have hD_null (X Y : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      endoActML (D.wedgeEndo X Y) (quadToML (kulkarniNomizu D D)) = 0 := by
    have h0 := endoActML_kulkarniNomizu_self_congr D (D.wedgeEndo X Y) 0 fun u v ↦ by
      simp only [LinearMap.BilinForm.wedgeEndo_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, map_zero, add_zero, smul_eq_mul]
      rw [hsymm u X, hsymm u Y]; ring
    rwa [endoActML_zero_left] at h0
  rw [curvatureActML_eq_tachibanaML_52]
  have hS : paperRicci (lc52 U hU_pos) x = D + L • (metric52 U hU_pos x).toBilinForm := by simp [D]
  ext X Y w
  rw [Pi.smul_apply, Pi.smul_apply, hS, tachibanaML_add_left, tachibanaML_smul_left,
    _root_.add_apply, _root_.smul_apply]
  have hD0 :
      tachibanaML D (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) X Y w = 0 := by
    have hR := paperRiemann04_eq_kulkarni_D52 U hU_pos x; dsimp only at hR
    rw [tachibanaML_def, hR, endoActML_smul_right, _root_.smul_apply, hD_null X Y,
      _root_.zero_apply, smul_zero]
  rw [hD0, zero_add]

/-- Every point of `U` belongs to the Deszcz locus `U_R`. -/
theorem deszczLocus_52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    DeszczLocus (metric52 U hU_pos) (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) =
      Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [mem_deszczLocus_iff]
  refine ⟨coordVec U 0 x, coordVec U 1 x, fun h0 ↦ ?_⟩
  have hv := DFunLike.congr_fun h0
    ![coordVec U 0 x, coordVec U 2 x, coordVec U 1 x, coordVec U 2 x]
  have hvec : ![coordVec U 0 x, coordVec U 2 x, coordVec U 1 x, coordVec U 2 x] =
      fun s ↦ coordVec U (![0, 2, 1, 2] s) x := by ext s; fin_cases s <;> rfl
  rw [hvec, tachibanaML_coordVec, _root_.zero_apply, Fin.sum_univ_four] at hv
  simp only [paperRiemann04_52_vec, R52num, ContinuousLinearMap.toBilinForm_apply, metric52_kd,
    Function.update_apply, kd] at hv
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  norm_num at hv; field_simp [hx0] at hv; norm_num at hv

/-- Every point of `U` belongs to the Ricci-generalized pseudosymmetry locus `U_G`. -/
theorem ricciGenLocus_52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    RicciGenLocus (lc52 U hU_pos) (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) =
      Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  rw [mem_ricciGenLocus_iff]
  have hmem :
      x ∈ DeszczLocus (metric52 U hU_pos) (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) := by
    rw [deszczLocus_52]; trivial
  rcases (mem_deszczLocus_iff _ _ _).mp hmem with ⟨X, Y, hne⟩
  refine ⟨X, Y, ?_⟩
  have heq :
      tachibanaML (paperRicci (lc52 U hU_pos) x)
          (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) X Y =
        (-1 / (2 * (x.1 0) ^ 3)) •
          tachibanaML (metric52 U hU_pos x).toBilinForm
            (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x) X Y :=
    (congrArg (fun M ↦ M Y)
      (congrFun (curvatureActML_eq_ricciTachibanaML_52 U hU_pos x) X)).symm.trans
      (congrArg (fun M ↦ M Y) (congrFun (curvatureActML_eq_tachibanaML_52 U hU_pos x) X))
  rw [heq]
  exact smul_ne_zero
    (div_ne_zero (by norm_num)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 (ne_of_gt (hU_pos x.1 x.2))))) hne

/-- `(U, metric52 U hU_pos)` is Deszcz pseudosymmetric with function `-1 / (2 x₀³)`. -/
theorem isDeszczPseudosymmetricWith_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsDeszczPseudosymmetricWith (metric52 U hU_pos) (lc52 U hU_pos)
      (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos))
      (fun x ↦ -1 / (2 * (x.1 0) ^ 3)) := by
  rw [isDeszczPseudosymmetricWith_iff]; intro x _ X Y
  exact congrArg (fun f ↦ f Y) (congrFun (curvatureActML_eq_tachibanaML_52 U hU_pos x) X)

/-- `(U, metric52 U hU_pos)` is Deszcz pseudosymmetric. -/
theorem isDeszczPseudosymmetric_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsDeszczPseudosymmetric (metric52 U hU_pos) (lc52 U hU_pos)
      (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) := by
  rw [isDeszczPseudosymmetric_iff]
  exact ⟨_, (isDeszczPseudosymmetricWith_iff _ _ _ _).mp
    (isDeszczPseudosymmetricWith_52 U hU_pos)⟩

/-- `(U, metric52 U hU_pos)` is Ricci-generalized pseudosymmetric with function `1`. -/
theorem isRicciGenPseudosymmetricWith_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsRicciGenPseudosymmetricWith (lc52 U hU_pos)
      (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) (fun _ ↦ 1) := by
  rw [isRicciGenPseudosymmetricWith_iff]; intro x _ X Y
  rw [one_smul]
  exact congrArg (fun f ↦ f Y) (congrFun (curvatureActML_eq_ricciTachibanaML_52 U hU_pos x) X)

/-- `(U, metric52 U hU_pos)` is Ricci-generalized pseudosymmetric. -/
theorem isRicciGenPseudosymmetric_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    IsRicciGenPseudosymmetric (lc52 U hU_pos)
      (paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos)) := by
  rw [isRicciGenPseudosymmetric_iff]
  exact ⟨_, (isRicciGenPseudosymmetricWith_iff _ _ _).mp
    (isRicciGenPseudosymmetricWith_52 U hU_pos)⟩

/-! ### 6. Covariant Derivatives, Failure of Chaki Pseudosymmetry, and Conditions `(B1)–(B4)` -/

private def S52comp (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k ↦ -(3 / (2 * (z 0) ^ 2)) * kd j 0 * kd k 0

private def conh52num (i j k l : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * (kd i l * kd j k - kd i k * kd j l)

private def K52num (i j k l : Fin 4) : ℝ :=
  R52num i j k l + (1 / 8 : ℝ) * (kd i l * kd j k - kd i k * kd j l)

private def P52num (i j k l : Fin 4) : ℝ :=
  R52num i j k l +
    (1 / 2 : ℝ) * (kd j 0 * kd k 0 * kd i l - kd i 0 * kd k 0 * kd j l)

private theorem contDiffOn_S52comp (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ S52comp z a b) U.1 := by
  rw [show (fun z ↦ S52comp z a b) =
      fun z ↦ (-(3 / 2 : ℝ) * kd a 0 * kd b 0) * ((z 0) ^ 2)⁻¹ by
    funext z; simp only [S52comp]; ring]
  exact contDiffOn_const_mul_inv_pow U hU_pos _ 2

private theorem contDiffOn_inv1_mul (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c d : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ (z 0)⁻¹ * N a b c d) U.1 := by
  rw [show (fun z : Eucl 4 ↦ (z 0)⁻¹ * N a b c d) = fun z ↦ N a b c d * ((z 0) ^ 1)⁻¹ by
    funext z; simp [mul_comm]]
  exact contDiffOn_const_mul_inv_pow U hU_pos _ 1

private theorem paperRicciCovForm_eq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    paperRicciCovForm (lc52 U hU_pos) = coordBilin U S52comp := by
  funext x; refine covForm_ext_coordVec U 1 fun idx ↦ ?_
  have h1 : (fun s : Fin 2 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x] := by ext s; fin_cases s <;> rfl
  simp only [h1, evalCov_paperRicciCovForm, evalCov_coordBilin_coordVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, paperRicci_52_kd, S52comp]

private theorem tensor04CovForm_eq_inv1_52 (U : TopologicalSpace.Opens (Eucl 4))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y)
    (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ (x : U) (i j k l : Fin 4),
      evalCov 𝓘(ℝ, Eucl 4) U 3 (T x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      (x.1 0)⁻¹ * N i j k l) :
    T = coordTensor04 U (fun z i j k l ↦ (z 0)⁻¹ * N i j k l) := by
  funext x; refine covForm_ext_coordVec U 3 fun idx ↦ ?_
  have hvec : (fun s : Fin 4 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x,
        coordVec U (idx 2) x, coordVec U (idx 3) x] := by ext s; fin_cases s <;> rfl
  rw [hvec, hT x (idx 0) (idx 1) (idx 2) (idx 3), evalCov_coordTensor04_coordVec]

private theorem paperRiemann04CovForm_eq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos) =
      coordTensor04 U (fun z i j k l ↦ (z 0)⁻¹ * R52num i j k l) :=
  tensor04CovForm_eq_inv1_52 U _ R52num fun x i j k l ↦ by
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_52_kd]

private theorem conharmonic04CovForm_eq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    conharmonic04CovForm (metric52 U hU_pos) (lc52 U hU_pos) =
      coordTensor04 U (fun z i j k l ↦ (z 0)⁻¹ * conh52num i j k l) := by
  refine tensor04CovForm_eq_inv1_52 U _ conh52num fun x i j k l ↦ ?_
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  simp only [evalCov_conharmonic04CovForm, conharmonic04_apply, finrank_euclideanSpace_fin,
    kulkarniNomizu_apply, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ContinuousLinearMap.toBilinForm_apply, paperRiemann04_52_kd, paperRicci_52_kd, metric52_kd,
    R52num, conh52num]
  field_simp [hx0]; ring

private theorem concircular04CovForm_eq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    concircular04CovForm (metric52 U hU_pos) (lc52 U hU_pos) =
      coordTensor04 U (fun z i j k l ↦ (z 0)⁻¹ * K52num i j k l) := by
  refine tensor04CovForm_eq_inv1_52 U _ K52num fun x i j k l ↦ ?_
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  simp only [evalCov_concircular04CovForm, concircular04_apply, finrank_euclideanSpace_fin,
    kulkarniNomizu_apply, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ContinuousLinearMap.toBilinForm_apply, paperScalar_52, paperRiemann04_52_kd, metric52_kd,
    K52num, R52num]
  field_simp [hx0]; ring

private theorem projective04CovForm_eq_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    projective04CovForm (metric52 U hU_pos) (lc52 U hU_pos) =
      coordTensor04 U (fun z i j k l ↦ (z 0)⁻¹ * P52num i j k l) := by
  refine tensor04CovForm_eq_inv1_52 U _ P52num fun x i j k l ↦ ?_
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  simp only [evalCov_projective04CovForm, projective04_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_52_kd,
    paperRicci_52_kd, metric52_kd, P52num, R52num]
  field_simp [hx0]; ring

private theorem covDeriv0k_paperRicci_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (h a b : Fin 4) :
    covDeriv0k (lc52 U hU_pos) 1 (paperRicciCovForm (lc52 U hU_pos)) x (coordVec U h x)
        ![coordVec U a x, coordVec U b x] =
      (3 / (4 * (x.1 0) ^ 3)) *
        (8 * kd h 0 * kd a 0 * kd b 0 - kd h a * kd b 0 - kd h b * kd a 0) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  have hcov :
      covDeriv0k (lc52 U hU_pos) 1 (paperRicciCovForm (lc52 U hU_pos)) x (coordVec U h x)
        ![coordVec U a x, coordVec U b x] =
        coordDeriv (fun z ↦ S52comp z a b) h x.1 -
          ∑ m : Fin 4, (coordChristoffel G52 G52inv x.1 h a m * S52comp x.1 m b +
            coordChristoffel G52 G52inv x.1 h b m * S52comp x.1 a m) := by
    simpa only [lc52_def, paperRicciCovForm_eq_52] using
      covDeriv0k_coordBilin U G52 G52inv (hG52 U) (fun y _ ↦ hSymm52 y)
        (fun _ hy ↦ hInv52 U hU_pos hy) (contDiffOn_S52comp U hU_pos) x h a b
  have hd : coordDeriv (fun z ↦ S52comp z a b) h x.1 =
      (3 / ((x.1 0) ^ 3)) * kd h 0 * kd a 0 * kd b 0 := by
    rw [show (fun z ↦ S52comp z a b) =
        fun z ↦ (-(3 / 2 : ℝ) * kd a 0 * kd b 0) * ((z 0) ^ 2)⁻¹ by
      funext z; simp only [S52comp]; ring,
      coordDeriv_const_mul_inv_pow _ 2 two_ne_zero hx0 h]
    norm_num; ring
  rw [hcov, Finset.sum_add_distrib, hd]
  simp only [S52comp]
  rw [sum_christoffel52_mul x.1 h a (fun m ↦ -(3 / (2 * x.1 0 ^ 2)) * kd m 0 * kd b 0),
    sum_christoffel52_mul x.1 h b (fun m ↦ -(3 / (2 * x.1 0 ^ 2)) * kd a 0 * kd m 0), kd_00]
  field_simp [hx0]; ring

private theorem covDeriv0k_inv1_mul (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : U) (h i j k l : Fin 4) :
    covDeriv0k (lc52 U hU_pos) 3 (coordTensor04 U (fun z a b c d ↦ (z 0)⁻¹ * N a b c d)) x
        (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      -(1 / (2 * (x.1 0) ^ 2)) *
        (6 * kd h 0 * N i j k l +
         kd i 0 * N h j k l - kd h i * N 0 j k l +
         kd j 0 * N i h k l - kd h j * N i 0 k l +
         kd k 0 * N i j h l - kd h k * N i j 0 l +
         kd l 0 * N i j k h - kd h l * N i j k 0) := by
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  have hcov :
      covDeriv0k (lc52 U hU_pos) 3 (coordTensor04 U (fun z a b c d ↦ (z 0)⁻¹ * N a b c d)) x
        (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
        coordDeriv (fun z ↦ (z 0)⁻¹ * N i j k l) h x.1 -
          ∑ m : Fin 4,
            (coordChristoffel G52 G52inv x.1 h i m * ((x.1 0)⁻¹ * N m j k l) +
              coordChristoffel G52 G52inv x.1 h j m * ((x.1 0)⁻¹ * N i m k l) +
              coordChristoffel G52 G52inv x.1 h k m * ((x.1 0)⁻¹ * N i j m l) +
              coordChristoffel G52 G52inv x.1 h l m * ((x.1 0)⁻¹ * N i j k m)) := by
    simpa only [lc52_def] using
      covDeriv0k_coordTensor04 U G52 G52inv (hG52 U) (fun y _ ↦ hSymm52 y)
        (fun _ hy ↦ hInv52 U hU_pos hy) (contDiffOn_inv1_mul U hU_pos N) x h i j k l
  have hd : coordDeriv (fun z : Eucl 4 ↦ (z 0)⁻¹ * N i j k l) h x.1 =
      -(1 / (x.1 0) ^ 2) * kd h 0 * N i j k l := by
    rw [show (fun z : Eucl 4 ↦ (z 0)⁻¹ * N i j k l) = fun z ↦ N i j k l * ((z 0) ^ 1)⁻¹ by
      funext z; simp [mul_comm], coordDeriv_const_mul_inv_pow _ 1 one_ne_zero hx0 h]
    norm_num; ring
  rw [hcov, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hd,
    sum_christoffel52_mul, sum_christoffel52_mul, sum_christoffel52_mul, sum_christoffel52_mul]
  field_simp [hx0]; ring

private theorem covDeriv0k_paperRiemann04_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (x : U) (h i j k l : Fin 4) :
    covDeriv0k (lc52 U hU_pos) 3
        (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      -(1 / (2 * (x.1 0) ^ 2)) *
        (6 * kd h 0 * R52num i j k l +
         kd i 0 * R52num h j k l - kd h i * R52num 0 j k l +
         kd j 0 * R52num i h k l - kd h j * R52num i 0 k l +
         kd k 0 * R52num i j h l - kd h k * R52num i j 0 l +
         kd l 0 * R52num i j k h - kd h l * R52num i j k 0) := by
  rw [paperRiemann04CovForm_eq_52, covDeriv0k_inv1_mul]

/-- `(U, metric52 U hU_pos)` is not Chaki `R`-pseudosymmetric when `U` is nonempty. -/
theorem not_isChakiPseudosymmetric_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (hU_ne : U.1.Nonempty) :
    ¬ IsChakiPseudosymmetric (lc52 U hU_pos) 3
      (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
  obtain ⟨pt, hpt⟩ := hU_ne
  let x₀ : U := ⟨pt, hpt⟩
  have hx0 : x₀.1 0 ≠ 0 := ne_of_gt (hU_pos pt hpt)
  rw [isChakiPseudosymmetric_iff]; rintro ⟨φ, hφ⟩
  have hmem : x₀ ∈ NonParallelLocus (lc52 U hU_pos) 3
      (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
    rw [mem_nonParallelLocus_iff]
    refine ⟨coordVec U 0 x₀,
      ![coordVec U 0 x₀, coordVec U 1 x₀, coordVec U 0 x₀, coordVec U 1 x₀], ?_⟩
    rw [covDeriv0k_paperRiemann04_52]; simp only [R52num, kd]
    intro h0; field_simp [hx0] at h0; norm_num at h0
  have hat := hφ x₀ hmem
  rw [isChakiPseudosymmetricAt_iff, isWeaklyTSymmetricIIIAt_iff] at hat
  have h1 := hat (coordVec U 0 x₀)
    ![coordVec U 0 x₀, coordVec U 1 x₀, coordVec U 0 x₀, coordVec U 1 x₀]
  have h2 := hat (coordVec U 0 x₀)
    ![coordVec U 1 x₀, coordVec U 2 x₀, coordVec U 1 x₀, coordVec U 2 x₀]
  have hcov (a b c d : Fin 4) :
      covectorActML (oneFormToCovForm φ x₀).toLinearMap (coordVec U 0 x₀)
          (toMultilinear 𝓘(ℝ, Eucl 4) U 3
            (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos) x₀))
          ![coordVec U a x₀, coordVec U b x₀,
            coordVec U c x₀, coordVec U d x₀] =
        -(evalOneForm φ x₀ (coordVec U a x₀) *
            paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x₀
              ![coordVec U 0 x₀, coordVec U b x₀,
                coordVec U c x₀, coordVec U d x₀] +
          evalOneForm φ x₀ (coordVec U b x₀) *
            paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x₀
              ![coordVec U a x₀, coordVec U 0 x₀,
                coordVec U c x₀, coordVec U d x₀] +
          evalOneForm φ x₀ (coordVec U c x₀) *
            paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x₀
              ![coordVec U a x₀, coordVec U b x₀,
                coordVec U 0 x₀, coordVec U d x₀] +
          evalOneForm φ x₀ (coordVec U d x₀) *
            paperRiemann04 (metric52 U hU_pos) (lc52 U hU_pos) x₀
              ![coordVec U a x₀, coordVec U b x₀,
                coordVec U c x₀, coordVec U 0 x₀]) := by
    rw [covectorActML_apply, Fin.sum_univ_four]
    have hu0 : Function.update
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U d x₀] 0 (coordVec U 0 x₀) =
        ![coordVec U 0 x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U d x₀] := by ext s; fin_cases s <;> rfl
    have hu1 : Function.update
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U d x₀] 1 (coordVec U 0 x₀) =
        ![coordVec U a x₀, coordVec U 0 x₀,
          coordVec U c x₀, coordVec U d x₀] := by ext s; fin_cases s <;> rfl
    have hu2 : Function.update
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U d x₀] 2 (coordVec U 0 x₀) =
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U 0 x₀, coordVec U d x₀] := by ext s; fin_cases s <;> rfl
    have hu3 : Function.update
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U d x₀] 3 (coordVec U 0 x₀) =
        ![coordVec U a x₀, coordVec U b x₀,
          coordVec U c x₀, coordVec U 0 x₀] := by ext s; fin_cases s <;> rfl
    have hphi (u : TangentSpace 𝓘(ℝ, Eucl 4) x₀) :
        (oneFormToCovForm φ x₀).toLinearMap u = evalOneForm φ x₀ u := by
      rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hphi, toMultilinear_apply,
      evalCov_paperRiemann04CovForm, hu0, hu1, hu2, hu3]
  rw [hcov 0 1 0 1] at h1
  rw [hcov 1 2 1 2] at h2
  rw [covDeriv0k_paperRiemann04_52, evalOneForm_smul, evalCov_paperRiemann04CovForm] at h1 h2
  simp only [paperRiemann04_52_kd, R52num, kd, Fin.isValue] at h1 h2
  norm_num at h1 h2
  field_simp [hx0] at h1 h2
  linarith

/-- Condition `(B1)` holds for `R` on `U`. -/
theorem condB1_riemann_52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    CondB1 (lc52 U hU_pos) (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
  rw [condB1_iff_coordVec]; intro x h i j k l
  rw [covDeriv0k_paperRiemann04_52, covDeriv0k_paperRiemann04_52, covDeriv0k_paperRiemann04_52]
  simp only [R52num, kd_00, kd_0_left]
  rw [kd_symm h i, kd_symm h j, kd_symm h k, kd_symm h l, kd_symm i j, kd_symm i k, kd_symm i l,
    kd_symm j k, kd_symm j l]
  ring

/-- Condition `(B1)` fails for the projective tensor `P` on nonempty `U`. -/
theorem not_condB1_projective_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (hU_ne : U.1.Nonempty) :
    ¬ CondB1 (lc52 U hU_pos) (projective04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
  obtain ⟨pt, hpt⟩ := hU_ne
  let x₀ : U := ⟨pt, hpt⟩
  have hx0 : x₀.1 0 ≠ 0 := ne_of_gt (hU_pos pt hpt)
  intro hB1
  have h := (condB1_iff_coordVec U (lc52 U hU_pos)
    (projective04CovForm (metric52 U hU_pos) (lc52 U hU_pos))).mp hB1 x₀ 0 1 2 1 2
  rw [projective04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    covDeriv0k_inv1_mul] at h
  simp only [P52num, R52num, kd] at h
  field_simp [hx0] at h
  norm_num at h

/-- Condition `(B1)` fails for the concircular tensor `K` on nonempty `U`. -/
theorem not_condB1_concircular_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (hU_ne : U.1.Nonempty) :
    ¬ CondB1 (lc52 U hU_pos) (concircular04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
  obtain ⟨pt, hpt⟩ := hU_ne
  let x₀ : U := ⟨pt, hpt⟩
  have hx0 : x₀.1 0 ≠ 0 := ne_of_gt (hU_pos pt hpt)
  intro hB1
  have h := (condB1_iff_coordVec U (lc52 U hU_pos)
    (concircular04CovForm (metric52 U hU_pos) (lc52 U hU_pos))).mp hB1 x₀ 0 1 2 1 2
  rw [concircular04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    covDeriv0k_inv1_mul] at h
  simp only [K52num, R52num, kd] at h
  field_simp [hx0] at h
  norm_num at h

/-- Condition `(B1)` fails for the conharmonic tensor `conh(R)` on nonempty `U`. -/
theorem not_condB1_conharmonic_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (hU_ne : U.1.Nonempty) :
    ¬ CondB1 (lc52 U hU_pos) (conharmonic04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) := by
  obtain ⟨pt, hpt⟩ := hU_ne
  let x₀ : U := ⟨pt, hpt⟩
  have hx0 : x₀.1 0 ≠ 0 := ne_of_gt (hU_pos pt hpt)
  intro hB1
  have h := (condB1_iff_coordVec U (lc52 U hU_pos)
    (conharmonic04CovForm (metric52 U hU_pos) (lc52 U hU_pos))).mp hB1 x₀ 0 1 2 1 2
  rw [conharmonic04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    covDeriv0k_inv1_mul] at h
  simp only [conh52num, kd] at h
  field_simp [hx0] at h
  norm_num at h

private theorem oneForm_eq_zero_of_coordVec (U : TopologicalSpace.Opens (Eucl 4))
    (α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1)
    (h : ∀ (x : U) (i : Fin 4), evalOneForm α x (coordVec U i x) = 0) : α = 0 := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = ![v 0] by ext s; fin_cases s; rfl]
  have h1 : evalOneForm α x (v 0) = oneFormToCovForm α x (v 0) := by
    rw [evalOneForm_def, oneFormToCovForm_apply]
  rw [← evalOneForm_def α x (v 0), ← evalOneForm_def 0 x (v 0), evalOneForm_zero, h1,
    ← sum_coordProj_smul_coordVec U x (v 0), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, oneFormToCovForm_apply, ← evalOneForm_def, h, mul_zero]

private theorem eq_zero_of_condB2_num_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y}
    (N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ (x : U) (i j k l : Fin 4),
      evalCov 𝓘(ℝ, Eucl 4) U 3 (T x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      (x.1 0)⁻¹ * N i j k l)
    (h0 : N 1 2 1 2 ≠ 0 ∧ N 2 0 1 2 = 0 ∧ N 0 1 1 2 = 0)
    (h1 : N 2 3 2 3 ≠ 0 ∧ N 3 1 2 3 = 0 ∧ N 1 2 2 3 = 0)
    (h2 : N 3 1 1 3 ≠ 0 ∧ N 2 3 1 3 = 0 ∧ N 1 2 1 3 = 0)
    (h3 : N 1 2 1 2 ≠ 0 ∧ N 2 3 1 2 = 0 ∧ N 3 1 1 2 = 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1} (h : CondB2 T α) : α = 0 := by
  refine oneForm_eq_zero_of_coordVec U α fun x i ↦ ?_
  have hcv := (condB2_iff_coordVec U T α).mp h x
  simp_rw [hT] at hcv
  have hx0 : (x.1 0)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hU_pos x.1 x.2))
  have extract {a b c d e : Fin 4} (hc1 : N b c d e ≠ 0) (hc2 : N c a d e = 0)
      (hc3 : N a b d e = 0) : evalOneForm α x (coordVec U a x) = 0 := by
    have eq0 := hcv a b c d e
    rw [hc2, hc3] at eq0
    simp only [mul_zero, add_zero] at eq0
    exact (mul_eq_zero.mp eq0).resolve_right (mul_ne_zero hx0 hc1)
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact extract h0.1 h0.2.1 h0.2.2
  · exact extract h1.1 h1.2.1 h1.2.2
  · exact extract h2.1 h2.2.2 h2.2.1
  · exact extract h3.1 h3.2.1 h3.2.2

/-- Condition `(B2)` for `R` forces `α = 0` everywhere on `U`. -/
theorem eq_zero_of_condB2_riemann_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α) : α = 0 := by
  refine eq_zero_of_condB2_num_52 U hU_pos R52num (fun x i j k l ↦ ?_) ?_ ?_ ?_ ?_ h
  · rw [evalCov_paperRiemann04CovForm, paperRiemann04_52_kd]
  · simp [R52num, kd]
  · simp [R52num, kd]
  · simp [R52num, kd]
  · simp [R52num, kd]

/-- Condition `(B2)` for `K` forces `α = 0` everywhere on `U`. -/
theorem eq_zero_of_condB2_concircular_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (concircular04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α) : α = 0 := by
  refine eq_zero_of_condB2_num_52 U hU_pos K52num (fun x i j k l ↦ ?_) ?_ ?_ ?_ ?_ h
  · rw [concircular04CovForm_eq_52, evalCov_coordTensor04_coordVec]
  · simp [K52num, R52num, kd]; norm_num
  · simp [K52num, R52num, kd]; norm_num
  · simp [K52num, R52num, kd]; norm_num
  · simp [K52num, R52num, kd]; norm_num

/-- Condition `(B2)` for `conh(R)` forces `α = 0` everywhere on `U`. -/
theorem eq_zero_of_condB2_conharmonic_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (conharmonic04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α) : α = 0 := by
  refine eq_zero_of_condB2_num_52 U hU_pos conh52num (fun x i j k l ↦ ?_) ?_ ?_ ?_ ?_ h
  · rw [conharmonic04CovForm_eq_52, evalCov_coordTensor04_coordVec]
  · simp [conh52num, kd]
  · simp [conh52num, kd]
  · simp [conh52num, kd]
  · simp [conh52num, kd]

/-- Condition `(B2)` for `P` forces `α = 0` everywhere on `U`. -/
theorem eq_zero_of_condB2_projective_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (projective04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α) : α = 0 := by
  refine eq_zero_of_condB2_num_52 U hU_pos P52num (fun x i j k l ↦ ?_) ?_ ?_ ?_ ?_ h
  · rw [projective04CovForm_eq_52, evalCov_coordTensor04_coordVec]
  · simp [P52num, R52num, kd]
  · simp [P52num, R52num, kd]
  · simp [P52num, R52num, kd]
  · simp [P52num, R52num, kd]

/-- Smooth `1`-form `(c / x₀, 0, 0, 0)` on `U`. -/
def alpha52 (U : TopologicalSpace.Opens (Eucl 4)) (hU_pos : ∀ x ∈ U.1, 0 < x 0)
    (c : ℝ) : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1 :=
  coordOneForm U (fun y i ↦ if i = 0 then c * (y 0)⁻¹ else 0) fun i ↦ by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      simpa only [pow_one] using contDiffOn_const_mul_inv_pow U hU_pos c 1
    · simp only [hi, ↓reduceIte]; exact contDiffOn_const

/-- Evaluation of `alpha52 U hU_pos c` on `coordVec U i x`. -/
@[simp]
theorem evalOneForm_alpha52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (c : ℝ) (x : U) (i : Fin 4) :
    evalOneForm (alpha52 U hU_pos c) x (coordVec U i x) =
      if i = 0 then c * (x.1 0)⁻¹ else 0 := by
  rw [alpha52, evalOneForm_coordOneForm]

private theorem evalOneForm_alpha52_kd (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (c : ℝ) (x : U) (i : Fin 4) :
    evalOneForm (alpha52 U hU_pos c) x (coordVec U i x) = c * (x.1 0)⁻¹ * kd i 0 := by
  rw [evalOneForm_alpha52]; by_cases h : i = 0 <;> simp [kd, h]

/-- Condition `(B3)` holds globally for `P` with `α = (-1 / x₀, 0, 0, 0)`. -/
theorem condB3_projective_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    CondB3 (lc52 U hU_pos) (projective04CovForm (metric52 U hU_pos) (lc52 U hU_pos))
      (alpha52 U hU_pos (-1)) := by
  rw [condB3_iff_coordVec]; intro x h i j k l
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  rw [projective04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
    evalOneForm_alpha52_kd, evalOneForm_alpha52_kd, evalOneForm_alpha52_kd]
  simp only [P52num, R52num, kd_00, kd_0_left]
  rw [kd_symm h i, kd_symm h j, kd_symm h k, kd_symm h l, kd_symm i j, kd_symm i k, kd_symm i l,
    kd_symm j k, kd_symm j l]
  field_simp [hx0]; ring

/-- Condition `(B3)` holds globally for `K` with `α = (-1 / x₀, 0, 0, 0)`. -/
theorem condB3_concircular_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    CondB3 (lc52 U hU_pos) (concircular04CovForm (metric52 U hU_pos) (lc52 U hU_pos))
      (alpha52 U hU_pos (-1)) := by
  rw [condB3_iff_coordVec]; intro x h i j k l
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  rw [concircular04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
    evalOneForm_alpha52_kd, evalOneForm_alpha52_kd, evalOneForm_alpha52_kd]
  simp only [K52num, R52num, kd_00, kd_0_left]
  rw [kd_symm h i, kd_symm h j, kd_symm h k, kd_symm h l, kd_symm i j, kd_symm i k, kd_symm i l,
    kd_symm j k, kd_symm j l]
  field_simp [hx0]; ring

/-- Condition `(B3)` holds globally for `conh(R)` with `α = (-3 / x₀, 0, 0, 0)`. -/
theorem condB3_conharmonic_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) :
    CondB3 (lc52 U hU_pos) (conharmonic04CovForm (metric52 U hU_pos) (lc52 U hU_pos))
      (alpha52 U hU_pos (-3)) := by
  rw [condB3_iff_coordVec]; intro x h i j k l
  have hx0 : x.1 0 ≠ 0 := ne_of_gt (hU_pos x.1 x.2)
  rw [conharmonic04CovForm_eq_52, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul, covDeriv0k_inv1_mul,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
    evalOneForm_alpha52_kd, evalOneForm_alpha52_kd, evalOneForm_alpha52_kd]
  simp only [conh52num, kd_0_left]
  rw [kd_symm h i, kd_symm h j, kd_symm h k, kd_symm h l, kd_symm i j, kd_symm i k, kd_symm i l,
    kd_symm j k, kd_symm j l]
  field_simp [hx0]; ring

/-- Condition `(B3)` for `R` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB3_riemann_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB3 (lc52 U hU_pos) (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α) :
    α = 0 := by
  refine eq_zero_of_condB2_riemann_52 U hU_pos ((condB2_iff _ _).mpr fun x u v w y z ↦ ?_)
  have h1 := (condB1_iff (lc52 U hU_pos)
    (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos))).mp
    (condB1_riemann_52 U hU_pos) x u v w y z
  have h3 := (condB3_iff (lc52 U hU_pos)
    (paperRiemann04CovForm (metric52 U hU_pos) (lc52 U hU_pos)) α).mp h x u v w y z
  linarith

/-- Condition `(B4)` fails for `S` on nonempty `U` for every smooth `1`-form `α`. -/
theorem not_condB4_ricci_52 (U : TopologicalSpace.Opens (Eucl 4))
    (hU_pos : ∀ x ∈ U.1, 0 < x 0) (hU_ne : U.1.Nonempty) :
    ∀ α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1,
      ¬ CondB4 (lc52 U hU_pos) (paperRicciCovForm (lc52 U hU_pos)) α := by
  obtain ⟨pt, hpt⟩ := hU_ne
  let x₀ : U := ⟨pt, hpt⟩
  have hx0 : x₀.1 0 ≠ 0 := ne_of_gt (hU_pos pt hpt)
  intro α hB4
  have h := (condB4_iff_coordVec U (lc52 U hU_pos)
    (paperRicciCovForm (lc52 U hU_pos)) α).mp hB4 x₀ 0 1 1
  rw [covDeriv0k_paperRicci_52, covDeriv0k_paperRicci_52] at h
  simp only [evalCov_paperRicciCovForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    paperRicci_52_kd, kd] at h
  field_simp [hx0] at h
  norm_num at h

end Papers.arxiv_1405_2181
