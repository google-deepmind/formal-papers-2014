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

public import Papers.arxiv_1405_2181.CoordFrames
public import Papers.arxiv_1405_2181.CoordMetrics

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Example 5.5 Core Setup, Frame, Connection, and Curvature (`arXiv:1405.2181v2`)

Formalizes the geometry of Example 5.5 (`main.tex`, lines 789–795)
on any open subset `U : TopologicalSpace.Opens (Eucl 5)` (with `U₅₅ = ⊤ = ℝ⁵` as concrete
connected instance) endowed with `g = dx² + dy² + du² + dv² + ρ² (x du - y dv + dz)²` (`ρ ≠ 0`)
under standard Lean axioms:

- Smooth nondegenerate metric `metric55`, Levi-Civita connection `lc55`, `1`-form `eta55`, and
  global orthonormal frame `f55` (`f55Basis`, `f55Proj`) with Lie brackets `mlieBracket_f55` and
  constant connection coefficients `omega55`.
- Explicit constant frame components for Riemann (`paperRiemann_f55`, `paperRiemann04_f55`),
  Ricci (`paperRicci_f55`), constant scalar curvature `κ = ρ²` (`paperScalar_55`), Ricci operator
  (`paperRicciOp_f55`, `paperRicciSq_f55`), and special curvature tensors `weyl04_f55`,
  `concircular04_f55`, `conharmonic04_f55`, and `projective04_f55`.

(Continued in `Example55Bianchi.lean`, `Example55Identities.lean`, and `Example55Roter.lean`.)
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 0. Pure Integer Tables on `Fin 5` for Frame Brackets, Connection, and Curvature -/

private def skewPairInt (a b p₁ q₁ p₂ q₂ : Fin 5) (s₂ : ℤ) : ℤ :=
  if a = p₁ ∧ b = q₁ then 1 else if a = q₁ ∧ b = p₁ then -1
  else if a = p₂ ∧ b = q₂ then s₂ else if a = q₂ ∧ b = p₂ then -s₂ else 0

private def lie55Int (a b : Fin 5) : ℤ :=
  if a = 0 ∧ b = 3 then -1 else if a = 3 ∧ b = 0 then 1
  else if a = 1 ∧ b = 4 then 1 else if a = 4 ∧ b = 1 then -1 else 0

private def omega55Int (a b c : Fin 5) : ℤ :=
  (if (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 0 ∧ c = 3) ∨ (a = 3 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 4 ∧ c = 2) ∨ (a = 2 ∧ b = 4 ∧ c = 1) ∨ (a = 4 ∧ b = 2 ∧ c = 1)
    then 1 else 0) -
  (if (a = 0 ∧ b = 3 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 0) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 1 ∧ c = 4) ∨ (a = 4 ∧ b = 1 ∧ c = 2)
    then 1 else 0)

private def kdInt (a b : Fin 5) : ℤ := if a = b then 1 else 0
private def p2Int (a b : Fin 5) : ℤ := if a = 2 ∧ b = 2 then 1 else 0
private def knInt (A B : Fin 5 → Fin 5 → ℤ) (a b c d : Fin 5) : ℤ :=
  A a d * B b c + A b c * B a d - A a c * B b d - A b d * B a c
private def sig1Int (a b : Fin 5) : ℤ := skewPairInt a b 0 1 3 4 1
private def sig2Int (a b : Fin 5) : ℤ := skewPairInt a b 0 3 1 4 (-1)
private def sig3Int (a b : Fin 5) : ℤ := skewPairInt a b 0 4 1 3 1
private def weyl55Int (a b c d : Fin 5) : ℤ :=
  sig1Int a b * sig1Int c d - 2 * sig2Int a b * sig2Int c d + sig3Int a b * sig3Int c d
private def riemann55Int (a b c d : Fin 5) : ℤ :=
  (knInt kdInt kdInt a b c d) / 2 - 2 * knInt kdInt p2Int a b c d + weyl55Int a b c d
private def riemannFromOmegaInt (a b c d : Fin 5) : ℤ :=
  -(∑ m : Fin 5, omega55Int b c m * omega55Int a m d -
    ∑ m : Fin 5, omega55Int a c m * omega55Int b m d - 2 * lie55Int a b * omega55Int 2 c d)
private def ricci55Int (b c : Fin 5) : ℤ := if b = c then (if b = 2 then -4 else 2) else 0

private theorem omega55Int_koszul : ∀ a b c : Fin 5, omega55Int a b c =
    lie55Int a b * kdInt c 2 - lie55Int a c * kdInt b 2 - lie55Int b c * kdInt a 2 := by decide
private theorem omega55Int_skew : ∀ a b c : Fin 5, omega55Int a b c = -omega55Int a c b := by
  decide
private theorem riemannFromOmegaInt_eq :
    ∀ a b c d : Fin 5, riemannFromOmegaInt a b c d = riemann55Int a b c d := by decide
private theorem ricci55Int_eq :
    ∀ b c : Fin 5, ∑ a : Fin 5, riemann55Int a b c a = ricci55Int b c := by decide
private theorem weyl55Int_eq : ∀ a b c d : Fin 5,
    6 * riemann55Int a b c d - 2 * knInt kdInt ricci55Int a b c d +
      knInt kdInt kdInt a b c d = 6 * weyl55Int a b c d := by decide

noncomputable section

/-! ### 1. Domain, Metric, Inverse, Levi-Civita Connection, and `1`-Form `η` -/

/-- Canonical full-space connected open domain `U₅₅ = ℝ⁵` for Example 5.5. -/
def U₅₅ : Opens (Eucl 5) := ⊤

/-- `U₅₅` is connected. -/
theorem isConnected_U₅₅ : IsConnected U₅₅.1 := isConnected_univ

/-- `U₅₅` is nonempty. -/
theorem nonempty_U₅₅ : U₅₅.1.Nonempty := isConnected_U₅₅.nonempty

/-- Coordinate `1`-form vector `η = (0, 0, -ρ, -ρ x, ρ y)` for Example 5.5. -/
def eta55Vec (ρ : ℝ) (z : Eucl 5) : Fin 5 → ℝ := ![0, 0, -ρ, -ρ * z 0, ρ * z 1]

/-- Definitional formula for `eta55Vec`. -/
theorem eta55Vec_def (ρ : ℝ) (z : Eucl 5) :
    eta55Vec ρ z = ![0, 0, -ρ, -ρ * z 0, ρ * z 1] := by rfl

/-- Metric matrix `G55 ρ z = diag(1, 1, 0, 1, 1) + η ⊗ η` for Example 5.5. -/
def G55 (ρ : ℝ) (z : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ (if i = j ∧ i ≠ 2 then (1 : ℝ) else 0) + eta55Vec ρ z i * eta55Vec ρ z j

/-- Definitional formula for `G55`. -/
theorem G55_def (ρ : ℝ) (z : Eucl 5) :
    G55 ρ z = Matrix.of fun i j ↦
      (if i = j ∧ i ≠ 2 then (1 : ℝ) else 0) + eta55Vec ρ z i * eta55Vec ρ z j := by rfl

/-- Component evaluation of `G55`. -/
@[simp] theorem G55_apply (ρ : ℝ) (z : Eucl 5) (i j : Fin 5) :
    G55 ρ z i j = (if i = j ∧ i ≠ 2 then (1 : ℝ) else 0) + eta55Vec ρ z i * eta55Vec ρ z j := by
  rw [G55_def]; rfl

/-- Pointwise inverse matrix `G55inv ρ z` of `G55 ρ z`. -/
def G55inv (ρ : ℝ) (z : Eucl 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 2 then z 0 ^ 2 + z 1 ^ 2 + (ρ ^ 2)⁻¹ else 1)
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -z 0
    else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then z 1 else 0

/-- Definitional formula for `G55inv`. -/
theorem G55inv_def (ρ : ℝ) (z : Eucl 5) :
    G55inv ρ z = Matrix.of fun i j ↦
      if i = j then (if i = 2 then z 0 ^ 2 + z 1 ^ 2 + (ρ ^ 2)⁻¹ else 1)
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -z 0
      else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then z 1 else 0 := by rfl

/-- Component evaluation of `G55inv`. -/
@[simp] theorem G55inv_apply (ρ : ℝ) (z : Eucl 5) (i j : Fin 5) :
    G55inv ρ z i j =
      if i = j then (if i = 2 then z 0 ^ 2 + z 1 ^ 2 + (ρ ^ 2)⁻¹ else 1)
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -z 0
      else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then z 1 else 0 := by
  rw [G55inv_def]; rfl

private theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private theorem contDiff_coord5 (k : Fin 5) : ContDiff ℝ ∞ (fun z : Eucl 5 ↦ z k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : Eucl 5 →L[ℝ] ℝ).contDiff

private theorem contDiff_eta55Vec (ρ : ℝ) (i : Fin 5) :
    ContDiff ℝ ∞ (fun z : Eucl 5 ↦ eta55Vec ρ z i) := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_coord5 0)
  · exact contDiff_const.mul (contDiff_coord5 1)

/-- Smoothness of all entries of `G55 ρ` on any open set `U ⊆ ℝ⁵`. -/
theorem contDiffOn_G55 (U : Opens (Eucl 5)) (ρ : ℝ) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z ↦ G55 ρ z i j) U.1 := by
  rw [show (fun z ↦ G55 ρ z i j) = _ from funext fun z ↦ G55_apply ρ z i j]
  exact (contDiff_const.add ((contDiff_eta55Vec ρ i).mul (contDiff_eta55Vec ρ j))).contDiffOn

/-- Symmetry of `G55 ρ z` for every `z : Eucl 5`. -/
theorem isSymm_G55 (ρ : ℝ) (z : Eucl 5) : (G55 ρ z).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, G55_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Matrix inverse relation `G55 ρ z * G55inv ρ z = 1` for `ρ ≠ 0`. -/
theorem mul_G55_G55inv {ρ : ℝ} (hρ : ρ ≠ 0) (z : Eucl 5) : G55 ρ z * G55inv ρ z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_five, G55_apply, G55inv_apply,
    eta55Vec]
  fin_cases i <;> fin_cases j <;> (try (simp; done)) <;> (simp; field_simp [hρ]; ring)

/-- Smooth nondegenerate metric `g` of Example 5.5 on `U`. -/
def metric55 (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 5)) (M := U) :=
  coordMetric U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ) (fun z _ ↦ isSymm_G55 ρ z)
    (fun z _ ↦ mul_G55_G55inv hρ z)

/-- Definitional formula for `metric55`. -/
theorem metric55_def (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    metric55 U ρ hρ = coordMetric U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ)
      (fun z _ ↦ isSymm_G55 ρ z) (fun z _ ↦ mul_G55_G55inv hρ z) := by rfl

/-- Levi-Civita connection of `metric55 U ρ hρ`. -/
def lc55 (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5) (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _) :=
  coordLC U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ) (fun z _ ↦ isSymm_G55 ρ z)
    (fun z _ ↦ mul_G55_G55inv hρ z)

/-- Definitional formula for `lc55`. -/
theorem lc55_def (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    lc55 U ρ hρ = coordLC U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ) (fun z _ ↦ isSymm_G55 ρ z)
      (fun z _ ↦ mul_G55_G55inv hρ z) := by rfl

theorem isLeviCivita_lc55 (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    (metric55 U ρ hρ).IsLeviCivitaConnection (lc55 U ρ hρ) :=
  isLeviCivitaConnection_coordLC U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ)
    (fun z _ ↦ isSymm_G55 ρ z) (fun z _ ↦ mul_G55_G55inv hρ z)

instance instContMDiffLC55 (U : Opens (Eucl 5)) (ρ : ℝ) (hρ : ρ ≠ 0) :
    ContMDiffCovariantDerivative (lc55 U ρ hρ) ∞ :=
  instContMDiffCovariantDerivativeCoordLC U (G55 ρ) (G55inv ρ) (contDiffOn_G55 U ρ)
    (fun z _ ↦ isSymm_G55 ρ z) (fun z _ ↦ mul_G55_G55inv hρ z)

/-- Smooth `1`-form `η = -ρ(dz + x du - y dv)` on `U`. -/
def eta55 (U : Opens (Eucl 5)) (ρ : ℝ) : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1 :=
  coordOneForm U (eta55Vec ρ) fun i ↦ (contDiff_eta55Vec ρ i).contDiffOn

/-- Coordinate evaluation of `eta55`. -/
@[simp] theorem evalOneForm_eta55 (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (i : Fin 5) :
    evalOneForm (eta55 U ρ) x (coordVec U i x) = eta55Vec ρ x.1 i := by
  rw [eta55, evalOneForm_coordOneForm]

/-! ### 2. Global Orthonormal Frame `f55`, Lie Brackets, Connection, and Curvature -/

/-- Orthonormal frame coefficients `f55Vec ρ z a` in the coordinate basis. -/
def f55Vec (ρ : ℝ) (z : Eucl 5) (a : Fin 5) : Fin 5 → ℝ :=
  if a = 0 then ![1, 0, 0, 0, 0] else if a = 1 then ![0, 1, 0, 0, 0]
  else if a = 2 then ![0, 0, ρ⁻¹, 0, 0] else if a = 3 then ![0, 0, -z 0, 1, 0]
  else ![0, 0, z 1, 0, 1]

/-- Global orthonormal frame `f55 U ρ a` on `U`. -/
def f55 (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) (x : U) : TangentSpace 𝓘(ℝ, Eucl 5) x :=
  ∑ i : Fin 5, f55Vec ρ x.1 a i • coordVec U i x

/-- Definitional formula for `f55`. -/
theorem f55_def (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) (x : U) :
    f55 U ρ a x = ∑ i : Fin 5, f55Vec ρ x.1 a i • coordVec U i x := by rfl

/-- Each orthonormal frame vector field `f55 U ρ a` is smooth on `U`. -/
theorem contMDiff_f55 (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) :
    ContMDiff 𝓘(ℝ, Eucl 5) (𝓘(ℝ, Eucl 5)).tangent ∞ (T% (f55 U ρ a)) := by
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl
  · rw [show f55 U ρ 0 = coordVec U 0 from funext fun x ↦ by
      simp [f55_def, f55Vec, Fin.sum_univ_five]]; exact contMDiff_coordVec U 0
  · rw [show f55 U ρ 1 = coordVec U 1 from funext fun x ↦ by
      simp [f55_def, f55Vec, Fin.sum_univ_five]]; exact contMDiff_coordVec U 1
  · rw [show f55 U ρ 2 = (fun _ : U ↦ ρ⁻¹) • coordVec U 2 from funext fun x ↦ by
      simp [f55_def, f55Vec, Fin.sum_univ_five]]
    exact contMDiff_const.smul_section (contMDiff_coordVec U 2)
  · rw [show f55 U ρ 3 = (fun y : U ↦ -y.1 0) • coordVec U 2 + coordVec U 3 from
      funext fun x ↦ by simp [f55_def, f55Vec, Fin.sum_univ_five]]
    exact ((contMDiff_restrict_opens U (contDiff_coord5 0).neg.contDiffOn).smul_section
      (contMDiff_coordVec U 2)).add_section (contMDiff_coordVec U 3)
  · rw [show f55 U ρ 4 = (fun y : U ↦ y.1 1) • coordVec U 2 + coordVec U 4 from
      funext fun x ↦ by simp [f55_def, f55Vec, Fin.sum_univ_five]]
    exact ((contMDiff_restrict_opens U (contDiff_coord5 1).contDiffOn).smul_section
      (contMDiff_coordVec U 2)).add_section (contMDiff_coordVec U 4)

/-- Dual coframe coefficients `f55CoVec ρ z a` for `f55`. -/
def f55CoVec (ρ : ℝ) (z : Eucl 5) (a : Fin 5) : Fin 5 → ℝ :=
  if a = 0 then ![1, 0, 0, 0, 0] else if a = 1 then ![0, 1, 0, 0, 0]
  else if a = 2 then ![0, 0, ρ, ρ * z 0, -ρ * z 1] else if a = 3 then ![0, 0, 0, 1, 0]
  else ![0, 0, 0, 0, 1]

/-- Dual coframe functionals `f55Proj U ρ a x : T_x U →L[ℝ] ℝ`. -/
def f55Proj (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) (x : U) :
    TangentSpace 𝓘(ℝ, Eucl 5) x →L[ℝ] ℝ :=
  ∑ i : Fin 5, f55CoVec ρ x.1 a i • coordProj U i x

/-- Definitional formula for `f55Proj`. -/
theorem f55Proj_def (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) (x : U) :
    f55Proj U ρ a x = ∑ i : Fin 5, f55CoVec ρ x.1 a i • coordProj U i x := by rfl

/-- Evaluation of `f55Proj` on `coordVec`. -/
theorem f55Proj_coordVec (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (a i : Fin 5) :
    f55Proj U ρ a x (coordVec U i x) = f55CoVec ρ x.1 a i := by
  rw [f55Proj_def]; simp [coordProj_coordVec]

/-- Duality relation `f55Proj U ρ a x (f55 U ρ b x) = δ_{ab}` when `ρ ≠ 0`. -/
@[simp] theorem f55Proj_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (a b : Fin 5) :
    f55Proj U ρ a x (f55 U ρ b x) = if a = b then 1 else 0 := by
  rw [f55_def, map_sum, Fin.sum_univ_five]; simp only [map_smul, smul_eq_mul, f55Proj_coordVec]
  fin_cases a <;> fin_cases b <;>
    simp [f55CoVec, f55Vec, inv_mul_cancel₀ hρ] <;> ring

private theorem coordProj_f55 (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (i a : Fin 5) :
    coordProj U i x (f55 U ρ a x) = f55Vec ρ x.1 a i := by
  rw [f55_def, map_sum]; simp [coordProj_coordVec]

private theorem f55Proj_apply (U : Opens (Eucl 5)) (ρ : ℝ) (a : Fin 5) (x : U)
    (v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    f55Proj U ρ a x v = ∑ i : Fin 5, f55CoVec ρ x.1 a i * coordProj U i x v := by
  rw [f55Proj_def]; simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- Frame expansion `∑ a, f55Proj a v • f55 a = v`. -/
theorem sum_f55Proj_smul_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    ∑ a : Fin 5, f55Proj U ρ a x v • f55 U ρ a x = v := by
  refine tangentVec_ext_coordProj U fun k ↦ ?_
  rw [map_sum, Fin.sum_univ_five]
  simp only [map_smul, smul_eq_mul, coordProj_f55, f55Proj_apply, Fin.sum_univ_five]
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · simp [f55CoVec, f55Vec]
  · simp [f55CoVec, f55Vec]
  · simp [f55CoVec, f55Vec]; field_simp [hρ]; ring
  · simp [f55CoVec, f55Vec]
  · simp [f55CoVec, f55Vec]

/-- Orthonormal basis `(f₀, ..., f₄)` of `TangentSpace 𝓘(ℝ, Eucl 5) x`. -/
def f55Basis (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x) :=
  Module.Basis.mk (v := fun a ↦ f55 U ρ a x)
    (Fintype.linearIndependent_iff.mpr fun c hc a ↦ by
      simpa [f55Proj_f55 U hρ] using congrArg (f55Proj U ρ a x) hc)
    (fun v _ ↦ by
      rw [← sum_f55Proj_smul_f55 U hρ x v]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-- The `a`-th basis vector of `f55Basis U hρ x` is `f55 U ρ a x`. -/
@[simp] theorem f55Basis_apply (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (a : Fin 5) :
    f55Basis U hρ x a = f55 U ρ a x := by rw [f55Basis, Module.Basis.coe_mk]

/-- Coordinates in `f55Basis U hρ x` are given by `f55Proj U ρ a x`. -/
@[simp] theorem f55Basis_repr_apply (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (v : TangentSpace 𝓘(ℝ, Eucl 5) x) (a : Fin 5) :
    (f55Basis U hρ x).repr v a = f55Proj U ρ a x v := by
  conv_lhs => rw [← sum_f55Proj_smul_f55 U hρ x v]
  rw [map_sum]
  simp_rw [map_smul, ← f55Basis_apply U hρ x, Module.Basis.repr_self]
  rw [Fin.sum_univ_five]
  fin_cases a <;> simp

/-- Extensionality for bilinear forms on `T_x U` via `f55`. -/
theorem bilinForm_ext_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) {x : U}
    {B₁ B₂ : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x)}
    (h : ∀ a b : Fin 5, B₁ (f55 U ρ a x) (f55 U ρ b x) = B₂ (f55 U ρ a x) (f55 U ρ b x)) :
    B₁ = B₂ :=
  (f55Basis U hρ x).ext fun a ↦ (f55Basis U hρ x).ext fun b ↦ by
    simpa only [f55Basis_apply] using h a b

/-- Extensionality for `Fin 4` multilinear maps on `T_x U` via `f55`. -/
theorem multilinearMap_fin4_ext_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) {x : U}
    {S T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ}
    (h : ∀ a b c d : Fin 5,
      S ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      T ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x]) : S = T :=
  Module.Basis.ext_multilinear (fun _ ↦ f55Basis U hρ x) fun idx ↦ by
    rw [show (fun s : Fin 4 ↦ f55Basis U hρ x (idx s)) =
      ![f55 U ρ (idx 0) x, f55 U ρ (idx 1) x, f55 U ρ (idx 2) x, f55 U ρ (idx 3) x] by
      ext s; fin_cases s <;> simp]
    exact h (idx 0) (idx 1) (idx 2) (idx 3)

/-- `η = -f²` everywhere on `U`. -/
theorem evalOneForm_eta55_eq (U : Opens (Eucl 5)) (ρ : ℝ) (x : U)
    (v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    evalOneForm (eta55 U ρ) x v = -(f55Proj U ρ 2 x v) := by
  rw [eta55, evalOneForm_coordOneForm_apply, f55Proj_def]
  simp [f55CoVec, eta55Vec, Fin.sum_univ_five]; ring

/-- Orthonormal frame orthogonality `metric55 (f_a, f_b) = δ_{ab}`. -/
@[simp] theorem metric55_apply_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b : Fin 5) : metric55 U ρ hρ x (f55 U ρ a x) (f55 U ρ b x) = if a = b then 1 else 0 := by
  rw [metric55_def, coordMetric_apply, coordBilin_apply]
  have h5 (p q : Fin 5) : G55 ρ x.1 p q =
      (if p = q ∧ p ≠ 2 then (1 : ℝ) else 0) + eta55Vec ρ x.1 p * eta55Vec ρ x.1 q :=
    G55_apply ρ x.1 p q
  simp only [Fin.sum_univ_five, h5, coordProj_f55, f55Vec, eta55Vec]
  fin_cases a <;> fin_cases b <;> simp <;> field_simp [hρ] <;> ring

/-- Frame expansion `metric55 x u v = ∑ a, f55Proj a u * f55Proj a v`. -/
theorem metric55_apply_f55Proj (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    metric55 U ρ hρ x u v = ∑ a : Fin 5, f55Proj U ρ a x u * f55Proj U ρ a x v := by
  conv_lhs => rw [← sum_f55Proj_smul_f55 U hρ x u, ← sum_f55Proj_smul_f55 U hρ x v]
  simp [metric55_apply_f55 U hρ, mul_comm]

private theorem f55_val_eq (U : Opens (Eucl 5)) (ρ : ℝ) (c : Fin 5) (y : U) :
    mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) y (f55 U ρ c y) =
      ∑ i : Fin 5, f55Vec ρ y.1 c i • EuclideanSpace.single i (1 : ℝ) := by
  rw [mvfderiv_subtype_val_apply,
    ← tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Eucl 5)) y (f55 U ρ c y), f55_def, map_sum]
  simp only [map_smul, tangentSpaceOpenEquiv_coordVec]; rfl

private theorem f55_coord2_eq (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    (EuclideanSpace.single (2 : Fin 5) (1 : ℝ) : Eucl 5) =
      ρ • mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x (f55 U ρ 2 x) := by
  rw [f55_val_eq]; simp [f55Vec, Fin.sum_univ_five, smul_smul, mul_inv_cancel₀ hρ]

private theorem eucl_proj_f55_val (U : Opens (Eucl 5)) (ρ : ℝ) (k p : Fin 5) (y : U) :
    (EuclideanSpace.proj k : Eucl 5 →L[ℝ] ℝ)
        (mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) y (f55 U ρ p y)) = f55Vec ρ y.1 p k := by
  rw [f55_val_eq, map_sum]; simp

private theorem mvfderiv_f55_apply (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (p q : Fin 5) (x : U) :
    mvfderiv 𝓘(ℝ, Eucl 5)
        (fun y : U ↦ mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) y (f55 U ρ q y))
        x (f55 U ρ p x) =
      (if p = 0 ∧ q = 3 then -ρ else if p = 1 ∧ q = 4 then ρ else 0) •
        mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x (f55 U ρ 2 x) := by
  simp_rw [f55_val_eq U ρ q]
  have hsub : MDifferentiableAt 𝓘(ℝ, Eucl 5) 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Eucl 5)) (n := ∞) (U := U)) x).mdifferentiableAt (by simp)
  have hconst (q' : Fin 5) (v : Eucl 5)
      (hv : (fun y : U ↦ ∑ i : Fin 5, f55Vec ρ y.1 q' i • EuclideanSpace.single i (1 : ℝ)) =
        fun _ : U ↦ v)
      (hz : (if p = 0 ∧ q' = 3 then -ρ else if p = 1 ∧ q' = 4 then ρ else 0) = 0) :
      mvfderiv 𝓘(ℝ, Eucl 5) (fun y : U ↦ ∑ i : Fin 5,
          f55Vec ρ y.1 q' i • EuclideanSpace.single i (1 : ℝ)) x (f55 U ρ p x) =
        (if p = 0 ∧ q' = 3 then -ρ else if p = 1 ∧ q' = 4 then ρ else 0) •
          mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x (f55 U ρ 2 x) := by
    rw [hv, mvfderiv_const, hz, zero_smul]; rfl
  have hclm (k : Fin 5) (c : ℝ) (hc : (fun y : U ↦ ∑ i : Fin 5,
      f55Vec ρ y.1 q i • EuclideanSpace.single i (1 : ℝ)) =
      fun y : U ↦ (c • ((EuclideanSpace.proj k : Eucl 5 →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)))) y.1 + EuclideanSpace.single q (1 : ℝ)) :
      mvfderiv 𝓘(ℝ, Eucl 5) (fun y : U ↦ ∑ i : Fin 5,
          f55Vec ρ y.1 q i • EuclideanSpace.single i (1 : ℝ)) x (f55 U ρ p x) =
        (c * ρ * f55Vec ρ x.1 p k) •
          mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x (f55 U ρ 2 x) := by
    let L : Eucl 5 →L[ℝ] Eucl 5 := c • ((EuclideanSpace.proj k : Eucl 5 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)))
    have hL : MDifferentiableAt 𝓘(ℝ, Eucl 5) 𝓘(ℝ, Eucl 5) (fun y : U ↦ L y.1) x :=
      (L.contDiff.contMDiff.comp (contMDiff_subtype_val (I := 𝓘(ℝ, Eucl 5))
        (n := ∞) (U := U))).contMDiffAt.mdifferentiableAt (by simp)
    rw [hc, mvfderiv_fun_add hL (mdifferentiableAt_const (c := EuclideanSpace.single q (1 : ℝ))),
      add_apply, mvfderiv_const, _root_.zero_apply, add_zero,
      show (fun y : U ↦ L y.1) = L ∘ Subtype.val from rfl,
      ContinuousLinearMap.mvfderiv_comp_apply L hsub (f55 U ρ p x)]
    change c • ((EuclideanSpace.proj k : Eucl 5 →L[ℝ] ℝ)
      (mvfderiv 𝓘(ℝ, Eucl 5) (Subtype.val : U → Eucl 5) x (f55 U ρ p x)) •
      (EuclideanSpace.single (2 : Fin 5) (1 : ℝ) : Eucl 5)) = _
    rw [eucl_proj_f55_val, f55_coord2_eq U hρ x, smul_smul, smul_smul]; congr 1; ring
  rcases fin5_cases q with rfl | rfl | rfl | rfl | rfl
  · exact hconst 0 (EuclideanSpace.single 0 (1 : ℝ))
      (funext fun y ↦ by simp [f55Vec, Fin.sum_univ_five]) (by fin_cases p <;> simp)
  · exact hconst 1 (EuclideanSpace.single 1 (1 : ℝ))
      (funext fun y ↦ by simp [f55Vec, Fin.sum_univ_five]) (by fin_cases p <;> simp)
  · exact hconst 2 (ρ⁻¹ • EuclideanSpace.single 2 (1 : ℝ))
      (funext fun y ↦ by simp [f55Vec, Fin.sum_univ_five]) (by fin_cases p <;> simp)
  · rw [hclm 0 (-1) (funext fun y ↦ by simp [f55Vec, Fin.sum_univ_five])]
    congr 1; fin_cases p <;> simp [f55Vec]
  · rw [hclm 1 1 (funext fun y ↦ by simp [f55Vec, Fin.sum_univ_five])]
    congr 1; fin_cases p <;> simp [f55Vec]

/-- Lie brackets `[f_a, f_b]` of the orthonormal frame `f55` on `U`. -/
theorem mlieBracket_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (a b : Fin 5) (x : U) :
    mlieBracket 𝓘(ℝ, Eucl 5) (f55 U ρ a) (f55 U ρ b) x =
      ((if a = 0 ∧ b = 3 then -ρ else if a = 3 ∧ b = 0 then ρ
        else if a = 1 ∧ b = 4 then ρ else if a = 4 ∧ b = 1 then -ρ else 0)) • f55 U ρ 2 x := by
  refine injective_mvfderiv_subtype_val x ?_
  have hsub : ContMDiffAt 𝓘(ℝ, Eucl 5) 𝓘(ℝ, Eucl 5) ∞ (Subtype.val : U → Eucl 5) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, Eucl 5)) (n := ∞) (U := U)).contMDiffAt
  rw [mvfderiv_mlieBracket hsub (by simp) ((contMDiff_f55 U ρ a x).mdifferentiableAt (by simp))
    ((contMDiff_f55 U ρ b x).mdifferentiableAt (by simp)), mvfderiv_f55_apply U hρ a b x,
    mvfderiv_f55_apply U hρ b a x, map_smul, ← sub_smul]
  congr 1; fin_cases a <;> fin_cases b <;> simp

/-- Orthonormal-frame Levi-Civita connection coefficients `ω_{abc} = g(∇_{f_a} f_b, f_c)`. -/
def omega55 (ρ : ℝ) (a b c : Fin 5) : ℝ := (ρ / 2) * (omega55Int a b c : ℝ)

/-- Skew-symmetry `omega55 ρ a b c = -omega55 ρ a c b`. -/
theorem omega55_skew (ρ : ℝ) (a b c : Fin 5) : omega55 ρ a b c = -omega55 ρ a c b := by
  rw [omega55, omega55, omega55Int_skew a b c]; push_cast; ring

/-- Explicit case evaluation of `omega55`. -/
theorem omega55_apply (ρ : ℝ) (a b c : Fin 5) :
    omega55 ρ a b c =
      if (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 0 ∧ c = 3) ∨
          (a = 3 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 4 ∧ c = 2) ∨
          (a = 2 ∧ b = 4 ∧ c = 1) ∨ (a = 4 ∧ b = 2 ∧ c = 1) then ρ / 2
      else if (a = 0 ∧ b = 3 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 0) ∨
          (a = 3 ∧ b = 2 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨
          (a = 2 ∧ b = 1 ∧ c = 4) ∨ (a = 4 ∧ b = 1 ∧ c = 2) then -(ρ / 2)
      else 0 := by
  rw [omega55]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [omega55Int]

/-- Levi-Civita connection on the orthonormal frame: `∇_{f_a} f_b = ∑ c, omega55 ρ a b c • f_c`. -/
theorem lc55_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (a b : Fin 5) (x : U) :
    lc55 U ρ hρ (f55 U ρ b) x (f55 U ρ a x) = ∑ c : Fin 5, omega55 ρ a b c • f55 U ρ c x := by
  rw [lc55_def, coordLC_def]
  let g := metric55 U ρ hρ
  let w := g.leviCivitaConnection (f55 U ρ b) x (f55 U ρ a x)
  suffices hproj : ∀ c : Fin 5, f55Proj U ρ c x w = omega55 ρ a b c by
    conv_lhs => change w; rw [← sum_f55Proj_smul_f55 U hρ x w]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hproj c]
  intro c
  have hkos := g.two_apply_leviCivitaConnection_eq_koszul
    ((contMDiff_f55 U ρ a x).mdifferentiableAt (by simp))
    ((contMDiff_f55 U ρ b x).mdifferentiableAt (by simp))
    ((contMDiff_f55 U ρ c x).mdifferentiableAt (by simp))
  change 2 * g x w (f55 U ρ c x) = g.koszul (f55 U ρ a) (f55 U ρ b) (f55 U ρ c) x at hkos
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hkos
  have hconst (p q : Fin 5) :
      mvfderiv 𝓘(ℝ, Eucl 5) (fun y : U ↦ g y (f55 U ρ p y) (f55 U ρ q y)) x = 0 := by
    rw [show (fun y : U ↦ g y (f55 U ρ p y) (f55 U ρ q y)) =
      fun _ : U ↦ (if p = q then (1 : ℝ) else 0) from
      funext fun y ↦ metric55_apply_f55 U hρ y p q]
    exact mvfderiv_const (I := 𝓘(ℝ, Eucl 5)) (c := if p = q then (1 : ℝ) else 0)
  simp only [hconst, _root_.zero_apply, add_zero, sub_zero, zero_add] at hkos
  have hgw : g x w (f55 U ρ c x) = f55Proj U ρ c x w := by
    rw [metric55_apply_f55Proj U hρ]; simp [f55Proj_f55 U hρ]
  have hbr (p q r : Fin 5) :
      g x (mlieBracket 𝓘(ℝ, Eucl 5) (f55 U ρ p) (f55 U ρ q) x) (f55 U ρ r x) =
        (lie55Int p q : ℝ) * ρ * (kdInt r 2 : ℝ) := by
    rw [mlieBracket_f55 U hρ p q x, map_smul, _root_.smul_apply, smul_eq_mul,
      metric55_apply_f55 U hρ]
    fin_cases p <;> fin_cases q <;> fin_cases r <;> simp [lie55Int, kdInt]
  rw [hgw, hbr a b c, hbr a c b, hbr b c a] at hkos
  have hInt := congrArg (Int.cast : ℤ → ℝ) (omega55Int_koszul a b c)
  push_cast at hInt; rw [omega55]
  linear_combination (1 / 2 : ℝ) * hkos - (ρ / 2 : ℝ) * hInt

private theorem cov_sum_fin (U : Opens (Eucl 5))
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5) (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _))
    (x : U) (v : TangentSpace 𝓘(ℝ, Eucl 5) x) (c : Fin 5 → ℝ)
    (V : Fin 5 → Π y : U, TangentSpace 𝓘(ℝ, Eucl 5) y)
    (hV : ∀ m, ContMDiff 𝓘(ℝ, Eucl 5) (𝓘(ℝ, Eucl 5)).tangent ∞ (T% (V m))) :
    cov (fun y ↦ ∑ m : Fin 5, c m • V m y) x v = ∑ m : Fin 5, c m • cov (V m) x v := by
  have hsm : ∀ s : Finset (Fin 5), ContMDiff 𝓘(ℝ, Eucl 5) (𝓘(ℝ, Eucl 5)).tangent ∞
      (T% (fun y ↦ ∑ m ∈ s, c m • V m y)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        exact (0 : ContMDiffSection 𝓘(ℝ, Eucl 5) (Eucl 5) ∞
          (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _)).contMDiff
    | insert a s ha ih =>
        have hfun : (T% (fun y : U ↦ ∑ m ∈ insert a s, c m • V m y)) =
            (T% (((fun _ : U ↦ c a) • V a) + fun y ↦ ∑ m ∈ s, c m • V m y)) := by
          ext y <;> simp [Finset.sum_insert ha]
        rw [hfun]; exact (contMDiff_const.smul_section (hV a)).add_section ih
  have hrec : ∀ s : Finset (Fin 5),
      cov (fun y ↦ ∑ m ∈ s, c m • V m y) x v = ∑ m ∈ s, c m • cov (V m) x v := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.zero (x := x) (by simp)) v
    | insert a s ha ih =>
        have ha_md : MDifferentiableAt 𝓘(ℝ, Eucl 5) (𝓘(ℝ, Eucl 5)).tangent
            (T% ((fun _ : U ↦ c a) • V a)) x :=
          (mdifferentiableAt_const (c := c a)).smul_section ((hV a x).mdifferentiableAt (by simp))
        have hadd := cov.isCovariantDerivativeOnUniv.add ha_md
          ((hsm s x).mdifferentiableAt (by simp)) (by simp)
        have hleib := cov.isCovariantDerivativeOnUniv.leibniz
          ((hV a x).mdifferentiableAt (by simp)) (mdifferentiableAt_const (c := c a)) (by simp)
        have hfun : (fun y : U ↦ ∑ m ∈ insert a s, c m • V m y) =
            ((fun _ : U ↦ c a) • V a) + fun y ↦ ∑ m ∈ s, c m • V m y :=
          funext fun y ↦ Finset.sum_insert ha
        rw [hfun, DFunLike.congr_fun hadd v, add_apply, DFunLike.congr_fun hleib v, add_apply,
          _root_.smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
          _root_.zero_apply, zero_smul, add_zero, Finset.sum_insert ha, ih]
  exact hrec Finset.univ

/-- Orthonormal-frame Riemann components `R_{abcd} = (ρ² / 4) * riemann55Int a b c d`. -/
def riemann55 (ρ : ℝ) (a b c d : Fin 5) : ℝ := (ρ ^ 2 / 4) * (riemann55Int a b c d : ℝ)

/-- Orthonormal-frame Ricci components `S_{bc} = diag(ρ²/2, ρ²/2, -ρ², ρ²/2, ρ²/2)`. -/
def ricci55 (ρ : ℝ) (b c : Fin 5) : ℝ := (ρ ^ 2 / 4) * (ricci55Int b c : ℝ)

/-- Orthonormal-frame Weyl components `C_{abcd} = (ρ² / 4) * weyl55Int a b c d`. -/
def weyl55 (ρ : ℝ) (a b c d : Fin 5) : ℝ := (ρ ^ 2 / 4) * (weyl55Int a b c d : ℝ)

/-- Explicit diagonal formula for `ricci55`. -/
theorem ricci55_apply (ρ : ℝ) (b c : Fin 5) :
    ricci55 ρ b c = if b = c then (if b = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) else 0 := by
  rw [ricci55]; fin_cases b <;> fin_cases c <;> simp [ricci55Int] <;> ring

private theorem skewPairInt_cast (a b p₁ q₁ p₂ q₂ : Fin 5) (s₂ : ℤ) :
    (skewPairInt a b p₁ q₁ p₂ q₂ s₂ : ℝ) =
      if a = p₁ ∧ b = q₁ then 1 else if a = q₁ ∧ b = p₁ then -1
      else if a = p₂ ∧ b = q₂ then (s₂ : ℝ) else if a = q₂ ∧ b = p₂ then -(s₂ : ℝ) else 0 := by
  simp only [skewPairInt]; split_ifs <;> simp

/-- Explicit formula for `weyl55`. -/
theorem weyl55_apply (ρ : ℝ) (a b c d : Fin 5) :
    weyl55 ρ a b c d =
      (ρ ^ 2 / 4) *
        ((if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1
          else if a = 3 ∧ b = 4 then 1 else if a = 4 ∧ b = 3 then -1 else 0) *
         (if c = 0 ∧ d = 1 then 1 else if c = 1 ∧ d = 0 then -1
          else if c = 3 ∧ d = 4 then 1 else if c = 4 ∧ d = 3 then -1 else 0) -
        2 *
         (if a = 0 ∧ b = 3 then 1 else if a = 3 ∧ b = 0 then -1
          else if a = 1 ∧ b = 4 then -1 else if a = 4 ∧ b = 1 then 1 else 0) *
         (if c = 0 ∧ d = 3 then 1 else if c = 3 ∧ d = 0 then -1
          else if c = 1 ∧ d = 4 then -1 else if c = 4 ∧ d = 1 then 1 else 0) +
         (if a = 0 ∧ b = 4 then 1 else if a = 4 ∧ b = 0 then -1
          else if a = 1 ∧ b = 3 then 1 else if a = 3 ∧ b = 1 then -1 else 0) *
         (if c = 0 ∧ d = 4 then 1 else if c = 4 ∧ d = 0 then -1
          else if c = 1 ∧ d = 3 then 1 else if c = 3 ∧ d = 1 then -1 else 0)) := by
  simp only [weyl55, weyl55Int, sig1Int, sig2Int, sig3Int]; push_cast
  simp only [skewPairInt_cast]; norm_num

/-- Explicit formula for `riemann55`. -/
theorem riemann55_apply (ρ : ℝ) (a b c d : Fin 5) :
    riemann55 ρ a b c d =
      weyl55 ρ a b c d +
        (1 / 3 : ℝ) *
          ((if a = d then (1 : ℝ) else 0) * ricci55 ρ b c +
            (if b = c then 1 else 0) * ricci55 ρ a d -
            (if a = c then 1 else 0) * ricci55 ρ b d -
            (if b = d then 1 else 0) * ricci55 ρ a c) -
        (ρ ^ 2 / 12 : ℝ) *
          ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) -
            (if a = c then 1 else 0) * (if b = d then 1 else 0)) := by
  simp only [riemann55, weyl55, ricci55]
  have hw := congrArg (Int.cast : ℤ → ℝ) (weyl55Int_eq a b c d); push_cast at hw
  have hkn1 : (knInt kdInt ricci55Int a b c d : ℝ) =
      (if a = d then (1 : ℝ) else 0) * (ricci55Int b c : ℝ) +
      (if b = c then 1 else 0) * (ricci55Int a d : ℝ) -
      (if a = c then 1 else 0) * (ricci55Int b d : ℝ) -
      (if b = d then 1 else 0) * (ricci55Int a c : ℝ) := by
    simp only [knInt, kdInt]; push_cast; split_ifs <;> norm_num
  have hkn2 : (knInt kdInt kdInt a b c d : ℝ) =
      2 * ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) -
        (if a = c then 1 else 0) * (if b = d then 1 else 0)) := by
    simp only [knInt, kdInt]; push_cast; split_ifs <;> ring
  rw [hkn1, hkn2] at hw; linear_combination (ρ ^ 2 / 24 : ℝ) * hw

/-- `(1, 3)` Riemann curvature on `f55`: `R(f_a, f_b) f_c = ∑ d, riemann55 ρ a b c d • f_d`. -/
theorem paperRiemann_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (a b c : Fin 5) :
    paperRiemann (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x) =
      ∑ d : Fin 5, riemann55 ρ a b c d • f55 U ρ d x := by
  let cov := lc55 U ρ hρ
  rw [paperRiemann_apply, cov.curvatureTensor_apply x (contMDiff_f55 U ρ a)
    (contMDiff_f55 U ρ b) (contMDiff_f55 U ρ c), curvatureOperator_apply]
  have hstep (p q r : Fin 5) :
      cov (fun y ↦ cov (f55 U ρ r) y (f55 U ρ q y)) x (f55 U ρ p x) =
        ∑ d : Fin 5, (∑ m : Fin 5, omega55 ρ q r m * omega55 ρ p m d) • f55 U ρ d x := by
    rw [show (fun y : U ↦ cov (f55 U ρ r) y (f55 U ρ q y)) =
        fun y : U ↦ ∑ m : Fin 5, omega55 ρ q r m • f55 U ρ m y from
      funext fun y ↦ lc55_f55 U hρ q r y,
      cov_sum_fin U cov x (f55 U ρ p x) (omega55 ρ q r) (f55 U ρ) (contMDiff_f55 U ρ)]
    change ∑ m : Fin 5, omega55 ρ q r m • lc55 U ρ hρ (f55 U ρ m) x (f55 U ρ p x) = _
    simp_rw [lc55_f55 U hρ p _ x, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ (Finset.sum_smul).symm
  have hbr : cov (f55 U ρ c) x (mlieBracket 𝓘(ℝ, Eucl 5) (f55 U ρ a) (f55 U ρ b) x) =
      ∑ d : Fin 5, ((lie55Int a b : ℝ) * ρ * omega55 ρ 2 c d) • f55 U ρ d x := by
    rw [mlieBracket_f55 U hρ a b x, map_smul, lc55_f55 U hρ 2 c x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_smul]; congr 1; fin_cases a <;> fin_cases b <;> simp [lie55Int]
  rw [hstep a b c, hstep b a c, hbr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← sub_smul, ← sub_smul, ← neg_smul, riemann55]; congr 1
  have heq := congrArg (Int.cast : ℤ → ℝ) (riemannFromOmegaInt_eq a b c d)
  rw [riemannFromOmegaInt] at heq; push_cast at heq
  have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ / 2 * v) = (ρ ^ 2 / 4) * (u * v) := by ring
  simp only [omega55, hmul, ← Finset.mul_sum]; rw [← heq]; ring

/-- `(0, 4)` Riemann curvature on `f55`: `R(f_a, f_b, f_c, f_d) = riemann55 ρ a b c d`. -/
theorem paperRiemann04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b c d : Fin 5) :
    paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] = riemann55 ρ a b c d := by
  rw [paperRiemann04_apply]
  change metric55 U ρ hρ x
    (paperRiemann (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x))
    (f55 U ρ d x) = _
  rw [paperRiemann_f55 U hρ x a b c, map_sum]; simp [metric55_apply_f55 U hρ, eq_comm]

/-- `(0, 2)` Ricci tensor on `f55`: `S(f_b, f_c) = ricci55 ρ b c`. -/
theorem paperRicci_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (b c : Fin 5) :
    paperRicci (lc55 U ρ hρ) x (f55 U ρ b x) (f55 U ρ c x) = ricci55 ρ b c := by
  rw [paperRicci_apply, (lc55 U ρ hρ).ricciTensor_eq_sum x (f55Basis U hρ x),
    ← Finset.sum_neg_distrib]
  have hsum : ∑ a : Fin 5, -((f55Basis U hρ x).repr
      ((lc55 U ρ hρ).curvatureTensor x (f55Basis U hρ x a) (f55 U ρ b x) (f55 U ρ c x)) a) =
      ∑ a : Fin 5, riemann55 ρ a b c a :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [f55Basis_apply, f55Basis_repr_apply, ← map_neg, ← paperRiemann_apply,
        paperRiemann_f55 U hρ, map_sum]; simp [f55Proj_f55 U hρ]
  rw [hsum, ricci55]
  have heq := congrArg (Int.cast : ℤ → ℝ) (ricci55Int_eq b c)
  push_cast at heq; rw [← heq]; simp only [riemann55, Finset.mul_sum]

/-- Constant scalar curvature `κ = ρ²` for Example 5.5. -/
@[simp] theorem paperScalar_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x = ρ ^ 2 := by
  rw [paperScalar_def,
    (metric55 U ρ hρ).scalarCurvature_eq_sum_pseudoOrthonormal (lc55 U ρ hρ) x
      (f55Basis U hρ x) (fun _ ↦ 1) (fun _ ↦ by norm_num)
      (fun i j ↦ by simp [f55Basis_apply, metric55_apply_f55 U hρ]), ← Finset.sum_neg_distrib]
  have hsum : ∑ i : Fin 5, -(1 * (lc55 U ρ hρ).ricciTensor x (f55Basis U hρ x i)
      (f55Basis U hρ x i)) = ∑ i : Fin 5, ricci55 ρ i i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [one_mul, f55Basis_apply, ← paperRicci_apply, paperRicci_f55 U hρ]
  rw [hsum, Fin.sum_univ_five]; simp only [ricci55_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring

/-- Ricci operator `paperRicciOp` on `f55`: `𝓢 f_a = (if a = 2 then -ρ² else ρ²/2) • f_a`. -/
@[simp] theorem paperRicciOp_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (a : Fin 5) :
    paperRicciOp (metric55 U ρ hρ) (lc55 U ρ hρ) x (f55 U ρ a x) =
      (if a = 2 then -(ρ ^ 2) else ρ ^ 2 / 2) • f55 U ρ a x := by
  refine sub_eq_zero.mp (((metric55 U ρ hρ).nondegenerate x).1 _ fun v ↦ ?_)
  rw [← sum_f55Proj_smul_f55 U hρ x v, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp only [ContinuousLinearMap.toBilinForm_apply, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, apply_paperRicciOp_apply, paperRicci_f55 U hρ,
    ricci55_apply, metric55_apply_f55 U hρ]
  split_ifs <;> ring

/-- Squared Ricci tensor `paperRicciSq` on `f55`: diagonal `diag(ρ⁴/4, ρ⁴/4, ρ⁴, ρ⁴/4, ρ⁴/4)`. -/
theorem paperRicciSq_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b : Fin 5) :
    paperRicciSq (metric55 U ρ hρ) (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) =
      if a = b then (if a = 2 then ρ ^ 4 else ρ ^ 4 / 4) else 0 := by
  rw [paperRicciSq_apply, paperRicciOp_f55 U hρ, map_smul, LinearMap.smul_apply, smul_eq_mul,
    paperRicci_f55 U hρ, ricci55_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- `(0, 4)` Weyl tensor on `f55`: `C(f_a, f_b, f_c, f_d) = weyl55 ρ a b c d`. -/
theorem weyl04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (a b c d : Fin 5) :
    weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] = weyl55 ρ a b c d := by
  simp [weyl04_apply, paperRiemann04_f55 U hρ, paperScalar_55 U hρ,
    metric55_apply_f55 U hρ, paperRicci_f55 U hρ, riemann55_apply]
  split_ifs <;> ring

/-- `(0, 4)` concircular tensor on `f55`. -/
theorem concircular04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b c d : Fin 5) :
    concircular04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      riemann55 ρ a b c d - (ρ ^ 2 / 20 : ℝ) *
        ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) -
          (if a = c then 1 else 0) * (if b = d then 1 else 0)) := by
  simp [concircular04_apply, paperRiemann04_f55 U hρ, paperScalar_55 U hρ, metric55_apply_f55 U hρ]
  split_ifs <;> ring

/-- `(0, 4)` conharmonic tensor on `f55`. -/
theorem conharmonic04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b c d : Fin 5) :
    conharmonic04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      weyl55 ρ a b c d - (ρ ^ 2 / 12 : ℝ) *
        ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) -
          (if a = c then 1 else 0) * (if b = d then 1 else 0)) := by
  simp [conharmonic04_apply, paperRiemann04_f55 U hρ, metric55_apply_f55 U hρ,
    paperRicci_f55 U hρ, riemann55_apply]
  split_ifs <;> ring

/-- `(0, 4)` Weyl projective tensor on `f55`. -/
theorem projective04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b c d : Fin 5) :
    projective04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      riemann55 ρ a b c d - (1 / 4 : ℝ) *
        (ricci55 ρ b c * (if a = d then 1 else 0) - ricci55 ρ a c * (if b = d then 1 else 0)) := by
  simp [projective04_apply, paperRiemann04_f55 U hρ, metric55_apply_f55 U hρ,
    paperRicci_f55 U hρ]
  norm_num

end

end Papers.arxiv_1405_2181
