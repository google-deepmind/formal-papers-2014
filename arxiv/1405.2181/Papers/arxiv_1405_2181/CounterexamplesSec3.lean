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

public import Papers.arxiv_1405_2181.TorseForming

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples for Section 3 Discrepancies in `arXiv:1405.2181v2`

Provides shared 4D Euclidean (`euclMetric4`) and product hyperbolic (`h2r2Metric4 = H² × ℝ²`)
testbeds along with genuine manifold counterexamples for Section 3 of `arXiv:1405.2181v2`
(`main.tex`) under standard Lean axioms:

1. `note415_tRecurrent_printed_counterexample` (`main.tex:415`): printed `∇_X T = 2 α ⊗ T` fails
   for `T = e^{x₀} dx₀ ⊗ dx₀`, `α = dx₀` on Euclidean `ℝ⁴`.
2. `note349_cyclicParallel_printed_counterexample` (`main.tex:349-350`, Theorem 3.1 (4)):
   cyclic-parallel symmetric `Z = diag(0, e^{4x₀}, 0, 0)` on `H² × ℝ²` satisfies
   `(-2ζ, ζ, ζ)` and refutes `(2ζ, -ζ, -ζ)`.
3. `sec317_nonunique_beta_ne_gamma_example` (`main.tex:317`): `H² × ℝ²` admits both
   `(0, 0, 0, 0, 0)` and `(0, dx₀, dx₀, -dx₀, -dx₀)` (`β ≠ γ`) as `IsWeaklyTSymmetric04At`
   solutions.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Shared Coordinate, Multilinear, and Kronecker Helpers -/

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Kronecker delta on `Fin 4`. -/
def ceKd4 (a b : Fin 4) : ℝ := if a = b then 1 else 0

theorem ceKd4_def (a b : Fin 4) : ceKd4 a b = if a = b then 1 else 0 := by rfl

theorem ceKd4_symm (a b : Fin 4) : ceKd4 a b = ceKd4 b a := by
  simp only [ceKd4, eq_comm]

theorem ceKd4_01 (a : Fin 4) : ceKd4 a 0 * ceKd4 a 1 = 0 := by
  fin_cases a <;> simp [ceKd4]

theorem ceKd4_10 (a : Fin 4) : ceKd4 a 1 * ceKd4 a 0 = 0 := by
  fin_cases a <;> simp [ceKd4]

theorem ceKd4_0_sq (a : Fin 4) : ceKd4 a 0 * ceKd4 a 0 = ceKd4 a 0 := by
  fin_cases a <;> simp [ceKd4]

theorem ceKd4_1_sq (a : Fin 4) : ceKd4 a 1 * ceKd4 a 1 = ceKd4 a 1 := by
  fin_cases a <;> simp [ceKd4]

theorem contDiff_ceCoord (k : Fin 4) : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ y k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : Eucl 4 →L[ℝ] ℝ).contDiff

theorem contDiff_ceExpMul (c : ℝ) : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (c * y 0)) :=
  (contDiff_const.mul (contDiff_ceCoord 0)).exp

theorem hasDerivAt_ceExpMul (c u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * u)) u := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  simpa [mul_comm] using hd.exp

theorem ceCoordDeriv_comp_proj {g : Eucl 4 → ℝ} {h : ℝ → ℝ} {k : Fin 4} {x : Eucl 4}
    {h' : ℝ} (hfun : g = fun y : Eucl 4 ↦ h (y k)) (hd : HasDerivAt h h' (x k)) (i : Fin 4) :
    coordDeriv g i x = h' * ceKd4 i k := by
  let L : Eucl 4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hcomp : g = h ∘ L := by rw [hfun]; rfl
  rw [hcomp, coordDeriv_def, (hd.comp_hasFDerivAt x L.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]
  change h' * (EuclideanSpace.proj (𝕜 := ℝ) k : Eucl 4 →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)) = h' * ceKd4 i k
  simp [ceKd4, eq_comm]

theorem ceCoordDeriv_const (c : ℝ) (i : Fin 4) (x : Eucl 4) :
    coordDeriv (fun _ : Eucl 4 ↦ c) i x = 0 := by
  simp [coordDeriv_def]

/-- Canonical full Euclidean space `ℝ⁴` as an open manifold for source counterexamples. -/
def ceU4 : TopologicalSpace.Opens (Eucl 4) := ⊤

theorem ceU4_def : ceU4 = ⊤ := by rfl

/-- Basepoint `(0, 0, 0, 0) ∈ ceU4`. -/
def ptCE4 : ceU4 := ⟨0, Set.mem_univ 0⟩

@[simp]
theorem ptCE4_coord (i : Fin 4) : ptCE4.1.1 i = 0 := by simp [ptCE4]

private def oneFormTimesCovFin3 {U : TopologicalSpace.Opens (Eucl 4)}
    (om : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1) {x : U} (Z : CovForm 𝓘(ℝ, Eucl 4) U 1 x) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
  (multilinearCurryLeftEquiv (RingHom.id ℝ)
      (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ).symm
    ((oneFormToCovForm om x).toLinearMap.smulRight (toMultilinear 𝓘(ℝ, Eucl 4) U 1 Z))

private theorem oneFormTimesCovFin3_apply {U : TopologicalSpace.Opens (Eucl 4)}
    (om : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1) {x : U} (Z : CovForm 𝓘(ℝ, Eucl 4) U 1 x)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    oneFormTimesCovFin3 om Z v =
      evalOneForm om x (v 0) * evalCov 𝓘(ℝ, Eucl 4) U 1 Z (Fin.tail v) := by
  rw [oneFormTimesCovFin3, multilinearCurryLeftEquiv_symm_apply]
  change (((oneFormToCovForm om x).toLinearMap (v 0)) •
    toMultilinear 𝓘(ℝ, Eucl 4) U 1 Z) (Fin.tail v) = _
  rw [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
    oneFormToCovForm_apply, evalOneForm_def, toMultilinear_apply]

/-- Coordinate-frame criterion for `IsWeaklyZSymmetricAt` on an open set `U ⊆ ℝ⁴`. -/
theorem isWeaklyZSymmetricAt_of_coordVec {U : TopologicalSpace.Opens (Eucl 4)}
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U → Type _))
    (Z : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 1 y)
    (δ η lmd : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1) (x : U)
    (hbasis : ∀ h i j : Fin 4,
      covDeriv0k cov 1 Z x (coordVec U h x) ![coordVec U i x, coordVec U j x] =
        evalOneForm δ x (coordVec U h x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![coordVec U i x, coordVec U j x] +
        evalOneForm η x (coordVec U i x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![coordVec U h x, coordVec U j x] +
        evalOneForm lmd x (coordVec U j x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![coordVec U i x, coordVec U h x]) :
    IsWeaklyZSymmetricAt cov Z δ η lmd x := by
  rw [isWeaklyZSymmetricAt_iff]
  let L₁ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    toMultilinear 𝓘(ℝ, Eucl 4) U 2 (covFormConnOfCov 𝓘(ℝ, Eucl 4) U cov 1 Z x)
  let L₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    oneFormTimesCovFin3 δ (Z x) +
      (oneFormTimesCovFin3 η (Z x)).domDomCongr (Equiv.swap 0 1) +
      (oneFormTimesCovFin3 lmd (Z x)).domDomCongr (Equiv.swap 0 2)
  have hL₁_eval (v : Fin 3 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      L₁ v = covDeriv0k cov 1 Z x (v 0) ![v 1, v 2] := by
    have htail : Fin.tail v = ![v 1, v 2] := by ext s; fin_cases s <;> rfl
    rw [← htail, covDeriv0k_def]
    exact (toMultilinear_apply 𝓘(ℝ, Eucl 4) U 2 _ v).trans (evalCov_succ _ _ _ _ _)
  have hL₂_eval (v : Fin 3 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      L₂ v =
        evalOneForm δ x (v 0) * evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![v 1, v 2] +
        evalOneForm η x (v 1) * evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![v 0, v 2] +
        evalOneForm lmd x (v 2) * evalCov 𝓘(ℝ, Eucl 4) U 1 (Z x) ![v 1, v 0] := by
    have h0 : Fin.tail v = ![v 1, v 2] := by ext s; fin_cases s <;> rfl
    have h1 : v ∘ Equiv.swap (0 : Fin 3) 1 = ![v 1, v 0, v 2] := by
      ext s; fin_cases s <;> exact congrArg v (by decide)
    have h2 : v ∘ Equiv.swap (0 : Fin 3) 2 = ![v 2, v 1, v 0] := by
      ext s; fin_cases s <;> exact congrArg v (by decide)
    have ht1 : Fin.tail ![v 1, v 0, v 2] = ![v 0, v 2] := by ext s; fin_cases s <;> rfl
    have ht2 : Fin.tail ![v 2, v 1, v 0] = ![v 1, v 0] := by ext s; fin_cases s <;> rfl
    simp only [L₂, _root_.add_apply, MultilinearMap.domDomCongr_apply]
    change oneFormTimesCovFin3 δ (Z x) v +
      oneFormTimesCovFin3 η (Z x) (v ∘ Equiv.swap 0 1) +
      oneFormTimesCovFin3 lmd (Z x) (v ∘ Equiv.swap 0 2) = _
    rw [h1, h2, oneFormTimesCovFin3_apply, oneFormTimesCovFin3_apply, oneFormTimesCovFin3_apply,
      h0, ht1, ht2]
    rfl
  have hL : L₁ = L₂ := multilinearMap_ext_coordVec U fun idx ↦ by
    rw [hL₁_eval, hL₂_eval]
    exact hbasis (idx 0) (idx 1) (idx 2)
  intro X X₁ X₂
  have hev := DFunLike.congr_fun hL ![X, X₁, X₂]
  rw [hL₁_eval, hL₂_eval] at hev
  exact hev

/-- Coordinate-frame criterion for `IsWeaklyTSymmetricIIIAt` on `(0, 2)` tensors over `U ⊆ ℝ⁴`. -/
theorem isWeaklyTSymmetricIIIAt_of_coordVec {U : TopologicalSpace.Opens (Eucl 4)}
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U → Type _))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 1 y)
    (α piForm : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1) (x : U)
    (hbasis : ∀ h i j : Fin 4,
      covDeriv0k cov 1 T x (coordVec U h x) ![coordVec U i x, coordVec U j x] =
        evalOneForm α x (coordVec U h x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (T x) ![coordVec U i x, coordVec U j x] +
        evalOneForm piForm x (coordVec U i x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (T x) ![coordVec U h x, coordVec U j x] +
        evalOneForm piForm x (coordVec U j x) *
          evalCov 𝓘(ℝ, Eucl 4) U 1 (T x) ![coordVec U i x, coordVec U h x]) :
    IsWeaklyTSymmetricIIIAt cov 1 T α piForm x := by
  have hz := (isWeaklyZSymmetricAt_iff cov T α piForm piForm x).mp
    (isWeaklyZSymmetricAt_of_coordVec cov T α piForm piForm x hbasis)
  rw [isWeaklyTSymmetricIIIAt_iff]; intro X w
  have hw : w = ![w 0, w 1] := by ext s; fin_cases s <;> rfl
  have hzu := hz X (w 0) (w 1)
  rw [← hw] at hzu
  have hu0 : Function.update w 0 X = ![X, w 1] := by rw [hw]; ext s; fin_cases s <;> rfl
  have hu1 : Function.update w 1 X = ![w 0, X] := by rw [hw]; ext s; fin_cases s <;> rfl
  have hev (v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      (oneFormToCovForm piForm x).toLinearMap v = evalOneForm piForm x v := by
    rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def]
  rw [covectorActML_apply, Fin.sum_univ_two, hev (w 0), hev (w 1),
    toMultilinear_apply, toMultilinear_apply, hu0, hu1]
  linarith

/-! ### 2. Flat Euclidean Manifold `(ceU4, euclMetric4)` -/

/-- Coordinate matrix for the flat Euclidean metric `euclMetric4`. -/
def euclG4 : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1

theorem contDiffOn_euclG4 (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x ↦ euclG4 x i j) ceU4.1 := contDiffOn_const

theorem isSymm_euclG4 (x : Eucl 4) : (euclG4 x).IsSymm := Matrix.isSymm_one

theorem mul_euclG4 (x : Eucl 4) : euclG4 x * euclG4 x = 1 := Matrix.mul_one 1

/-- Flat Euclidean metric `δ = dx₀² + dx₁² + dx₂² + dx₃²` on `ceU4 = ℝ⁴`. -/
def euclMetric4 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 4)) (M := ceU4) :=
  coordMetric ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)

theorem euclMetric4_def :
    euclMetric4 = coordMetric ceU4 euclG4 euclG4 contDiffOn_euclG4
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x) := by rfl

@[simp]
theorem euclMetric4_apply_coordVec (x : ceU4) (i j : Fin 4) :
    euclMetric4 x (coordVec ceU4 i x) (coordVec ceU4 j x) = ceKd4 i j := by
  rw [euclMetric4_def, coordMetric_apply_coordVec]
  by_cases h : i = j <;> simp [euclG4, Matrix.one_apply, ceKd4, h]

/-- Levi-Civita connection of `euclMetric4`. -/
def euclLC4 :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : ceU4 → Type _) :=
  coordLC ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)

theorem euclLC4_def :
    euclLC4 = coordLC ceU4 euclG4 euclG4 contDiffOn_euclG4
      (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x) := by rfl

instance instContMDiffCovariantDerivativeEuclLC4 : ContMDiffCovariantDerivative euclLC4 ∞ :=
  instContMDiffCovariantDerivativeCoordLC ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)

theorem isLeviCivitaConnection_euclLC4 : euclMetric4.IsLeviCivitaConnection euclLC4 :=
  isLeviCivitaConnection_coordLC ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun x _ ↦ isSymm_euclG4 x) (fun x _ ↦ mul_euclG4 x)

private theorem coordChristoffel_eucl4 (z : Eucl 4) (i j k : Fin 4) :
    coordChristoffel euclG4 euclG4 z i j k = 0 := by
  simp [coordChristoffel_def, euclG4, ceCoordDeriv_const]

theorem paperRiemann_euclLC4 (x : ceU4) : paperRiemann euclLC4 x = 0 := by
  have hr (i j k : Fin 4) :
      paperRiemann euclLC4 x (coordVec ceU4 i x) (coordVec ceU4 j x)
        (coordVec ceU4 k x) = 0 := by
    have h1 : paperRiemann euclLC4 x (coordVec ceU4 i x) (coordVec ceU4 j x)
        (coordVec ceU4 k x) =
        ∑ l : Fin 4, coordRiemann13 euclG4 euclG4 x.1 i j k l • coordVec ceU4 l x := by
      simpa only [euclLC4_def] using
        paperRiemann_coordLC_coordVec ceU4 euclG4 euclG4 contDiffOn_euclG4
          (fun y _ ↦ isSymm_euclG4 y) (fun y _ ↦ mul_euclG4 y) x i j k
    rw [h1]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hc0 : coordRiemann13 euclG4 euclG4 x.1 i j k l = 0 := by
      simp [coordRiemann13_def, coordChristoffel_eucl4, ceCoordDeriv_const]
    rw [hc0, zero_smul]
  ext u v w
  rw [← sum_coordProj_smul_coordVec ceU4 x u, ← sum_coordProj_smul_coordVec ceU4 x v,
    ← sum_coordProj_smul_coordVec ceU4 x w]
  simp [hr]

theorem covDeriv0k_euclOneForm (om : Eucl 4 → Fin 4 → ℝ)
    (hom : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ om z i) ceU4.1)
    (x : ceU4) (i j : Fin 4) :
    covDeriv0k euclLC4 0 (oneFormToCovForm (coordOneForm ceU4 om hom)) x
        (coordVec ceU4 i x) ![coordVec ceU4 j x] =
      coordDeriv (fun z ↦ om z j) i x.1 := by
  have h1 := covDeriv0k_coordOneForm ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun y _ ↦ isSymm_euclG4 y) (fun y _ ↦ mul_euclG4 y) om hom x i j
  rw [← euclLC4_def] at h1
  simp [h1, coordChristoffel_eucl4]

theorem covDeriv0k_euclBilin (Z : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hZ : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Z z a b) ceU4.1)
    (x : ceU4) (i j k : Fin 4) :
    covDeriv0k euclLC4 1 (coordBilin ceU4 Z) x (coordVec ceU4 i x)
        ![coordVec ceU4 j x, coordVec ceU4 k x] =
      coordDeriv (fun z ↦ Z z j k) i x.1 := by
  have h1 := covDeriv0k_coordBilin ceU4 euclG4 euclG4 contDiffOn_euclG4
    (fun y _ ↦ isSymm_euclG4 y) (fun y _ ↦ mul_euclG4 y) hZ x i j k
  rw [← euclLC4_def] at h1
  simp [h1, coordChristoffel_eucl4]

/-! ### 3. Product Hyperbolic Metric `H² × ℝ²` on `ceU4` -/

/-- Coordinate matrix for the product hyperbolic metric `H² × ℝ²` on `ℝ⁴`. -/
def h2r2G (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, Real.exp (2 * z 0), 1, 1]

/-- Inverse coordinate matrix for `h2r2G`. -/
def h2r2Ginv (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, Real.exp (-2 * z 0), 1, 1]

private theorem h2r2G_kd (z : Eucl 4) (a b : Fin 4) :
    h2r2G z a b = ceKd4 a b * (1 - ceKd4 a 1) +
      Real.exp (2 * z 0) * ceKd4 a 1 * ceKd4 b 1 := by
  fin_cases a <;> fin_cases b <;> simp [h2r2G, ceKd4]

private theorem h2r2Ginv_kd (z : Eucl 4) (a b : Fin 4) :
    h2r2Ginv z a b = ceKd4 a b * (1 - ceKd4 a 1) +
      Real.exp (-2 * z 0) * ceKd4 a 1 * ceKd4 b 1 := by
  fin_cases a <;> fin_cases b <;> simp [h2r2Ginv, ceKd4]

theorem contDiffOn_h2r2G (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ h2r2G z i j) ceU4.1 := by
  have hfun : (fun z ↦ h2r2G z i j) = fun z : Eucl 4 ↦
      ceKd4 i j * (1 - ceKd4 i 1) + Real.exp (2 * z 0) * ceKd4 i 1 * ceKd4 j 1 :=
    funext fun z ↦ h2r2G_kd z i j
  rw [hfun]
  exact (contDiff_const.add (((contDiff_ceExpMul 2).mul contDiff_const).mul
    contDiff_const)).contDiffOn

theorem isSymm_h2r2G (z : Eucl 4) : (h2r2G z).IsSymm := by
  ext i j
  change h2r2G z j i = h2r2G z i j
  by_cases h : i = j <;> simp [h2r2G, h, eq_comm]

theorem mul_h2r2G (z : Eucl 4) : h2r2G z * h2r2Ginv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [h2r2G, h2r2Ginv, ← Real.exp_add]

/-- Smooth nondegenerate metric `g = dx₀² + e^{2x₀} dx₁² + dx₂² + dx₃²` (`H² × ℝ²`). -/
def h2r2Metric4 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 4)) (M := ceU4) :=
  coordMetric ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
    (fun z _ ↦ isSymm_h2r2G z) (fun z _ ↦ mul_h2r2G z)

theorem h2r2Metric4_def :
    h2r2Metric4 = coordMetric ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
      (fun z _ ↦ isSymm_h2r2G z) (fun z _ ↦ mul_h2r2G z) := by rfl

/-- Levi-Civita connection of `h2r2Metric4`. -/
def h2r2LC4 :
    CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : ceU4 → Type _) :=
  coordLC ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
    (fun z _ ↦ isSymm_h2r2G z) (fun z _ ↦ mul_h2r2G z)

theorem h2r2LC4_def :
    h2r2LC4 = coordLC ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
      (fun z _ ↦ isSymm_h2r2G z) (fun z _ ↦ mul_h2r2G z) := by rfl

instance instContMDiffCovariantDerivativeH2R2LC4 : ContMDiffCovariantDerivative h2r2LC4 ∞ :=
  instContMDiffCovariantDerivativeCoordLC ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
    (fun z _ ↦ isSymm_h2r2G z) (fun z _ ↦ mul_h2r2G z)

@[simp]
theorem h2r2Metric4_apply_coordVec (x : ceU4) (i j : Fin 4) :
    h2r2Metric4 x (coordVec ceU4 i x) (coordVec ceU4 j x) =
      if i = j then (if i = 1 then Real.exp (2 * x.1 0) else 1) else 0 := by
  rw [h2r2Metric4_def, coordMetric_apply_coordVec]
  fin_cases i <;> fin_cases j <;> simp [h2r2G]

theorem coordChristoffel_h2r2 (z : Eucl 4) (i j k : Fin 4) :
    coordChristoffel h2r2G h2r2Ginv z i j k =
      ceKd4 i 0 * ceKd4 j 1 * ceKd4 k 1 + ceKd4 i 1 * ceKd4 j 0 * ceKd4 k 1 -
        Real.exp (2 * z 0) * ceKd4 i 1 * ceKd4 j 1 * ceKd4 k 0 := by
  have hderiv (a b c : Fin 4) :
      coordDeriv (fun y ↦ h2r2G y a b) c z =
        2 * Real.exp (2 * z 0) * ceKd4 a 1 * ceKd4 b 1 * ceKd4 c 0 := by
    have hfun : (fun y ↦ h2r2G y a b) = fun y : Eucl 4 ↦
        ceKd4 a b * (1 - ceKd4 a 1) + Real.exp (2 * y 0) * ceKd4 a 1 * ceKd4 b 1 :=
      funext fun y ↦ h2r2G_kd y a b
    have hd : HasDerivAt
        (fun s ↦ ceKd4 a b * (1 - ceKd4 a 1) + Real.exp (2 * s) * ceKd4 a 1 * ceKd4 b 1)
        (2 * Real.exp (2 * z 0) * ceKd4 a 1 * ceKd4 b 1) (z 0) :=
      (((hasDerivAt_ceExpMul 2 (z 0)).mul_const _).mul_const _).const_add _ |>.congr_deriv
        (by ring)
    exact (ceCoordDeriv_comp_proj hfun hd c).trans (by ring)
  rw [coordChristoffel_def, Fin.sum_univ_four]
  simp_rw [hderiv, h2r2Ginv_kd]
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp [ceKd4]
  · simp only [ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring_nf
    simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · simp [ceKd4]
  · simp [ceKd4]

private theorem paperRiemann04_h2r2_kd (x : ceU4) (i j k l : Fin 4) :
    paperRiemann04 h2r2Metric4 h2r2LC4 x
        ![coordVec ceU4 i x, coordVec ceU4 j x, coordVec ceU4 k x, coordVec ceU4 l x] =
      -Real.exp (2 * x.1 0) *
        (ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
        (ceKd4 k 0 * ceKd4 l 1 - ceKd4 k 1 * ceKd4 l 0) := by
  have hderiv (a b c d : Fin 4) :
      coordDeriv (fun y ↦ coordChristoffel h2r2G h2r2Ginv y b c d) a x.1 =
        -2 * Real.exp (2 * x.1 0) * ceKd4 b 1 * ceKd4 c 1 * ceKd4 d 0 * ceKd4 a 0 := by
    have hfun : (fun y ↦ coordChristoffel h2r2G h2r2Ginv y b c d) = fun y : Eucl 4 ↦
        ceKd4 b 0 * ceKd4 c 1 * ceKd4 d 1 + ceKd4 b 1 * ceKd4 c 0 * ceKd4 d 1 -
          Real.exp (2 * y 0) * ceKd4 b 1 * ceKd4 c 1 * ceKd4 d 0 :=
      funext fun y ↦ coordChristoffel_h2r2 y b c d
    have hd : HasDerivAt (fun s ↦
        ceKd4 b 0 * ceKd4 c 1 * ceKd4 d 1 + ceKd4 b 1 * ceKd4 c 0 * ceKd4 d 1 -
          Real.exp (2 * s) * ceKd4 b 1 * ceKd4 c 1 * ceKd4 d 0)
        (-2 * Real.exp (2 * x.1 0) * ceKd4 b 1 * ceKd4 c 1 * ceKd4 d 0) (x.1 0) :=
      ((((hasDerivAt_ceExpMul 2 (x.1 0)).mul_const _).mul_const _).mul_const _).const_sub _
        |>.congr_deriv (by ring)
    exact (ceCoordDeriv_comp_proj hfun hd a).trans (by ring)
  have hsum (a b c d : Fin 4) :
      ∑ m : Fin 4, coordChristoffel h2r2G h2r2Ginv x.1 a c m *
          coordChristoffel h2r2G h2r2Ginv x.1 b m d =
        (-Real.exp (2 * x.1 0) * ceKd4 a 1 * ceKd4 c 1) * (ceKd4 b 1 * ceKd4 d 1) +
        (ceKd4 a 0 * ceKd4 c 1 + ceKd4 a 1 * ceKd4 c 0) *
          (ceKd4 b 0 * ceKd4 d 1 - Real.exp (2 * x.1 0) * ceKd4 b 1 * ceKd4 d 0) := by
    rw [Fin.sum_univ_four]
    simp only [coordChristoffel_h2r2, ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have h13 (m : Fin 4) :
      coordRiemann13 h2r2G h2r2Ginv x.1 i j k m =
        -(ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
          (ceKd4 k 0 * ceKd4 m 1 - Real.exp (2 * x.1 0) * ceKd4 k 1 * ceKd4 m 0) := by
    rw [coordRiemann13_def, hderiv i j k m, hderiv j i k m, Finset.sum_sub_distrib, hsum j i k m,
      hsum i j k m]
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  have h04 : paperRiemann04 h2r2Metric4 h2r2LC4 x
      ![coordVec ceU4 i x, coordVec ceU4 j x, coordVec ceU4 k x, coordVec ceU4 l x] =
      coordRiemann04 h2r2G h2r2Ginv x.1 i j k l := by
    simpa only [h2r2Metric4_def, h2r2LC4_def] using
      paperRiemann04_coordLC_coordVec ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
        (fun y _ ↦ isSymm_h2r2G y) (fun y _ ↦ mul_h2r2G y) x i j k l
  rw [h04, coordRiemann04_def, Fin.sum_univ_four]
  simp_rw [h13, h2r2G_kd]
  rw [ceKd4_symm 0 l, ceKd4_symm 1 l]
  simp only [ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-! ### 4. Note 3 (`main.tex:415`, Eq. (3.7)): Printed `T`-Recurrent `2 α ⊗ T` vs `α ⊗ T` -/

/-- Note 3 (`main.tex:415`, Equation (3.7)): on `(ceU4, euclMetric4, euclLC4)` with
`T = e^{x₀} dx₀ ⊗ dx₀` and `α = dx₀`, `T` is `T`-recurrent (`∇_X T = α(X) T`) and weakly
`T`-symmetric of Type III with `(α, 0)`, whereas the printed formula `∇_X T = 2 α(X) T` fails. -/
theorem note415_tRecurrent_printed_counterexample :
    let Tmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun z i j ↦ Real.exp (z 0) * ceKd4 i 0 * ceKd4 j 0
    let T : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Tmat
    let α : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun _ i ↦ ceKd4 i 0) (fun _ ↦ contDiffOn_const)
    euclMetric4.IsLeviCivitaConnection euclLC4 ∧
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T ∧
    IsWeaklyTSymmetricIIIWith euclLC4 1 T α 0 ∧
    (∀ x : ceU4, IsTRecurrentAt euclLC4 1 T α x) ∧
    (∀ x : ceU4,
      covDeriv0k euclLC4 1 T x (coordVec ceU4 0 x) ![coordVec ceU4 0 x, coordVec ceU4 0 x] ≠
        2 * evalOneForm α x (coordVec ceU4 0 x) *
          evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 0 x, coordVec ceU4 0 x]) := by
  intro Tmat T α
  have hT_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Tmat z a b) ceU4.1 :=
    ((((contDiff_ceCoord 0).exp.mul contDiff_const).mul contDiff_const)).contDiffOn
  have hT_sm : SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 1 T := smoothCovForm_coordBilin ceU4 hT_cd
  have hT_eval (x : ceU4) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (T x) ![coordVec ceU4 a x, coordVec ceU4 b x] =
        Tmat x.1 a b :=
    evalCov_coordBilin_coordVec ceU4 Tmat x a b
  have hT_cov (x : ceU4) (h i j : Fin 4) :
      covDeriv0k euclLC4 1 T x (coordVec ceU4 h x) ![coordVec ceU4 i x, coordVec ceU4 j x] =
        coordDeriv (fun z ↦ Tmat z i j) h x.1 :=
    covDeriv0k_euclBilin Tmat hT_cd x h i j
  have hrec : ∀ x : ceU4, IsTRecurrentAt euclLC4 1 T α x := fun x ↦ by
    rw [isTRecurrentAt_iff]
    refine isWeaklyTSymmetricIIIAt_of_coordVec euclLC4 T α 0 x fun h i j ↦ ?_
    rw [hT_cov, evalOneForm_coordOneForm, evalOneForm_zero, evalOneForm_zero,
      hT_eval, hT_eval, hT_eval]
    rw [ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ Real.exp s * ceKd4 i 0 * ceKd4 j 0)
      rfl (((Real.hasDerivAt_exp (x.1 0)).mul_const _).mul_const _) h]
    simp only [Tmat]; ring
  refine ⟨isLeviCivitaConnection_euclLC4, hT_sm,
    (isWeaklyTSymmetricIIIWith_iff euclLC4 1 T α 0).mpr
      (fun x ↦ (isTRecurrentAt_iff euclLC4 1 T α x).mp (hrec x)),
    hrec, fun x h0 ↦ ?_⟩
  rw [hT_cov, evalOneForm_coordOneForm, hT_eval] at h0
  rw [ceCoordDeriv_comp_proj (k := 0) (h := fun s ↦ Real.exp s * ceKd4 0 0 * ceKd4 0 0)
    rfl (((Real.hasDerivAt_exp (x.1 0)).mul_const _).mul_const _) 0] at h0
  simp only [Tmat, ceKd4, ↓reduceIte, mul_one] at h0
  linarith [Real.exp_pos (x.1 0)]

/-! ### 5. Note 2 (`main.tex:349-350`) and Section 3 Remark (`main.tex:317`) on `H² × ℝ²` -/

/-- Note 2 (`main.tex:349-350`, Theorem 3.1 (4)): on `H² × ℝ²`, the smooth nonzero
symmetric `(0, 2)` tensor `Z = diag(0, e^{4 x₀}, 0, 0)` is cyclic parallel (`IsCyclicParallel02`),
satisfies `IsWeaklyZSymmetricAt h2r2LC4 Z (-2 • ζ) ζ ζ x` with `ζ = (-1, 0, 0, 0)`, and refutes
the printed `(2 • ζ, -ζ, -ζ)` everywhere. -/
theorem note349_cyclicParallel_printed_counterexample :
    let Zmat : Eucl 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun z i j ↦ Real.exp (4 * z 0) * ceKd4 i 1 * ceKd4 j 1
    let Z : Π x : ceU4, CovForm 𝓘(ℝ, Eucl 4) ceU4 1 x := coordBilin ceU4 Zmat
    let ζ : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun _ i ↦ -ceKd4 i 0) (fun _ ↦ contDiffOn_const)
    h2r2Metric4.IsLeviCivitaConnection h2r2LC4 ∧
    (∀ (x : ceU4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x),
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![u, v] = evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![v, u]) ∧
    (∀ x : ceU4, Z x ≠ 0) ∧
    IsCyclicParallel02 h2r2LC4 Z ∧
    (∀ x : ceU4, IsWeaklyZSymmetricAt h2r2LC4 Z (-(2 : ℝ) • ζ) ζ ζ x) ∧
    (∀ x : ceU4, ¬ IsWeaklyZSymmetricAt h2r2LC4 Z ((2 : ℝ) • ζ) (-ζ) (-ζ) x) := by
  intro Zmat Z ζ
  have hZ_cd (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Zmat z a b) ceU4.1 :=
    (((contDiff_ceExpMul 4).mul contDiff_const).mul contDiff_const).contDiffOn
  have hZ_eval (x : ceU4) (a b : Fin 4) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![coordVec ceU4 a x, coordVec ceU4 b x] =
        Zmat x.1 a b :=
    evalCov_coordBilin_coordVec ceU4 Zmat x a b
  have hcov_Z (x : ceU4) (h i j : Fin 4) :
      covDeriv0k h2r2LC4 1 Z x (coordVec ceU4 h x) ![coordVec ceU4 i x, coordVec ceU4 j x] =
        Real.exp (4 * x.1 0) * (2 * ceKd4 h 0 * ceKd4 i 1 * ceKd4 j 1 -
          ceKd4 h 1 * ceKd4 i 0 * ceKd4 j 1 - ceKd4 h 1 * ceKd4 i 1 * ceKd4 j 0) := by
    have hc := covDeriv0k_coordBilin ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
      (fun y _ ↦ isSymm_h2r2G y) (fun y _ ↦ mul_h2r2G y) hZ_cd x h i j
    rw [← h2r2LC4_def] at hc
    change covDeriv0k h2r2LC4 1 Z x (coordVec ceU4 h x)
      ![coordVec ceU4 i x, coordVec ceU4 j x] = _ at hc
    rw [hc]
    have hd : coordDeriv (fun z ↦ Zmat z i j) h x.1 =
        4 * Real.exp (4 * x.1 0) * ceKd4 i 1 * ceKd4 j 1 * ceKd4 h 0 := by
      refine (ceCoordDeriv_comp_proj (k := 0)
        (h := fun s ↦ Real.exp (4 * s) * ceKd4 i 1 * ceKd4 j 1)
        rfl (((hasDerivAt_ceExpMul 4 (x.1 0)).mul_const _).mul_const _) h).trans (by ring)
    rw [hd]; simp_rw [Fin.sum_univ_four, coordChristoffel_h2r2, Zmat]
    simp only [ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hws_neg : ∀ x : ceU4, IsWeaklyZSymmetricAt h2r2LC4 Z (-(2 : ℝ) • ζ) ζ ζ x := fun x ↦
    isWeaklyZSymmetricAt_of_coordVec h2r2LC4 Z (-(2 : ℝ) • ζ) ζ ζ x fun h i j ↦ by
      rw [hcov_Z, evalOneForm_smul, evalOneForm_coordOneForm, evalOneForm_coordOneForm,
        evalOneForm_coordOneForm, hZ_eval, hZ_eval, hZ_eval]
      simp only [Zmat]; ring
  have hsym : ∀ (x : ceU4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x),
      evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![u, v] = evalCov 𝓘(ℝ, Eucl 4) ceU4 1 (Z x) ![v, u] := by
    intro x u v
    let B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
      mlToBilin (toMultilinear 𝓘(ℝ, Eucl 4) ceU4 1 (Z x))
    have hB : B = B.flip := bilinForm_ext_coordVec ceU4 fun i j ↦ by
      change B (coordVec ceU4 i x) (coordVec ceU4 j x) =
        B (coordVec ceU4 j x) (coordVec ceU4 i x)
      simp only [B, mlToBilin_apply, toMultilinear_apply, hZ_eval]
      simp only [Zmat]; ring
    have hev : B u v = B v u := DFunLike.congr_fun (DFunLike.congr_fun hB u) v
    simpa only [B, mlToBilin_apply, toMultilinear_apply] using hev
  have hcyc : IsCyclicParallel02 h2r2LC4 Z := by
    rw [isCyclicParallel02_iff]
    intro x X Y W
    have hX := (isWeaklyZSymmetricAt_iff _ _ _ _ _ x).mp (hws_neg x) X Y W
    have hY := (isWeaklyZSymmetricAt_iff _ _ _ _ _ x).mp (hws_neg x) Y W X
    have hW := (isWeaklyZSymmetricAt_iff _ _ _ _ _ x).mp (hws_neg x) W X Y
    rw [hX, hY, hW]
    simp only [evalOneForm_smul, neg_smul, evalOneForm_neg]
    rw [hsym x X Y, hsym x W Y, hsym x W X]
    ring
  refine ⟨isLeviCivitaConnection_coordLC ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
      (fun y _ ↦ isSymm_h2r2G y) (fun y _ ↦ mul_h2r2G y),
    hsym, fun x h0 ↦ ?_, hcyc, hws_neg, fun x hbad ↦ ?_⟩
  · have h1 := congrArg (fun T ↦ evalCov 𝓘(ℝ, Eucl 4) ceU4 1 T
      ![coordVec ceU4 1 x, coordVec ceU4 1 x]) h0
    rw [hZ_eval, evalCov_zero_tensor] at h1
    simp only [Zmat, ceKd4, ↓reduceIte, mul_one] at h1
    exact (Real.exp_pos _).ne' h1
  · have h0 := (isWeaklyZSymmetricAt_iff _ _ _ _ _ x).mp hbad (coordVec ceU4 0 x)
      (coordVec ceU4 1 x) (coordVec ceU4 1 x)
    rw [hcov_Z, evalOneForm_smul, evalOneForm_neg, evalOneForm_coordOneForm,
      evalOneForm_coordOneForm, hZ_eval, hZ_eval] at h0
    simp only [Zmat, ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero]
      at h0
    linarith [Real.exp_pos (4 * x.1 0)]

/-- Section 3 remark (`main.tex:317`): on `H² × ℝ²` (symmetric space, `R ≠ 0`, `∇R = 0`),
the Riemann tensor admits both the Chaki solution `(0, 0, 0, 0, 0)` (`ε = 0`) and the asymmetric
solution `(0, dx₀, dx₀, -dx₀, -dx₀)` (`β ≠ γ`) for `IsWeaklyTSymmetric04At` everywhere. -/
theorem sec317_nonunique_beta_ne_gamma_example :
    let R := paperRiemann04CovForm h2r2Metric4 h2r2LC4
    let dx0 : SmoothForm 𝓘(ℝ, Eucl 4) ceU4 ℝ 1 :=
      coordOneForm ceU4 (fun _ i ↦ ceKd4 i 0) (fun _ ↦ contDiffOn_const)
    (∀ x : ceU4, R x ≠ 0) ∧
    (∀ x : ceU4, IsWeaklyTSymmetric04At h2r2LC4 R 0 0 0 0 0 x) ∧
    (∀ x : ceU4, IsWeaklyTSymmetric04At h2r2LC4 R 0 dx0 dx0 (-dx0) (-dx0) x) ∧
    dx0 ≠ -dx0 := by
  intro R dx0
  let Rcomp (z : Eucl 4) (i j k l : Fin 4) : ℝ :=
    -Real.exp (2 * z 0) * (ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
      (ceKd4 k 0 * ceKd4 l 1 - ceKd4 k 1 * ceKd4 l 0)
  have hR_cd (i j k l : Fin 4) : ContDiffOn ℝ ∞ (fun z ↦ Rcomp z i j k l) ceU4.1 :=
    (((contDiff_ceExpMul 2).neg.mul contDiff_const).mul contDiff_const).contDiffOn
  have hReq : R = coordTensor04 ceU4 Rcomp := by
    funext x; refine covForm_ext_coordVec ceU4 3 fun idx ↦ ?_
    have hvec : (fun s : Fin 4 ↦ coordVec ceU4 (idx s) x) =
        ![coordVec ceU4 (idx 0) x, coordVec ceU4 (idx 1) x,
          coordVec ceU4 (idx 2) x, coordVec ceU4 (idx 3) x] := by ext s; fin_cases s <;> rfl
    rw [hvec, evalCov_paperRiemann04CovForm, paperRiemann04_h2r2_kd, evalCov_coordTensor04_coordVec]
  have hnab0 : ∀ x : ceU4, ∀ (X X₁ X₂ X₃ X₄ : TangentSpace 𝓘(ℝ, Eucl 4) x),
      covDeriv0k h2r2LC4 3 R x X ![X₁, X₂, X₃, X₄] = 0 := by
    intro x X X₁ X₂ X₃ X₄
    let L₁ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
      toMultilinear 𝓘(ℝ, Eucl 4) ceU4 4 (covFormConnOfCov 𝓘(ℝ, Eucl 4) ceU4 h2r2LC4 3 R x)
    have hL₁_eval (v : Fin 5 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
        L₁ v = covDeriv0k h2r2LC4 3 R x (v 0) ![v 1, v 2, v 3, v 4] := by
      have htail : Fin.tail v = ![v 1, v 2, v 3, v 4] := by ext s; fin_cases s <;> rfl
      rw [← htail, covDeriv0k_def]
      exact (toMultilinear_apply 𝓘(ℝ, Eucl 4) ceU4 4 _ v).trans (evalCov_succ _ _ _ _ _)
    have hL : L₁ = 0 := (multilinearMap_eq_zero_iff_coordVec ceU4 L₁).mpr fun idx ↦ by
      rw [hL₁_eval, hReq]
      have hc := covDeriv0k_coordTensor04 ceU4 h2r2G h2r2Ginv contDiffOn_h2r2G
        (fun y _ ↦ isSymm_h2r2G y) (fun y _ ↦ mul_h2r2G y) hR_cd x
        (idx 0) (idx 1) (idx 2) (idx 3) (idx 4)
      rw [← h2r2LC4_def] at hc
      rw [hc]
      have hd : coordDeriv (fun z ↦ Rcomp z (idx 1) (idx 2) (idx 3) (idx 4)) (idx 0) x.1 =
          -2 * Real.exp (2 * x.1 0) *
            (ceKd4 (idx 1) 0 * ceKd4 (idx 2) 1 - ceKd4 (idx 1) 1 * ceKd4 (idx 2) 0) *
            (ceKd4 (idx 3) 0 * ceKd4 (idx 4) 1 - ceKd4 (idx 3) 1 * ceKd4 (idx 4) 0) *
            ceKd4 (idx 0) 0 := by
        have hd_aux : HasDerivAt (fun s ↦
            -Real.exp (2 * s) *
              (ceKd4 (idx 1) 0 * ceKd4 (idx 2) 1 - ceKd4 (idx 1) 1 * ceKd4 (idx 2) 0) *
              (ceKd4 (idx 3) 0 * ceKd4 (idx 4) 1 - ceKd4 (idx 3) 1 * ceKd4 (idx 4) 0))
            (-2 * Real.exp (2 * x.1 0) *
              (ceKd4 (idx 1) 0 * ceKd4 (idx 2) 1 - ceKd4 (idx 1) 1 * ceKd4 (idx 2) 0) *
              (ceKd4 (idx 3) 0 * ceKd4 (idx 4) 1 - ceKd4 (idx 3) 1 * ceKd4 (idx 4) 0))
            (x.1 0) :=
          (((hasDerivAt_ceExpMul 2 (x.1 0)).neg.mul_const _).mul_const _).congr_deriv (by ring)
        exact ceCoordDeriv_comp_proj rfl hd_aux (idx 0)
      rw [hd]
      simp_rw [Fin.sum_univ_four, coordChristoffel_h2r2, Rcomp]
      rcases fin4_cases (idx 1) with h1 | h1 | h1 | h1 <;>
        rcases fin4_cases (idx 2) with h2 | h2 | h2 | h2 <;>
        simp only [h1, h2, ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
    have hev := DFunLike.congr_fun hL ![X, X₁, X₂, X₃, X₄]
    rw [hL₁_eval, _root_.zero_apply] at hev
    exact hev
  have hform (x : ceU4) (X₁ X₂ X₃ X₄ : TangentSpace 𝓘(ℝ, Eucl 4) x) :
      evalCov 𝓘(ℝ, Eucl 4) ceU4 3 (R x) ![X₁, X₂, X₃, X₄] =
        -Real.exp (2 * x.1 0) *
          (coordProj ceU4 0 x X₁ * coordProj ceU4 1 x X₂ -
           coordProj ceU4 1 x X₁ * coordProj ceU4 0 x X₂) *
          (coordProj ceU4 0 x X₃ * coordProj ceU4 1 x X₄ -
           coordProj ceU4 1 x X₃ * coordProj ceU4 0 x X₄) := by
    have h2 (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
        (∑ a : Fin 4, ∑ b : Fin 4,
          (ceKd4 a 0 * ceKd4 b 1 - ceKd4 a 1 * ceKd4 b 0) *
            (coordProj ceU4 a x u * coordProj ceU4 b x v)) =
          coordProj ceU4 0 x u * coordProj ceU4 1 x v -
            coordProj ceU4 1 x u * coordProj ceU4 0 x v := by
      simp only [Fin.sum_univ_four, ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hReq, evalCov_coordTensor04]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hkl (i j : Fin 4) :
        (∑ k : Fin 4, ∑ l : Fin 4, Rcomp x.1 i j k l * coordProj ceU4 i x X₁ *
            coordProj ceU4 j x X₂ * coordProj ceU4 k x X₃ * coordProj ceU4 l x X₄) =
          -Real.exp (2 * x.1 0) * (ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
            coordProj ceU4 i x X₁ * coordProj ceU4 j x X₂ *
            (coordProj ceU4 0 x X₃ * coordProj ceU4 1 x X₄ -
             coordProj ceU4 1 x X₃ * coordProj ceU4 0 x X₄) := by
      have hterm (k l : Fin 4) :
          Rcomp x.1 i j k l * coordProj ceU4 i x X₁ * coordProj ceU4 j x X₂ *
              coordProj ceU4 k x X₃ * coordProj ceU4 l x X₄ =
            (-Real.exp (2 * x.1 0) * (ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
              coordProj ceU4 i x X₁ * coordProj ceU4 j x X₂) *
            ((ceKd4 k 0 * ceKd4 l 1 - ceKd4 k 1 * ceKd4 l 0) *
              (coordProj ceU4 k x X₃ * coordProj ceU4 l x X₄)) := by
        simp only [Rcomp]; ring
      simp_rw [hterm, ← Finset.mul_sum, h2 X₃ X₄]
    simp_rw [hkl, ← Finset.sum_mul]
    have hterm2 (i j : Fin 4) :
        -Real.exp (2 * x.1 0) * (ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
            coordProj ceU4 i x X₁ * coordProj ceU4 j x X₂ =
          -Real.exp (2 * x.1 0) *
            ((ceKd4 i 0 * ceKd4 j 1 - ceKd4 i 1 * ceKd4 j 0) *
              (coordProj ceU4 i x X₁ * coordProj ceU4 j x X₂)) := by ring
    simp_rw [hterm2, ← Finset.mul_sum, h2 X₁ X₂]
  refine ⟨fun x h0 ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := congrArg (fun T ↦ evalCov 𝓘(ℝ, Eucl 4) ceU4 3 T
      ![coordVec ceU4 0 x, coordVec ceU4 1 x, coordVec ceU4 0 x, coordVec ceU4 1 x]) h0
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_h2r2_kd, evalCov_zero_tensor] at h1
    simp only [ceKd4, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero] at h1
    exact (Real.exp_pos _).ne' (neg_eq_zero.mp h1)
  · rw [isWeaklyTSymmetric04At_iff]; intro X X₁ X₂ X₃ X₄
    rw [hnab0]
    simp only [evalOneForm_zero, zero_mul, add_zero]
  · rw [isWeaklyTSymmetric04At_iff]; intro X X₁ X₂ X₃ X₄
    rw [hnab0]
    have hdx (v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
        evalOneForm dx0 x v = coordProj ceU4 0 x v := by
      rw [evalOneForm_coordOneForm_apply]; simp [ceKd4]
    simp only [evalOneForm_zero, evalOneForm_neg, zero_mul, zero_add, neg_mul, hdx, hform x]
    ring
  · have h1 := congrArg (fun f ↦ evalOneForm f ptCE4 (coordVec ceU4 0 ptCE4)) h0
    rw [evalOneForm_neg, evalOneForm_coordOneForm] at h1
    simp only [ceKd4, ↓reduceIte] at h1
    linarith

end Papers.arxiv_1405_2181
