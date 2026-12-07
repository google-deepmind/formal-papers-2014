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

public import Papers.arxiv_1405_2181.Example53

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1405_2181.WeakSymmetry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Example 5.3: Non-Chaki, Non-Deszcz, and Conditions `(B1)–(B4)` (`arXiv:1405.2181v2`)

Completes Example 5.3 (`main.tex`, lines 745–752) on Gödel
spacetime `(U₅₃, metric53 a ha)` (`a ≠ 0`) under standard Lean axioms:

- Failure of Chaki pseudosymmetry (`not_isChakiPseudosymmetric_metric53`) and Deszcz
  pseudosymmetry (`not_isDeszczPseudosymmetric_metric53`).
- Condition `(B1)` holds for `R` (`condB1_riemann_metric53`) and `K`
  (`condB1_concircular_metric53`), and fails for `C, P, conh(R)`
  (`not_condB1_weyl_metric53`, `not_condB1_projective_metric53`,
  `not_condB1_conharmonic_metric53`).
- Condition `(B2)` is trivial (`α = 0`) for `R, C, P, K, conh(R)`
  (`eq_zero_of_condB2_*_metric53`).
- Condition `(B3)` is trivial (`α = 0`) for `R, K` (`eq_zero_of_condB3_riemann_metric53`,
  `eq_zero_of_condB3_concircular_metric53`), and fails for `C, P, conh(R)` for every `1`-form `α`
  (`not_condB3_weyl_metric53`, `not_condB3_projective_metric53`,
  `not_condB3_conharmonic_metric53`).
- Condition `(B4)` fails for the Ricci tensor `S` for every `1`-form `α`
  (`not_condB4_ricci_metric53`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Coordinate Calculus, Evaluation Bridges, and Diagonal Frame Helpers -/

private def pt53 : U₅₃ := ⟨0, trivial⟩

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega

private theorem coordDeriv_eq_zero_of_ne {g : ℝ → ℝ} {x : Eucl 4} (hg : DifferentiableAt ℝ g (x 0))
    {h : Fin 4} (hh : h ≠ 0) :
    coordDeriv (fun z : Eucl 4 ↦ g (z 0)) h x = 0 := by
  have hp : HasFDerivAt (fun z : Eucl 4 ↦ z 0)
      (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4)) x :=
    (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4)).hasFDerivAt
  have hf : HasFDerivAt (fun z : Eucl 4 ↦ g (z 0))
      (deriv g (x 0) • (EuclideanSpace.proj (0 : Fin 4) : StrongDual ℝ (Eucl 4))) x :=
    hg.hasDerivAt.comp_hasFDerivAt x hp
  rw [coordDeriv_def, hf.fderiv]
  simp [hh.symm]

private theorem metric53_coordVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (i j : Fin 4) :
    metric53 a ha x (coordVec U₅₃ i x) (coordVec U₅₃ j x) = G53 a x.1 i j := by
  rw [metric53_def, coordMetric_apply_coordVec]

private theorem paperRicci_coordVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (j k : Fin 4) :
    paperRicci (lc53 a ha) x (coordVec U₅₃ j x) (coordVec U₅₃ k x) = ricci53 x.1 j k :=
  paperRicci_metric53_coordVec ha x j k

private theorem paperRiemann04_coordVec {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (i j k l : Fin 4) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x
        ![coordVec U₅₃ i x, coordVec U₅₃ j x, coordVec U₅₃ k x, coordVec U₅₃ l x] =
      riemann04_53 a x.1 i j k l :=
  paperRiemann04_metric53_coordVec ha x i j k l

private theorem paperRiemann04_coordVec_fun {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (idx : Fin 4 → Fin 4) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x (fun s ↦ coordVec U₅₃ (idx s) x) =
      riemann04_53 a x.1 (idx 0) (idx 1) (idx 2) (idx 3) := by
  have hvec : (fun s : Fin 4 ↦ coordVec U₅₃ (idx s) x) =
      ![coordVec U₅₃ (idx 0) x, coordVec U₅₃ (idx 1) x,
        coordVec U₅₃ (idx 2) x, coordVec U₅₃ (idx 3) x] := by
    ext s; rcases fin4_cases s with rfl | rfl | rfl | rfl <;> rfl
  rw [hvec, paperRiemann04_coordVec]

private def knMetricRicci53 (a : ℝ) (x : Eucl 4) (i j k l : Fin 4) : ℝ :=
  G53 a x i l * ricci53 x j k + G53 a x j k * ricci53 x i l -
    G53 a x i k * ricci53 x j l - G53 a x j l * ricci53 x i k

private def knMetricMetric53 (a : ℝ) (x : Eucl 4) (i j k l : Fin 4) : ℝ :=
  G53 a x i l * G53 a x j k + G53 a x j k * G53 a x i l -
    G53 a x i k * G53 a x j l - G53 a x j l * G53 a x i k

private def weyl04_53 (a : ℝ) (x : Eucl 4) (i j k l : Fin 4) : ℝ :=
  riemann04_53 a x i j k l - (1 / 2 : ℝ) * knMetricRicci53 a x i j k l -
    (1 / (12 * a ^ 2)) * knMetricMetric53 a x i j k l

private def conharmonic04_53 (a : ℝ) (x : Eucl 4) (i j k l : Fin 4) : ℝ :=
  riemann04_53 a x i j k l - (1 / 2 : ℝ) * knMetricRicci53 a x i j k l

private def projective04_53 (a : ℝ) (x : Eucl 4) (i j k l : Fin 4) : ℝ :=
  riemann04_53 a x i j k l -
    (1 / 3 : ℝ) * (ricci53 x j k * G53 a x i l - ricci53 x i k * G53 a x j l)

private theorem contDiffOn_ricci53 (j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ ricci53 y j k) U₅₃.1 := by
  have h0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : Eucl 4 →L[ℝ] ℝ).contDiff
  refine ContDiff.contDiffOn ?_
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [ricci53_apply, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte]
  all_goals first
    | exact contDiff_const
    | exact (Real.contDiff_exp.comp h0).neg
    | exact (Real.contDiff_exp.comp (contDiff_const.mul h0)).neg

private theorem contDiffOn_riemann04_53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ riemann04_53 a y i j k l) U₅₃.1 := by
  have h0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : Eucl 4 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (y 0)) := Real.contDiff_exp.comp h0
  have h2 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (2 * y 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul h0)
  rw [show (fun y ↦ riemann04_53 a y i j k l) = _ from
    funext fun y ↦ riemann04_53_apply a y i j k l]
  refine ContDiff.contDiffOn ?_
  exact contDiff_const.mul
    (((((contDiff_const.mul h2).mul contDiff_const).mul contDiff_const).sub
      ((contDiff_const.mul h1).mul contDiff_const)).sub contDiff_const |>.sub
      (((contDiff_const.mul h2).mul contDiff_const).mul contDiff_const))

private theorem contDiffOn_knMetricRicci53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ knMetricRicci53 a y i j k l) U₅₃.1 :=
  ((((contDiffOn_G53 a i l).mul (contDiffOn_ricci53 j k)).add
    ((contDiffOn_G53 a j k).mul (contDiffOn_ricci53 i l))).sub
    ((contDiffOn_G53 a i k).mul (contDiffOn_ricci53 j l))).sub
    ((contDiffOn_G53 a j l).mul (contDiffOn_ricci53 i k))

private theorem contDiffOn_knMetricMetric53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ knMetricMetric53 a y i j k l) U₅₃.1 :=
  ((((contDiffOn_G53 a i l).mul (contDiffOn_G53 a j k)).add
    ((contDiffOn_G53 a j k).mul (contDiffOn_G53 a i l))).sub
    ((contDiffOn_G53 a i k).mul (contDiffOn_G53 a j l))).sub
    ((contDiffOn_G53 a j l).mul (contDiffOn_G53 a i k))

private theorem contDiffOn_weyl04_53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ weyl04_53 a y i j k l) U₅₃.1 :=
  ((contDiffOn_riemann04_53 a i j k l).sub
    (contDiffOn_const.mul (contDiffOn_knMetricRicci53 a i j k l))).sub
    (contDiffOn_const.mul (contDiffOn_knMetricMetric53 a i j k l))

private theorem contDiffOn_conharmonic04_53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ conharmonic04_53 a y i j k l) U₅₃.1 :=
  (contDiffOn_riemann04_53 a i j k l).sub
    (contDiffOn_const.mul (contDiffOn_knMetricRicci53 a i j k l))

private theorem contDiffOn_projective04_53 (a : ℝ) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ projective04_53 a y i j k l) U₅₃.1 :=
  (contDiffOn_riemann04_53 a i j k l).sub
    (contDiffOn_const.mul
      (((contDiffOn_ricci53 j k).mul (contDiffOn_G53 a i l)).sub
        ((contDiffOn_ricci53 i k).mul (contDiffOn_G53 a j l))))

private theorem tensor04CovForm_eq_coordTensor04 {T : Π y : U₅₃, CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y}
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ (x : U₅₃) (i j k l : Fin 4),
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (T x)
        ![coordVec U₅₃ i x, coordVec U₅₃ j x, coordVec U₅₃ k x, coordVec U₅₃ l x] =
      Tcomp x.1 i j k l) :
    T = coordTensor04 U₅₃ Tcomp := by
  funext x
  refine covForm_ext_coordVec U₅₃ 3 fun idx ↦ ?_
  have hvec : (fun s : Fin 4 ↦ coordVec U₅₃ (idx s) x) =
      ![coordVec U₅₃ (idx 0) x, coordVec U₅₃ (idx 1) x,
        coordVec U₅₃ (idx 2) x, coordVec U₅₃ (idx 3) x] := by
    ext s; rcases fin4_cases s with rfl | rfl | rfl | rfl <;> rfl
  rw [hvec, hT x (idx 0) (idx 1) (idx 2) (idx 3), evalCov_coordTensor04_coordVec]

private theorem paperRiemann04CovForm_eq_coord {a : ℝ} (ha : a ≠ 0) :
    paperRiemann04CovForm (metric53 a ha) (lc53 a ha) =
      coordTensor04 U₅₃ (riemann04_53 a) :=
  tensor04CovForm_eq_coordTensor04 (riemann04_53 a) fun x i j k l ↦ by
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_coordVec]

private theorem weyl04CovForm_eq_coord {a : ℝ} (ha : a ≠ 0) :
    weyl04CovForm (metric53 a ha) (lc53 a ha) = coordTensor04 U₅₃ (weyl04_53 a) :=
  tensor04CovForm_eq_coordTensor04 (weyl04_53 a) fun x i j k l ↦ by
    simp only [evalCov_weyl04CovForm, weyl04_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      paperScalar_metric53 ha, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, metric53_coordVec, paperRicci_coordVec,
      paperRiemann04_coordVec, weyl04_53, knMetricRicci53, knMetricMetric53]
    ring

private theorem conharmonic04CovForm_eq_coord {a : ℝ} (ha : a ≠ 0) :
    conharmonic04CovForm (metric53 a ha) (lc53 a ha) =
      coordTensor04 U₅₃ (conharmonic04_53 a) :=
  tensor04CovForm_eq_coordTensor04 (conharmonic04_53 a) fun x i j k l ↦ by
    rw [evalCov_conharmonic04CovForm, conharmonic04_apply]
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, kulkarniNomizu_apply,
      ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      metric53_coordVec, paperRicci_coordVec, paperRiemann04_coordVec, conharmonic04_53,
      knMetricRicci53]
    ring

private theorem projective04CovForm_eq_coord {a : ℝ} (ha : a ≠ 0) :
    projective04CovForm (metric53 a ha) (lc53 a ha) =
      coordTensor04 U₅₃ (projective04_53 a) :=
  tensor04CovForm_eq_coordTensor04 (projective04_53 a) fun x i j k l ↦ by
    rw [evalCov_projective04CovForm, projective04_apply]
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, metric53_coordVec, paperRicci_coordVec, paperRiemann04_coordVec,
      projective04_53]
    norm_num

private theorem paperRicciCovForm_eq_coord {a : ℝ} (ha : a ≠ 0) :
    paperRicciCovForm (lc53 a ha) = coordBilin U₅₃ (fun z ↦ Matrix.of (ricci53 z)) := by
  funext x
  refine covForm_ext_coordVec U₅₃ 1 fun idx ↦ ?_
  have hvec : (fun s : Fin 2 ↦ coordVec U₅₃ (idx s) x) =
      ![coordVec U₅₃ (idx 0) x, coordVec U₅₃ (idx 1) x] := by
    ext s; fin_cases s <;> rfl
  rw [hvec, evalCov_paperRicciCovForm, evalCov_coordBilin_coordVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [paperRicci_coordVec ha]
  rfl

private def frameVec (x : U₅₃) (i : Fin 4) : TangentSpace 𝓘(ℝ, Eucl 4) x :=
  if i = 0 then coordVec U₅₃ 0 x
  else if i = 1 then Real.exp (-x.1 0) • coordVec U₅₃ 1 x - coordVec U₅₃ 3 x
  else if i = 2 then coordVec U₅₃ 2 x
  else coordVec U₅₃ 3 x

private theorem oneForm_eq_zero_of_frameVec (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1)
    (h : ∀ (x : U₅₃) (r : Fin 4), evalOneForm α x (frameVec x r) = 0) : α = 0 := by
  have hc (x : U₅₃) (i : Fin 4) : evalOneForm α x (coordVec U₅₃ i x) = 0 := by
    have hv : ∀ r : Fin 4, oneFormToCovForm α x (frameVec x r) = 0 := fun r ↦ by
      rw [oneFormToCovForm_apply, ← evalOneForm_def]; exact h x r
    have hc1 : coordVec U₅₃ 1 x = Real.exp (x.1 0) • (frameVec x 1 + frameVec x 3) := by
      simp only [frameVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_add_cancel, smul_smul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [evalOneForm_def, ← oneFormToCovForm_apply]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact hv 0
    · rw [hc1, map_smul, map_add, hv 1, hv 3, add_zero, smul_zero]
    · exact hv 2
    · exact hv 3
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv0 : v = ![v 0] := by ext s; fin_cases s; rfl
  rw [hv0, show ((0 : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1).1 x) ![v 0] = 0 from rfl,
    ← oneFormToCovForm_apply, ← sum_coordProj_smul_coordVec U₅₃ x (v 0), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, oneFormToCovForm_apply, ← evalOneForm_def, hc x i, mul_zero]

/-! ### 2. Failure of Chaki Pseudosymmetry and Deszcz Pseudosymmetry -/

/-- Gödel spacetime is not Chaki pseudosymmetric (`main.tex:745`). -/
theorem not_isChakiPseudosymmetric_metric53 {a : ℝ} (ha : a ≠ 0) :
    ¬ IsChakiPseudosymmetric (lc53 a ha) 3 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) := by
  rw [isChakiPseudosymmetric_iff]
  rintro ⟨φ, hφ⟩
  have hd_eq :
      covDeriv0k (lc53 a ha) 3 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) pt53
          (coordVec U₅₃ 1 pt53)
          ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53,
            coordVec U₅₃ 3 pt53] =
        -(1 / 4 : ℝ) * a ^ 2 := by
    rw [paperRiemann04CovForm_eq_coord ha, lc53_def,
      covDeriv0k_coordTensor04 U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
        (G53_mul_G53inv ha) (contDiffOn_riemann04_53 a)]
    have hdiff : coordDeriv (fun z ↦ riemann04_53 a z 0 1 1 3) 1 pt53.1 = 0 := by
      have hfun : (fun z : Eucl 4 ↦ riemann04_53 a z 0 1 1 3) = fun _ ↦ 0 := by
        funext z; simp [riemann04_53_apply, signPair_apply]
      rw [hfun]; simp [coordDeriv_def]
    rw [hdiff, Fin.sum_univ_four]
    simp_rw [coordChristoffel_G53 ha]
    simp only [pt53, christoffel53_apply, riemann04_53_apply, signPair_apply, Fin.isValue,
      Fin.reduceEq, and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
      PiLp.zero_apply, mul_zero, Real.exp_zero]
    ring
  have hne : -(1 / 4 : ℝ) * a ^ 2 ≠ 0 := by
    intro hz
    have ha2 : a ^ 2 = 0 := by linarith
    exact ha (sq_eq_zero_iff.mp ha2)
  have hmem : pt53 ∈ NonParallelLocus (lc53 a ha) 3
      (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) :=
    (mem_nonParallelLocus_iff _ _ _ _).mpr ⟨coordVec U₅₃ 1 pt53, _, hd_eq.symm ▸ hne⟩
  have hch := ((isWeaklyTSymmetricIIIAt_iff _ _ _ _ _ _).mp
    ((isChakiPseudosymmetricAt_iff _ _ _ _ _).mp (hφ pt53 hmem)))
    (coordVec U₅₃ 1 pt53)
    ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 3 pt53]
  have hR0 : evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) pt53)
      ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53,
        coordVec U₅₃ 3 pt53] = 0 := by
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_coordVec]
    simp [riemann04_53_apply, signPair_apply]
  have hcov0 : covectorActML (oneFormToCovForm φ pt53).toLinearMap (coordVec U₅₃ 1 pt53)
      (toMultilinear 𝓘(ℝ, Eucl 4) U₅₃ 3
        (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) pt53))
      ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53,
        coordVec U₅₃ 3 pt53] = 0 := by
    let v : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) pt53 :=
      ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 3 pt53]
    change covectorActML (oneFormToCovForm φ pt53).toLinearMap (coordVec U₅₃ 1 pt53)
      (toMultilinear 𝓘(ℝ, Eucl 4) U₅₃ 3
        (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) pt53)) v = 0
    rw [covectorActML_apply, Fin.sum_univ_four]
    have hu0 : Function.update v 0 (coordVec U₅₃ 1 pt53) =
        ![coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53,
          coordVec U₅₃ 3 pt53] := by ext s; fin_cases s <;> rfl
    have hu1 : Function.update v 1 (coordVec U₅₃ 1 pt53) = v := by ext s; fin_cases s <;> rfl
    have hu2 : Function.update v 2 (coordVec U₅₃ 1 pt53) = v := by ext s; fin_cases s <;> rfl
    have hu3 : Function.update v 3 (coordVec U₅₃ 1 pt53) =
        ![coordVec U₅₃ 0 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 1 pt53,
          coordVec U₅₃ 1 pt53] := by ext s; fin_cases s <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2, hu3, v,
      toMultilinear_apply, evalCov_paperRiemann04CovForm, paperRiemann04_coordVec]
    simp [riemann04_53_apply, signPair_apply]
  rw [hd_eq, hR0, hcov0, mul_zero, sub_zero] at hch
  exact hne hch

/-- Gödel spacetime is not Deszcz pseudosymmetric (`main.tex:746`). -/
theorem not_isDeszczPseudosymmetric_metric53 {a : ℝ} (ha : a ≠ 0) :
    ¬ IsDeszczPseudosymmetric (metric53 a ha) (lc53 a ha)
      (paperRiemann04 (metric53 a ha) (lc53 a ha)) := by
  rw [isDeszczPseudosymmetric_iff]
  rintro ⟨L, hL⟩
  have hRG := (isRicciGenPseudosymmetricWith_iff _ _ _).mp
    (isRicciGenPseudosymmetricWith_metric53 ha)
  have hQSR_1 :
      tachibanaML (paperRicci (lc53 a ha) pt53)
          (paperRiemann04 (metric53 a ha) (lc53 a ha) pt53)
          (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 3 pt53)
          (fun s : Fin 4 ↦ coordVec U₅₃ (![0, 1, 3, 1] s) pt53) =
        -(1 / 4 : ℝ) * a ^ 2 := by
    rw [tachibanaML_coordVec, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Function.update_apply]
    simp_rw [paperRicci_coordVec ha, paperRiemann04_coordVec_fun ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pt53, ricci53_apply,
      riemann04_53_apply, signPair_apply, Fin.isValue, Fin.reduceEq, and_self, and_true,
      and_false, or_self, or_true, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.exp_zero]
    ring
  have hne2 : -(1 / 4 : ℝ) * a ^ 2 ≠ 0 := by
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))
  have hmemRG : pt53 ∈ RicciGenLocus (lc53 a ha)
      (paperRiemann04 (metric53 a ha) (lc53 a ha)) :=
    (mem_ricciGenLocus_iff _ _ _).mpr ⟨coordVec U₅₃ 0 pt53, coordVec U₅₃ 3 pt53, fun hz ↦
      hne2 (hQSR_1.symm.trans (DFunLike.congr_fun hz _))⟩
  have hQSR_2 :
      tachibanaML (paperRicci (lc53 a ha) pt53)
          (paperRiemann04 (metric53 a ha) (lc53 a ha) pt53)
          (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 2 pt53)
          (fun s : Fin 4 ↦ coordVec U₅₃ (![2, 1, 0, 1] s) pt53) = 0 := by
    rw [tachibanaML_coordVec, Fin.sum_univ_four]
    simp_rw [paperRicci_coordVec ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pt53, ricci53_apply,
      Fin.isValue, Fin.reduceEq, and_true, and_false, or_self, ↓reduceIte]
    ring
  have hQgR_2 :
      tachibanaML (metric53 a ha pt53).toBilinForm
          (paperRiemann04 (metric53 a ha) (lc53 a ha) pt53)
          (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 2 pt53)
          (fun s : Fin 4 ↦ coordVec U₅₃ (![2, 1, 0, 1] s) pt53) =
        -(3 / 4 : ℝ) * a ^ 4 := by
    rw [tachibanaML_coordVec, Fin.sum_univ_four]
    simp only [ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Function.update_apply]
    simp_rw [metric53_coordVec ha, paperRiemann04_coordVec_fun ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pt53, G53_apply,
      riemann04_53_apply, signPair_apply, Fin.isValue, Fin.reduceEq, and_self, and_true,
      and_false, or_self, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.exp_zero]
    ring
  have hne4 : -(3 / 4 : ℝ) * a ^ 4 ≠ 0 := by
    intro hz; exact ha (eq_zero_of_pow_eq_zero (by linarith : a ^ 4 = 0))
  have hmemD : pt53 ∈ DeszczLocus (metric53 a ha)
      (paperRiemann04 (metric53 a ha) (lc53 a ha)) :=
    (mem_deszczLocus_iff _ _ _).mpr ⟨coordVec U₅₃ 0 pt53, coordVec U₅₃ 2 pt53, fun hz ↦
      hne4 (hQgR_2.symm.trans (DFunLike.congr_fun hz _))⟩
  have hRR_1 := DFunLike.congr_fun
    (hRG pt53 hmemRG (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 3 pt53))
    (fun s : Fin 4 ↦ coordVec U₅₃ (![0, 1, 3, 1] s) pt53)
  have hRR_2 := DFunLike.congr_fun
    (hRG pt53 hmemRG (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 2 pt53))
    (fun s : Fin 4 ↦ coordVec U₅₃ (![2, 1, 0, 1] s) pt53)
  have hD_1 := DFunLike.congr_fun
    (hL pt53 hmemD (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 3 pt53))
    (fun s : Fin 4 ↦ coordVec U₅₃ (![0, 1, 3, 1] s) pt53)
  have hD_2 := DFunLike.congr_fun
    (hL pt53 hmemD (coordVec U₅₃ 0 pt53) (coordVec U₅₃ 2 pt53))
    (fun s : Fin 4 ↦ coordVec U₅₃ (![2, 1, 0, 1] s) pt53)
  simp only [_root_.smul_apply, smul_eq_mul, one_mul, hQSR_1, hQSR_2, hQgR_2]
    at hRR_1 hRR_2 hD_1 hD_2
  have hL0 : L pt53 = 0 := by
    have hz : L pt53 * (-(3 / 4 : ℝ) * a ^ 4) = 0 := hD_2.symm.trans hRR_2
    exact (mul_eq_zero.mp hz).resolve_right hne4
  rw [hL0, zero_mul] at hD_1
  exact hne2 (hRR_1.symm.trans hD_1)

/-! ### 3. Condition `(B1)` for `R, C, P, K, conh(R)` -/

private def ggCovForm {a : ℝ} (ha : a ≠ 0) (y : U₅₃) : CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y :=
  quadToCovForm (kulkarniNomizu (metric53 a ha y).toBilinForm (metric53 a ha y).toBilinForm)

private theorem evalCov_ggCovForm {a : ℝ} (ha : a ≠ 0) (y : U₅₃)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) y) :
    evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) w =
      kulkarniNomizu (metric53 a ha y).toBilinForm (metric53 a ha y).toBilinForm
        (w 0) (w 1) (w 2) (w 3) :=
  evalCov_quadToCovForm _ _

private theorem smoothCovForm_ggCovForm {a : ℝ} (ha : a ≠ 0) :
    SmoothCovForm (I := 𝓘(ℝ, Eucl 4)) 3 (ggCovForm ha) := by
  rw [smoothCovForm_iff]
  intro W hW
  have hm := (smoothCovForm_iff 1 (metricCovForm (metric53 a ha))).mp
    (smoothCovForm_metricCovForm (metric53 a ha))
  have hpair (i j : Fin 4) :
      ContMDiff 𝓘(ℝ, Eucl 4) 𝓘(ℝ) ∞ (fun y : U₅₃ ↦ metric53 a ha y (W i y) (W j y)) := by
    have h := hm ![W i, W j] (fun s ↦ by fin_cases s <;> simp [hW])
    have heq : (fun y : U₅₃ ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 1 (metricCovForm (metric53 a ha) y)
          (fun s ↦ ![W i, W j] s y)) =
        fun y : U₅₃ ↦ metric53 a ha y (W i y) (W j y) := by
      funext y; rw [evalCov_metricCovForm]; rfl
    rwa [heq] at h
  have hfun : (fun y : U₅₃ ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) =
      fun y ↦ metric53 a ha y (W 0 y) (W 3 y) * metric53 a ha y (W 1 y) (W 2 y) +
        metric53 a ha y (W 1 y) (W 2 y) * metric53 a ha y (W 0 y) (W 3 y) -
        metric53 a ha y (W 0 y) (W 2 y) * metric53 a ha y (W 1 y) (W 3 y) -
        metric53 a ha y (W 1 y) (W 3 y) * metric53 a ha y (W 0 y) (W 2 y) := by
    funext y
    rw [evalCov_ggCovForm, kulkarniNomizu_apply]
    rfl
  rw [hfun]
  exact (((((hpair 0 3).mul (hpair 1 2)).add ((hpair 1 2).mul (hpair 0 3))).sub
    ((hpair 0 2).mul (hpair 1 3))).sub ((hpair 1 3).mul (hpair 0 2)))

private theorem exists_contMDiff_vec4 {x : U₅₃} (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    ∃ W : Fin 4 → Π y : U₅₃, TangentSpace 𝓘(ℝ, Eucl 4) y,
      (∀ s : Fin 4, ContMDiff 𝓘(ℝ, Eucl 4) (𝓘(ℝ, Eucl 4)).tangent ∞ (T% (W s))) ∧
      (fun s : Fin 4 ↦ W s x) = w := by
  obtain ⟨W₀, hW₀, hw₀⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Eucl 4) (Eucl 4) ∞ (w 0)
  obtain ⟨W₁, hW₁, hw₁⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Eucl 4) (Eucl 4) ∞ (w 1)
  obtain ⟨W₂, hW₂, hw₂⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Eucl 4) (Eucl 4) ∞ (w 2)
  obtain ⟨W₃, hW₃, hw₃⟩ := exists_contMDiff_section_eq 𝓘(ℝ, Eucl 4) (Eucl 4) ∞ (w 3)
  refine ⟨![W₀, W₁, W₂, W₃], fun s ↦ ?_, ?_⟩
  · rcases fin4_cases s with rfl | rfl | rfl | rfl <;> assumption
  · ext s; rcases fin4_cases s with rfl | rfl | rfl | rfl <;> simp [hw₀, hw₁, hw₂, hw₃]

private theorem covDeriv0k_ggCovForm {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (u : TangentSpace 𝓘(ℝ, Eucl 4) x) (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    covDeriv0k (lc53 a ha) 3 (ggCovForm ha) x u w = 0 := by
  obtain ⟨W, hW, hWeq⟩ := exists_contMDiff_vec4 w
  let _ := instTopologicalSpaceTotalSpaceCovForm 𝓘(ℝ, Eucl 4) U₅₃ 3
  have hT_md := ((smoothCovForm_def 3 _).mp (smoothCovForm_ggCovForm ha) x).mdifferentiableAt
    (by simp)
  rw [← hWeq, covDeriv0k_def, evalCov_covFormConnOfCov _ _ (lc53 a ha) 3 hT_md
    (fun s ↦ (hW s x).mdifferentiableAt (by simp)) u]
  let f : Fin 4 → Fin 4 → U₅₃ → ℝ := fun i j y ↦ metric53 a ha y (W i y) (W j y)
  have hf_md (i j : Fin 4) : MDifferentiableAt 𝓘(ℝ, Eucl 4) 𝓘(ℝ) (f i j) x :=
    (metric53 a ha).mdifferentiableAt_apply
      ((hW i x).mdifferentiableAt (by simp)) ((hW j x).mdifferentiableAt (by simp))
  have hfd (i j : Fin 4) : mvfderiv 𝓘(ℝ, Eucl 4) (f i j) x u =
      metric53 a ha x (lc53 a ha (W i) x u) (W j x) +
        metric53 a ha x (W i x) (lc53 a ha (W j) x u) :=
    (isLeviCivita_lc53 a ha).isMetricCompatible.mvfderiv_eq
      ((hW i x).mdifferentiableAt (by simp)) ((hW j x).mdifferentiableAt (by simp)) u
  have hfun : (fun y : U₅₃ ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) =
      fun y ↦ f 0 3 y * f 1 2 y + f 1 2 y * f 0 3 y -
        f 0 2 y * f 1 3 y - f 1 3 y * f 0 2 y := by
    funext y; rw [evalCov_ggCovForm, kulkarniNomizu_apply]; rfl
  have hm_prod (i j k l : Fin 4) :
      mvfderiv 𝓘(ℝ, Eucl 4) (fun y ↦ f i j y * f k l y) x u =
        mvfderiv 𝓘(ℝ, Eucl 4) (f i j) x u * f k l x +
          f i j x * mvfderiv 𝓘(ℝ, Eucl 4) (f k l) x u := by
    have hm := congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u)
      (mvfderiv_fun_mul (hf_md i j) (hf_md k l))
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hm
    rw [hm]; ring
  have h0312 := (hf_md 0 3).mul (hf_md 1 2)
  have h1203 := (hf_md 1 2).mul (hf_md 0 3)
  have h0213 := (hf_md 0 2).mul (hf_md 1 3)
  have h1302 := (hf_md 1 3).mul (hf_md 0 2)
  have hsum_md := (h0312.add h1203).sub h0213
  rw [hfun]
  have hmv :
      mvfderiv 𝓘(ℝ, Eucl 4)
          (fun y ↦ f 0 3 y * f 1 2 y + f 1 2 y * f 0 3 y -
            f 0 2 y * f 1 3 y - f 1 3 y * f 0 2 y) x u =
        mvfderiv 𝓘(ℝ, Eucl 4) (fun y ↦ f 0 3 y * f 1 2 y) x u +
          mvfderiv 𝓘(ℝ, Eucl 4) (fun y ↦ f 1 2 y * f 0 3 y) x u -
          mvfderiv 𝓘(ℝ, Eucl 4) (fun y ↦ f 0 2 y * f 1 3 y) x u -
          mvfderiv 𝓘(ℝ, Eucl 4) (fun y ↦ f 1 3 y * f 0 2 y) x u := by
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u)
      (mvfderiv_fun_sub hsum_md h1302)
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u)
      (mvfderiv_fun_sub (h0312.add h1203) h0213)
    have h3 := congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u)
      (mvfderiv_fun_add h0312 h1203)
    simp only [sub_apply, add_apply, Pi.sub_def, Pi.add_def, Pi.mul_def] at h1 h2 h3
    exact h1.trans (by rw [h2, h3])
  rw [hmv, hm_prod 0 3 1 2, hm_prod 1 2 0 3, hm_prod 0 2 1 3, hm_prod 1 3 0 2,
    hfd 0 3, hfd 1 2, hfd 0 2, hfd 1 3, Fin.sum_univ_four]
  simp only [evalCov_ggCovForm, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    Function.update_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  simp only [f]
  ring

/-- Condition `(B1)` holds globally for `R` on Gödel spacetime. -/
theorem condB1_riemann_metric53 {a : ℝ} (ha : a ≠ 0) :
    CondB1 (lc53 a ha) (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) := by
  have hp := (isProperGenCurvTensor_iff (lc53 a ha) (metric53 a ha)
    (paperRiemann (lc53 a ha))).mp
    (isProperGenCurvTensor_paperRiemann (metric53 a ha) (lc53 a ha) (isLeviCivita_lc53 a ha))
  have heq : (fun y : U₅₃ ↦ mlToCovForm 3 (lower13 (metric53 a ha) (paperRiemann (lc53 a ha)) y)) =
      paperRiemann04CovForm (metric53 a ha) (lc53 a ha) := by
    funext y
    refine covForm_ext 𝓘(ℝ, Eucl 4) U₅₃ 3 fun w ↦ ?_
    rw [evalCov_mlToCovForm, evalCov_paperRiemann04CovForm, lower13_apply, paperRiemann04_apply]
  rw [heq] at hp
  exact hp.2

/-- Condition `(B1)` holds globally for the concircular curvature tensor `K` on Gödel spacetime
(`main.tex:750`). -/
theorem condB1_concircular_metric53 {a : ℝ} (ha : a ≠ 0) :
    CondB1 (lc53 a ha) (concircular04CovForm (metric53 a ha) (lc53 a ha)) := by
  have hcov_eq (x : U₅₃) (u : TangentSpace 𝓘(ℝ, Eucl 4) x)
      (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
      covDeriv0k (lc53 a ha) 3 (concircular04CovForm (metric53 a ha) (lc53 a ha)) x u w =
        covDeriv0k (lc53 a ha) 3 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) x u w := by
    obtain ⟨W, hW, hWeq⟩ := exists_contMDiff_vec4 w
    let _ := instTopologicalSpaceTotalSpaceCovForm 𝓘(ℝ, Eucl 4) U₅₃ 3
    have hK_sm := smoothCovForm_concircular04CovForm (metric53 a ha) (lc53 a ha)
    have hR_sm := smoothCovForm_paperRiemann04CovForm (metric53 a ha) (lc53 a ha)
    have hgg_sm := smoothCovForm_ggCovForm ha
    have hK_md := ((smoothCovForm_def 3 _).mp hK_sm x).mdifferentiableAt (by simp)
    have hR_md := ((smoothCovForm_def 3 _).mp hR_sm x).mdifferentiableAt (by simp)
    have hgg_md := ((smoothCovForm_def 3 _).mp hgg_sm x).mdifferentiableAt (by simp)
    have hW_md (s : Fin 4) := (hW s x).mdifferentiableAt (by simp)
    let c : ℝ := (-1 / a ^ 2) / (2 * 4 * (4 - 1))
    have hev (y : U₅₃) (v : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) y) :
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (concircular04CovForm (metric53 a ha) (lc53 a ha) y) v =
          evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) y) v -
            c * evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) v := by
      simp only [evalCov_concircular04CovForm, concircular04_apply,
        evalCov_paperRiemann04CovForm, evalCov_ggCovForm, finrank_euclideanSpace_fin,
        Nat.cast_ofNat, paperScalar_metric53 ha, c]
    have hfR_md : MDifferentiableAt 𝓘(ℝ, Eucl 4) 𝓘(ℝ)
        (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
          (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) y) (fun s ↦ W s y)) x :=
      (((smoothCovForm_iff 3 _).mp hR_sm W hW) x).mdifferentiableAt (by simp)
    have hfgg_md : MDifferentiableAt 𝓘(ℝ, Eucl 4) 𝓘(ℝ)
        (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x :=
      (((smoothCovForm_iff 3 _).mp hgg_sm W hW) x).mdifferentiableAt (by simp)
    have hfun :
        (fun y : U₅₃ ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
          (concircular04CovForm (metric53 a ha) (lc53 a ha) y) (fun s ↦ W s y)) =
        fun y ↦
          evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
            (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) y) (fun s ↦ W s y) -
          c * evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y) :=
      funext fun y ↦ hev y (fun s ↦ W s y)
    have hmul_md : MDifferentiableAt 𝓘(ℝ, Eucl 4) 𝓘(ℝ)
        (fun y ↦ c * evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x :=
      (mdifferentiableAt_const (c := c)).mul hfgg_md
    have hmv_mul :
        mvfderiv 𝓘(ℝ, Eucl 4)
            (fun y ↦ c * evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x u =
          c * mvfderiv 𝓘(ℝ, Eucl 4)
            (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x u := by
      have hm := mvfderiv_fun_mul (mdifferentiableAt_const (c := c)) hfgg_md
      simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mvfderiv_const,
        zero_apply, mul_zero, add_zero] using
        congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u) hm
    have hmv_sub :
        mvfderiv 𝓘(ℝ, Eucl 4)
            (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
              (concircular04CovForm (metric53 a ha) (lc53 a ha) y) (fun s ↦ W s y)) x u =
          mvfderiv 𝓘(ℝ, Eucl 4)
            (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
              (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) y) (fun s ↦ W s y)) x u -
            c * mvfderiv 𝓘(ℝ, Eucl 4)
              (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x u := by
      rw [hfun]
      have hs := congrArg (fun L : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ ↦ L u)
        (mvfderiv_fun_sub hfR_md hmul_md)
      simpa only [sub_apply, hmv_mul] using hs
    have hK := evalCov_covFormConnOfCov _ _ (lc53 a ha) 3 hK_md hW_md u
    have hR := evalCov_covFormConnOfCov _ _ (lc53 a ha) 3 hR_md hW_md u
    have hG := evalCov_covFormConnOfCov _ _ (lc53 a ha) 3 hgg_md hW_md u
    have hG0 : covDeriv0k (lc53 a ha) 3 (ggCovForm ha) x u w = 0 := covDeriv0k_ggCovForm ha x u w
    rw [← hWeq, covDeriv0k_def] at hG0
    rw [← hWeq, covDeriv0k_def, covDeriv0k_def, hK, hmv_sub, hR]
    simp_rw [hev x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdG :
        mvfderiv 𝓘(ℝ, Eucl 4)
            (fun y ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha y) (fun s ↦ W s y)) x u =
          ∑ s : Fin 4, evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (ggCovForm ha x)
            (Function.update (fun i ↦ W i x) s (lc53 a ha (W s) x u)) :=
      sub_eq_zero.mp (hG.symm.trans hG0)
    rw [hdG]; ring
  rw [condB1_iff]
  intro x h i j k l
  rw [hcov_eq, hcov_eq, hcov_eq]
  exact (condB1_iff _ _).mp (condB1_riemann_metric53 ha) x h i j k l

private def cycB1_53At0 (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Tcomp 0 2 0 0 2 - (1 / 2 : ℝ) * Tcomp 0 2 3 3 2 -
    (1 / 2 : ℝ) * Tcomp 0 0 2 0 2 + Tcomp 0 1 2 1 2 - Tcomp 0 1 2 3 2

private theorem cyc12302_eq_coordTensor04 {a : ℝ} (ha : a ≠ 0)
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hTsm : ∀ i j k l : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Tcomp z i j k l) U₅₃.1)
    (hTdiff0 : ∀ i j k l : Fin 4, coordDeriv (fun z ↦ Tcomp z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 3 pt53.1 = 0) :
    covDeriv0k (lc53 a ha) 3 (coordTensor04 U₅₃ Tcomp) pt53 (coordVec U₅₃ 1 pt53)
        ![coordVec U₅₃ 2 pt53, coordVec U₅₃ 3 pt53, coordVec U₅₃ 0 pt53,
          coordVec U₅₃ 2 pt53] +
      covDeriv0k (lc53 a ha) 3 (coordTensor04 U₅₃ Tcomp) pt53 (coordVec U₅₃ 2 pt53)
        ![coordVec U₅₃ 3 pt53, coordVec U₅₃ 1 pt53, coordVec U₅₃ 0 pt53,
          coordVec U₅₃ 2 pt53] +
      covDeriv0k (lc53 a ha) 3 (coordTensor04 U₅₃ Tcomp) pt53 (coordVec U₅₃ 3 pt53)
        ![coordVec U₅₃ 1 pt53, coordVec U₅₃ 2 pt53, coordVec U₅₃ 0 pt53,
          coordVec U₅₃ 2 pt53] = cycB1_53At0 Tcomp := by
  rw [lc53_def]
  rw [covDeriv0k_coordTensor04 U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha) hTsm pt53 1 2 3 0 2,
    covDeriv0k_coordTensor04 U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha) hTsm pt53 2 3 1 0 2,
    covDeriv0k_coordTensor04 U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha) hTsm pt53 3 1 2 0 2]
  rw [(hTdiff0 2 3 0 2).1, (hTdiff0 3 1 0 2).2.1, (hTdiff0 1 2 0 2).2.2]
  simp_rw [Fin.sum_univ_four, coordChristoffel_G53 ha]
  simp only [pt53, christoffel53_apply, cycB1_53At0, Fin.isValue, Fin.reduceEq,
    and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
    PiLp.zero_apply, neg_zero, Real.exp_zero]
  ring

private theorem coordDeriv_zero_123 {g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ}
    (hg : ∀ i j k l : Fin 4, DifferentiableAt ℝ (g i j k l) 0)
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ z i j k l, Tcomp z i j k l = g i j k l (z 0)) (i j k l : Fin 4) :
    coordDeriv (fun z ↦ Tcomp z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 3 pt53.1 = 0 := by
  have heq : (fun z : Eucl 4 ↦ Tcomp z i j k l) = fun z ↦ g i j k l (z 0) :=
    funext fun z ↦ hT z i j k l
  rw [heq]
  exact ⟨coordDeriv_eq_zero_of_ne (hg i j k l) (by decide),
    coordDeriv_eq_zero_of_ne (hg i j k l) (by decide),
    coordDeriv_eq_zero_of_ne (hg i j k l) (by decide)⟩

private def G53Scalar (a : ℝ) (i j : Fin 4) (t : ℝ) : ℝ :=
  a ^ 2 * (if i = 0 ∧ j = 0 then -1
    else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (2 * t)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then Real.exp t
    else if i = 2 ∧ j = 2 then -1 else if i = 3 ∧ j = 3 then 1 else 0)

private def ricci53Scalar (j k : Fin 4) (t : ℝ) : ℝ :=
  if j = 1 ∧ k = 1 then -Real.exp (2 * t)
  else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then -Real.exp t
  else if j = 3 ∧ k = 3 then -1 else 0

private def riemann04_53Scalar (a : ℝ) (i j k l : Fin 4) (t : ℝ) : ℝ :=
  a ^ 2 * (
    -(3 / 4 : ℝ) * Real.exp (2 * t) * signPair i j 0 1 * signPair k l 0 1 -
    (1 / 2 : ℝ) * Real.exp t *
      (signPair i j 0 1 * signPair k l 0 3 + signPair i j 0 3 * signPair k l 0 1) -
    (1 / 2 : ℝ) * signPair i j 0 3 * signPair k l 0 3 -
    (1 / 4 : ℝ) * Real.exp (2 * t) * signPair i j 1 3 * signPair k l 1 3)

private theorem diffAt_G53_0 (a : ℝ) (i j : Fin 4) :
    DifferentiableAt ℝ (G53Scalar a i j) 0 := by
  refine DifferentiableAt.const_mul ?_ _
  split_ifs
  all_goals first
    | exact differentiableAt_const _
    | exact (((differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).const_mul 2).exp
        ).const_mul _
    | exact (differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).exp

private theorem diffAt_ricci53_0 (j k : Fin 4) :
    DifferentiableAt ℝ (ricci53Scalar j k) 0 := by
  change DifferentiableAt ℝ (fun t ↦ ricci53Scalar j k t) 0
  simp only [ricci53Scalar]
  split_ifs
  all_goals first
    | exact differentiableAt_const _
    | exact (((differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).const_mul 2).exp).neg
    | exact ((differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).exp).neg

private theorem diffAt_riemann04_0 (a : ℝ) (i j k l : Fin 4) :
    DifferentiableAt ℝ (riemann04_53Scalar a i j k l) 0 := by
  have he1 : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp t) 0 :=
    (differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).exp
  have he2 : DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (2 * t)) 0 :=
    ((differentiableAt_id : DifferentiableAt ℝ _root_.id (0 : ℝ)).const_mul 2).exp
  exact ((((((he2.const_mul _).mul_const _).mul_const _).sub
    ((he1.const_mul _).mul_const _)).sub_const _).sub
    (((he2.const_mul _).mul_const _).mul_const _)).const_mul _

private theorem diffAt_knMetricRicci53_0 (a : ℝ) (i j k l : Fin 4) :
    DifferentiableAt ℝ (fun t ↦
      G53Scalar a i l t * ricci53Scalar j k t + G53Scalar a j k t * ricci53Scalar i l t -
        G53Scalar a i k t * ricci53Scalar j l t - G53Scalar a j l t * ricci53Scalar i k t) 0 :=
  ((((diffAt_G53_0 a i l).mul (diffAt_ricci53_0 j k)).add
    ((diffAt_G53_0 a j k).mul (diffAt_ricci53_0 i l))).sub
    ((diffAt_G53_0 a i k).mul (diffAt_ricci53_0 j l))).sub
    ((diffAt_G53_0 a j l).mul (diffAt_ricci53_0 i k))

private theorem coordDeriv_weyl04_zero (a : ℝ) (i j k l : Fin 4) :
    coordDeriv (fun z ↦ weyl04_53 a z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ weyl04_53 a z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ weyl04_53 a z i j k l) 3 pt53.1 = 0 := by
  refine coordDeriv_zero_123 (g := fun i j k l t ↦
      riemann04_53Scalar a i j k l t -
        (1 / 2 : ℝ) * (G53Scalar a i l t * ricci53Scalar j k t +
          G53Scalar a j k t * ricci53Scalar i l t -
          G53Scalar a i k t * ricci53Scalar j l t -
          G53Scalar a j l t * ricci53Scalar i k t) -
        (1 / (12 * a ^ 2)) * (G53Scalar a i l t * G53Scalar a j k t +
          G53Scalar a j k t * G53Scalar a i l t -
          G53Scalar a i k t * G53Scalar a j l t -
          G53Scalar a j l t * G53Scalar a i k t)) ?_ (weyl04_53 a) (fun z i j k l ↦ by
      simp only [weyl04_53, knMetricRicci53, knMetricMetric53, riemann04_53_apply, G53_apply,
        ricci53_apply, riemann04_53Scalar, G53Scalar, ricci53Scalar]) i j k l
  intro a' b' c' d'
  refine ((diffAt_riemann04_0 a a' b' c' d').sub
    ((diffAt_knMetricRicci53_0 a a' b' c' d').const_mul _)).sub ?_
  refine DifferentiableAt.const_mul ?_ _
  exact ((((diffAt_G53_0 a a' d').mul (diffAt_G53_0 a b' c')).add
    ((diffAt_G53_0 a b' c').mul (diffAt_G53_0 a a' d'))).sub
    ((diffAt_G53_0 a a' c').mul (diffAt_G53_0 a b' d'))).sub
    ((diffAt_G53_0 a b' d').mul (diffAt_G53_0 a a' c'))

private theorem coordDeriv_conharmonic04_zero (a : ℝ) (i j k l : Fin 4) :
    coordDeriv (fun z ↦ conharmonic04_53 a z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ conharmonic04_53 a z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ conharmonic04_53 a z i j k l) 3 pt53.1 = 0 := by
  refine coordDeriv_zero_123 (g := fun i j k l t ↦
      riemann04_53Scalar a i j k l t -
        (1 / 2 : ℝ) * (G53Scalar a i l t * ricci53Scalar j k t +
          G53Scalar a j k t * ricci53Scalar i l t -
          G53Scalar a i k t * ricci53Scalar j l t -
          G53Scalar a j l t * ricci53Scalar i k t)) ?_ (conharmonic04_53 a) (fun z i j k l ↦ by
      simp only [conharmonic04_53, knMetricRicci53, riemann04_53_apply, G53_apply, ricci53_apply,
        riemann04_53Scalar, G53Scalar, ricci53Scalar]) i j k l
  intro a' b' c' d'
  exact (diffAt_riemann04_0 a a' b' c' d').sub
    ((diffAt_knMetricRicci53_0 a a' b' c' d').const_mul _)

private theorem coordDeriv_projective04_zero (a : ℝ) (i j k l : Fin 4) :
    coordDeriv (fun z ↦ projective04_53 a z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ projective04_53 a z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ projective04_53 a z i j k l) 3 pt53.1 = 0 := by
  refine coordDeriv_zero_123 (g := fun i j k l t ↦
      riemann04_53Scalar a i j k l t -
        (1 / 3 : ℝ) * (ricci53Scalar j k t * G53Scalar a i l t -
          ricci53Scalar i k t * G53Scalar a j l t)) ?_ (projective04_53 a) (fun z i j k l ↦ by
      simp only [projective04_53, riemann04_53_apply, G53_apply, ricci53_apply, riemann04_53Scalar,
        G53Scalar, ricci53Scalar]) i j k l
  intro a' b' c' d'
  refine (diffAt_riemann04_0 a a' b' c' d').sub (DifferentiableAt.const_mul ?_ _)
  exact ((diffAt_ricci53_0 b' c').mul (diffAt_G53_0 a a' d')).sub
    ((diffAt_ricci53_0 a' c').mul (diffAt_G53_0 a b' d'))

private theorem cycB1_weyl04_ne_zero {a : ℝ} (ha : a ≠ 0) : cycB1_53At0 (weyl04_53 a) ≠ 0 := by
  have hval : cycB1_53At0 (weyl04_53 a) = (1 / 4 : ℝ) * a ^ 2 := by
    simp only [cycB1_53At0, weyl04_53, riemann04_53_apply, knMetricRicci53, knMetricMetric53,
      G53_apply, ricci53_apply, signPair_apply, Fin.isValue, Fin.reduceEq, and_self, and_true,
      and_false, or_self, or_false, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.exp_zero]
    field_simp [ha]; ring
  rw [hval]; intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))

private theorem cycB1_projective04_ne_zero {a : ℝ} (ha : a ≠ 0) :
    cycB1_53At0 (projective04_53 a) ≠ 0 := by
  have hval : cycB1_53At0 (projective04_53 a) = (1 / 6 : ℝ) * a ^ 2 := by
    simp only [cycB1_53At0, projective04_53, riemann04_53_apply, G53_apply, ricci53_apply,
      signPair_apply, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, or_self,
      or_false, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.exp_zero]
    ring
  rw [hval]; intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))

private theorem cycB1_conharmonic04_ne_zero {a : ℝ} (ha : a ≠ 0) :
    cycB1_53At0 (conharmonic04_53 a) ≠ 0 := by
  have hval : cycB1_53At0 (conharmonic04_53 a) = (1 / 4 : ℝ) * a ^ 2 := by
    simp only [cycB1_53At0, conharmonic04_53, riemann04_53_apply, knMetricRicci53, G53_apply,
      ricci53_apply, signPair_apply, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_false, ↓reduceIte, PiLp.zero_apply, mul_zero, Real.exp_zero]
    ring
  rw [hval]; intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))

private theorem not_condB1_12302 {a : ℝ} (ha : a ≠ 0)
    {T : Π y : U₅₃, CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y}
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hTeq : T = coordTensor04 U₅₃ Tcomp)
    (hTsm : ∀ i j k l : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Tcomp z i j k l) U₅₃.1)
    (hTdiff0 : ∀ i j k l : Fin 4, coordDeriv (fun z ↦ Tcomp z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 3 pt53.1 = 0)
    (hne : cycB1_53At0 Tcomp ≠ 0) :
    ¬ CondB1 (lc53 a ha) T := by
  intro hB1
  have h := (condB1_iff_coordVec U₅₃ (lc53 a ha) T).mp hB1 pt53 1 2 3 0 2
  rw [hTeq, cyc12302_eq_coordTensor04 ha Tcomp hTsm hTdiff0] at h
  exact hne h

/-- Condition `(B1)` fails for the Weyl conformal tensor `C` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB1_weyl_metric53 {a : ℝ} (ha : a ≠ 0) :
    ¬ CondB1 (lc53 a ha) (weyl04CovForm (metric53 a ha) (lc53 a ha)) :=
  not_condB1_12302 ha (weyl04_53 a) (weyl04CovForm_eq_coord ha)
    (contDiffOn_weyl04_53 a) (coordDeriv_weyl04_zero a) (cycB1_weyl04_ne_zero ha)

/-- Condition `(B1)` fails for the Weyl projective tensor `P` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB1_projective_metric53 {a : ℝ} (ha : a ≠ 0) :
    ¬ CondB1 (lc53 a ha) (projective04CovForm (metric53 a ha) (lc53 a ha)) :=
  not_condB1_12302 ha (projective04_53 a) (projective04CovForm_eq_coord ha)
    (contDiffOn_projective04_53 a) (coordDeriv_projective04_zero a) (cycB1_projective04_ne_zero ha)

/-- Condition `(B1)` fails for the conharmonic tensor `conh(R)` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB1_conharmonic_metric53 {a : ℝ} (ha : a ≠ 0) :
    ¬ CondB1 (lc53 a ha) (conharmonic04CovForm (metric53 a ha) (lc53 a ha)) :=
  not_condB1_12302 ha (conharmonic04_53 a) (conharmonic04CovForm_eq_coord ha)
    (contDiffOn_conharmonic04_53 a) (coordDeriv_conharmonic04_zero a)
    (cycB1_conharmonic04_ne_zero ha)

/-! ### 4. Condition `(B2)` for `R, C, P, K, conh(R)` -/

private theorem eq_zero_of_condB2_witness
    {T : Π y : U₅₃, CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y}
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1} (hB2 : CondB2 T α)
    (hw : ∀ (x : U₅₃) (r : Fin 4), ∃ b c d e : Fin 4,
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (T x)
        ![frameVec x b, frameVec x c, frameVec x d, frameVec x e] ≠ 0 ∧
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (T x)
        ![frameVec x c, frameVec x r, frameVec x d, frameVec x e] = 0 ∧
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (T x)
        ![frameVec x r, frameVec x b, frameVec x d, frameVec x e] = 0) :
    α = 0 := by
  refine oneForm_eq_zero_of_frameVec α fun x r ↦ ?_
  obtain ⟨b, c, d, e, hbc, hcr, hrb⟩ := hw x r
  have heq := (condB2_iff T α).mp hB2 x
    (frameVec x r) (frameVec x b) (frameVec x c) (frameVec x d) (frameVec x e)
  rw [hcr, hrb, mul_zero, mul_zero, add_zero, add_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_right hbc

private theorem metric53_frameVec_pair {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (p q : Fin 4) :
    metric53 a ha x (frameVec x p) (frameVec x q) =
      a ^ 2 * (if p = 0 ∧ q = 0 then -1
        else if p = 1 ∧ q = 1 then -(1 / 2 : ℝ)
        else if p = 2 ∧ q = 2 then -1
        else if p = 3 ∧ q = 3 then 1 else 0) := by
  have hexp : Real.exp (x.1 0) * Real.exp (-x.1 0) = 1 :=
    Real.exp_neg (x.1 0) ▸ mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hexp1 : Real.exp (-x.1 0) * Real.exp (x.1 0) = 1 := by rw [mul_comm, hexp]
  have hexp2 : Real.exp (-x.1 0) * (Real.exp (-x.1 0) * Real.exp (2 * x.1 0)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp [two_mul]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    simp only [frameVec, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      metric53_coordVec, G53_apply, Fin.isValue, Fin.reduceEq, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte] <;>
    (try ring; done)
  · calc Real.exp (-x.1 0) *
            (Real.exp (-x.1 0) * (a ^ 2 * ((1 / 2 : ℝ) * Real.exp (2 * x.1 0))) -
              a ^ 2 * Real.exp (x.1 0)) -
          (Real.exp (-x.1 0) * (a ^ 2 * Real.exp (x.1 0)) - a ^ 2 * 1)
        = a ^ 2 * ((1 / 2 : ℝ) * (Real.exp (-x.1 0) * (Real.exp (-x.1 0) * Real.exp (2 * x.1 0))) -
            2 * (Real.exp (-x.1 0) * Real.exp (x.1 0)) + 1) := by ring
      _ = _ := by rw [hexp2, hexp1]; ring
  · calc Real.exp (-x.1 0) * (a ^ 2 * Real.exp (x.1 0)) - a ^ 2 * 1
        = a ^ 2 * (Real.exp (-x.1 0) * Real.exp (x.1 0) - 1) := by ring
      _ = _ := by rw [hexp1]; ring
  · calc Real.exp (-x.1 0) * (a ^ 2 * Real.exp (x.1 0)) - a ^ 2 * 1
        = a ^ 2 * (Real.exp (-x.1 0) * Real.exp (x.1 0) - 1) := by ring
      _ = _ := by rw [hexp1]; ring

private theorem paperRicci_frameVec_pair {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (p q : Fin 4) :
    paperRicci (lc53 a ha) x (frameVec x p) (frameVec x q) =
      if p = 3 ∧ q = 3 then -1 else 0 := by
  have hexp : Real.exp (-x.1 0) * Real.exp (x.1 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-x.1 0) * Real.exp (-x.1 0) * Real.exp (2 * x.1 0) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp [two_mul]
  rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    simp only [frameVec, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      paperRicci_coordVec ha, ricci53_apply, Fin.isValue, Fin.reduceEq, and_self, and_true,
      and_false, or_self, or_true, or_false, ↓reduceIte] <;>
    (try ring; done)
  · calc Real.exp (-x.1 0) * (Real.exp (-x.1 0) * -Real.exp (2 * x.1 0) - -Real.exp (x.1 0)) -
          (Real.exp (-x.1 0) * -Real.exp (x.1 0) - -1)
        = -(Real.exp (-x.1 0) * Real.exp (-x.1 0) * Real.exp (2 * x.1 0)) +
            2 * (Real.exp (-x.1 0) * Real.exp (x.1 0)) - 1 := by ring
      _ = 0 := by rw [hexp2, hexp]; ring
  · calc Real.exp (-x.1 0) * -Real.exp (x.1 0) - -1
        = -(Real.exp (-x.1 0) * Real.exp (x.1 0)) + 1 := by ring
      _ = 0 := by rw [hexp]; ring
  · calc Real.exp (-x.1 0) * -Real.exp (x.1 0) - -1
        = -(Real.exp (-x.1 0) * Real.exp (x.1 0)) + 1 := by ring
      _ = 0 := by rw [hexp]; ring

private def fProj (x : U₅₃) (i : Fin 4) : TangentSpace 𝓘(ℝ, Eucl 4) x →L[ℝ] ℝ :=
  if i = 0 then coordProj U₅₃ 0 x
  else if i = 1 then Real.exp (x.1 0) • coordProj U₅₃ 1 x
  else if i = 2 then coordProj U₅₃ 2 x
  else coordProj U₅₃ 3 x + Real.exp (x.1 0) • coordProj U₅₃ 1 x

private theorem fProj_frameVec (x : U₅₃) (i j : Fin 4) :
    fProj x i (frameVec x j) = if i = j then 1 else 0 := by
  have hexp : Real.exp (x.1 0) * Real.exp (-x.1 0) = 1 :=
    Real.exp_neg (x.1 0) ▸ mul_inv_cancel₀ (Real.exp_ne_zero _)
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [fProj, frameVec, hexp]

private def fProjSq (x : U₅₃) (i : Fin 4) : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 4) x) :=
  (fProj x i).toLinearMap.smulRight (fProj x i).toLinearMap

@[simp]
private theorem fProjSq_apply (x : U₅₃) (i : Fin 4) (u v : TangentSpace 𝓘(ℝ, Eucl 4) x) :
    fProjSq x i u v = fProj x i u * fProj x i v := rfl

private theorem paperRiemann04_apply_frame' {a : ℝ} (ha : a ≠ 0) (x : U₅₃)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 4) x) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x w =
      a ^ 2 * (
        (1 / 4 : ℝ) * kulkarniNomizu (fProjSq x 0) (fProjSq x 1) (w 0) (w 1) (w 2) (w 3) +
        (1 / 2 : ℝ) * kulkarniNomizu (fProjSq x 0) (fProjSq x 3) (w 0) (w 1) (w 2) (w 3) +
        (1 / 4 : ℝ) * kulkarniNomizu (fProjSq x 1) (fProjSq x 3) (w 0) (w 1) (w 2) (w 3)) := by
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 4) x) ℝ :=
    a ^ 2 • ((1 / 4 : ℝ) • quadToML (kulkarniNomizu (fProjSq x 0) (fProjSq x 1)) +
      (1 / 2 : ℝ) • quadToML (kulkarniNomizu (fProjSq x 0) (fProjSq x 3)) +
      (1 / 4 : ℝ) • quadToML (kulkarniNomizu (fProjSq x 1) (fProjSq x 3)))
  have hM : paperRiemann04 (metric53 a ha) (lc53 a ha) x = M := by
    refine multilinearMap_fin4_ext_coordVec U₅₃ fun i j k l ↦ ?_
    rw [paperRiemann04_coordVec]
    have h2 : Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    simp only [M, _root_.smul_apply, _root_.add_apply, quadToML_apply, kulkarniNomizu_apply,
      fProjSq_apply, smul_eq_mul, riemann04_53_apply, signPair_apply, fProj, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, add_apply, smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      coordProj_coordVec]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, mul_zero,
        zero_mul, add_zero, zero_add, sub_zero]
    all_goals
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, h2] <;>
      ring
  refine (DFunLike.congr_fun hM w).trans ?_
  simp only [M, _root_.smul_apply, _root_.add_apply, quadToML_apply, smul_eq_mul]

private theorem paperRiemann04_frameVec_pair {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (p q r s : Fin 4) :
    paperRiemann04 (metric53 a ha) (lc53 a ha) x
        ![frameVec x p, frameVec x q, frameVec x r, frameVec x s] =
      a ^ 2 * (
        (1 / 4 : ℝ) *
          ((if p = 0 then 1 else 0) * (if s = 0 then 1 else 0) *
            ((if q = 1 then 1 else 0) * (if r = 1 then 1 else 0)) +
           (if q = 0 then 1 else 0) * (if r = 0 then 1 else 0) *
            ((if p = 1 then 1 else 0) * (if s = 1 then 1 else 0)) -
           (if p = 0 then 1 else 0) * (if r = 0 then 1 else 0) *
            ((if q = 1 then 1 else 0) * (if s = 1 then 1 else 0)) -
           (if q = 0 then 1 else 0) * (if s = 0 then 1 else 0) *
            ((if p = 1 then 1 else 0) * (if r = 1 then 1 else 0))) +
        (1 / 2 : ℝ) *
          ((if p = 0 then 1 else 0) * (if s = 0 then 1 else 0) *
            ((if q = 3 then 1 else 0) * (if r = 3 then 1 else 0)) +
           (if q = 0 then 1 else 0) * (if r = 0 then 1 else 0) *
            ((if p = 3 then 1 else 0) * (if s = 3 then 1 else 0)) -
           (if p = 0 then 1 else 0) * (if r = 0 then 1 else 0) *
            ((if q = 3 then 1 else 0) * (if s = 3 then 1 else 0)) -
           (if q = 0 then 1 else 0) * (if s = 0 then 1 else 0) *
            ((if p = 3 then 1 else 0) * (if r = 3 then 1 else 0))) +
        (1 / 4 : ℝ) *
          ((if p = 1 then 1 else 0) * (if s = 1 then 1 else 0) *
            ((if q = 3 then 1 else 0) * (if r = 3 then 1 else 0)) +
           (if q = 1 then 1 else 0) * (if r = 1 then 1 else 0) *
            ((if p = 3 then 1 else 0) * (if s = 3 then 1 else 0)) -
           (if p = 1 then 1 else 0) * (if r = 1 then 1 else 0) *
            ((if q = 3 then 1 else 0) * (if s = 3 then 1 else 0)) -
           (if q = 1 then 1 else 0) * (if s = 1 then 1 else 0) *
            ((if p = 3 then 1 else 0) * (if r = 3 then 1 else 0)))) := by
  rw [paperRiemann04_apply_frame' ha]
  simp only [kulkarniNomizu_apply, fProjSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    fProj_frameVec, eq_comm]

private theorem condB2_witness_non013_R_C_K_P
    (eval : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h01 : eval 0 1 0 1 ≠ 0 ∧ eval 1 2 0 1 = 0 ∧ eval 2 0 0 1 = 0 ∧
      eval 1 3 0 1 = 0 ∧ eval 3 0 0 1 = 0)
    (h13 : eval 1 3 1 3 ≠ 0 ∧ eval 3 0 1 3 = 0 ∧ eval 0 1 1 3 = 0)
    (h03 : eval 0 3 0 3 ≠ 0 ∧ eval 3 1 0 3 = 0 ∧ eval 1 0 0 3 = 0) (r : Fin 4) :
    ∃ b c d e : Fin 4, eval b c d e ≠ 0 ∧ eval c r d e = 0 ∧ eval r b d e = 0 := by
  fin_cases r
  · exact ⟨1, 3, 1, 3, h13.1, h13.2.1, h13.2.2⟩
  · exact ⟨0, 3, 0, 3, h03.1, h03.2.1, h03.2.2⟩
  · exact ⟨0, 1, 0, 1, h01.1, h01.2.1, h01.2.2.1⟩
  · exact ⟨0, 1, 0, 1, h01.1, h01.2.2.2.1, h01.2.2.2.2⟩

/-- Condition `(B2)` for `R` forces `α = 0` everywhere on Gödel spacetime (`main.tex:750`). -/
theorem eq_zero_of_condB2_riemann_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB2 (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 := by
  refine eq_zero_of_condB2_witness h fun x r ↦ ?_
  have hw := condB2_witness_non013_R_C_K_P
    (fun p q s t ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
      (paperRiemann04CovForm (metric53 a ha) (lc53 a ha) x)
      ![frameVec x p, frameVec x q, frameVec x s, frameVec x t])
  refine hw ?_ ?_ ?_ r <;>
    simp only [evalCov_paperRiemann04CovForm, paperRiemann04_frameVec_pair ha,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
  all_goals norm_num
  all_goals exact fun hz ↦ ha hz

/-- Condition `(B2)` for `C` forces `α = 0` everywhere on Gödel spacetime (`main.tex:749–750`). -/
theorem eq_zero_of_condB2_weyl_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB2 (weyl04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 := by
  refine eq_zero_of_condB2_witness h fun x r ↦ ?_
  have hw := condB2_witness_non013_R_C_K_P
    (fun p q s t ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
      (weyl04CovForm (metric53 a ha) (lc53 a ha) x)
      ![frameVec x p, frameVec x q, frameVec x s, frameVec x t])
  refine hw ?_ ?_ ?_ r <;>
    simp only [evalCov_weyl04CovForm, weyl04_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      paperScalar_metric53 ha, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, paperRiemann04_frameVec_pair ha,
      metric53_frameVec_pair ha, paperRicci_frameVec_pair ha, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, ↓reduceIte]
  · refine ⟨?_, by ring, by ring, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)
  · refine ⟨?_, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)
  · refine ⟨?_, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)

/-- Condition `(B2)` for `K` forces `α = 0` everywhere on Gödel spacetime (`main.tex:749–750`). -/
theorem eq_zero_of_condB2_concircular_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB2 (concircular04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 := by
  refine eq_zero_of_condB2_witness h fun x r ↦ ?_
  have hw := condB2_witness_non013_R_C_K_P
    (fun p q s t ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
      (concircular04CovForm (metric53 a ha) (lc53 a ha) x)
      ![frameVec x p, frameVec x q, frameVec x s, frameVec x t])
  refine hw ?_ ?_ ?_ r <;>
    simp only [evalCov_concircular04CovForm, concircular04_apply, finrank_euclideanSpace_fin,
      Nat.cast_ofNat, paperScalar_metric53 ha, kulkarniNomizu_apply,
      ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      paperRiemann04_frameVec_pair ha, metric53_frameVec_pair ha, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, ↓reduceIte]
  · refine ⟨?_, by ring, by ring, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)
  · refine ⟨?_, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)
  · refine ⟨?_, by ring, by ring⟩
    intro hz; apply ha; exact sq_eq_zero_iff.mp (by field_simp [ha] at hz; linarith)

/-- Condition `(B2)` for `P` forces `α = 0` everywhere on Gödel spacetime (`main.tex:749–750`). -/
theorem eq_zero_of_condB2_projective_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB2 (projective04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 := by
  refine eq_zero_of_condB2_witness h fun x r ↦ ?_
  have hw := condB2_witness_non013_R_C_K_P
    (fun p q s t ↦ evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3
      (projective04CovForm (metric53 a ha) (lc53 a ha) x)
      ![frameVec x p, frameVec x q, frameVec x s, frameVec x t])
  refine hw ?_ ?_ ?_ r <;>
    simp only [evalCov_projective04CovForm, projective04_apply, finrank_euclideanSpace_fin,
      Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_frameVec_pair ha,
      metric53_frameVec_pair ha, paperRicci_frameVec_pair ha, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, ↓reduceIte]
  · refine ⟨?_, by ring, by ring, by ring, by ring⟩
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))
  · refine ⟨?_, by ring, by ring⟩
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))
  · refine ⟨?_, by ring, by ring⟩
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))

private theorem conharmonic04_frameVec_eval {a : ℝ} (ha : a ≠ 0) (x : U₅₃) (p q s t : Fin 4) :
    evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
        ![frameVec x p, frameVec x q, frameVec x s, frameVec x t] =
      paperRiemann04 (metric53 a ha) (lc53 a ha) x
          ![frameVec x p, frameVec x q, frameVec x s, frameVec x t] -
        (1 / 2 : ℝ) *
          (metric53 a ha x (frameVec x p) (frameVec x t) *
            paperRicci (lc53 a ha) x (frameVec x q) (frameVec x s) +
          metric53 a ha x (frameVec x q) (frameVec x s) *
            paperRicci (lc53 a ha) x (frameVec x p) (frameVec x t) -
          metric53 a ha x (frameVec x p) (frameVec x s) *
            paperRicci (lc53 a ha) x (frameVec x q) (frameVec x t) -
          metric53 a ha x (frameVec x q) (frameVec x t) *
            paperRicci (lc53 a ha) x (frameVec x p) (frameVec x s)) := by
  rw [evalCov_conharmonic04CovForm, conharmonic04_apply, finrank_euclideanSpace_fin,
    kulkarniNomizu_apply]
  simp only [Nat.cast_ofNat, ContinuousLinearMap.toBilinForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- Condition `(B2)` for `conh(R)` forces `α = 0` everywhere on Gödel spacetime
(`main.tex:749–750`). -/
theorem eq_zero_of_condB2_conharmonic_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB2 (conharmonic04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 := by
  refine eq_zero_of_condB2_witness h fun x r ↦ ?_
  have h01 :
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 0, frameVec x 1, frameVec x 0, frameVec x 1] ≠ 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 1, frameVec x 2, frameVec x 0, frameVec x 1] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 2, frameVec x 0, frameVec x 0, frameVec x 1] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 1, frameVec x 3, frameVec x 0, frameVec x 1] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 3, frameVec x 0, frameVec x 0, frameVec x 1] = 0 := by
    simp only [conharmonic04_frameVec_eval ha, paperRiemann04_frameVec_pair ha,
      metric53_frameVec_pair ha, paperRicci_frameVec_pair ha, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, ↓reduceIte]
    refine ⟨?_, by ring, by ring, by ring, by ring⟩
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))
  have h23 :
      evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 2, frameVec x 3, frameVec x 2, frameVec x 3] ≠ 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 3, frameVec x 0, frameVec x 2, frameVec x 3] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 0, frameVec x 2, frameVec x 2, frameVec x 3] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 3, frameVec x 1, frameVec x 2, frameVec x 3] = 0 ∧
        evalCov 𝓘(ℝ, Eucl 4) U₅₃ 3 (conharmonic04CovForm (metric53 a ha) (lc53 a ha) x)
          ![frameVec x 1, frameVec x 2, frameVec x 2, frameVec x 3] = 0 := by
    simp only [conharmonic04_frameVec_eval ha, paperRiemann04_frameVec_pair ha,
      metric53_frameVec_pair ha, paperRicci_frameVec_pair ha, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, ↓reduceIte]
    refine ⟨?_, by ring, by ring, by ring, by ring⟩
    intro hz; exact ha (sq_eq_zero_iff.mp (by linarith))
  fin_cases r
  · exact ⟨2, 3, 2, 3, h23.1, h23.2.1, h23.2.2.1⟩
  · exact ⟨2, 3, 2, 3, h23.1, h23.2.2.2.1, h23.2.2.2.2⟩
  · exact ⟨0, 1, 0, 1, h01.1, h01.2.1, h01.2.2.1⟩
  · exact ⟨0, 1, 0, 1, h01.1, h01.2.2.2.1, h01.2.2.2.2⟩

/-! ### 5. Condition `(B3)` for `R, C, P, K, conh(R)` -/

private theorem eq_zero_of_condB1_and_condB3
    {T : Π y : U₅₃, CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y}
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 4) (Eucl 4) (TangentSpace 𝓘(ℝ, Eucl 4) : U₅₃ → Type _))
    (hB1 : CondB1 cov T)
    (hB2zero : ∀ β : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1, CondB2 T β → β = 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1} (hB3 : CondB3 cov T α) : α = 0 := by
  refine hB2zero α ((condB2_iff T α).mpr fun x h i j k l ↦ ?_)
  have h1 := (condB1_iff cov T).mp hB1 x h i j k l
  have h3 := (condB3_iff cov T α).mp hB3 x h i j k l
  linarith

/-- Condition `(B3)` for `R` forces `α = 0` everywhere on Gödel spacetime (`main.tex:751–752`). -/
theorem eq_zero_of_condB3_riemann_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB3 (lc53 a ha) (paperRiemann04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 :=
  eq_zero_of_condB1_and_condB3 (lc53 a ha) (condB1_riemann_metric53 ha)
    (fun _ ↦ eq_zero_of_condB2_riemann_metric53 ha) h

/-- Condition `(B3)` for `K` forces `α = 0` everywhere on Gödel spacetime (`main.tex:749–752`). -/
theorem eq_zero_of_condB3_concircular_metric53 {a : ℝ} (ha : a ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1}
    (h : CondB3 (lc53 a ha) (concircular04CovForm (metric53 a ha) (lc53 a ha)) α) : α = 0 :=
  eq_zero_of_condB1_and_condB3 (lc53 a ha) (condB1_concircular_metric53 ha)
    (fun _ ↦ eq_zero_of_condB2_concircular_metric53 ha) h

private theorem not_condB3_12302 {a : ℝ} (ha : a ≠ 0)
    {T : Π y : U₅₃, CovForm 𝓘(ℝ, Eucl 4) U₅₃ 3 y}
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hTeq : T = coordTensor04 U₅₃ Tcomp)
    (hTsm : ∀ i j k l : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Tcomp z i j k l) U₅₃.1)
    (hTdiff0 : ∀ i j k l : Fin 4, coordDeriv (fun z ↦ Tcomp z i j k l) 1 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 2 pt53.1 = 0 ∧
      coordDeriv (fun z ↦ Tcomp z i j k l) 3 pt53.1 = 0)
    (h23 : Tcomp 0 2 3 0 2 = 0) (h31 : Tcomp 0 3 1 0 2 = 0) (h12 : Tcomp 0 1 2 0 2 = 0)
    (hne : cycB1_53At0 Tcomp ≠ 0) (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1) :
    ¬ CondB3 (lc53 a ha) T α := by
  intro hB3
  have heq := (condB3_iff_coordVec U₅₃ (lc53 a ha) T α).mp hB3 pt53 1 2 3 0 2
  rw [hTeq, cyc12302_eq_coordTensor04 ha Tcomp hTsm hTdiff0,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
    evalCov_coordTensor04_coordVec] at heq
  change cycB1_53At0 Tcomp =
    evalOneForm α pt53 (coordVec U₅₃ 1 pt53) * Tcomp 0 2 3 0 2 +
    evalOneForm α pt53 (coordVec U₅₃ 2 pt53) * Tcomp 0 3 1 0 2 +
    evalOneForm α pt53 (coordVec U₅₃ 3 pt53) * Tcomp 0 1 2 0 2 at heq
  rw [h23, h31, h12, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at heq
  exact hne heq

/-- Condition `(B3)` fails for `C` for every smooth `1`-form `α` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB3_weyl_metric53 {a : ℝ} (ha : a ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1) :
    ¬ CondB3 (lc53 a ha) (weyl04CovForm (metric53 a ha) (lc53 a ha)) α := by
  refine not_condB3_12302 ha (weyl04_53 a) (weyl04CovForm_eq_coord ha)
    (contDiffOn_weyl04_53 a) (coordDeriv_weyl04_zero a) ?_ ?_ ?_ (cycB1_weyl04_ne_zero ha) α <;>
    simp [weyl04_53, riemann04_53_apply, knMetricRicci53, knMetricMetric53, G53_apply,
      ricci53_apply, signPair_apply]

/-- Condition `(B3)` fails for `P` for every smooth `1`-form `α` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB3_projective_metric53 {a : ℝ} (ha : a ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1) :
    ¬ CondB3 (lc53 a ha) (projective04CovForm (metric53 a ha) (lc53 a ha)) α := by
  refine not_condB3_12302 ha (projective04_53 a) (projective04CovForm_eq_coord ha)
    (contDiffOn_projective04_53 a) (coordDeriv_projective04_zero a) ?_ ?_ ?_
    (cycB1_projective04_ne_zero ha) α <;>
    simp [projective04_53, riemann04_53_apply, G53_apply, ricci53_apply, signPair_apply]

/-- Condition `(B3)` fails for `conh(R)` for every smooth `1`-form `α` on Gödel spacetime
(`main.tex:749–750`). -/
theorem not_condB3_conharmonic_metric53 {a : ℝ} (ha : a ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1) :
    ¬ CondB3 (lc53 a ha) (conharmonic04CovForm (metric53 a ha) (lc53 a ha)) α := by
  refine not_condB3_12302 ha (conharmonic04_53 a) (conharmonic04CovForm_eq_coord ha)
    (contDiffOn_conharmonic04_53 a) (coordDeriv_conharmonic04_zero a) ?_ ?_ ?_
    (cycB1_conharmonic04_ne_zero ha) α <;>
    simp [conharmonic04_53, riemann04_53_apply, knMetricRicci53, G53_apply, ricci53_apply,
      signPair_apply]

/-! ### 6. Condition `(B4)` for the Ricci Tensor `S` -/

/-- Condition `(B4)` fails for the Ricci tensor `S` for every smooth `1`-form `α` on Gödel
spacetime (`main.tex:750–752`). -/
theorem not_condB4_ricci_metric53 {a : ℝ} (ha : a ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 4) U₅₃ ℝ 1) :
    ¬ CondB4 (lc53 a ha) (paperRicciCovForm (lc53 a ha)) α := by
  intro hB4
  have heq := (condB4_iff_coordVec U₅₃ (lc53 a ha) (paperRicciCovForm (lc53 a ha)) α).mp
    hB4 pt53 1 3 0
  have hcov (i k l : Fin 4) :
      covDeriv0k (lc53 a ha) 1 (paperRicciCovForm (lc53 a ha)) pt53 (coordVec U₅₃ i pt53)
          ![coordVec U₅₃ k pt53, coordVec U₅₃ l pt53] =
        coordDeriv (fun z ↦ ricci53 z k l) i pt53.1 -
          ∑ m : Fin 4,
            (coordChristoffel (G53 a) (G53inv a) pt53.1 i k m * ricci53 pt53.1 m l +
             coordChristoffel (G53 a) (G53inv a) pt53.1 i l m * ricci53 pt53.1 k m) := by
    rw [paperRicciCovForm_eq_coord ha, lc53_def]
    exact covDeriv0k_coordBilin U₅₃ (G53 a) (G53inv a) (contDiffOn_G53 a) (isSymm_G53 a)
      (G53_mul_G53inv ha) (Z := fun z ↦ Matrix.of (ricci53 z)) contDiffOn_ricci53 pt53 i k l
  have hd (i k l : Fin 4) (hi : i ≠ 0) :
      coordDeriv (fun z ↦ ricci53 z k l) i pt53.1 = 0 := by
    have hfun : (fun z : Eucl 4 ↦ ricci53 z k l) =
        fun z ↦ ricci53Scalar k l (z 0) :=
      funext fun z ↦ by simp only [ricci53_apply, ricci53Scalar]
    rw [hfun]
    exact coordDeriv_eq_zero_of_ne (diffAt_ricci53_0 k l) hi
  rw [hcov 1 3 0, hcov 3 1 0, hd 1 3 0 (by decide), hd 3 1 0 (by decide)] at heq
  simp_rw [Fin.sum_univ_four, coordChristoffel_G53 ha] at heq
  rw [evalCov_paperRicciCovForm, evalCov_paperRicciCovForm] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
  simp_rw [paperRicci_coordVec ha] at heq
  simp only [pt53, christoffel53_apply, ricci53_apply, Fin.isValue, Fin.reduceEq, and_self,
    and_true, and_false, or_self, or_true, or_false, ↓reduceIte, PiLp.zero_apply, mul_zero,
    Real.exp_zero] at heq
  norm_num at heq

end Papers.arxiv_1405_2181
