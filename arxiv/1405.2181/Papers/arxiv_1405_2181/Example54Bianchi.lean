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

public import Papers.arxiv_1405_2181.Example54

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1405_2181.WeakSymmetry

/-!
# Example 5.4 Bianchi Conditions `(B1)–(B4)` and Projective Non-GCT (`arXiv:1405.2181v2`)

Completes Example 5.4 (`main.tex`, lines 148 and 786–787) on any open
subset `U : TopologicalSpace.Opens (Eucl 4)` endowed with `metric54 U`, under standard Lean axioms:

- Condition `(B1)` holds for `R` (`condB1_riemann_54`) and fails on nonempty `U` for `conh(R)`,
  `K`, and `P` (`not_condB1_conharmonic_54`, `not_condB1_concircular_54`,
  `not_condB1_projective_54`).
- Condition `(B2)` forces `α = 0` on `U` for `R`, `conh(R)`, `K`, and `P`
  (`eq_zero_of_condB2_*_54`).
- Condition `(B3)` forces `α = 0` for `R` (`eq_zero_of_condB3_riemann_54`), while holding globally
  for `K` and `P` with `alpha54PK U` (`+ (3 + e^{x₀}) / (1 + e^{x₀})`, correcting the sign typo in
  `main.tex` line 787) and for `conh(R)` with `alpha54Conh U`.
- Condition `(B4)` holds globally for `S` with `alpha54Ricci U` (`condB4_ricci_54`).
- The Weyl projective curvature tensor `projective13 (lc54 U)` fails to be a generalized curvature
  tensor on any nonempty `U` (`not_isGenCurvTensor_projective13_54`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Component Framework for Curvature-Type Tensors on `metric54 U` -/

private def kd (a b : Fin 4) : ℝ := if a = b then 1 else 0

private theorem kd_symm (a b : Fin 4) : kd a b = kd b a := by simp only [kd, eq_comm]

private theorem kd_00 : kd (0 : Fin 4) 0 = 1 := by simp [kd]

private theorem kd_right_zero (a : Fin 4) : kd a 0 = if a = 0 then 1 else 0 := rfl

private theorem kd_left_zero (a : Fin 4) : kd 0 a = if a = 0 then 1 else 0 := by
  simp [kd, eq_comm]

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

private theorem contDiff_exp2_0 : ContDiff ℝ ∞ (fun y : Eucl 4 ↦ Real.exp (2 * y 0)) :=
  (contDiff_const.mul contDiff_coord0).exp

private theorem contDiff_comp_exp0 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ (fun s ↦ f (Real.exp s))) :
    ContDiff ℝ ∞ (fun y : Eucl 4 ↦ f (Real.exp (y 0))) :=
  hf.comp contDiff_coord0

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

private def s54d (t : ℝ) (a : Fin 4) : ℝ :=
  kd a 0 * (3 / (4 * (t + 1))) + (1 - kd a 0) * (t * (2 * t + 3) / (4 * (t + 1) ^ 2))

private theorem metric54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i j : Fin 4) :
    metric54 U x (coordVec U i x) (coordVec U j x) = g54d (Real.exp (x.1 0)) i * kd i j := by
  rw [metric54_def, coordMetric_apply_coordVec, G54_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i = 0 <;> simp [g54d, kd, hi]
  · simp [g54d, kd, hij]

private theorem paperRicci_54_kd (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (j k : Fin 4) :
    paperRicci (lc54 U) x (coordVec U j x) (coordVec U k x) =
      s54d (Real.exp (x.1 0)) j * kd j k := by
  rw [paperRicci_54_coordVec]
  by_cases hjk : j = k
  · subst hjk; by_cases hj : j = 0 <;> simp [s54d, kd, hj] <;> ring
  · simp [s54d, kd, hjk]

private theorem sum_christoffel54_mul (x : Eucl 4) (h a : Fin 4) (F : Fin 4 → ℝ) :
    ∑ m : Fin 4, coordChristoffel G54 G54inv x h a m * F m =
      (Real.exp (x 0) / (2 * (Real.exp (x 0) + 1))) * (2 * kd h 0 * kd a 0 - kd h a) * F 0 +
        (1 / 2 : ℝ) * (kd h 0 * (F a - kd a 0 * F 0) + kd a 0 * (F h - kd h 0 * F 0)) := by
  have ht1 := exp_add_one_ne_zero (x 0)
  rw [Fin.sum_univ_four]
  have hc (m : Fin 4) : coordChristoffel G54 G54inv x h a m =
      (if m = 0 then (Real.exp (x 0) / (2 * (Real.exp (x 0) + 1))) *
          (2 * kd h 0 * kd a 0 - kd h a)
        else (1 / 2 : ℝ) * (kd h 0 * kd a m + kd a 0 * kd h m)) := by
    rw [coordChristoffel_54]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, kd]; field_simp [ht1]
    · simp [hm, kd]
  simp_rw [hc]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  fin_cases h <;> fin_cases a <;> simp [kd]

private def A54 (m01 m10 m11 : ℝ) (i j : Fin 4) : ℝ :=
  m01 * kd i 0 * (1 - kd j 0) + m10 * (1 - kd i 0) * kd j 0 +
    m11 * (1 - kd i 0) * (1 - kd j 0)

private def T54comp (m01 m10 m11 : ℝ → ℝ) (z : Eucl 4) (i j k l : Fin 4) : ℝ :=
  A54 (m01 (Real.exp (z 0))) (m10 (Real.exp (z 0))) (m11 (Real.exp (z 0))) i j *
      kd i l * kd j k -
    A54 (m01 (Real.exp (z 0))) (m10 (Real.exp (z 0))) (m11 (Real.exp (z 0))) j i *
      kd i k * kd j l

private def r01_54 (t : ℝ) : ℝ := t / (4 * (t + 1))
private def r11_54 (t : ℝ) : ℝ := t ^ 2 / (4 * (t + 1))

private def c01_54 (t : ℝ) : ℝ := -(t * (t + 2) / (4 * (t + 1)))
private def c11_54 (t : ℝ) : ℝ := -(t ^ 2 * (t + 2) / (4 * (t + 1) ^ 2))

private def k01_54 (t : ℝ) : ℝ := -(t ^ 2 / (8 * (t + 1)))
private def k11_54 (t : ℝ) : ℝ := t ^ 3 / (8 * (t + 1) ^ 2)

private def p01_54 (t : ℝ) : ℝ := -(t ^ 2 / (6 * (t + 1)))
private def p10_54 (_ : ℝ) : ℝ := 0
private def p11_54 (t : ℝ) : ℝ := t ^ 3 / (12 * (t + 1) ^ 2)

private theorem contDiffOn_T54comp (U : TopologicalSpace.Opens (Eucl 4)) (m01 m10 m11 : ℝ → ℝ)
    (hm01 : ContDiff ℝ ∞ (fun s ↦ m01 (Real.exp s)))
    (hm10 : ContDiff ℝ ∞ (fun s ↦ m10 (Real.exp s)))
    (hm11 : ContDiff ℝ ∞ (fun s ↦ m11 (Real.exp s))) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ T54comp m01 m10 m11 z i j k l) U.1 := by
  have hA (a b : Fin 4) : ContDiff ℝ ∞
      (fun z : Eucl 4 ↦ A54 (m01 (Real.exp (z 0))) (m10 (Real.exp (z 0)))
        (m11 (Real.exp (z 0))) a b) :=
    ((((contDiff_comp_exp0 hm01).mul contDiff_const).mul contDiff_const).add
      (((contDiff_comp_exp0 hm10).mul contDiff_const).mul contDiff_const)).add
        (((contDiff_comp_exp0 hm11).mul contDiff_const).mul contDiff_const)
  have hfun : (fun z ↦ T54comp m01 m10 m11 z i j k l) = fun z : Eucl 4 ↦
      A54 (m01 (Real.exp (z 0))) (m10 (Real.exp (z 0))) (m11 (Real.exp (z 0))) i j *
        kd i l * kd j k -
      A54 (m01 (Real.exp (z 0))) (m10 (Real.exp (z 0))) (m11 (Real.exp (z 0))) j i *
        kd i k * kd j l := rfl
  rw [hfun]
  exact (((((hA i j).mul contDiff_const).mul contDiff_const).sub
    (((hA j i).mul contDiff_const).mul contDiff_const))).contDiffOn

private theorem coordDeriv_T54comp {m01 m10 m11 : ℝ → ℝ} {dm01 dm10 dm11 : ℝ} {x : Eucl 4}
    (hd01 : HasDerivAt (fun s ↦ m01 (Real.exp s)) dm01 (x 0))
    (hd10 : HasDerivAt (fun s ↦ m10 (Real.exp s)) dm10 (x 0))
    (hd11 : HasDerivAt (fun s ↦ m11 (Real.exp s)) dm11 (x 0)) (h i j k l : Fin 4) :
    coordDeriv (fun z ↦ T54comp m01 m10 m11 z i j k l) h x =
      (A54 dm01 dm10 dm11 i j * kd i l * kd j k -
        A54 dm01 dm10 dm11 j i * kd i k * kd j l) * kd h 0 := by
  refine coordDeriv_comp_coord0 (h := fun s ↦
    A54 (m01 (Real.exp s)) (m10 (Real.exp s)) (m11 (Real.exp s)) i j * kd i l * kd j k -
    A54 (m01 (Real.exp s)) (m10 (Real.exp s)) (m11 (Real.exp s)) j i * kd i k * kd j l)
    rfl ?_ h
  have hdA (a b : Fin 4) :
      HasDerivAt (fun s ↦ A54 (m01 (Real.exp s)) (m10 (Real.exp s)) (m11 (Real.exp s)) a b)
        (A54 dm01 dm10 dm11 a b) (x 0) :=
    (((hd01.mul_const _).mul_const _).add ((hd10.mul_const _).mul_const _)).add
      ((hd11.mul_const _).mul_const _)
  exact (((((hdA i j).mul_const _).mul_const _).sub
    (((hdA j i).mul_const _).mul_const _))).congr_deriv (by ring)

private theorem tensor04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y)
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ (x : U) (i j k l : Fin 4),
      evalCov 𝓘(ℝ, Eucl 4) U 3 (T x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      Tcomp x.1 i j k l) :
    T = coordTensor04 U Tcomp := by
  funext x; refine covForm_ext_coordVec U 3 fun idx ↦ ?_
  have hvec : (fun s : Fin 4 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x,
        coordVec U (idx 2) x, coordVec U (idx 3) x] := by ext s; fin_cases s <;> rfl
  rw [hvec, hT x (idx 0) (idx 1) (idx 2) (idx 3), evalCov_coordTensor04_coordVec]

private theorem paperRiemann04_54_T54comp (U : TopologicalSpace.Opens (Eucl 4)) (x : U)
    (i j k l : Fin 4) :
    paperRiemann04 (metric54 U) (lc54 U) x
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      T54comp r01_54 r01_54 r11_54 x.1 i j k l := by
  rw [paperRiemann04_54_coordVec]
  have ht1 := exp_add_one_ne_zero (x.1 0)
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [T54comp, A54, r01_54, r11_54, kd, hi, hj, ↓reduceIte] <;>
    field_simp [ht1] <;> ring

private theorem paperRiemann04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    paperRiemann04CovForm (metric54 U) (lc54 U) =
      coordTensor04 U (T54comp r01_54 r01_54 r11_54) :=
  tensor04CovForm_eq_54 U _ _ fun x i j k l ↦ by
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_54_T54comp]

private theorem conharmonic04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    conharmonic04CovForm (metric54 U) (lc54 U) =
      coordTensor04 U (T54comp c01_54 c01_54 c11_54) := by
  refine tensor04CovForm_eq_54 U _ _ fun x i j k l ↦ ?_
  have ht1 := exp_add_one_ne_zero (x.1 0)
  simp only [evalCov_conharmonic04CovForm, conharmonic04_apply, finrank_euclideanSpace_fin,
    kulkarniNomizu_apply, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ContinuousLinearMap.toBilinForm_apply, paperRiemann04_54_T54comp, paperRicci_54_kd,
    metric54_kd, T54comp, A54, r01_54, r11_54, c01_54, c11_54, g54d, s54d]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [hi, hj, kd_left_zero, kd_right_zero, ↓reduceIte] <;>
    field_simp [ht1] <;> ring

private theorem concircular04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    concircular04CovForm (metric54 U) (lc54 U) =
      coordTensor04 U (T54comp k01_54 k01_54 k11_54) := by
  refine tensor04CovForm_eq_54 U _ _ fun x i j k l ↦ ?_
  have ht1 := exp_add_one_ne_zero (x.1 0)
  simp only [evalCov_concircular04CovForm, concircular04_apply, finrank_euclideanSpace_fin,
    kulkarniNomizu_apply, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ContinuousLinearMap.toBilinForm_apply, paperScalar_54, paperRiemann04_54_T54comp,
    metric54_kd, T54comp, A54, r01_54, r11_54, k01_54, k11_54, g54d]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [hi, hj, kd_left_zero, kd_right_zero, ↓reduceIte] <;>
    field_simp [ht1] <;> ring

private theorem projective04CovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    projective04CovForm (metric54 U) (lc54 U) =
      coordTensor04 U (T54comp p01_54 p10_54 p11_54) := by
  refine tensor04CovForm_eq_54 U _ _ fun x i j k l ↦ ?_
  have ht1 := exp_add_one_ne_zero (x.1 0)
  simp only [evalCov_projective04CovForm, projective04_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_54_T54comp,
    paperRicci_54_kd, metric54_kd, T54comp, A54, r01_54, r11_54, p01_54, p10_54, p11_54,
    g54d, s54d]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [hi, hj, kd_left_zero, kd_right_zero, ↓reduceIte] <;>
    field_simp [ht1] <;> ring

private theorem covDeriv0k_coordTensor04_54 (U : TopologicalSpace.Opens (Eucl 4))
    (Tcomp : Eucl 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hT : ∀ a b c d : Fin 4, ContDiffOn ℝ ∞ (fun z ↦ Tcomp z a b c d) U.1)
    (x : U) (h i j k l : Fin 4) :
    covDeriv0k (lc54 U) 3 (coordTensor04 U Tcomp) x (coordVec U h x)
        ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      coordDeriv (fun z ↦ Tcomp z i j k l) h x.1 -
        ∑ m : Fin 4,
          (coordChristoffel G54 G54inv x.1 h i m * Tcomp x.1 m j k l +
            coordChristoffel G54 G54inv x.1 h j m * Tcomp x.1 i m k l +
            coordChristoffel G54 G54inv x.1 h k m * Tcomp x.1 i j m l +
            coordChristoffel G54 G54inv x.1 h l m * Tcomp x.1 i j k m) := by
  rw [lc54_def]
  exact covDeriv0k_coordTensor04 U G54 G54inv (contDiffOn_G54 U)
    (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) hT x h i j k l

/-! ### 2. Condition `(B2)` for `R, conh(R), K, P` -/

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

private theorem eq_zero_of_condB2_T54comp (U : TopologicalSpace.Opens (Eucl 4))
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y} (m01 m10 m11 : ℝ → ℝ)
    (hT : T = coordTensor04 U (T54comp m01 m10 m11))
    (hm11 : ∀ x : U, m11 (Real.exp (x.1 0)) ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1} (h : CondB2 T α) : α = 0 := by
  refine oneForm_eq_zero_of_coordVec U α fun x i ↦ ?_
  have hcv := (condB2_iff_coordVec U T α).mp h x
  simp_rw [hT, evalCov_coordTensor04_coordVec] at hcv
  have extract (a b c d e : Fin 4) (hc1 : T54comp m01 m10 m11 x.1 b c d e ≠ 0)
      (hc2 : T54comp m01 m10 m11 x.1 c a d e = 0)
      (hc3 : T54comp m01 m10 m11 x.1 a b d e = 0) :
      evalOneForm α x (coordVec U a x) = 0 := by
    have eq0 := hcv a b c d e
    rw [hc2, hc3, mul_zero, mul_zero, add_zero, add_zero] at eq0
    exact (mul_eq_zero.mp eq0).resolve_right hc1
  have h11 : -(m11 (Real.exp (x.1 0))) ≠ 0 := neg_ne_zero.mpr (hm11 x)
  fin_cases i
  · exact extract 0 1 2 1 2 (by simpa [T54comp, A54, kd] using h11)
      (by simp [T54comp, kd]) (by simp [T54comp, kd])
  · exact extract 1 2 3 2 3 (by simpa [T54comp, A54, kd] using h11)
      (by simp [T54comp, kd]) (by simp [T54comp, kd])
  · exact extract 2 1 3 1 3 (by simpa [T54comp, A54, kd] using h11)
      (by simp [T54comp, kd]) (by simp [T54comp, kd])
  · exact extract 3 1 2 1 2 (by simpa [T54comp, A54, kd] using h11)
      (by simp [T54comp, kd]) (by simp [T54comp, kd])

/-- Condition `(B2)` for `R` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB2_riemann_54 (U : TopologicalSpace.Opens (Eucl 4))
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (paperRiemann04CovForm (metric54 U) (lc54 U)) α) : α = 0 :=
  eq_zero_of_condB2_T54comp U r01_54 r01_54 r11_54 (paperRiemann04CovForm_eq_54 U)
    (fun x ↦ div_ne_zero (pow_ne_zero 2 (Real.exp_ne_zero _))
      (mul_ne_zero (by norm_num) (exp_add_one_ne_zero _))) h

/-- Condition `(B2)` for `conh(R)` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB2_conharmonic_54 (U : TopologicalSpace.Opens (Eucl 4))
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (conharmonic04CovForm (metric54 U) (lc54 U)) α) : α = 0 :=
  eq_zero_of_condB2_T54comp U c01_54 c01_54 c11_54 (conharmonic04CovForm_eq_54 U)
    (fun x ↦ neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (Real.exp_ne_zero _)) (add_pos (Real.exp_pos _) two_pos).ne')
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero _))))) h

/-- Condition `(B2)` for `K` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB2_concircular_54 (U : TopologicalSpace.Opens (Eucl 4))
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (concircular04CovForm (metric54 U) (lc54 U)) α) : α = 0 :=
  eq_zero_of_condB2_T54comp U k01_54 k01_54 k11_54 (concircular04CovForm_eq_54 U)
    (fun x ↦ div_ne_zero (pow_ne_zero 3 (Real.exp_ne_zero _))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero _)))) h

/-- Condition `(B2)` for `P` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB2_projective_54 (U : TopologicalSpace.Opens (Eucl 4))
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB2 (projective04CovForm (metric54 U) (lc54 U)) α) : α = 0 :=
  eq_zero_of_condB2_T54comp U p01_54 p10_54 p11_54 (projective04CovForm_eq_54 U)
    (fun x ↦ div_ne_zero (pow_ne_zero 3 (Real.exp_ne_zero _))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero _)))) h

/-! ### 3. Conditions `(B3)` and `(B1)` for `R, conh(R), K, P` -/

/-- Smooth `1`-form `((3 + e^{x₀}) / (1 + e^{x₀}), 0, 0, 0)` witnessing `(B3)` for `P` and `K`. -/
def alpha54PK (U : TopologicalSpace.Opens (Eucl 4)) : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1 :=
  coordOneForm U
    (fun y i ↦ if i = 0 then (3 + Real.exp (y 0)) / (1 + Real.exp (y 0)) else 0)
    fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact ((contDiff_const.add contDiff_exp0).div (contDiff_const.add contDiff_exp0)
          fun y ↦ one_add_exp_ne_zero (y 0)).contDiffOn
      · simp only [hi, ↓reduceIte]; exact contDiffOn_const

/-- Coordinate evaluation of `alpha54PK U`. -/
@[simp]
theorem evalOneForm_alpha54PK (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i : Fin 4) :
    evalOneForm (alpha54PK U) x (coordVec U i x) =
      if i = 0 then (3 + Real.exp (x.1 0)) / (1 + Real.exp (x.1 0)) else 0 := by
  rw [alpha54PK, evalOneForm_coordOneForm]

private theorem evalOneForm_alpha54PK_kd (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (i : Fin 4) :
    evalOneForm (alpha54PK U) x (coordVec U i x) =
      ((3 + Real.exp (x.1 0)) / (1 + Real.exp (x.1 0))) * kd i 0 := by
  rw [evalOneForm_alpha54PK]; by_cases h : i = 0 <;> simp [kd, h]

/-- Smooth `1`-form `(-e^{x₀}(3 + e^{x₀}) / (2 + 3e^{x₀} + e^{2x₀}), 0, 0, 0)` witnessing `(B3)`
for `conh(R)`. -/
def alpha54Conh (U : TopologicalSpace.Opens (Eucl 4)) : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1 :=
  coordOneForm U
    (fun y i ↦
      if i = 0 then
        -(Real.exp (y 0) * (3 + Real.exp (y 0)) /
          (2 + 3 * Real.exp (y 0) + Real.exp (2 * y 0)))
      else 0)
    fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact (((contDiff_exp0.mul (contDiff_const.add contDiff_exp0)).div
          ((contDiff_const.add (contDiff_const.mul contDiff_exp0)).add contDiff_exp2_0)
          fun y ↦ (add_pos (add_pos (by norm_num) (mul_pos (by norm_num) (Real.exp_pos _)))
            (Real.exp_pos _)).ne').neg).contDiffOn
      · simp only [hi, ↓reduceIte]; exact contDiffOn_const

/-- Coordinate evaluation of `alpha54Conh U`. -/
@[simp]
theorem evalOneForm_alpha54Conh (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i : Fin 4) :
    evalOneForm (alpha54Conh U) x (coordVec U i x) =
      if i = 0 then
        -(Real.exp (x.1 0) * (3 + Real.exp (x.1 0)) /
          (2 + 3 * Real.exp (x.1 0) + Real.exp (2 * x.1 0)))
      else 0 := by
  rw [alpha54Conh, evalOneForm_coordOneForm]

private theorem evalOneForm_alpha54Conh_kd (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (i : Fin 4) :
    evalOneForm (alpha54Conh U) x (coordVec U i x) =
      -(Real.exp (x.1 0) * (3 + Real.exp (x.1 0)) /
        ((1 + Real.exp (x.1 0)) * (2 + Real.exp (x.1 0)))) * kd i 0 := by
  rw [evalOneForm_alpha54Conh, show Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 by
    rw [two_mul, Real.exp_add, sq]]
  have hden : 2 + 3 * Real.exp (x.1 0) + Real.exp (x.1 0) ^ 2 =
      (1 + Real.exp (x.1 0)) * (2 + Real.exp (x.1 0)) := by ring
  rw [hden]; by_cases h : i = 0 <;> simp [kd, h]

private def E01_54 (i j k l : Fin 4) : ℝ :=
  kd i 0 * (1 - kd j 0) * kd i l * kd j k - kd j 0 * (1 - kd i 0) * kd i k * kd j l

private def E10_54 (i j k l : Fin 4) : ℝ :=
  (1 - kd i 0) * kd j 0 * kd i l * kd j k - (1 - kd j 0) * kd i 0 * kd i k * kd j l

private def E11_54 (i j k l : Fin 4) : ℝ :=
  (1 - kd i 0) * (1 - kd j 0) * (kd i l * kd j k - kd i k * kd j l)

private def christSum54c (c : ℝ) (h a : Fin 4) (F : Fin 4 → ℝ) : ℝ :=
  c * (2 * kd h 0 * kd a 0 - kd h a) * F 0 +
    (1 / 2 : ℝ) * (kd h 0 * (F a - kd a 0 * F 0) + kd a 0 * (F h - kd h 0 * F 0))

private def gammaSum54c (c : ℝ) (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h i j k l : Fin 4) : ℝ :=
  christSum54c c h i (fun m ↦ E m j k l) + christSum54c c h j (fun m ↦ E i m k l) +
    christSum54c c h k (fun m ↦ E i j m l) + christSum54c c h l (fun m ↦ E i j k m)

private def cycDeriv54 (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (h i j k l : Fin 4) : ℝ :=
  E i j k l * kd h 0 + E j h k l * kd i 0 + E h i k l * kd j 0

private def cycGamma54c (c : ℝ) (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h i j k l : Fin 4) : ℝ :=
  gammaSum54c c E h i j k l + gammaSum54c c E i j h k l + gammaSum54c c E j h i k l

private theorem cycDeriv_E01_54 (h i j k l : Fin 4) :
    cycDeriv54 E01_54 h i j k l = 0 := by
  simp only [cycDeriv54, E01_54]
  by_cases hh : h = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0
  all_goals simp only [hh, hi, hj, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals ring

private theorem cycDeriv_E10_54 (h i j k l : Fin 4) :
    cycDeriv54 E10_54 h i j k l = 0 := by
  simp only [cycDeriv54, E10_54]
  by_cases hh : h = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0
  all_goals simp only [hh, hi, hj, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals ring

private theorem cycGamma_E01_54 (c : ℝ) (h i j k l : Fin 4) :
    cycGamma54c c E01_54 h i j k l = c * cycDeriv54 E11_54 h i j k l := by
  simp only [cycGamma54c, gammaSum54c, christSum54c, cycDeriv54, E01_54, E11_54]
  rw [kd_symm i h, kd_symm j h, kd_symm j i]
  by_cases hh : h = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    by_cases hk : k = 0 <;> by_cases hl : l = 0
  all_goals simp only [hh, hi, hj, hk, hl, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals ring

private theorem gammaSum54c_swap (c : ℝ) (E₁ E₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hE : ∀ a b u v, E₁ a b u v = -E₂ a b v u) (h i j k l : Fin 4) :
    gammaSum54c c E₁ h i j k l = -gammaSum54c c E₂ h i j l k := by
  simp only [gammaSum54c, christSum54c, hE]; ring

private theorem cycGamma_E10_54 (c : ℝ) (h i j k l : Fin 4) :
    cycGamma54c c E10_54 h i j k l = c * cycDeriv54 E11_54 h i j k l := by
  have hE10 (a b u v : Fin 4) : E10_54 a b u v = -E01_54 a b v u := by
    simp only [E10_54, E01_54]; ring
  have h1 := cycGamma_E01_54 c h i j l k
  simp only [cycGamma54c, gammaSum54c_swap c E10_54 E01_54 hE10, cycDeriv54, E11_54] at h1 ⊢
  linear_combination -h1

private theorem cycGamma_E11_54 (c : ℝ) (h i j k l : Fin 4) :
    cycGamma54c c E11_54 h i j k l = cycDeriv54 E11_54 h i j k l := by
  simp only [cycGamma54c, gammaSum54c, christSum54c, cycDeriv54, E11_54]
  rw [kd_symm i h, kd_symm j h, kd_symm j i]
  by_cases hh : h = 0 <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    by_cases hk : k = 0 <;> by_cases hl : l = 0
  all_goals simp only [hh, hi, hj, hk, hl, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals ring

private def T54alg (m01 m10 m11 : ℝ) (i j k l : Fin 4) : ℝ :=
  A54 m01 m10 m11 i j * kd i l * kd j k - A54 m01 m10 m11 j i * kd i k * kd j l

private def covDeriv54alg (t m01 m10 m11 dm01 dm10 dm11 : ℝ) (h i j k l : Fin 4) : ℝ :=
  (A54 dm01 dm10 dm11 i j * kd i l * kd j k -
      A54 dm01 dm10 dm11 j i * kd i k * kd j l) * kd h 0 -
    (christSum54c (t / (2 * (t + 1))) h i (fun m ↦ T54alg m01 m10 m11 m j k l) +
      christSum54c (t / (2 * (t + 1))) h j (fun m ↦ T54alg m01 m10 m11 i m k l) +
      christSum54c (t / (2 * (t + 1))) h k (fun m ↦ T54alg m01 m10 m11 i j m l) +
      christSum54c (t / (2 * (t + 1))) h l (fun m ↦ T54alg m01 m10 m11 i j k m))

private theorem condB3_T54comp_alg (t m01 m10 m11 dm01 dm10 dm11 α₀ : ℝ)
    (hode : dm11 - m11 - (t / (2 * (t + 1))) * (m01 + m10) = α₀ * m11)
    (h i j k l : Fin 4) :
    covDeriv54alg t m01 m10 m11 dm01 dm10 dm11 h i j k l +
        covDeriv54alg t m01 m10 m11 dm01 dm10 dm11 i j h k l +
        covDeriv54alg t m01 m10 m11 dm01 dm10 dm11 j h i k l =
      α₀ * kd h 0 * T54alg m01 m10 m11 i j k l +
        α₀ * kd i 0 * T54alg m01 m10 m11 j h k l +
        α₀ * kd j 0 * T54alg m01 m10 m11 h i k l := by
  have hcov (a b c d e : Fin 4) :
      covDeriv54alg t m01 m10 m11 dm01 dm10 dm11 a b c d e =
        (dm01 * E01_54 b c d e + dm10 * E10_54 b c d e + dm11 * E11_54 b c d e) * kd a 0 -
          (m01 * gammaSum54c (t / (2 * (t + 1))) E01_54 a b c d e +
           m10 * gammaSum54c (t / (2 * (t + 1))) E10_54 a b c d e +
           m11 * gammaSum54c (t / (2 * (t + 1))) E11_54 a b c d e) := by
    simp only [covDeriv54alg, gammaSum54c, christSum54c, T54alg, A54, E01_54, E10_54, E11_54]
    ring
  have hT (b c d e : Fin 4) :
      T54alg m01 m10 m11 b c d e =
        m01 * E01_54 b c d e + m10 * E10_54 b c d e + m11 * E11_54 b c d e := by
    simp only [T54alg, A54, E01_54, E10_54, E11_54]; ring
  rw [hcov h i j k l, hcov i j h k l, hcov j h i k l, hT i j k l, hT j h k l, hT h i k l]
  have hd01 := cycDeriv_E01_54 h i j k l
  have hd10 := cycDeriv_E10_54 h i j k l
  have hg01 := cycGamma_E01_54 (t / (2 * (t + 1))) h i j k l
  have hg10 := cycGamma_E10_54 (t / (2 * (t + 1))) h i j k l
  have hg11 := cycGamma_E11_54 (t / (2 * (t + 1))) h i j k l
  simp only [cycDeriv54, cycGamma54c] at hd01 hd10 hg01 hg10 hg11
  have hdm : dm11 = α₀ * m11 + m11 + (t / (2 * (t + 1))) * (m01 + m10) := by linarith
  rw [hdm]
  linear_combination dm01 * hd01 + dm10 * hd10 - m01 * hg01 - m10 * hg10 - m11 * hg11 -
    α₀ * m01 * hd01 - α₀ * m10 * hd10

private theorem condB3_T54comp_of_ode (U : TopologicalSpace.Opens (Eucl 4))
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y} {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (m01 m10 m11 dm11 α₀ : ℝ → ℝ)
    (hm01 : ContDiff ℝ ∞ (fun s ↦ m01 (Real.exp s)))
    (hm10 : ContDiff ℝ ∞ (fun s ↦ m10 (Real.exp s)))
    (hm11 : ContDiff ℝ ∞ (fun s ↦ m11 (Real.exp s)))
    (hd11 : ∀ s : ℝ, HasDerivAt (fun u ↦ m11 (Real.exp u)) (dm11 (Real.exp s)) s)
    (hT : T = coordTensor04 U (T54comp m01 m10 m11))
    (hα : ∀ (x : U) (a : Fin 4),
      evalOneForm α x (coordVec U a x) = α₀ (Real.exp (x.1 0)) * kd a 0)
    (hode : ∀ t : ℝ, 0 < t →
      dm11 t - m11 t - (t / (2 * (t + 1))) * (m01 t + m10 t) = α₀ t * m11 t) :
    CondB3 (lc54 U) T α := by
  rw [condB3_iff_coordVec]; intro x h i j k l
  have hcd := contDiffOn_T54comp U m01 m10 m11 hm01 hm10 hm11
  rw [hT, covDeriv0k_coordTensor04_54 U _ hcd, covDeriv0k_coordTensor04_54 U _ hcd,
    covDeriv0k_coordTensor04_54 U _ hcd, evalCov_coordTensor04_coordVec,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec]
  have hd01 := (hm01.differentiable (by simp) (x.1 0)).hasDerivAt
  have hd10 := (hm10.differentiable (by simp) (x.1 0)).hasDerivAt
  simp only [Finset.sum_add_distrib, sum_christoffel54_mul,
    coordDeriv_T54comp hd01 hd10 (hd11 (x.1 0)), hα]
  exact condB3_T54comp_alg (Real.exp (x.1 0)) (m01 (Real.exp (x.1 0)))
    (m10 (Real.exp (x.1 0))) (m11 (Real.exp (x.1 0))) _ _ (dm11 (Real.exp (x.1 0)))
    (α₀ (Real.exp (x.1 0))) (hode (Real.exp (x.1 0)) (Real.exp_pos _)) h i j k l

/-- Condition `(B3)` holds globally for `conh(R)` with `alpha54Conh U`. -/
theorem condB3_conharmonic_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CondB3 (lc54 U) (conharmonic04CovForm (metric54 U) (lc54 U)) (alpha54Conh U) := by
  have hm01 : ContDiff ℝ ∞ (fun s ↦ c01_54 (Real.exp s)) :=
    (Real.contDiff_exp.mul (Real.contDiff_exp.add contDiff_const)).div
      (contDiff_const.mul (Real.contDiff_exp.add contDiff_const))
      (fun s ↦ mul_ne_zero (by norm_num) (exp_add_one_ne_zero s)) |>.neg
  have hm11 : ContDiff ℝ ∞ (fun s ↦ c11_54 (Real.exp s)) :=
    ((Real.contDiff_exp.pow 2).mul (Real.contDiff_exp.add contDiff_const)).div
      (contDiff_const.mul ((Real.contDiff_exp.add contDiff_const).pow 2))
      (fun s ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero s))) |>.neg
  have hd11 (s : ℝ) : HasDerivAt (fun u ↦ c11_54 (Real.exp u))
      (-(Real.exp s ^ 2 * (Real.exp s ^ 2 + 3 * Real.exp s + 4) /
        (4 * (Real.exp s + 1) ^ 3))) s := by
    have ht1 := exp_add_one_ne_zero s
    have hnum := ((Real.hasDerivAt_exp s).pow 2).mul ((Real.hasDerivAt_exp s).add_const 2)
    have hden := (((Real.hasDerivAt_exp s).add_const 1).pow 2).const_mul 4
    refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))).neg.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]; field_simp [ht1]; ring
  refine condB3_T54comp_of_ode U c01_54 c01_54 c11_54
    (fun t ↦ -(t ^ 2 * (t ^ 2 + 3 * t + 4) / (4 * (t + 1) ^ 3)))
    (fun t ↦ -(t * (3 + t) / ((1 + t) * (2 + t)))) hm01 hm01 hm11 hd11
    (conharmonic04CovForm_eq_54 U) (evalOneForm_alpha54Conh_kd U) fun t ht ↦ ?_
  have ht1 : t + 1 ≠ 0 := (add_pos ht one_pos).ne'
  have ht1' : 1 + t ≠ 0 := by linarith
  have ht2 : 2 + t ≠ 0 := (add_pos two_pos ht).ne'
  simp only [c01_54, c11_54]; field_simp [ht1, ht1', ht2]; ring

/-- Condition `(B3)` holds globally for `K` with `alpha54PK U` (`+(3 + e^{x₀}) / (1 + e^{x₀})`). -/
theorem condB3_concircular_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CondB3 (lc54 U) (concircular04CovForm (metric54 U) (lc54 U)) (alpha54PK U) := by
  have hm01 : ContDiff ℝ ∞ (fun s ↦ k01_54 (Real.exp s)) :=
    (Real.contDiff_exp.pow 2).div
      (contDiff_const.mul (Real.contDiff_exp.add contDiff_const))
      (fun s ↦ mul_ne_zero (by norm_num) (exp_add_one_ne_zero s)) |>.neg
  have hm11 : ContDiff ℝ ∞ (fun s ↦ k11_54 (Real.exp s)) :=
    (Real.contDiff_exp.pow 3).div
      (contDiff_const.mul ((Real.contDiff_exp.add contDiff_const).pow 2))
      (fun s ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero s)))
  have hd11 (s : ℝ) : HasDerivAt (fun u ↦ k11_54 (Real.exp u))
      (Real.exp s ^ 3 * (Real.exp s + 3) / (8 * (Real.exp s + 1) ^ 3)) s := by
    have ht1 := exp_add_one_ne_zero s
    have hnum := (Real.hasDerivAt_exp s).pow 3
    have hden := (((Real.hasDerivAt_exp s).add_const 1).pow 2).const_mul 8
    refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))).congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp [ht1]; ring
  refine condB3_T54comp_of_ode U k01_54 k01_54 k11_54
    (fun t ↦ t ^ 3 * (t + 3) / (8 * (t + 1) ^ 3)) (fun t ↦ (3 + t) / (1 + t))
    hm01 hm01 hm11 hd11 (concircular04CovForm_eq_54 U) (evalOneForm_alpha54PK_kd U)
    fun t ht ↦ ?_
  have ht1 : t + 1 ≠ 0 := (add_pos ht one_pos).ne'
  have ht1' : 1 + t ≠ 0 := by linarith
  simp only [k01_54, k11_54]; field_simp [ht1, ht1']; ring

/-- Condition `(B3)` holds globally for `P` with `alpha54PK U` (`+(3 + e^{x₀}) / (1 + e^{x₀})`). -/
theorem condB3_projective_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CondB3 (lc54 U) (projective04CovForm (metric54 U) (lc54 U)) (alpha54PK U) := by
  have hm01 : ContDiff ℝ ∞ (fun s ↦ p01_54 (Real.exp s)) :=
    (Real.contDiff_exp.pow 2).div
      (contDiff_const.mul (Real.contDiff_exp.add contDiff_const))
      (fun s ↦ mul_ne_zero (by norm_num) (exp_add_one_ne_zero s)) |>.neg
  have hm10 : ContDiff ℝ ∞ (fun s ↦ p10_54 (Real.exp s)) := contDiff_const
  have hm11 : ContDiff ℝ ∞ (fun s ↦ p11_54 (Real.exp s)) :=
    (Real.contDiff_exp.pow 3).div
      (contDiff_const.mul ((Real.contDiff_exp.add contDiff_const).pow 2))
      (fun s ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero s)))
  have hd11 (s : ℝ) : HasDerivAt (fun u ↦ p11_54 (Real.exp u))
      (Real.exp s ^ 3 * (Real.exp s + 3) / (12 * (Real.exp s + 1) ^ 3)) s := by
    have ht1 := exp_add_one_ne_zero s
    have hnum := (Real.hasDerivAt_exp s).pow 3
    have hden := (((Real.hasDerivAt_exp s).add_const 1).pow 2).const_mul 12
    refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))).congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp [ht1]; ring
  refine condB3_T54comp_of_ode U p01_54 p10_54 p11_54
    (fun t ↦ t ^ 3 * (t + 3) / (12 * (t + 1) ^ 3)) (fun t ↦ (3 + t) / (1 + t))
    hm01 hm10 hm11 hd11 (projective04CovForm_eq_54 U) (evalOneForm_alpha54PK_kd U)
    fun t ht ↦ ?_
  have ht1 : t + 1 ≠ 0 := (add_pos ht one_pos).ne'
  have ht1' : 1 + t ≠ 0 := by linarith
  simp only [p01_54, p10_54, p11_54]; field_simp [ht1, ht1']; ring

/-- Condition `(B1)` holds for `R` on `U`. -/
theorem condB1_riemann_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CondB1 (lc54 U) (paperRiemann04CovForm (metric54 U) (lc54 U)) := by
  have hprop := (isProperGenCurvTensor_iff (lc54 U) (metric54 U)
    (paperRiemann (lc54 U))).mp (isProperGenCurvTensor_paperRiemann (metric54 U) (lc54 U)
      (isLeviCivitaConnection_lc54 U))
  have heq : (fun x : U ↦ mlToCovForm 3 (lower13 (metric54 U) (paperRiemann (lc54 U)) x)) =
      paperRiemann04CovForm (metric54 U) (lc54 U) := by
    funext x; refine covForm_ext 𝓘(ℝ, Eucl 4) U 3 fun w ↦ ?_
    rw [evalCov_mlToCovForm, evalCov_paperRiemann04CovForm, lower13_apply, paperRiemann04_apply]
  rw [← heq]
  exact hprop.2

private theorem not_condB1_of_condB3_54 (U : TopologicalSpace.Opens (Eucl 4)) (hU : U.1.Nonempty)
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 4) U 3 y} {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (hB3 : CondB3 (lc54 U) T α)
    (h0 : ∀ x : U, evalOneForm α x (coordVec U 0 x) *
      evalCov 𝓘(ℝ, Eucl 4) U 3 (T x)
        ![coordVec U 1 x, coordVec U 2 x, coordVec U 1 x, coordVec U 2 x] ≠ 0)
    (h1 : ∀ x : U, evalOneForm α x (coordVec U 1 x) = 0)
    (h2 : ∀ x : U, evalOneForm α x (coordVec U 2 x) = 0) :
    ¬ CondB1 (lc54 U) T := by
  intro hB1
  rcases hU with ⟨x₀, hx₀⟩
  let x : U := ⟨x₀, hx₀⟩
  have hb1 := (condB1_iff (lc54 U) T).mp hB1 x
    (coordVec U 0 x) (coordVec U 1 x) (coordVec U 2 x) (coordVec U 1 x) (coordVec U 2 x)
  have hb3 := (condB3_iff (lc54 U) T α).mp hB3 x
    (coordVec U 0 x) (coordVec U 1 x) (coordVec U 2 x) (coordVec U 1 x) (coordVec U 2 x)
  rw [hb1, h1 x, h2 x, zero_mul, zero_mul, add_zero, add_zero] at hb3
  exact h0 x hb3.symm

/-- On any nonempty open set `U`, condition `(B1)` fails for `conh(R)`. -/
theorem not_condB1_conharmonic_54 (U : TopologicalSpace.Opens (Eucl 4)) (hU : U.1.Nonempty) :
    ¬ CondB1 (lc54 U) (conharmonic04CovForm (metric54 U) (lc54 U)) := by
  refine not_condB1_of_condB3_54 U hU (condB3_conharmonic_54 U) (fun x ↦ ?_)
    (fun x ↦ by simp) (fun x ↦ by simp)
  rw [conharmonic04CovForm_eq_54, evalCov_coordTensor04_coordVec, evalOneForm_alpha54Conh_kd]
  simp only [T54comp, A54, c11_54, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    sub_zero, zero_add, zero_sub, neg_neg]
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)

/-- On any nonempty open set `U`, condition `(B1)` fails for `K`. -/
theorem not_condB1_concircular_54 (U : TopologicalSpace.Opens (Eucl 4)) (hU : U.1.Nonempty) :
    ¬ CondB1 (lc54 U) (concircular04CovForm (metric54 U) (lc54 U)) := by
  refine not_condB1_of_condB3_54 U hU (condB3_concircular_54 U) (fun x ↦ ?_)
    (fun x ↦ by simp) (fun x ↦ by simp)
  rw [concircular04CovForm_eq_54, evalCov_coordTensor04_coordVec, evalOneForm_alpha54PK_kd]
  simp only [T54comp, A54, k11_54, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    sub_zero, zero_add, zero_sub]
  exact mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))

/-- On any nonempty open set `U`, condition `(B1)` fails for `P`. -/
theorem not_condB1_projective_54 (U : TopologicalSpace.Opens (Eucl 4)) (hU : U.1.Nonempty) :
    ¬ CondB1 (lc54 U) (projective04CovForm (metric54 U) (lc54 U)) := by
  refine not_condB1_of_condB3_54 U hU (condB3_projective_54 U) (fun x ↦ ?_)
    (fun x ↦ by simp) (fun x ↦ by simp)
  rw [projective04CovForm_eq_54, evalCov_coordTensor04_coordVec, evalOneForm_alpha54PK_kd]
  simp only [T54comp, A54, p11_54, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    sub_zero, zero_add, zero_sub]
  exact mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))

/-- Condition `(B3)` for `R` forces `α = 0` on `U`. -/
theorem eq_zero_of_condB3_riemann_54 (U : TopologicalSpace.Opens (Eucl 4))
    {α : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1}
    (h : CondB3 (lc54 U) (paperRiemann04CovForm (metric54 U) (lc54 U)) α) : α = 0 := by
  refine eq_zero_of_condB2_riemann_54 U ((condB2_iff _ _).mpr fun x u v w y z ↦ ?_)
  have h1 := (condB1_iff (lc54 U) (paperRiemann04CovForm (metric54 U) (lc54 U))).mp
    (condB1_riemann_54 U) x u v w y z
  have h3 := (condB3_iff (lc54 U) (paperRiemann04CovForm (metric54 U) (lc54 U)) α).mp
    h x u v w y z
  linarith

/-! ### 4. Condition `(B4)` for `S` and Non-Generalized-Curvature Property of `P` -/

private def S54comp (z : Eucl 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k ↦ s54d (Real.exp (z 0)) j * kd j k

private theorem contDiffOn_s54d (U : TopologicalSpace.Opens (Eucl 4)) (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : Eucl 4 ↦ s54d (Real.exp (z 0)) a) U.1 := by
  have h1 : ContDiff ℝ ∞ (fun z : Eucl 4 ↦ 3 / (4 * (Real.exp (z 0) + 1))) :=
    contDiff_const.div (contDiff_const.mul (contDiff_exp0.add contDiff_const))
      fun z ↦ mul_ne_zero (by norm_num) (exp_add_one_ne_zero (z 0))
  have h2 : ContDiff ℝ ∞
      (fun z : Eucl 4 ↦ Real.exp (z 0) * (2 * Real.exp (z 0) + 3) /
        (4 * (Real.exp (z 0) + 1) ^ 2)) :=
    (contDiff_exp0.mul ((contDiff_const.mul contDiff_exp0).add contDiff_const)).div
      (contDiff_const.mul ((contDiff_exp0.add contDiff_const).pow 2))
      fun z ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (exp_add_one_ne_zero (z 0)))
  have hfun : (fun z : Eucl 4 ↦ s54d (Real.exp (z 0)) a) =
      fun z ↦ kd a 0 * (3 / (4 * (Real.exp (z 0) + 1))) +
        (1 - kd a 0) * (Real.exp (z 0) * (2 * Real.exp (z 0) + 3) /
          (4 * (Real.exp (z 0) + 1) ^ 2)) := rfl
  rw [hfun]
  exact ((contDiff_const.mul h1).add (contDiff_const.mul h2)).contDiffOn

private theorem contDiffOn_S54comp (U : TopologicalSpace.Opens (Eucl 4)) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z ↦ S54comp z a b) U.1 :=
  (contDiffOn_s54d U a).mul contDiffOn_const

private theorem coordDeriv_S54comp (x : Eucl 4) (h a b : Fin 4) :
    coordDeriv (fun z ↦ S54comp z a b) h x =
      (kd a 0 * (-(3 * Real.exp (x 0) / (4 * (Real.exp (x 0) + 1) ^ 2))) +
        (1 - kd a 0) *
          (Real.exp (x 0) * (Real.exp (x 0) + 3) / (4 * (Real.exp (x 0) + 1) ^ 3))) *
        kd a b * kd h 0 := by
  have ht1 := exp_add_one_ne_zero (x 0)
  have hd1 : HasDerivAt (fun s ↦ 3 / (4 * (Real.exp s + 1)))
      (-(3 * Real.exp (x 0) / (4 * (Real.exp (x 0) + 1) ^ 2))) (x 0) := by
    refine ((hasDerivAt_const (x 0) (3 : ℝ)).div
      (((Real.hasDerivAt_exp (x 0)).add_const 1).const_mul 4)
      (mul_ne_zero (by norm_num) ht1)).congr_deriv ?_
    field_simp [ht1]; ring
  have hd2 : HasDerivAt
      (fun s ↦ Real.exp s * (2 * Real.exp s + 3) / (4 * (Real.exp s + 1) ^ 2))
      (Real.exp (x 0) * (Real.exp (x 0) + 3) / (4 * (Real.exp (x 0) + 1) ^ 3)) (x 0) := by
    have hnum := (Real.hasDerivAt_exp (x 0)).mul
      (((Real.hasDerivAt_exp (x 0)).const_mul 2).add_const 3)
    have hden := (((Real.hasDerivAt_exp (x 0)).add_const 1).pow 2).const_mul 4
    refine (hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht1))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]; field_simp [ht1]; ring
  exact coordDeriv_comp_coord0 (h := fun s ↦ s54d (Real.exp s) a * kd a b) rfl
    (((hd1.const_mul (kd a 0)).add (hd2.const_mul (1 - kd a 0))).mul_const _) h

/-- Smooth `1`-form `(-e^{x₀}(e^{x₀} + 3) / (5e^{x₀} + 2e^{2x₀} + 3), 0, 0, 0)` witnessing
`(B4)` for `S`. -/
def alpha54Ricci (U : TopologicalSpace.Opens (Eucl 4)) : SmoothForm 𝓘(ℝ, Eucl 4) U ℝ 1 :=
  coordOneForm U
    (fun y i ↦
      if i = 0 then
        -(Real.exp (y 0) * (Real.exp (y 0) + 3) /
          (5 * Real.exp (y 0) + 2 * Real.exp (2 * y 0) + 3))
      else 0)
    fun i ↦ by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact (((contDiff_exp0.mul (contDiff_exp0.add contDiff_const)).div
          (((contDiff_const.mul contDiff_exp0).add
            (contDiff_const.mul contDiff_exp2_0)).add contDiff_const)
          fun y ↦ (add_pos (add_pos (mul_pos (by norm_num) (Real.exp_pos _))
            (mul_pos two_pos (Real.exp_pos _))) (by norm_num)).ne').neg).contDiffOn
      · simp only [hi, ↓reduceIte]; exact contDiffOn_const

/-- Coordinate evaluation of `alpha54Ricci U`. -/
@[simp]
theorem evalOneForm_alpha54Ricci (U : TopologicalSpace.Opens (Eucl 4)) (x : U) (i : Fin 4) :
    evalOneForm (alpha54Ricci U) x (coordVec U i x) =
      if i = 0 then
        -(Real.exp (x.1 0) * (Real.exp (x.1 0) + 3) /
          (5 * Real.exp (x.1 0) + 2 * Real.exp (2 * x.1 0) + 3))
      else 0 := by
  rw [alpha54Ricci, evalOneForm_coordOneForm]

private theorem evalOneForm_alpha54Ricci_kd (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (i : Fin 4) :
    evalOneForm (alpha54Ricci U) x (coordVec U i x) =
      -(Real.exp (x.1 0) * (Real.exp (x.1 0) + 3) /
        ((Real.exp (x.1 0) + 1) * (2 * Real.exp (x.1 0) + 3))) * kd i 0 := by
  rw [evalOneForm_alpha54Ricci, show Real.exp (2 * x.1 0) = Real.exp (x.1 0) ^ 2 by
    rw [two_mul, Real.exp_add, sq]]
  have hden : 5 * Real.exp (x.1 0) + 2 * Real.exp (x.1 0) ^ 2 + 3 =
      (Real.exp (x.1 0) + 1) * (2 * Real.exp (x.1 0) + 3) := by ring
  rw [hden]; by_cases h : i = 0 <;> simp [kd, h]

private theorem paperRicciCovForm_eq_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    paperRicciCovForm (lc54 U) = coordBilin U S54comp := by
  funext x; refine covForm_ext_coordVec U 1 fun idx ↦ ?_
  have h1 : (fun s : Fin 2 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x] := by ext s; fin_cases s <;> rfl
  simp only [h1, evalCov_paperRicciCovForm, evalCov_coordBilin_coordVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, paperRicci_54_kd, S54comp]

private theorem covDeriv0k_paperRicci_54 (U : TopologicalSpace.Opens (Eucl 4))
    (x : U) (h a b : Fin 4) :
    covDeriv0k (lc54 U) 1 (paperRicciCovForm (lc54 U)) x (coordVec U h x)
        ![coordVec U a x, coordVec U b x] =
      coordDeriv (fun z ↦ S54comp z a b) h x.1 -
        ∑ m : Fin 4,
          (coordChristoffel G54 G54inv x.1 h a m * S54comp x.1 m b +
            coordChristoffel G54 G54inv x.1 h b m * S54comp x.1 a m) := by
  rw [paperRicciCovForm_eq_54, lc54_def]
  exact covDeriv0k_coordBilin U G54 G54inv (contDiffOn_G54 U)
    (fun y _ ↦ isSymm_G54 y) (fun y _ ↦ mul_G54_G54inv y) (contDiffOn_S54comp U) x h a b

/-- Condition `(B4)` holds globally for `S` with `alpha54Ricci U`. -/
theorem condB4_ricci_54 (U : TopologicalSpace.Opens (Eucl 4)) :
    CondB4 (lc54 U) (paperRicciCovForm (lc54 U)) (alpha54Ricci U) := by
  rw [condB4_iff_coordVec]; intro x i k l
  rw [covDeriv0k_paperRicci_54, covDeriv0k_paperRicci_54,
    evalCov_paperRicciCovForm, evalCov_paperRicciCovForm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, paperRicci_54_kd,
    Finset.sum_add_distrib, sum_christoffel54_mul, coordDeriv_S54comp,
    evalOneForm_alpha54Ricci_kd]
  simp_rw [S54comp, s54d]
  have ht1 := exp_add_one_ne_zero (x.1 0)
  have h2t3 : 2 * Real.exp (x.1 0) + 3 ≠ 0 :=
    (add_pos (mul_pos two_pos (Real.exp_pos _)) (by norm_num)).ne'
  field_simp [ht1, h2t3]
  by_cases hi : i = 0 <;> by_cases hk : k = 0 <;> by_cases hl : l = 0
  all_goals simp only [hi, hk, hl, kd_left_zero, kd_right_zero, ↓reduceIte]
  all_goals (try rw [kd_symm k i]); ring

/-- On any nonempty open set `U`, the Weyl projective curvature tensor `projective13 (lc54 U)`
is not a generalized curvature tensor (`main.tex` line 148): `P_{0110} ≠ P_{1001}`. -/
theorem not_isGenCurvTensor_projective13_54 (U : TopologicalSpace.Opens (Eucl 4))
    (hU : U.1.Nonempty) :
    ¬ IsGenCurvTensor (metric54 U) (projective13 (lc54 U)) := by
  intro hGCT
  rcases hU with ⟨x₀, hx₀⟩
  let x : U := ⟨x₀, hx₀⟩
  have hswap := ((isGenCurvTensor_iff (metric54 U) (projective13 (lc54 U))).mp hGCT x
    (coordVec U 0 x) (coordVec U 1 x) (coordVec U 1 x) (coordVec U 0 x)).2.2
  have hP (a b c d : Fin 4) :
      metric54 U x (projective13 (lc54 U) x (coordVec U a x) (coordVec U b x) (coordVec U c x))
        (coordVec U d x) = T54comp p01_54 p10_54 p11_54 x.1 a b c d := by
    have hlow := lower13_apply (metric54 U) (projective13 (lc54 U)) x
      ![coordVec U a x, coordVec U b x, coordVec U c x, coordVec U d x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] at hlow
    rw [← hlow, lower13_projective13, ← evalCov_projective04CovForm, projective04CovForm_eq_54,
      evalCov_coordTensor04_coordVec]
  rw [hP 0 1 1 0, hP 1 0 0 1] at hswap
  simp only [T54comp, A54, p01_54, p10_54, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, sub_zero, add_zero] at hswap
  have hneg : -(Real.exp (x.1 0) ^ 2 / (6 * (Real.exp (x.1 0) + 1))) < 0 :=
    neg_lt_zero.mpr (div_pos (pow_pos (Real.exp_pos _) 2)
      (mul_pos (by norm_num) (exp_add_one_pos _)))
  linarith

end Papers.arxiv_1405_2181
