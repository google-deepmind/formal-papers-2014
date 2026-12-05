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

public import Papers.arxiv_1405_2181.Example51
public import Papers.arxiv_1405_2181.CoordFrames

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_1405_2181.WeakSymmetry

/-!
# Example 5.1 Curvature Decompositions, Gen. Roter Type, and `(B1)–(B4)` (`arXiv:1405.2181v1`)

Completes Example 5.1 (`main.tex`, lines 641–659 and 706–717) on
`U₅ = ℝ⁵` under standard Lean axioms:

- Kulkarni–Nomizu decompositions `paperRiemann04_eq_ricci_combo_51` and
  `kulkarniNomizu_ricciSq_ricciSq_51`;
- Weyl pseudosymmetry `weylCurvatureAct_eq_51` (`C · C = -(1/24) e^{-x⁰} Q(g, C)`) and
  `isPseudosymmetricWeyl_51`;
- Curvature difference `curvatureActML_sub_ricciTachibana_51` (`R · R - Q(S, R)`);
- Failure of Roter type (`not_isRoterType_51`) and generalized Roter type (`genRoter_identity_51`,
  `isGenRoterType_51_of_contMDiff`, `isGenRoterType_51`);
- Exact status of `(B1)–(B4)` for `R, C, P, K, conh(R), S` (`condB1_riemann_51`,
  `not_condB1_*_51`, `eq_zero_of_condB2_*_51`, `eq_zero_of_condB3_riemann_51`,
  `not_condB3_*_51`, `condB4_ricci_51`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndo_apply)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Component Algebra and Kulkarni–Nomizu Decompositions -/

private def kd (a b : Fin 5) : ℝ := if a = b then 1 else 0

private theorem kd_symm (a b : Fin 5) : kd a b = kd b a := by simp only [kd, eq_comm]

@[simp] private theorem kd_self (a : Fin 5) : kd a a = 1 := by simp [kd]

private theorem kd_idem (a b : Fin 5) : kd a b * kd a b = kd a b := by
  by_cases h : a = b <;> simp [kd, h]

private theorem kd_ne_mul {a b : Fin 5} (h : a ≠ b) (c : Fin 5) : kd a c * kd b c = 0 := by
  by_cases ha : a = c
  · subst ha; simp [kd, h.symm]
  · simp [kd, ha]

private theorem kd_mul_left (a b : Fin 5) (f : Fin 5 → ℝ) :
    kd a b * f a = kd a b * f b := by by_cases h : a = b <;> simp [kd, h]

private theorem kd_mul_right (a b : Fin 5) (f : Fin 5 → ℝ) :
    kd a b * f b = kd a b * f a := by by_cases h : a = b <;> simp [kd, h]

private theorem coordProj_coordVec_kd (x : U₅) (m p : Fin 5) :
    coordProj U₅ m x (coordVec U₅ p x) = kd m p := by
  rw [coordProj_coordVec, kd]
  by_cases h : p = m
  · subst h; simp
  · simp [h, Ne.symm h]

private def d51 (x : Eucl 5) (a : Fin 5) : ℝ := if a = 1 then Real.exp (x 4) else 1

private def e51 (x : Eucl 5) (a b : Fin 5) : ℝ :=
  Real.exp (x 0 + (kd a 1 + kd b 1) * x 4)

private theorem e51_eq (x : Eucl 5) (a b : Fin 5) :
    e51 x a b = Real.exp (x 0) * d51 x a * d51 x b := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
    simp [e51, d51, kd, ha, hb, add_mul, Real.exp_add, mul_assoc]

@[simp] private theorem e51_zero (a b : Fin 5) : e51 0 a b = 1 := by simp [e51]

private theorem e51_ne_zero (x : Eucl 5) (a b : Fin 5) : e51 x a b ≠ 0 :=
  Real.exp_ne_zero _

private theorem exp_neg_mul_exp (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem exp_two_mul (t : ℝ) : Real.exp (2 * t) = Real.exp t * Real.exp t := by
  rw [two_mul, Real.exp_add]

private theorem exp_three_mul (t : ℝ) :
    Real.exp (3 * t) = Real.exp t * Real.exp t * Real.exp t := by
  rw [show (3 : ℝ) * t = t + t + t by ring, Real.exp_add, Real.exp_add]

private theorem exp_neg_two_mul (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
  rw [show (-2 : ℝ) * t = -t + -t by ring, Real.exp_add]

private theorem exp_neg_three_mul (t : ℝ) :
    Real.exp (-3 * t) = Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
  rw [show (-3 : ℝ) * t = -t + -t + -t by ring, Real.exp_add, Real.exp_add]

private theorem exp_neg_four_mul (t : ℝ) :
    Real.exp (-4 * t) = Real.exp (-t) * Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
  rw [show (-4 : ℝ) * t = -t + -t + -t + -t by ring, Real.exp_add, Real.exp_add, Real.exp_add]

private def lam51 : Fin 5 → ℝ := ![0, 1, 3 / 4, 3 / 4, 1]

private def alpha51C (a b : Fin 5) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) then 1 / 2 else 1 / 4

private theorem alpha51_eq (x : Eucl 5) (a b : Fin 5) :
    alpha51 x a b = alpha51C a b * Real.exp (-x 0) := by
  simp only [alpha51_def, alpha51C]; split_ifs <;> ring

private def beta51C (a b : Fin 5) : ℝ :=
  if a = b then 0 else alpha51C a b - (1 / 3 : ℝ) * (lam51 a + lam51 b) + 7 / 24

private def delta4 (i j k l : Fin 5) : ℝ := kd i l * kd j k - kd i k * kd j l

private theorem delta4_self (i k l : Fin 5) : delta4 i i k l = 0 := by simp [delta4]; ring

private theorem G51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    G51 x a b = Real.exp (x 0) * d51 x a * kd a b := by
  rw [G51_def, g51Diag_def]; fin_cases a <;> fin_cases b <;> simp [d51, kd, Real.exp_add]

private theorem S51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    S51 x a b = lam51 a * d51 x a * kd a b := by
  rw [S51_def, ricci51Diag_def]; fin_cases a <;> fin_cases b <;> simp [lam51, d51, kd]

private theorem S2_51_apply_kd (x : Eucl 5) (a b : Fin 5) :
    S2_51 x a b = Real.exp (-x 0) * (lam51 a) ^ 2 * d51 x a * kd a b := by
  rw [S2_51_def, ricciSq51Diag_def]
  fin_cases a <;> fin_cases b <;> simp [lam51, d51, kd, Real.exp_add] <;> ring

private theorem metric51_kd (x : U₅) (a b : Fin 5) :
    (metric51 U₅ x).toBilinForm (coordVec U₅ a x) (coordVec U₅ b x) =
      Real.exp (x.1 0) * d51 x.1 a * kd a b := by
  rw [ContinuousLinearMap.toBilinForm_apply, metric51_coordVec, G51_apply_kd]

private theorem paperRicci_kd (x : U₅) (a b : Fin 5) :
    paperRicci (lc51 U₅) x (coordVec U₅ a x) (coordVec U₅ b x) =
      lam51 a * d51 x.1 a * kd a b := by
  rw [paperRicci_lc51_coordVec, S51_apply_kd]

private theorem paperRicciSq_kd (x : U₅) (a b : Fin 5) :
    paperRicciSq (metric51 U₅) (lc51 U₅) x (coordVec U₅ a x) (coordVec U₅ b x) =
      Real.exp (-x.1 0) * (lam51 a) ^ 2 * d51 x.1 a * kd a b := by
  rw [paperRicciSq_51, S2_51_apply_kd]

private theorem riemann04_51_eq_e51 (x : Eucl 5) (i j k l : Fin 5) :
    riemann04_51 x i j k l = e51 x i j * (alpha51C i j * delta4 i j k l) := by
  rw [riemann04_51_def, alpha51_def, G51_apply_kd, G51_apply_kd, G51_apply_kd, G51_apply_kd,
    e51_eq, delta4]
  have ha : (if i = 0 ∨ j = 0 ∨ i = j then (0 : ℝ)
      else if i = 1 ∧ j = 4 ∨ i = 4 ∧ j = 1 then (1 / 2 : ℝ) * Real.exp (-x 0)
      else (1 / 4 : ℝ) * Real.exp (-x 0)) = alpha51C i j * Real.exp (-x 0) := by
    simp only [alpha51C]; split_ifs <;> ring
  rw [ha]
  have hex := exp_neg_mul_exp (x 0)
  calc alpha51C i j * Real.exp (-x 0) *
          (Real.exp (x 0) * d51 x i * kd i l * (Real.exp (x 0) * d51 x j * kd j k) -
           Real.exp (x 0) * d51 x i * kd i k * (Real.exp (x 0) * d51 x j * kd j l))
      = (Real.exp (-x 0) * Real.exp (x 0)) * (Real.exp (x 0) * d51 x i * d51 x j) *
          (alpha51C i j * (kd i l * kd j k - kd i k * kd j l)) := by ring
    _ = _ := by rw [hex, one_mul]

private theorem kulkarni_diag_coordVec {x : U₅}
    (A B : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x)) (a b : Fin 5 → ℝ)
    (hA : ∀ p q : Fin 5, A (coordVec U₅ p x) (coordVec U₅ q x) = a p * d51 x.1 p * kd p q)
    (hB : ∀ p q : Fin 5, B (coordVec U₅ p x) (coordVec U₅ q x) = b p * d51 x.1 p * kd p q)
    (i j k l : Fin 5) :
    kulkarniNomizu A B (coordVec U₅ i x) (coordVec U₅ j x)
        (coordVec U₅ k x) (coordVec U₅ l x) =
      d51 x.1 i * d51 x.1 j * (a i * b j + a j * b i) * delta4 i j k l := by
  rw [kulkarniNomizu_apply, hA, hA, hA, hA, hB, hB, hB, hB, delta4]; ring

private theorem kulkarni_gg_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (metric51 U₅ x).toBilinForm (metric51 U₅ x).toBilinForm
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      Real.exp (x.1 0) * e51 x.1 i j * (2 * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ (fun _ ↦ Real.exp (x.1 0)) (fun _ ↦ Real.exp (x.1 0))
    (metric51_kd x) (metric51_kd x), e51_eq]; ring

private theorem kulkarni_gS_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicci (lc51 U₅) x)
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      e51 x.1 i j * ((lam51 i + lam51 j) * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ (fun _ ↦ Real.exp (x.1 0)) lam51
    (metric51_kd x) (paperRicci_kd x), e51_eq]; ring

private theorem kulkarni_gS2_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      Real.exp (-x.1 0) * e51 x.1 i j * (((lam51 i) ^ 2 + (lam51 j) ^ 2) * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ (fun _ ↦ Real.exp (x.1 0))
    (fun p ↦ Real.exp (-x.1 0) * (lam51 p) ^ 2) (metric51_kd x)
    (fun p q ↦ by rw [paperRicciSq_kd]), e51_eq]; ring

private theorem kulkarni_SS_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicci (lc51 U₅) x)
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      Real.exp (-x.1 0) * e51 x.1 i j * (2 * lam51 i * lam51 j * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ lam51 lam51 (paperRicci_kd x) (paperRicci_kd x), e51_eq]
  have hex := exp_neg_mul_exp (x.1 0)
  linear_combination -(d51 x.1 i * d51 x.1 j * (2 * lam51 i * lam51 j * delta4 i j k l)) * hex

private theorem kulkarni_SS2_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      Real.exp (-2 * x.1 0) * e51 x.1 i j *
        (lam51 i * lam51 j * (lam51 i + lam51 j) * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ lam51 (fun p ↦ Real.exp (-x.1 0) * (lam51 p) ^ 2)
    (paperRicci_kd x) (fun p q ↦ by rw [paperRicciSq_kd]), e51_eq, exp_neg_two_mul]
  have hex := exp_neg_mul_exp (x.1 0)
  linear_combination -(Real.exp (-x.1 0) * d51 x.1 i * d51 x.1 j *
    (lam51 i * lam51 j * (lam51 i + lam51 j) * delta4 i j k l)) * hex

private theorem kulkarni_S2S2_coordVec (x : U₅) (i j k l : Fin 5) :
    kulkarniNomizu (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (coordVec U₅ i x) (coordVec U₅ j x) (coordVec U₅ k x) (coordVec U₅ l x) =
      Real.exp (-3 * x.1 0) * e51 x.1 i j *
        (2 * (lam51 i) ^ 2 * (lam51 j) ^ 2 * delta4 i j k l) := by
  rw [kulkarni_diag_coordVec _ _ (fun p ↦ Real.exp (-x.1 0) * (lam51 p) ^ 2)
    (fun p ↦ Real.exp (-x.1 0) * (lam51 p) ^ 2)
    (fun p q ↦ by rw [paperRicciSq_kd]) (fun p q ↦ by rw [paperRicciSq_kd]),
    e51_eq, exp_neg_three_mul]
  have hex := exp_neg_mul_exp (x.1 0)
  linear_combination -(Real.exp (-x.1 0) ^ 2 * d51 x.1 i * d51 x.1 j *
    (2 * (lam51 i) ^ 2 * (lam51 j) ^ 2 * delta4 i j k l)) * hex

/-- Decomposition `R = (65/36) e^{x⁰} S ∧ S - (34/9) e^{2x⁰} S ∧ S² + (20/9) e^{3x⁰} S² ∧ S²`
(`main.tex:642-645`). -/
theorem paperRiemann04_eq_ricci_combo_51 (x : U₅) :
    paperRiemann04 (metric51 U₅) (lc51 U₅) x =
      ((65 / 36 : ℝ) * Real.exp (x.1 0)) •
        quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicci (lc51 U₅) x)) -
      ((34 / 9 : ℝ) * Real.exp (2 * x.1 0)) •
        quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)) +
      ((20 / 9 : ℝ) * Real.exp (3 * x.1 0)) •
        quadToML (kulkarniNomizu (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)) := by
  refine multilinearMap_fin4_ext_coordVec U₅ fun i j k l ↦ ?_
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, paperRiemann04_lc51_coordVec, riemann04_51_eq_e51,
    kulkarni_SS_coordVec, kulkarni_SS2_coordVec, kulkarni_S2S2_coordVec, exp_two_mul,
    exp_three_mul, exp_neg_two_mul, exp_neg_three_mul]
  have hid : alpha51C i j * delta4 i j k l =
      ((65 / 36 : ℝ) * (2 * lam51 i * lam51 j) -
       (34 / 9 : ℝ) * (lam51 i * lam51 j * (lam51 i + lam51 j)) +
       (20 / 9 : ℝ) * (2 * (lam51 i) ^ 2 * (lam51 j) ^ 2)) * delta4 i j k l := by
    by_cases hij : i = j
    · subst hij; rw [delta4_self, mul_zero, mul_zero]
    · congr 1; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | simp [alpha51C, lam51]
      all_goals norm_num
  set e := Real.exp (x.1 0)
  set f := Real.exp (-x.1 0)
  have hex : f * e = 1 := exp_neg_mul_exp (x.1 0)
  let c1 : ℝ := (65 / 36 : ℝ) * (2 * lam51 i * lam51 j * delta4 i j k l)
  let c2 : ℝ := (34 / 9 : ℝ) * (lam51 i * lam51 j * (lam51 i + lam51 j) * delta4 i j k l)
  let c3 : ℝ := (20 / 9 : ℝ) * (2 * (lam51 i) ^ 2 * (lam51 j) ^ 2 * delta4 i j k l)
  linear_combination e51 x.1 i j * hid -
    e51 x.1 i j * (c1 - (f * e + 1) * c2 + (f ^ 2 * e ^ 2 + f * e + 1) * c3) * hex

private theorem kulkarniNomizu_ricciSq_ricciSq_ml_51 (x : U₅) :
    quadToML (kulkarniNomizu (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (paperRicciSq (metric51 U₅) (lc51 U₅) x)) =
      ((7 / 2 : ℝ) * Real.exp (-x.1 0)) •
        quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)) -
      ((49 / 16 : ℝ) * Real.exp (-2 * x.1 0)) •
        quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicci (lc51 U₅) x)) -
      ((3 / 2 : ℝ) * Real.exp (-2 * x.1 0)) •
        quadToML (kulkarniNomizu (metric51 U₅ x).toBilinForm
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)) +
      ((21 / 8 : ℝ) * Real.exp (-3 * x.1 0)) •
        quadToML (kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicci (lc51 U₅) x)) -
      ((9 / 8 : ℝ) * Real.exp (-4 * x.1 0)) • gaussian04 (metric51 U₅) x := by
  refine multilinearMap_fin4_ext_coordVec U₅ fun i j k l ↦ ?_
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, quadToML_apply,
    gaussian04_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    kulkarni_S2S2_coordVec, kulkarni_SS2_coordVec, kulkarni_SS_coordVec,
    kulkarni_gS2_coordVec, kulkarni_gS_coordVec, kulkarni_gg_coordVec,
    exp_neg_two_mul, exp_neg_three_mul, exp_neg_four_mul]
  have hid : (2 * (lam51 i) ^ 2 * (lam51 j) ^ 2) * delta4 i j k l =
      ((7 / 2 : ℝ) * (lam51 i * lam51 j * (lam51 i + lam51 j)) -
       (49 / 16 : ℝ) * (2 * lam51 i * lam51 j) -
       (3 / 2 : ℝ) * ((lam51 i) ^ 2 + (lam51 j) ^ 2) +
       (21 / 8 : ℝ) * (lam51 i + lam51 j) - 9 / 8) * delta4 i j k l := by
    by_cases hij : i = j
    · subst hij; rw [delta4_self, mul_zero, mul_zero]
    · congr 1; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp [lam51]; norm_num)
  set f := Real.exp (-x.1 0)
  have hex : f * Real.exp (x.1 0) = 1 := exp_neg_mul_exp (x.1 0)
  linear_combination (f ^ 3 * e51 x.1 i j) * hid +
    ((9 / 8 : ℝ) * f ^ 3 * e51 x.1 i j * delta4 i j k l) * hex

/-- Kulkarni–Nomizu polynomial identity for `S² ∧ S²` (`main.tex:646-652`). -/
theorem kulkarniNomizu_ricciSq_ricciSq_51 (x : U₅)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 5) x) :
    kulkarniNomizu (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (paperRicciSq (metric51 U₅) (lc51 U₅) x)
        (w 0) (w 1) (w 2) (w 3) =
      (7 / 2 : ℝ) * Real.exp (-x.1 0) *
        kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) -
      (49 / 16 : ℝ) * Real.exp (-2 * x.1 0) *
        kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicci (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) -
      (3 / 2 : ℝ) * Real.exp (-2 * x.1 0) *
        kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) +
      (21 / 8 : ℝ) * Real.exp (-3 * x.1 0) *
        kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicci (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) -
      (9 / 8 : ℝ) * Real.exp (-4 * x.1 0) * gaussian04 (metric51 U₅) x w := by
  simpa only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul]
    using DFunLike.congr_fun (kulkarniNomizu_ricciSq_ricciSq_ml_51 x) w

/-! ### 2. Bilinear Reduction, Weyl Pseudosymmetry, and `R · R - Q(S, R)` -/

private def curvatureActBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ curvatureActML B T X Y)
    (fun X₁ X₂ Y ↦ by
      simp only [curvatureActML_def, map_add, LinearMap.add_apply, endoActML_add_left])
    (fun c X Y ↦ by
      simp only [curvatureActML_def, map_smul, LinearMap.smul_apply, endoActML_smul_left])
    (fun X Y₁ Y₂ ↦ by
      simp only [curvatureActML_def, map_add, endoActML_add_left])
    (fun c X Y ↦ by
      simp only [curvatureActML_def, map_smul, endoActML_smul_left])

@[simp] private theorem curvatureActBilin_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ) (X Y : V) :
    curvatureActBilin B T X Y = curvatureActML B T X Y := rfl

private theorem curvatureActML_wedgeEndoBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : BilinForm ℝ V) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ) (X Y : V) :
    curvatureActML A.wedgeEndoBilin T X Y = tachibanaML A T X Y := by
  rw [curvatureActML_def, tachibanaML_def, LinearMap.BilinForm.wedgeEndoBilin_apply]

private theorem weyl04_coordVec_eq (x : U₅) (i j k l : Fin 5) :
    weyl04 (metric51 U₅) (lc51 U₅) x
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * (beta51C i j * delta4 i j k l) := by
  simp only [weyl04_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, paperScalar_51, paperRiemann04_lc51_coordVec,
    riemann04_51_eq_e51, kulkarni_gS_coordVec, kulkarni_gg_coordVec]
  have hex := exp_neg_mul_exp (x.1 0)
  by_cases hij : i = j
  · subst hij; rw [delta4_self]; ring
  · simp only [beta51C, hij, ↓reduceIte]
    linear_combination (7 / 24 : ℝ) * (e51 x.1 i j * delta4 i j k l) * hex

private theorem weyl13_coordVec_eq (x : U₅) (a b : Fin 5) :
    weyl13 (metric51 U₅) (lc51 U₅) x (coordVec U₅ a x) (coordVec U₅ b x) =
      (beta51C a b * Real.exp (-x.1 0)) •
        (metric51 U₅ x).toBilinForm.wedgeEndo (coordVec U₅ a x) (coordVec U₅ b x) := by
  refine linearMap_ext_coordVec U₅ fun c ↦ ?_
  refine sub_eq_zero.mp (((metric51 U₅).nondegenerate x).1 _ fun z ↦ ?_)
  rw [← sum_coordProj_smul_coordVec U₅ x z, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
  suffices h0 : metric51 U₅ x
      (weyl13 (metric51 U₅) (lc51 U₅) x (coordVec U₅ a x) (coordVec U₅ b x)
        (coordVec U₅ c x) -
      ((beta51C a b * Real.exp (-x.1 0)) •
        (metric51 U₅ x).toBilinForm.wedgeEndo (coordVec U₅ a x) (coordVec U₅ b x))
        (coordVec U₅ c x)) (coordVec U₅ l x) = 0 by
    change coordProj U₅ l x z * _ = 0; rw [h0, mul_zero]
  rw [map_sub, sub_apply, sub_eq_zero]
  have hw := lower13_weyl13 (metric51 U₅) (lc51 U₅) x
    ![coordVec U₅ a x, coordVec U₅ b x, coordVec U₅ c x, coordVec U₅ l x]
  rw [lower13_apply] at hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hw
  change metric51 U₅ x (weyl13 (metric51 U₅) (lc51 U₅) x (coordVec U₅ a x) (coordVec U₅ b x)
    (coordVec U₅ c x)) (coordVec U₅ l x) = weyl04 (metric51 U₅) (lc51 U₅) x
      ![coordVec U₅ a x, coordVec U₅ b x, coordVec U₅ c x, coordVec U₅ l x] at hw
  rw [hw, weyl04_coordVec_eq, LinearMap.smul_apply, wedgeEndo_apply, map_smul, smul_apply,
    smul_eq_mul, map_sub, sub_apply, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  change _ = (beta51C a b * Real.exp (-x.1 0)) *
    ((metric51 U₅ x).toBilinForm (coordVec U₅ b x) (coordVec U₅ c x) *
      (metric51 U₅ x).toBilinForm (coordVec U₅ a x) (coordVec U₅ l x) -
     (metric51 U₅ x).toBilinForm (coordVec U₅ a x) (coordVec U₅ c x) *
      (metric51 U₅ x).toBilinForm (coordVec U₅ b x) (coordVec U₅ l x))
  rw [metric51_kd, metric51_kd, metric51_kd, metric51_kd, e51_eq, delta4]
  have hex := exp_neg_mul_exp (x.1 0)
  linear_combination -(beta51C a b * Real.exp (x.1 0) * d51 x.1 a * d51 x.1 b *
    (kd a l * kd b c - kd a c * kd b l)) * hex

private def inB1 (a : Fin 5) : Bool := decide (a = 1 ∨ a = 4)

private theorem beta51C_ne_block (a b : Fin 5) (hblock : inB1 a ≠ inB1 b) :
    beta51C a b = -(1 / 24 : ℝ) := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hblock | (simp [beta51C, alpha51C, lam51]; norm_num)

private theorem beta51C_block_eq (a b q : Fin 5) (hblock : inB1 a = inB1 b)
    (hqa : q ≠ a) (hqb : q ≠ b) : beta51C a q = beta51C b q := by
  fin_cases a <;> fin_cases b <;> fin_cases q <;>
    first
    | exact absurd rfl hqa
    | exact absurd rfl hqb
    | exact absurd hblock (by decide)
    | simp [beta51C, alpha51C, lam51]
  all_goals norm_num

private theorem beta51C_symm (p q : Fin 5) : beta51C p q = beta51C q p := by
  fin_cases p <;> fin_cases q <;> simp [beta51C, alpha51C, lam51] <;> ring

private def tachibanaComb (F : Fin 5 → Fin 5 → Fin 5 → ℝ) (x y i j k l : Fin 5) : ℝ :=
  let t (p q r s : Fin 5) : ℝ :=
    (1 - kd q x) * (1 - kd q y) * F x y q * kd q s * (kd x p * kd y r + kd y p * kd x r)
  t i j k l - t j i k l - t i j l k + t j i l k

private theorem tachibanaComb_congr_offdiag {F₁ F₂ : Fin 5 → Fin 5 → Fin 5 → ℝ}
    {x y : Fin 5} (h : ∀ q : Fin 5, q ≠ x → q ≠ y → F₁ x y q = F₂ x y q)
    (i j k l : Fin 5) :
    tachibanaComb F₁ x y i j k l = tachibanaComb F₂ x y i j k l := by
  have ht (p q r s : Fin 5) :
      (1 - kd q x) * (1 - kd q y) * F₁ x y q * kd q s * (kd x p * kd y r + kd y p * kd x r) =
      (1 - kd q x) * (1 - kd q y) * F₂ x y q * kd q s * (kd x p * kd y r + kd y p * kd x r) := by
    by_cases hqx : q = x
    · subst hqx; simp [kd]
    · by_cases hqy : q = y
      · subst hqy; simp [kd]
      · rw [h q hqx hqy]
  simp only [tachibanaComb, ht]

private def tachibanaHalfP (M₀ : Fin 5 → Fin 5 → ℝ) (x y i j k l : Fin 5) : ℝ :=
  M₀ x k * (-kd y i * kd x l * kd j k + kd y j * kd x l * kd i k -
    kd y l * (kd i x * kd j k - kd i k * kd j x))

private def tachibanaHalfQ (M₀ : Fin 5 → Fin 5 → ℝ) (x y i j k l : Fin 5) : ℝ :=
  M₀ x k * (1 - kd k x) * (1 - kd k y) *
    (kd i k * (1 - kd i x) * (1 - kd i y) * (kd x j * kd y l + kd y j * kd x l) -
     kd j k * (1 - kd j x) * (1 - kd j y) * (kd x i * kd y l + kd y i * kd x l))

private theorem tachibanaHalfP_eq_Q (M₀ : Fin 5 → Fin 5 → ℝ) (hMdiag : ∀ p, M₀ p p = 0)
    {x y : Fin 5} (hxy : x ≠ y) (i j k l : Fin 5) :
    tachibanaHalfP M₀ x y i j k l =
      tachibanaHalfQ M₀ x y i j k l -
        M₀ x y * kd y k * kd y l * (kd x i * kd y j - kd x j * kd y i) := by
  by_cases hkx : k = x
  · subst hkx; simp [tachibanaHalfP, tachibanaHalfQ, kd, hMdiag, hxy, Ne.symm hxy]
  · by_cases hky : k = y
    · subst hky
      simp only [tachibanaHalfP, tachibanaHalfQ, kd_self, sub_self, mul_zero, zero_mul]
      rw [kd_symm j k, kd_symm i k, kd_symm i x, kd_symm j x]; ring
    · have hky0 : kd y k = 0 := by simp [kd, Ne.symm hky]
      have hkx' : kd k x = 0 := by simp [kd, hkx]
      have hky' : kd k y = 0 := by simp [kd, hky]
      have hi : kd i k * (1 - kd i x) * (1 - kd i y) = kd i k := by
        by_cases h : i = k <;> simp [kd, h, hkx, hky]
      have hj : kd j k * (1 - kd j x) * (1 - kd j y) = kd j k := by
        by_cases h : j = k <;> simp [kd, h, hkx, hky]
      simp only [tachibanaHalfP, tachibanaHalfQ, hky0, hkx', hky', sub_zero, mul_one, hi, hj]
      rw [kd_symm i x, kd_symm j x]; ring

private theorem tachibanaHalf_eq (M₀ : Fin 5 → Fin 5 → ℝ)
    (hMsymm : ∀ p q, M₀ p q = M₀ q p) (hMdiag : ∀ p, M₀ p p = 0)
    {x y : Fin 5} (hxy : x ≠ y) (i j k l : Fin 5) :
    -(kd y i * M₀ x j * delta4 x j k l + kd y j * M₀ i x * delta4 i x k l +
      kd y k * M₀ i j * delta4 i j x l + kd y l * M₀ i j * delta4 i j k x) =
      tachibanaHalfQ M₀ x y i j k l - tachibanaHalfQ M₀ x y i j l k := by
  have hPQ : tachibanaHalfP M₀ x y i j k l - tachibanaHalfP M₀ x y i j l k =
      tachibanaHalfQ M₀ x y i j k l - tachibanaHalfQ M₀ x y i j l k := by
    rw [tachibanaHalfP_eq_Q M₀ hMdiag hxy, tachibanaHalfP_eq_Q M₀ hMdiag hxy]; ring
  rw [← hPQ]
  have hM0l (a b : Fin 5) : kd i a * kd j b * M₀ i j = kd i a * kd j b * M₀ a b := by
    have h1 : kd i a * M₀ i j = kd i a * M₀ a j := kd_mul_left i a (fun p ↦ M₀ p j)
    have h2 : kd j b * M₀ a j = kd j b * M₀ a b := kd_mul_left j b (fun p ↦ M₀ a p)
    linear_combination kd j b * h1 + kd i a * h2
  have hm_ik : kd i k * M₀ i x = kd i k * M₀ x k := by rw [hMsymm i x]; exact kd_mul_left i k _
  have hm_il : kd i l * M₀ i x = kd i l * M₀ x l := by rw [hMsymm i x]; exact kd_mul_left i l _
  have hm_il_jx : kd i l * kd j x * M₀ i j = kd i l * kd j x * M₀ x l := by
    rw [hM0l l x, hMsymm l x]
  have hm_ik_jx : kd i k * kd j x * M₀ i j = kd i k * kd j x * M₀ x k := by
    rw [hM0l k x, hMsymm k x]
  simp only [delta4, tachibanaHalfP]
  linear_combination
    -(kd y i * kd x l) * kd_mul_left j k (M₀ x) + (kd y i * kd x k) * kd_mul_left j l (M₀ x) +
    (kd y j * kd x l) * hm_ik - (kd y j * kd x k) * hm_il -
    kd y k * hm_il_jx + kd y k * hM0l x l - kd y l * hM0l x k + kd y l * hm_ik_jx

private theorem tachibanaML_diag_delta4_coordVec {x₀ : U₅}
    (A : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x₀))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x₀) ℝ)
    (A₀ : Fin 5 → ℝ) (M₀ : Fin 5 → Fin 5 → ℝ)
    (hA : ∀ p q : Fin 5, A (coordVec U₅ p x₀) (coordVec U₅ q x₀) = A₀ p * kd p q)
    (hT : ∀ p q r s : Fin 5,
      T ![coordVec U₅ p x₀, coordVec U₅ q x₀, coordVec U₅ r x₀, coordVec U₅ s x₀] =
        M₀ p q * delta4 p q r s)
    (hMsymm : ∀ p q : Fin 5, M₀ p q = M₀ q p) (hMdiag : ∀ p : Fin 5, M₀ p p = 0)
    (x y i j k l : Fin 5) :
    tachibanaML A T (coordVec U₅ x x₀) (coordVec U₅ y x₀)
        ![coordVec U₅ i x₀, coordVec U₅ j x₀, coordVec U₅ k x₀, coordVec U₅ l x₀] =
      tachibanaComb (fun a b q ↦ A₀ b * M₀ a q - A₀ a * M₀ b q) x y i j k l := by
  by_cases hxy : x = y
  · subst hxy
    rw [tachibanaML_def, LinearMap.BilinForm.wedgeEndo_self, endoActML_zero_left,
      _root_.zero_apply]
    simp [tachibanaComb]
  · have hvec : ![coordVec U₅ i x₀, coordVec U₅ j x₀, coordVec U₅ k x₀, coordVec U₅ l x₀] =
        fun s ↦ coordVec U₅ (![i, j, k, l] s) x₀ := by ext s; fin_cases s <;> rfl
    rw [hvec, tachibanaML_coordVec, Fin.sum_univ_four]
    have hu0 (c : Fin 5) : (fun r ↦ coordVec U₅ (Function.update ![i, j, k, l] 0 c r) x₀) =
        ![coordVec U₅ c x₀, coordVec U₅ j x₀, coordVec U₅ k x₀, coordVec U₅ l x₀] := by
      ext r; fin_cases r <;> rfl
    have hu1 (c : Fin 5) : (fun r ↦ coordVec U₅ (Function.update ![i, j, k, l] 1 c r) x₀) =
        ![coordVec U₅ i x₀, coordVec U₅ c x₀, coordVec U₅ k x₀, coordVec U₅ l x₀] := by
      ext r; fin_cases r <;> rfl
    have hu2 (c : Fin 5) : (fun r ↦ coordVec U₅ (Function.update ![i, j, k, l] 2 c r) x₀) =
        ![coordVec U₅ i x₀, coordVec U₅ j x₀, coordVec U₅ c x₀, coordVec U₅ l x₀] := by
      ext r; fin_cases r <;> rfl
    have hu3 (c : Fin 5) : (fun r ↦ coordVec U₅ (Function.update ![i, j, k, l] 3 c r) x₀) =
        ![coordVec U₅ i x₀, coordVec U₅ j x₀, coordVec U₅ k x₀, coordVec U₅ c x₀] := by
      ext r; fin_cases r <;> rfl
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2, hu3, hA, hT,
      tachibanaComb]
    have hyx : y ≠ x := Ne.symm hxy
    have hHy := tachibanaHalf_eq M₀ hMsymm hMdiag hxy i j k l
    have hHx := tachibanaHalf_eq M₀ hMsymm hMdiag hyx i j k l
    have hfilt (u p s : Fin 5) :
        (1 - kd p x) * (1 - kd p y) * M₀ u p * kd p s =
          (1 - kd s x) * (1 - kd s y) * M₀ u s * kd p s * (1 - kd p x) * (1 - kd p y) := by
      by_cases hpx : p = x
      · subst hpx; simp [kd]
      · by_cases hpy : p = y
        · subst hpy; simp [kd]
        · by_cases hps : p = s
          · subst hps; simp [kd, hpx, hpy]
          · simp [kd, hps]
    simp only [tachibanaHalfQ] at hHy hHx
    linear_combination A₀ y * hHy - A₀ x * hHx -
      (A₀ y * (kd x i * kd y k + kd y i * kd x k)) * hfilt x j l +
      (A₀ x * (kd x i * kd y k + kd y i * kd x k)) * hfilt y j l +
      (A₀ y * (kd x j * kd y k + kd y j * kd x k)) * hfilt x i l -
      (A₀ x * (kd x j * kd y k + kd y j * kd x k)) * hfilt y i l +
      (A₀ y * (kd x i * kd y l + kd y i * kd x l)) * hfilt x j k -
      (A₀ x * (kd x i * kd y l + kd y i * kd x l)) * hfilt y j k -
      (A₀ y * (kd x j * kd y l + kd y j * kd x l)) * hfilt x i k +
      (A₀ x * (kd x j * kd y l + kd y j * kd x l)) * hfilt y i k

/-- Weyl curvature derivation identity `C · C = -(1/24) e^{-x⁰} Q(g, C)` (`main.tex:653-655`). -/
theorem weylCurvatureAct_eq_51 (x : U₅) (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (weyl13 (metric51 U₅) (lc51 U₅) x)
        (weyl04 (metric51 U₅) (lc51 U₅) x) X Y =
      (-(1 / 24 : ℝ) * Real.exp (-x.1 0)) •
        tachibanaML (metric51 U₅ x).toBilinForm (weyl04 (metric51 U₅) (lc51 U₅) x) X Y := by
  have heq : curvatureActBilin (weyl13 (metric51 U₅) (lc51 U₅) x)
        (weyl04 (metric51 U₅) (lc51 U₅) x) =
      (-(1 / 24 : ℝ) * Real.exp (-x.1 0)) •
        curvatureActBilin (metric51 U₅ x).toBilinForm.wedgeEndoBilin
          (weyl04 (metric51 U₅) (lc51 U₅) x) := by
    refine linearMap_ext_coordVec U₅ fun a ↦ linearMap_ext_coordVec U₅ fun b ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, curvatureActBilin_apply,
      curvatureActBilin_apply, curvatureActML_wedgeEndoBilin, curvatureActML_def,
      weyl13_coordVec_eq, endoActML_smul_left]
    have hT := tachibanaML_def (metric51 U₅ x).toBilinForm
      (weyl04 (metric51 U₅) (lc51 U₅) x) (coordVec U₅ a x) (coordVec U₅ b x)
    by_cases hblock : inB1 a = inB1 b
    · have hQ0 : tachibanaML (metric51 U₅ x).toBilinForm
          (weyl04 (metric51 U₅) (lc51 U₅) x) (coordVec U₅ a x) (coordVec U₅ b x) = 0 := by
        refine multilinearMap_fin4_ext_coordVec U₅ fun i j k l ↦ ?_
        let ag (p : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p
        let mC (p q : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p * d51 x.1 q * beta51C p q
        have hmC_symm (p q : Fin 5) : mC p q = mC q p := by
          simp only [mC, beta51C_symm p q]; ring
        have hmC_diag (p : Fin 5) : mC p p = 0 := by simp [mC, beta51C]
        have hmC_eq (p q r s : Fin 5) :
            weyl04 (metric51 U₅) (lc51 U₅) x
                ![coordVec U₅ p x, coordVec U₅ q x, coordVec U₅ r x, coordVec U₅ s x] =
              mC p q * delta4 p q r s := by
          rw [weyl04_coordVec_eq, e51_eq]; simp only [mC]; ring
        rw [tachibanaML_diag_delta4_coordVec _ _ ag mC (metric51_kd x) hmC_eq hmC_symm hmC_diag,
          tachibanaComb_congr_offdiag (F₂ := fun _ _ _ ↦ 0) (fun q hqa hqb ↦ ?_) i j k l]
        · simp [tachibanaComb]
        · simp only [ag, mC, beta51C_block_eq a b q hblock hqa hqb]; ring
      rw [← hT, hQ0, smul_zero, smul_zero]
    · rw [beta51C_ne_block a b hblock, hT]
  simpa only [LinearMap.smul_apply, curvatureActBilin_apply, curvatureActML_wedgeEndoBilin] using
    DFunLike.congr_fun (DFunLike.congr_fun heq X) Y

/-- Example 5.1 is a manifold with pseudosymmetric Weyl tensor (`IsPseudosymmetricWeyl`). -/
theorem isPseudosymmetricWeyl_51 : IsPseudosymmetricWeyl (metric51 U₅) (lc51 U₅) := by
  rw [isPseudosymmetricWeyl_iff]
  exact ⟨fun x ↦ -(1 / 24 : ℝ) * Real.exp (-x.1 0), fun x _ X Y ↦ weylCurvatureAct_eq_51 x X Y⟩

private theorem riemann_sub_ricciTachibana_alg (a b q : Fin 5) (hqa : q ≠ a) (hqb : q ≠ b) :
    alpha51C a b * (alpha51C a q - alpha51C b q) -
        (lam51 b * alpha51C a q - lam51 a * alpha51C b q) =
      (25 / 9 : ℝ) * (lam51 b * (lam51 a * lam51 q * (lam51 a + lam51 q)) -
        lam51 a * (lam51 b * lam51 q * (lam51 b + lam51 q))) +
      (28 / 9 : ℝ) * ((lam51 b) ^ 2 * (lam51 a * lam51 q * (lam51 a + lam51 q)) -
        (lam51 a) ^ 2 * (lam51 b * lam51 q * (lam51 b + lam51 q))) := by
  fin_cases a <;> fin_cases b <;> fin_cases q <;>
    first
    | exact absurd rfl hqa
    | exact absurd rfl hqb
    | simp [alpha51C, lam51]
  all_goals norm_num

/-- Curvature difference `R · R - Q(S, R)` (`main.tex:656-659`). -/
theorem curvatureActML_sub_ricciTachibana_51 (x : U₅)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc51 U₅) x) (paperRiemann04 (metric51 U₅) (lc51 U₅) x) X Y -
        tachibanaML (paperRicci (lc51 U₅) x) (paperRiemann04 (metric51 U₅) (lc51 U₅) x) X Y =
      ((25 / 9 : ℝ) * Real.exp (2 * x.1 0)) •
        tachibanaML (paperRicci (lc51 U₅) x)
          (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
            (paperRicciSq (metric51 U₅) (lc51 U₅) x))) X Y +
      ((28 / 9 : ℝ) * Real.exp (3 * x.1 0)) •
        tachibanaML (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
            (paperRicciSq (metric51 U₅) (lc51 U₅) x))) X Y := by
  let LhsB := curvatureActBilin (paperRiemann (lc51 U₅) x)
      (paperRiemann04 (metric51 U₅) (lc51 U₅) x) -
    curvatureActBilin (paperRicci (lc51 U₅) x).wedgeEndoBilin
      (paperRiemann04 (metric51 U₅) (lc51 U₅) x)
  let RhsB :=
    ((25 / 9 : ℝ) * Real.exp (2 * x.1 0)) •
      curvatureActBilin (paperRicci (lc51 U₅) x).wedgeEndoBilin
        (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x))) +
    ((28 / 9 : ℝ) * Real.exp (3 * x.1 0)) •
      curvatureActBilin (paperRicciSq (metric51 U₅) (lc51 U₅) x).wedgeEndoBilin
        (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)))
  have heq : LhsB = RhsB := by
    refine linearMap_ext_coordVec U₅ fun a ↦ linearMap_ext_coordVec U₅ fun b ↦ ?_
    refine multilinearMap_fin4_ext_coordVec U₅ fun i j k l ↦ ?_
    let ag (p : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p
    let aS (p : Fin 5) : ℝ := lam51 p * d51 x.1 p
    let aS2 (p : Fin 5) : ℝ := Real.exp (-x.1 0) * (lam51 p) ^ 2 * d51 x.1 p
    let mR (p q : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p * d51 x.1 q * alpha51C p q
    let mSS2 (p q : Fin 5) : ℝ :=
      (1 - kd p q) * Real.exp (-x.1 0) * d51 x.1 p * d51 x.1 q *
        (lam51 p * lam51 q * (lam51 p + lam51 q))
    have hmR_symm (p q : Fin 5) : mR p q = mR q p := by
      have ha : alpha51C p q = alpha51C q p := by fin_cases p <;> fin_cases q <;> simp [alpha51C]
      simp only [mR, ha]; ring
    have hmR_diag (p : Fin 5) : mR p p = 0 := by simp [mR, alpha51C]
    have hmSS2_symm (p q : Fin 5) : mSS2 p q = mSS2 q p := by simp only [mSS2, kd_symm p q]; ring
    have hmSS2_diag (p : Fin 5) : mSS2 p p = 0 := by simp [mSS2]
    have hmR_eq (p q r s : Fin 5) :
        paperRiemann04 (metric51 U₅) (lc51 U₅) x
            ![coordVec U₅ p x, coordVec U₅ q x, coordVec U₅ r x, coordVec U₅ s x] =
          mR p q * delta4 p q r s := by
      rw [paperRiemann04_lc51_coordVec, riemann04_51_eq_e51, e51_eq]; simp only [mR]; ring
    have hmSS2_eq (p q r s : Fin 5) :
        quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
            (paperRicciSq (metric51 U₅) (lc51 U₅) x))
            ![coordVec U₅ p x, coordVec U₅ q x, coordVec U₅ r x, coordVec U₅ s x] =
          mSS2 p q * delta4 p q r s := by
      simp only [quadToML_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, kulkarni_SS2_coordVec, e51_eq,
        exp_neg_two_mul]
      by_cases hpq : p = q
      · subst hpq; rw [delta4_self]; ring
      · have hk0 : kd p q = 0 := by simp [kd, hpq]
        have hex := exp_neg_mul_exp (x.1 0)
        simp only [mSS2, hk0, sub_zero, one_mul]
        linear_combination (Real.exp (-x.1 0) * d51 x.1 p * d51 x.1 q *
          (lam51 p * lam51 q * (lam51 p + lam51 q)) * delta4 p q r s) * hex
    have hR_act :
        curvatureActML (paperRiemann (lc51 U₅) x) (paperRiemann04 (metric51 U₅) (lc51 U₅) x)
            (coordVec U₅ a x) (coordVec U₅ b x)
            ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
          alpha51 x.1 a b *
            tachibanaComb (fun p r q ↦ ag r * mR p q - ag p * mR r q) a b i j k l := by
      have hdef := tachibanaML_def (metric51 U₅ x).toBilinForm
        (paperRiemann04 (metric51 U₅) (lc51 U₅) x) (coordVec U₅ a x) (coordVec U₅ b x)
      rw [curvatureActML_def, paperRiemann_lc51_coordVec, endoActML_smul_left, ← hdef,
        _root_.smul_apply, smul_eq_mul,
        tachibanaML_diag_delta4_coordVec _ _ ag mR (metric51_kd x) hmR_eq hmR_symm hmR_diag]
    have hS_act := tachibanaML_diag_delta4_coordVec (paperRicci (lc51 U₅) x)
      (paperRiemann04 (metric51 U₅) (lc51 U₅) x) aS mR (paperRicci_kd x)
      hmR_eq hmR_symm hmR_diag a b i j k l
    have hS_ss2 := tachibanaML_diag_delta4_coordVec (paperRicci (lc51 U₅) x)
      (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
        (paperRicciSq (metric51 U₅) (lc51 U₅) x)))
      aS mSS2 (paperRicci_kd x) hmSS2_eq hmSS2_symm hmSS2_diag a b i j k l
    have hS2_ss2 := tachibanaML_diag_delta4_coordVec (paperRicciSq (metric51 U₅) (lc51 U₅) x)
      (quadToML (kulkarniNomizu (paperRicci (lc51 U₅) x)
        (paperRicciSq (metric51 U₅) (lc51 U₅) x)))
      aS2 mSS2 (paperRicciSq_kd x) hmSS2_eq hmSS2_symm hmSS2_diag a b i j k l
    simp only [LhsB, RhsB, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, curvatureActBilin_apply,
      curvatureActML_wedgeEndoBilin]
    refine (congrArg₂ (· - ·) hR_act hS_act).trans (.trans ?_
      (congrArg₂ (· + ·) (congrArg _ hS_ss2.symm) (congrArg _ hS2_ss2.symm)))
    let F_lhs (p r q : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p * d51 x.1 r * d51 x.1 q *
      (alpha51C p r * (alpha51C p q - alpha51C r q) -
        (lam51 r * alpha51C p q - lam51 p * alpha51C r q))
    let F_rhs (p r q : Fin 5) : ℝ := Real.exp (x.1 0) * d51 x.1 p * d51 x.1 r * d51 x.1 q *
      ((25 / 9 : ℝ) * (lam51 r * (lam51 p * lam51 q * (lam51 p + lam51 q)) -
          lam51 p * (lam51 r * lam51 q * (lam51 r + lam51 q))) +
        (28 / 9 : ℝ) * ((lam51 r) ^ 2 * (lam51 p * lam51 q * (lam51 p + lam51 q)) -
          (lam51 p) ^ 2 * (lam51 r * lam51 q * (lam51 r + lam51 q))))
    have hL :
        alpha51 x.1 a b * tachibanaComb (fun p r q ↦ ag r * mR p q - ag p * mR r q) a b i j k l -
          tachibanaComb (fun p r q ↦ aS r * mR p q - aS p * mR r q) a b i j k l =
        tachibanaComb F_lhs a b i j k l := by
      have hcongr := tachibanaComb_congr_offdiag
        (F₁ := fun p r q ↦ alpha51 x.1 p r * (ag r * mR p q - ag p * mR r q) -
          (aS r * mR p q - aS p * mR r q)) (F₂ := F_lhs) (x := a) (y := b)
        (fun q _ _ ↦ by
          have hex := exp_neg_mul_exp (x.1 0)
          simp only [alpha51_eq, ag, aS, mR, F_lhs]
          linear_combination (Real.exp (x.1 0) * d51 x.1 a * d51 x.1 b * d51 x.1 q *
            (alpha51C a b * (alpha51C a q - alpha51C b q))) * hex) i j k l
      rw [← hcongr]; simp only [tachibanaComb]; ring
    have hR :
        (25 / 9 : ℝ) * Real.exp (2 * x.1 0) *
            tachibanaComb (fun p r q ↦ aS r * mSS2 p q - aS p * mSS2 r q) a b i j k l +
          (28 / 9 : ℝ) * Real.exp (3 * x.1 0) *
            tachibanaComb (fun p r q ↦ aS2 r * mSS2 p q - aS2 p * mSS2 r q) a b i j k l =
        tachibanaComb F_rhs a b i j k l := by
      have hcongr := tachibanaComb_congr_offdiag
        (F₁ := fun p r q ↦
          (25 / 9 : ℝ) * Real.exp (2 * x.1 0) * (aS r * mSS2 p q - aS p * mSS2 r q) +
          (28 / 9 : ℝ) * Real.exp (3 * x.1 0) * (aS2 r * mSS2 p q - aS2 p * mSS2 r q))
        (F₂ := F_rhs) (x := a) (y := b)
        (fun q hqa hqb ↦ by
          have hex := exp_neg_mul_exp (x.1 0)
          have hkaq : kd a q = 0 := by simp [kd, Ne.symm hqa]
          have hkbq : kd b q = 0 := by simp [kd, Ne.symm hqb]
          simp only [aS, aS2, mSS2, hkaq, hkbq, sub_zero, one_mul, exp_two_mul, exp_three_mul,
            F_rhs]
          let T1 : ℝ := Real.exp (x.1 0) * d51 x.1 a * d51 x.1 b * d51 x.1 q *
            ((25 / 9 : ℝ) * (lam51 b * (lam51 a * lam51 q * (lam51 a + lam51 q)) -
              lam51 a * (lam51 b * lam51 q * (lam51 b + lam51 q))))
          let T2 : ℝ := Real.exp (x.1 0) * d51 x.1 a * d51 x.1 b * d51 x.1 q *
            ((28 / 9 : ℝ) * (lam51 b ^ 2 * (lam51 a * lam51 q * (lam51 a + lam51 q)) -
              lam51 a ^ 2 * (lam51 b * lam51 q * (lam51 b + lam51 q))))
          linear_combination (T1 + (Real.exp (-x.1 0) * Real.exp (x.1 0) + 1) * T2) * hex)
        i j k l
      rw [← hcongr]; simp only [tachibanaComb]; ring
    rw [hL, hR]
    refine tachibanaComb_congr_offdiag (fun q hqa hqb ↦ ?_) i j k l
    simp only [F_lhs, F_rhs, riemann_sub_ricciTachibana_alg a b q hqa hqb]
  have hXY := DFunLike.congr_fun (DFunLike.congr_fun heq X) Y
  simpa only [LhsB, RhsB, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    curvatureActBilin_apply, curvatureActML_wedgeEndoBilin] using hXY

/-! ### 3. Failure of Roter Type and Generalized Roter Type -/

private def pt51 : U₅ := ⟨0, mem_U₅ 0⟩

/-- Example 5.1 is not a Roter-type manifold (`main.tex:706`). -/
theorem not_isRoterType_51 : ¬ IsRoterType (metric51 U₅) (lc51 U₅) := by
  rw [isRoterType_iff]
  rintro ⟨N₁, N₂, N₃, -, -, -, hR⟩
  have eval_pair (i j : Fin 5) (hij : i ≠ j) :
      alpha51C i j = 2 * N₁ pt51 + (lam51 i + lam51 j) * N₂ pt51 +
        (2 * lam51 i * lam51 j) * N₃ pt51 := by
    have hw := hR pt51 ![coordVec U₅ i pt51, coordVec U₅ j pt51,
      coordVec U₅ j pt51, coordVec U₅ i pt51]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_lc51_coordVec,
      riemann04_51_eq_e51, kulkarni_gg_coordVec, kulkarni_gS_coordVec, kulkarni_SS_coordVec] at hw
    have hd : delta4 i j j i = 1 := by simp [delta4, kd, hij]
    have hex0 : Real.exp (pt51.1 0) = 1 := by simp [pt51]
    have hexm0 : Real.exp (-pt51.1 0) = 1 := by simp [pt51]
    have he51 : e51 pt51.1 i j = 1 := by simp [pt51]
    simp only [hex0, hexm0, he51, one_mul, mul_one, hd] at hw
    linarith
  have h01 := eval_pair 0 1 (by decide)
  have h12 := eval_pair 1 2 (by decide)
  have h14 := eval_pair 1 4 (by decide)
  simp only [alpha51C, lam51, Fin.isValue, Fin.reduceEq] at h01 h12 h14
  norm_num at h01 h12 h14; linarith

private theorem genRoter_alg_51 (R KSS KSS2 KgS KgS2 Kgg KS2S2 G t l6 : ℝ)
    (hR : R = (65 / 36 : ℝ) * Real.exp t * KSS - (34 / 9 : ℝ) * Real.exp (2 * t) * KSS2 +
      (20 / 9 : ℝ) * Real.exp (3 * t) * KS2S2)
    (hS2 : KS2S2 = (7 / 2 : ℝ) * Real.exp (-t) * KSS2 - (49 / 16 : ℝ) * Real.exp (-2 * t) * KSS -
      (3 / 2 : ℝ) * Real.exp (-2 * t) * KgS2 + (21 / 8 : ℝ) * Real.exp (-3 * t) * KgS -
      (9 / 8 : ℝ) * Real.exp (-4 * t) * G)
    (hG : G = (1 / 2 : ℝ) * Kgg) :
    R = (-(1 / 16 : ℝ) * Real.exp (-2 * t) * (80 * Real.exp (3 * t) - 49 * l6)) * KSS +
        ((1 / 2 : ℝ) * Real.exp (-t) * (8 * Real.exp (3 * t) - 7 * l6)) * KSS2 +
        ((7 / 24 : ℝ) * Real.exp (-3 * t) * (20 * Real.exp (3 * t) - 9 * l6)) * KgS +
        (-(1 / 6 : ℝ) * Real.exp (-2 * t) * (20 * Real.exp (3 * t) - 9 * l6)) * KgS2 +
        (-(1 / 16 : ℝ) * Real.exp (-4 * t) * (20 * Real.exp (3 * t) - 9 * l6)) * Kgg +
        l6 * KS2S2 := by
  rw [exp_two_mul, exp_three_mul, exp_neg_two_mul, exp_neg_three_mul, exp_neg_four_mul] at *
  set e := Real.exp t; set f := Real.exp (-t)
  have hex : f * e = 1 := exp_neg_mul_exp t
  rw [hR]; rw [hG] at hS2
  linear_combination ((20 / 9 : ℝ) * (e * e * e) - l6) * hS2 -
    (65 / 36 : ℝ) * e * (f * e + 1) * KSS * hex + (34 / 9 : ℝ) * e ^ 2 * KSS2 * hex

/-- Generalized Roter-type decomposition of `R` for any smooth function `L₆ : U₅ → ℝ`
(`main.tex:706-712`). -/
theorem genRoter_identity_51 (L₆ : U₅ → ℝ) (x : U₅)
    (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl 5) x) :
    paperRiemann04 (metric51 U₅) (lc51 U₅) x w =
      (-(1 / 16 : ℝ) * Real.exp (-2 * x.1 0) * (80 * Real.exp (3 * x.1 0) - 49 * L₆ x)) *
        kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicci (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) +
      ((1 / 2 : ℝ) * Real.exp (-x.1 0) * (8 * Real.exp (3 * x.1 0) - 7 * L₆ x)) *
        kulkarniNomizu (paperRicci (lc51 U₅) x) (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) +
      ((7 / 24 : ℝ) * Real.exp (-3 * x.1 0) * (20 * Real.exp (3 * x.1 0) - 9 * L₆ x)) *
        kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicci (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) +
      (-(1 / 6 : ℝ) * Real.exp (-2 * x.1 0) * (20 * Real.exp (3 * x.1 0) - 9 * L₆ x)) *
        kulkarniNomizu (metric51 U₅ x).toBilinForm (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) +
      (-(1 / 16 : ℝ) * Real.exp (-4 * x.1 0) * (20 * Real.exp (3 * x.1 0) - 9 * L₆ x)) *
        kulkarniNomizu (metric51 U₅ x).toBilinForm (metric51 U₅ x).toBilinForm
          (w 0) (w 1) (w 2) (w 3) +
      L₆ x * kulkarniNomizu (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (paperRicciSq (metric51 U₅) (lc51 U₅) x)
          (w 0) (w 1) (w 2) (w 3) := by
  refine genRoter_alg_51 _ _ _ _ _ _ _ (gaussian04 (metric51 U₅) x w) (x.1 0) (L₆ x) ?_
    (kulkarniNomizu_ricciSq_ricciSq_51 x w) (gaussian04_apply (metric51 U₅) x w)
  simpa only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul]
    using DFunLike.congr_fun (paperRiemann04_eq_ricci_combo_51 x) w

/-- Any smooth choice of `L₆ : U₅ → ℝ` witnesses `IsGenRoterType` via `genRoter_identity_51`. -/
theorem isGenRoterType_51_of_contMDiff {L₆ : U₅ → ℝ}
    (hL₆ : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞ L₆) :
    IsGenRoterType (metric51 U₅) (lc51 U₅) := by
  rw [isGenRoterType_iff]
  have hexp (c : ℝ) : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞ (fun x : U₅ ↦ Real.exp (c * x.1 0)) :=
    contMDiff_restrict_opens U₅
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 5 →L[ℝ] ℝ).contDiff).exp
        |>.contDiffOn)
  have he1 : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞ (fun x : U₅ ↦ Real.exp (-x.1 0)) := by
    simpa only [neg_one_mul] using hexp (-1)
  have h1 : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞
      (fun x : U₅ ↦ -(1 / 16 : ℝ) * Real.exp (-2 * x.1 0) * (80 * Real.exp (3 * x.1 0) -
        49 * L₆ x)) :=
    (contMDiff_const.mul (hexp (-2))).mul
      ((contMDiff_const.mul (hexp 3)).sub (contMDiff_const.mul hL₆))
  have h2 : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞
      (fun x : U₅ ↦ (1 / 2 : ℝ) * Real.exp (-x.1 0) * (8 * Real.exp (3 * x.1 0) - 7 * L₆ x)) :=
    (contMDiff_const.mul he1).mul
      ((contMDiff_const.mul (hexp 3)).sub (contMDiff_const.mul hL₆))
  have hcom : ContMDiff 𝓘(ℝ, Eucl 5) 𝓘(ℝ) ∞ (fun x : U₅ ↦ 20 * Real.exp (3 * x.1 0) - 9 * L₆ x) :=
    (contMDiff_const.mul (hexp 3)).sub (contMDiff_const.mul hL₆)
  refine ⟨_, _, _, _, _, L₆, h1, h2, (contMDiff_const.mul (hexp (-3))).mul hcom,
    (contMDiff_const.mul (hexp (-2))).mul hcom, (contMDiff_const.mul (hexp (-4))).mul hcom,
    hL₆, fun x w ↦ genRoter_identity_51 L₆ x w⟩

/-- Example 5.1 is a generalized Roter-type manifold (`main.tex:706-713`). -/
theorem isGenRoterType_51 : IsGenRoterType (metric51 U₅) (lc51 U₅) :=
  isGenRoterType_51_of_contMDiff (L₆ := fun _ ↦ 0) (contMDiff_const (c := (0 : ℝ)))

/-! ### 4. Conditions `(B1)–(B4)` for `R, C, P, K, conh(R), S` -/

private def R51num (i j k l : Fin 5) : ℝ := alpha51C i j * delta4 i j k l

private def C51num (i j k l : Fin 5) : ℝ := beta51C i j * delta4 i j k l

private def K51num (i j k l : Fin 5) : ℝ := (alpha51C i j - 7 / 40) * delta4 i j k l

private def conh51num (i j k l : Fin 5) : ℝ :=
  (alpha51C i j - (1 / 3 : ℝ) * (lam51 i + lam51 j)) * delta4 i j k l

private def P51num (i j k l : Fin 5) : ℝ :=
  alpha51C i j * delta4 i j k l -
    (1 / 4 : ℝ) * (lam51 j * kd i l * kd j k - lam51 i * kd i k * kd j l)

private theorem tensor04CovForm_eq_e51
    (T : Π y : U₅, CovForm 𝓘(ℝ, Eucl 5) U₅ 3 y)
    (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hT : ∀ (x : U₅) (i j k l : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (T x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * N i j k l) :
    T = coordTensor04 U₅ (fun z i j k l ↦ e51 z i j * N i j k l) := by
  funext x; refine covForm_ext_coordVec U₅ 3 fun idx ↦ ?_
  have hvec : (fun s : Fin 4 ↦ coordVec U₅ (idx s) x) =
      ![coordVec U₅ (idx 0) x, coordVec U₅ (idx 1) x,
        coordVec U₅ (idx 2) x, coordVec U₅ (idx 3) x] := by ext s; fin_cases s <;> rfl
  rw [hvec, hT x (idx 0) (idx 1) (idx 2) (idx 3), evalCov_coordTensor04_coordVec]

private theorem evalCov_paperRiemann04_e51 (x : U₅) (i j k l : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (paperRiemann04CovForm (metric51 U₅) (lc51 U₅) x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * R51num i j k l := by
  rw [evalCov_paperRiemann04CovForm, paperRiemann04_lc51_coordVec, riemann04_51_eq_e51, R51num]

private theorem evalCov_weyl04_e51 (x : U₅) (i j k l : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (weyl04CovForm (metric51 U₅) (lc51 U₅) x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * C51num i j k l := by
  rw [evalCov_weyl04CovForm, weyl04_coordVec_eq, C51num]

private theorem evalCov_concircular04_e51 (x : U₅) (i j k l : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (concircular04CovForm (metric51 U₅) (lc51 U₅) x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * K51num i j k l := by
  simp only [evalCov_concircular04CovForm, concircular04_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperScalar_51,
    paperRiemann04_lc51_coordVec, riemann04_51_eq_e51, kulkarni_gg_coordVec, K51num]
  have hex := exp_neg_mul_exp (x.1 0)
  linear_combination -(7 / 40 : ℝ) * (e51 x.1 i j * delta4 i j k l) * hex

private theorem evalCov_conharmonic04_e51 (x : U₅) (i j k l : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (conharmonic04CovForm (metric51 U₅) (lc51 U₅) x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * conh51num i j k l := by
  simp only [evalCov_conharmonic04CovForm, conharmonic04_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_lc51_coordVec,
    riemann04_51_eq_e51, kulkarni_gS_coordVec, conh51num]
  ring

private theorem evalCov_projective04_e51 (x : U₅) (i j k l : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (projective04CovForm (metric51 U₅) (lc51 U₅) x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * P51num i j k l := by
  simp only [evalCov_projective04CovForm, projective04_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, paperRiemann04_lc51_coordVec,
    riemann04_51_eq_e51, P51num]
  change e51 x.1 i j * (alpha51C i j * delta4 i j k l) -
      (5 - 1 : ℝ)⁻¹ * (paperRicci (lc51 U₅) x (coordVec U₅ j x) (coordVec U₅ k x) *
          (metric51 U₅ x).toBilinForm (coordVec U₅ i x) (coordVec U₅ l x) -
        paperRicci (lc51 U₅) x (coordVec U₅ i x) (coordVec U₅ k x) *
          (metric51 U₅ x).toBilinForm (coordVec U₅ j x) (coordVec U₅ l x)) = _
  rw [paperRicci_kd, paperRicci_kd, metric51_kd, metric51_kd, e51_eq]
  ring

private theorem contDiffOn_e51_mul (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (i j k l : Fin 5) :
    ContDiffOn ℝ ∞ (fun z : Eucl 5 ↦ e51 z i j * N i j k l) U₅.1 := by
  have h0 : ContDiff ℝ ∞ (fun z : Eucl 5 ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 5 →L[ℝ] ℝ).contDiff
  have h4 : ContDiff ℝ ∞ (fun z : Eucl 5 ↦ z 4) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 4 : Eucl 5 →L[ℝ] ℝ).contDiff
  exact (((h0.add (contDiff_const.mul h4)).exp).mul contDiff_const).contDiffOn

private theorem coordDeriv_e51_mul_zero (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (h i j k l : Fin 5) :
    coordDeriv (fun z ↦ e51 z i j * N i j k l) h 0 =
      (kd h 0 + kd h 4 * (kd i 1 + kd j 1)) * N i j k l := by
  let L : Eucl 5 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : Eucl 5 →L[ℝ] ℝ) +
      (kd i 1 + kd j 1) • (EuclideanSpace.proj (𝕜 := ℝ) 4 : Eucl 5 →L[ℝ] ℝ)
  have hfun : (fun z : Eucl 5 ↦ e51 z i j * N i j k l) =
      fun z ↦ Real.exp (L z) * N i j k l := by funext z; simp [e51, L]
  have hdf : HasFDerivAt (fun z : Eucl 5 ↦ Real.exp (L z) * N i j k l)
      (N i j k l • Real.exp (L 0) • L) 0 :=
    ((Real.hasDerivAt_exp (L 0)).comp_hasFDerivAt 0 L.hasFDerivAt).mul_const (N i j k l)
  rw [coordDeriv_def, hfun, hdf.fderiv]
  simp only [smul_apply, smul_eq_mul, map_zero, Real.exp_zero, one_mul]
  have hLh : L (EuclideanSpace.single h (1 : ℝ)) = kd h 0 + kd h 4 * (kd i 1 + kd j 1) := by
    fin_cases h <;> simp [L, kd]
  rw [mul_comm (N i j k l), hLh]

private theorem gamma51_at0 (i j k : Fin 5) :
    gamma51 0 i j k =
      (1 / 2 : ℝ) * (kd i 0 * kd j k + kd i 4 * kd j 1 * kd k 1 +
        kd j 0 * kd i k + kd j 4 * kd i 1 * kd k 1 -
        kd k 0 * kd i j - kd k 4 * kd i 1 * kd j 1) := by
  have h0 : (0 : Eucl 5) 4 = 0 := rfl
  rw [gamma51_apply, h0, Real.exp_zero, ite_self, mul_one, mul_one]; rfl

private def deriv51At0 (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (h i j k l : Fin 5) : ℝ :=
  (kd h 0 + kd h 4 * (kd i 1 + kd j 1)) * N i j k l -
    ∑ m : Fin 5,
      (gamma51 0 h i m * N m j k l + gamma51 0 h j m * N i m k l +
       gamma51 0 h k m * N i j m l + gamma51 0 h l m * N i j k m)

private def cyc51At0 (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (h i j k l : Fin 5) : ℝ :=
  deriv51At0 N h i j k l + deriv51At0 N i j h k l + deriv51At0 N j h i k l

private theorem covDeriv0k_e51_at_zero (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (h i j k l : Fin 5) :
    covDeriv0k (lc51 U₅) 3 (coordTensor04 U₅ (fun z a b c d ↦ e51 z a b * N a b c d)) pt51
        (coordVec U₅ h pt51)
        ![coordVec U₅ i pt51, coordVec U₅ j pt51, coordVec U₅ k pt51, coordVec U₅ l pt51] =
      deriv51At0 N h i j k l := by
  have hcov :
      covDeriv0k (lc51 U₅) 3 (coordTensor04 U₅ (fun z a b c d ↦ e51 z a b * N a b c d)) pt51
          (coordVec U₅ h pt51)
          ![coordVec U₅ i pt51, coordVec U₅ j pt51, coordVec U₅ k pt51, coordVec U₅ l pt51] =
        coordDeriv (fun z ↦ e51 z i j * N i j k l) h pt51.1 -
          ∑ m : Fin 5,
            (coordChristoffel G51 G51inv pt51.1 h i m * (e51 pt51.1 m j * N m j k l) +
             coordChristoffel G51 G51inv pt51.1 h j m * (e51 pt51.1 i m * N i m k l) +
             coordChristoffel G51 G51inv pt51.1 h k m * (e51 pt51.1 i j * N i j m l) +
             coordChristoffel G51 G51inv pt51.1 h l m * (e51 pt51.1 i j * N i j k m)) := by
    rw [lc51_def]
    exact covDeriv0k_coordTensor04 U₅ G51 G51inv (contDiffOn_G51 U₅)
      (fun y _ ↦ isSymm_G51 y) (fun y _ ↦ mul_G51_G51inv y)
      (contDiffOn_e51_mul N) pt51 h i j k l
  rw [hcov]
  have hpt : pt51.1 = 0 := rfl
  simp_rw [hpt, coordDeriv_e51_mul_zero, coordChristoffel_G51, e51_zero, one_mul]; rfl

private theorem not_condB1_e51 {T : Π y : U₅, CovForm 𝓘(ℝ, Eucl 5) U₅ 3 y}
    (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hTeq : T = coordTensor04 U₅ (fun z a b c d ↦ e51 z a b * N a b c d))
    (h i j k l : Fin 5) (hne : cyc51At0 N h i j k l ≠ 0) :
    ¬ CondB1 (lc51 U₅) T := by
  intro hB1
  have heq := (condB1_iff_coordVec U₅ (lc51 U₅) T).mp hB1 pt51 h i j k l
  rw [hTeq, covDeriv0k_e51_at_zero, covDeriv0k_e51_at_zero, covDeriv0k_e51_at_zero] at heq
  exact hne heq

/-- Condition `(B1)` holds globally for `R` on `U₅`. -/
theorem condB1_riemann_51 :
    CondB1 (lc51 U₅) (paperRiemann04CovForm (metric51 U₅) (lc51 U₅)) := by
  have hp := (isProperGenCurvTensor_iff (lc51 U₅) (metric51 U₅) (paperRiemann (lc51 U₅))).mp
    (isProperGenCurvTensor_paperRiemann (metric51 U₅) (lc51 U₅) (isLeviCivita_lc51 U₅))
  have heq : (fun y : U₅ ↦ mlToCovForm 3 (lower13 (metric51 U₅) (paperRiemann (lc51 U₅)) y)) =
      paperRiemann04CovForm (metric51 U₅) (lc51 U₅) := by
    funext y; refine covForm_ext 𝓘(ℝ, Eucl 5) U₅ 3 fun w ↦ ?_
    rw [evalCov_mlToCovForm, evalCov_paperRiemann04CovForm, lower13_apply, paperRiemann04_apply]
  rw [heq] at hp
  exact hp.2

/-- Condition `(B1)` fails for the Weyl tensor `C` on `U₅` (`main.tex:714`). -/
theorem not_condB1_weyl_51 : ¬ CondB1 (lc51 U₅) (weyl04CovForm (metric51 U₅) (lc51 U₅)) := by
  refine not_condB1_e51 C51num (tensor04CovForm_eq_e51 _ _ evalCov_weyl04_e51) 0 1 4 1 4 ?_
  simp only [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, C51num, beta51C, alpha51C,
    lam51, delta4, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num

/-- Condition `(B1)` fails for the projective tensor `P` on `U₅` (`main.tex:714`). -/
theorem not_condB1_projective_51 :
    ¬ CondB1 (lc51 U₅) (projective04CovForm (metric51 U₅) (lc51 U₅)) := by
  refine not_condB1_e51 P51num (tensor04CovForm_eq_e51 _ _ evalCov_projective04_e51) 0 1 2 1 2 ?_
  simp only [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, P51num, alpha51C, lam51,
    delta4, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num

/-- Condition `(B1)` fails for the concircular tensor `K` on `U₅` (`main.tex:714`). -/
theorem not_condB1_concircular_51 :
    ¬ CondB1 (lc51 U₅) (concircular04CovForm (metric51 U₅) (lc51 U₅)) := by
  refine not_condB1_e51 K51num (tensor04CovForm_eq_e51 _ _ evalCov_concircular04_e51)
    0 1 2 1 2 ?_
  simp only [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, K51num, alpha51C, delta4,
    kd, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num

/-- Condition `(B1)` fails for the conharmonic tensor `conh(R)` on `U₅` (`main.tex:714`). -/
theorem not_condB1_conharmonic_51 :
    ¬ CondB1 (lc51 U₅) (conharmonic04CovForm (metric51 U₅) (lc51 U₅)) := by
  refine not_condB1_e51 conh51num (tensor04CovForm_eq_e51 _ _ evalCov_conharmonic04_e51)
    0 1 2 1 2 ?_
  simp only [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, conh51num, alpha51C, lam51,
    delta4, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte]; norm_num

private theorem oneForm_eq_zero_of_coordVec (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1)
    (h : ∀ (x : U₅) (i : Fin 5), evalOneForm α x (coordVec U₅ i x) = 0) : α = 0 := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = ![v 0] by ext s; fin_cases s; rfl]
  have h1 : evalOneForm α x (v 0) = oneFormToCovForm α x (v 0) := by
    rw [evalOneForm_def, oneFormToCovForm_apply]
  rw [← evalOneForm_def α x (v 0), ← evalOneForm_def 0 x (v 0), evalOneForm_zero, h1,
    ← sum_coordProj_smul_coordVec U₅ x (v 0), map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, oneFormToCovForm_apply, ← evalOneForm_def, h, mul_zero]

private theorem eq_zero_of_condB2_e51 (T : Π y : U₅, CovForm 𝓘(ℝ, Eucl 5) U₅ 3 y)
    (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hT : ∀ (x : U₅) (i j k l : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U₅ 3 (T x)
        ![coordVec U₅ i x, coordVec U₅ j x, coordVec U₅ k x, coordVec U₅ l x] =
      e51 x.1 i j * N i j k l)
    (hw : ∀ a : Fin 5, ∃ b c d e : Fin 5, N b c d e ≠ 0 ∧ N c a d e = 0 ∧ N a b d e = 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1} (h : CondB2 T α) : α = 0 := by
  refine oneForm_eq_zero_of_coordVec α fun x a ↦ ?_
  obtain ⟨b, c, d, e, hbc, hca, hab⟩ := hw a
  have eq0 := (condB2_iff_coordVec U₅ T α).mp h x a b c d e
  rw [hT, hT, hT, hca, hab, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at eq0
  exact (mul_eq_zero.mp eq0).resolve_right (mul_ne_zero (e51_ne_zero x.1 b c) hbc)

/-- Condition `(B2)` for `R` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB2_riemann_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB2 (paperRiemann04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_e51 _ R51num evalCov_paperRiemann04_e51 (fun a ↦ ?_) h
  fin_cases a
  · exact ⟨1, 2, 1, 2, by simp [R51num, alpha51C, delta4, kd]⟩
  · exact ⟨2, 3, 2, 3, by simp [R51num, alpha51C, delta4, kd]⟩
  · exact ⟨1, 3, 1, 3, by simp [R51num, alpha51C, delta4, kd]⟩
  · exact ⟨1, 2, 1, 2, by simp [R51num, alpha51C, delta4, kd]⟩
  · exact ⟨1, 2, 1, 2, by simp [R51num, alpha51C, delta4, kd]⟩

private theorem condB2_witness_non0_block (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (h0 : N 1 2 1 2 ≠ 0 ∧ N 2 0 1 2 = 0 ∧ N 0 1 1 2 = 0)
    (h1 : N 0 2 0 2 ≠ 0 ∧ N 2 1 0 2 = 0 ∧ N 1 0 0 2 = 0)
    (h234 : N 0 1 0 1 ≠ 0 ∧ N 1 2 0 1 = 0 ∧ N 2 0 0 1 = 0 ∧
      N 1 3 0 1 = 0 ∧ N 3 0 0 1 = 0 ∧ N 1 4 0 1 = 0 ∧ N 4 0 0 1 = 0) (a : Fin 5) :
    ∃ b c d e : Fin 5, N b c d e ≠ 0 ∧ N c a d e = 0 ∧ N a b d e = 0 := by
  fin_cases a
  · exact ⟨1, 2, 1, 2, h0⟩
  · exact ⟨0, 2, 0, 2, h1⟩
  · exact ⟨0, 1, 0, 1, h234.1, h234.2.1, h234.2.2.1⟩
  · exact ⟨0, 1, 0, 1, h234.1, h234.2.2.2.1, h234.2.2.2.2.1⟩
  · exact ⟨0, 1, 0, 1, h234.1, h234.2.2.2.2.2.1, h234.2.2.2.2.2.2⟩

/-- Condition `(B2)` for `C` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB2_weyl_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB2 (weyl04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_e51 _ C51num evalCov_weyl04_e51
    (condB2_witness_non0_block C51num ?_ ?_ ?_) h <;>
    simp [C51num, beta51C, alpha51C, lam51, delta4, kd] <;> norm_num

/-- Condition `(B2)` for `K` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB2_concircular_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB2 (concircular04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_e51 _ K51num evalCov_concircular04_e51
    (condB2_witness_non0_block K51num ?_ ?_ ?_) h <;>
    simp [K51num, alpha51C, delta4, kd]; norm_num

/-- Condition `(B2)` for `conh(R)` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB2_conharmonic_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB2 (conharmonic04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_e51 _ conh51num evalCov_conharmonic04_e51
    (condB2_witness_non0_block conh51num ?_ ?_ ?_) h <;>
    simp [conh51num, alpha51C, lam51, delta4, kd]; norm_num

/-- Condition `(B2)` for `P` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB2_projective_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB2 (projective04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_e51 _ P51num evalCov_projective04_e51 (fun a ↦ ?_) h
  fin_cases a
  · exact ⟨1, 2, 2, 1, by simp [P51num, alpha51C, lam51, delta4, kd]; norm_num⟩
  · exact ⟨0, 2, 2, 0, by simp [P51num, alpha51C, lam51, delta4, kd]⟩
  · exact ⟨0, 1, 1, 0, by simp [P51num, alpha51C, lam51, delta4, kd]⟩
  · exact ⟨0, 1, 1, 0, by simp [P51num, alpha51C, lam51, delta4, kd]⟩
  · exact ⟨0, 1, 1, 0, by simp [P51num, alpha51C, lam51, delta4, kd]⟩

/-- Condition `(B3)` for `R` forces `α = 0` everywhere on `U₅`. -/
theorem eq_zero_of_condB3_riemann_51 {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1}
    (h : CondB3 (lc51 U₅) (paperRiemann04CovForm (metric51 U₅) (lc51 U₅)) α) : α = 0 := by
  refine eq_zero_of_condB2_riemann_51 ((condB2_iff _ _).mpr fun x u v w y z ↦ ?_)
  have h1 := (condB1_iff (lc51 U₅) (paperRiemann04CovForm (metric51 U₅) (lc51 U₅))).mp
    condB1_riemann_51 x u v w y z
  have h3 := (condB3_iff (lc51 U₅) (paperRiemann04CovForm (metric51 U₅) (lc51 U₅)) α).mp
    h x u v w y z
  linarith

private theorem condB3_e51_eq_at0 {T : Π y : U₅, CovForm 𝓘(ℝ, Eucl 5) U₅ 3 y}
    (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hTeq : T = coordTensor04 U₅ (fun z a b c d ↦ e51 z a b * N a b c d))
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1} (hB3 : CondB3 (lc51 U₅) T α)
    (h i j k l : Fin 5) :
    cyc51At0 N h i j k l =
      evalOneForm α pt51 (coordVec U₅ h pt51) * N i j k l +
      evalOneForm α pt51 (coordVec U₅ i pt51) * N j h k l +
      evalOneForm α pt51 (coordVec U₅ j pt51) * N h i k l := by
  have heq := (condB3_iff_coordVec U₅ (lc51 U₅) T α).mp hB3 pt51 h i j k l
  rw [hTeq, covDeriv0k_e51_at_zero, covDeriv0k_e51_at_zero, covDeriv0k_e51_at_zero,
    evalCov_coordTensor04_coordVec, evalCov_coordTensor04_coordVec,
    evalCov_coordTensor04_coordVec] at heq
  have hpt : pt51.1 = 0 := rfl
  rw [hpt, e51_zero, one_mul, e51_zero, one_mul, e51_zero, one_mul] at heq
  exact heq

private theorem not_condB3_e51_pair {T : Π y : U₅, CovForm 𝓘(ℝ, Eucl 5) U₅ 3 y}
    (N : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hTeq : T = coordTensor04 U₅ (fun z a b c d ↦ e51 z a b * N a b c d))
    (b₁ c₁ b₂ c₂ : Fin 5)
    (h1 : N c₁ 0 b₁ c₁ = 0 ∧ N 0 b₁ b₁ c₁ = 0)
    (h2 : N c₂ 0 b₂ c₂ = 0 ∧ N 0 b₂ b₂ c₂ = 0)
    (hne : cyc51At0 N 0 b₁ c₁ b₁ c₁ * N b₂ c₂ b₂ c₂ ≠
      cyc51At0 N 0 b₂ c₂ b₂ c₂ * N b₁ c₁ b₁ c₁)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1) : ¬ CondB3 (lc51 U₅) T α := by
  intro hB3
  have e1 := condB3_e51_eq_at0 N hTeq hB3 0 b₁ c₁ b₁ c₁
  have e2 := condB3_e51_eq_at0 N hTeq hB3 0 b₂ c₂ b₂ c₂
  rw [h1.1, h1.2, mul_zero, mul_zero, add_zero, add_zero] at e1
  rw [h2.1, h2.2, mul_zero, mul_zero, add_zero, add_zero] at e2
  apply hne
  linear_combination (N b₂ c₂ b₂ c₂) * e1 - (N b₁ c₁ b₁ c₁) * e2

/-- Condition `(B3)` fails for `C` for every smooth `1`-form `α` (`main.tex:714`). -/
theorem not_condB3_weyl_51 (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1) :
    ¬ CondB3 (lc51 U₅) (weyl04CovForm (metric51 U₅) (lc51 U₅)) α :=
  not_condB3_e51_pair C51num (tensor04CovForm_eq_e51 _ _ evalCov_weyl04_e51) 1 4 1 2
    (by simp [C51num, delta4, kd]) (by simp [C51num, delta4, kd])
    (by simp [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, C51num, beta51C, alpha51C,
      lam51, delta4, kd]; norm_num) α

/-- Condition `(B3)` fails for `P` for every smooth `1`-form `α` (`main.tex:714`). -/
theorem not_condB3_projective_51 (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1) :
    ¬ CondB3 (lc51 U₅) (projective04CovForm (metric51 U₅) (lc51 U₅)) α := by
  intro hB3
  have h := condB3_e51_eq_at0 P51num (tensor04CovForm_eq_e51 _ _ evalCov_projective04_e51)
    hB3 0 1 2 1 2
  simp only [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, P51num, alpha51C, lam51,
    delta4, kd, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
  norm_num at h

/-- Condition `(B3)` fails for `K` for every smooth `1`-form `α` (`main.tex:714`). -/
theorem not_condB3_concircular_51 (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1) :
    ¬ CondB3 (lc51 U₅) (concircular04CovForm (metric51 U₅) (lc51 U₅)) α :=
  not_condB3_e51_pair K51num (tensor04CovForm_eq_e51 _ _ evalCov_concircular04_e51) 1 2 1 4
    (by simp [K51num, delta4, kd]) (by simp [K51num, delta4, kd])
    (by simp [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, K51num, alpha51C, delta4,
      kd]; norm_num) α

/-- Condition `(B3)` fails for `conh(R)` for every smooth `1`-form `α` (`main.tex:714`). -/
theorem not_condB3_conharmonic_51 (α : SmoothForm 𝓘(ℝ, Eucl 5) U₅ ℝ 1) :
    ¬ CondB3 (lc51 U₅) (conharmonic04CovForm (metric51 U₅) (lc51 U₅)) α :=
  not_condB3_e51_pair conh51num (tensor04CovForm_eq_e51 _ _ evalCov_conharmonic04_e51) 1 2 2 3
    (by simp [conh51num, delta4, kd]) (by simp [conh51num, delta4, kd])
    (by simp [cyc51At0, deriv51At0, Fin.sum_univ_five, gamma51_at0, conh51num, alpha51C, lam51,
      delta4, kd]; norm_num) α

private theorem contDiffOn_S51 (a b : Fin 5) : ContDiffOn ℝ ∞ (fun z ↦ S51 z a b) U₅.1 := by
  have hfun : (fun z ↦ S51 z a b) = fun z ↦ lam51 a * d51 z a * kd a b :=
    funext fun z ↦ S51_apply_kd z a b
  rw [hfun]
  by_cases ha : a = 1
  · subst ha
    have h4 : ContDiff ℝ ∞ (fun z : Eucl 5 ↦ Real.exp (z 4)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 4 : Eucl 5 →L[ℝ] ℝ).contDiff.exp
    simpa only [d51, ↓reduceIte] using ((contDiff_const.mul h4).mul contDiff_const).contDiffOn
  · simp only [d51, ha, ↓reduceIte]; exact contDiffOn_const

private theorem coordDeriv_S51 (i k l : Fin 5) (x : Eucl 5) :
    coordDeriv (fun z ↦ S51 z k l) i x = kd i 4 * kd k 1 * kd k l * Real.exp (x 4) := by
  have hfun : (fun z ↦ S51 z k l) = fun z ↦ lam51 k * d51 z k * kd k l :=
    funext fun z ↦ S51_apply_kd z k l
  rw [hfun]
  by_cases hk : k = 1
  · subst hk
    let L : Eucl 5 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 4
    have hl1 : lam51 1 = 1 := rfl
    have hdf : HasFDerivAt (fun z : Eucl 5 ↦ Real.exp (L z) * kd 1 l)
        (kd 1 l • Real.exp (L x) • L) x :=
      ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt).mul_const (kd 1 l)
    have hfun1 : (fun z : Eucl 5 ↦ lam51 1 * d51 z 1 * kd 1 l) =
        fun z ↦ Real.exp (L z) * kd 1 l := by funext z; simp [d51, hl1, L]
    rw [hfun1, coordDeriv_def, hdf.fderiv]
    simp only [smul_apply, smul_eq_mul, L]
    fin_cases i <;> simp [kd]
  · have hconst : (fun z : Eucl 5 ↦ lam51 k * d51 z k * kd k l) =
        Function.const (Eucl 5) (lam51 k * kd k l) := by funext z; simp [d51, hk]
    rw [hconst, coordDeriv_def, fderiv_const]; simp [kd, hk]

private theorem paperRicciCovForm_eq_51 :
    paperRicciCovForm (lc51 U₅) = coordBilin U₅ S51 := by
  funext x; refine covForm_ext_coordVec U₅ 1 fun idx ↦ ?_
  have ht : (fun s : Fin 2 ↦ coordVec U₅ (idx s) x) =
      ![coordVec U₅ (idx 0) x, coordVec U₅ (idx 1) x] := by ext s; fin_cases s <;> rfl
  rw [ht, evalCov_paperRicciCovForm, evalCov_coordBilin_coordVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, paperRicci_lc51_coordVec]

/-- Condition `(B4)` holds globally for `S` with `phi51 U₅ = (-1/2, 0, 0, 0, 0)`
(`main.tex:715-717`). -/
theorem condB4_ricci_51 :
    CondB4 (lc51 U₅) (paperRicciCovForm (lc51 U₅)) (phi51 U₅) := by
  rw [condB4_iff_coordVec]; intro x i k l
  have hcov (a b c : Fin 5) :
      covDeriv0k (lc51 U₅) 1 (paperRicciCovForm (lc51 U₅)) x (coordVec U₅ a x)
          ![coordVec U₅ b x, coordVec U₅ c x] =
        coordDeriv (fun z ↦ S51 z b c) a x.1 -
          ∑ m : Fin 5,
            (coordChristoffel G51 G51inv x.1 a b m * S51 x.1 m c +
             coordChristoffel G51 G51inv x.1 a c m * S51 x.1 b m) := by
    rw [paperRicciCovForm_eq_51, lc51_def]
    exact covDeriv0k_coordBilin U₅ G51 G51inv (contDiffOn_G51 U₅)
      (fun y _ ↦ isSymm_G51 y) (fun y _ ↦ mul_G51_G51inv y)
      contDiffOn_S51 x a b c
  rw [hcov i k l, hcov k i l, coordDeriv_S51, coordDeriv_S51, evalCov_paperRicciCovForm,
    evalCov_paperRicciCovForm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, paperRicci_lc51_coordVec, evalOneForm_phi51]
  simp_rw [coordChristoffel_G51, S51_apply_kd]
  have hsum (a b c : Fin 5) :
      ∑ m : Fin 5,
        (gamma51 x.1 a b m * (lam51 m * d51 x.1 m * kd m c) +
         gamma51 x.1 a c m * (lam51 b * d51 x.1 b * kd b m)) =
      gamma51 x.1 a b c * (lam51 c * d51 x.1 c) + gamma51 x.1 a c b * (lam51 b * d51 x.1 b) := by
    rw [Finset.sum_add_distrib,
      Finset.sum_eq_single c (fun m _ hm ↦ by simp [kd, hm]) (by simp),
      Finset.sum_eq_single b (fun m _ hm ↦ by simp [kd, Ne.symm hm]) (by simp)]
    simp [kd]
  rw [hsum i k l, hsum k i l]
  have hgam_symm : gamma51 x.1 i k l = gamma51 x.1 k i l := by
    simpa only [coordChristoffel_G51] using coordChristoffel_symm
      (G := G51) (Ginv := G51inv) (x := x.1) isSymm_G51 i k l
  rw [hgam_symm]
  have hphi (a : Fin 5) : (if a = 0 then -(1 / 2 : ℝ) else 0) = -(1 / 2 : ℝ) * kd a 0 := by
    by_cases ha : a = 0 <;> simp [kd, ha]
  rw [hphi i, hphi k]
  have hpart (a b : Fin 5) :
      kd a 4 * kd b 1 * kd b l * Real.exp (x.1 4) -
        gamma51 x.1 a l b * (lam51 b * d51 x.1 b) =
      -(1 / 2 : ℝ) * kd a 0 * (lam51 b * d51 x.1 b * kd b l) -
      (1 / 2 : ℝ) * (kd l 0 * kd a b * (lam51 b * d51 x.1 b) +
        kd l 4 * kd a 1 * kd b 1 * Real.exp (x.1 4)) +
      (1 / 2 : ℝ) * (kd a 4 * kd b 1 * kd l 1 + kd b 4 * kd a 1 * kd l 1) *
        Real.exp (x.1 4) := by
    have hb0 : kd b 0 * (lam51 b * d51 x.1 b) = 0 := by by_cases h : b = 0 <;> simp [kd, lam51, h]
    have hb1 : kd b 1 * (lam51 b * d51 x.1 b) = kd b 1 * Real.exp (x.1 4) := by
      by_cases h : b = 1 <;> simp [kd, lam51, d51, h]
    have hb4 : kd b 4 * (lam51 b * d51 x.1 b) = kd b 4 := by
      by_cases h : b = 4 <;> simp [kd, lam51, d51, h]
    have hb1l : kd b 1 * kd b l = kd b 1 * kd l 1 := by by_cases h : b = 1 <;> simp [kd, h, eq_comm]
    have hg : gamma51 x.1 a l b =
        (1 / 2 : ℝ) * (kd a 0 * kd l b + kd a 4 * kd l 1 * kd b 1 +
          kd l 0 * kd a b + kd l 4 * kd a 1 * kd b 1 -
          kd b 0 * kd a l * d51 x.1 a - kd b 4 * kd a 1 * kd l 1 * Real.exp (x.1 4)) := by
      rw [gamma51_apply]; rfl
    rw [hg, kd_symm l b]
    linear_combination (kd a 4 * Real.exp (x.1 4)) * hb1l -
      (1 / 2 : ℝ) * kd a 4 * kd l 1 * hb1 - (1 / 2 : ℝ) * kd l 4 * kd a 1 * hb1 +
      (1 / 2 : ℝ) * kd a l * d51 x.1 a * hb0 +
      (1 / 2 : ℝ) * kd a 1 * kd l 1 * Real.exp (x.1 4) * hb4
  have hSsymm : kd i k * (lam51 k * d51 x.1 k) = kd k i * (lam51 i * d51 x.1 i) := by
    rw [kd_mul_right i k (fun p ↦ lam51 p * d51 x.1 p), kd_symm i k]
  linear_combination hpart i k - hpart k i - (1 / 2 : ℝ) * kd l 0 * hSsymm

end Papers.arxiv_1405_2181
