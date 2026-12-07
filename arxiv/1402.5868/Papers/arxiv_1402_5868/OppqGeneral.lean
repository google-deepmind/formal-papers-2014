module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. Handy, Daniel Vrinceanu, Rahul
   Gupta, "A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the
   Sextic Anharmonic and Bender-Dunne Potentials", arXiv:1402.5868v1 (17 Feb 2014),
   https://arxiv.org/abs/1402.5868, DOI: https://doi.org/10.1088/1751-8113/47/29/295203.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Hankel
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Quantization

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# General OPPQ and QES Moment Theory

This module formalizes the general Orthogonal Polynomial Projection Quantization (OPPQ) framework
and its application to quasi-exactly solvable (QES) quantum systems under standard Lean
axioms:

* Normalization of monic orthogonal polynomial sequences into the OPPQ reference basis
  `oppqPoly`, leading coefficients `oppqLead`, and consecutive norm ratios `oppqRatio`, together
  with the monic and orthonormal three-term recurrence relations.
* Hankel--Hadamard determinantal positivity, Heine's determinantal representations for monic
  orthogonal polynomials and squared norms, and the determinantal formula for orthonormal
  projection coefficients.
* Square-summability, Bessel's inequality, asymptotic decay, and Parseval's identity for OPPQ
  projection coefficients, together with linear moment-equation expansion and determinantal
  quantization conditions.
* Exact QES projection vanishing, exact QES determinantal quantization for all orders above the QES
  degree threshold, recursive QES moment identities, and parity-reduced QES moment recursions on
  the real line.

## Main declarations

* `oppqPoly`, `oppqPoly_def`, `oppqPoly_apply`, `oppqLead`, `oppqLead_def`, `oppqLead_apply`,
  `oppqRatio`, `oppqRatio_def`, `oppqRatio_apply`: normalized OPPQ polynomial basis, leading
  coefficients, and norm ratios.
* `oppqPoly_orthonormal`, `oppq_monic_recurrence`, `oppq_normRatio_sq`,
  `oppq_orthonormal_recurrence`: orthonormality and three-term recurrences for monic and normalized
  bases.
* `oppq_hankelDet_pos`, `oppq_monicPoly_det`, `oppq_proj_det`: Hankel--Hadamard positivity and
  determinantal formulas for orthogonal polynomials, squared norms, and projections.
* `oppq_bessel_and_decay`, `oppq_moment_projection`, `oppq_det_quantization`: Bessel/Parseval
  convergence and OPPQ moment-equation determinantal quantization.
* `qes_projection_vanishes`, `qes_det_vanishes_for_all_ge`, `qes_moment_recurrence`,
  `qes_parity_moment_recurrence`: QES projection vanishing, exact quantization, and recursive moment
  identities.

## Source correspondence

Sections 2.2, 2.3, 3, and 3.1, Eqs. (7)--(23) of `arXiv:1402.5868v1`:

* Section 2.2, Eq. (7): `oppqPoly`, `oppqPoly_orthonormal`.
* Section 2.2, Eqs. (8)--(16): `oppq_bessel_and_decay`, `oppq_moment_projection`,
  `oppq_det_quantization`.
* Section 2.3, Eqs. (17)--(18): `oppq_monic_recurrence`, `oppq_normRatio_sq`,
  `oppq_orthonormal_recurrence`.
* Section 2.3, Eqs. (19)--(20): `oppq_hankelDet_pos`, `oppq_monicPoly_det`, `oppq_proj_det`.
* Section 3, Eqs. (21)--(22), and Section 3.1, Eq. (23) with parity remark:
  `qes_projection_vanishes`, `qes_det_vanishes_for_all_ge`, `qes_moment_recurrence`,
  `qes_parity_moment_recurrence`.

## Formalization notes

* In `oppq_bessel_and_decay` (Section 2.2, Eqs. (13)--(14)), square-summability, Bessel's
  inequality, and projection decay $\Omega_j \to 0$ hold unconditionally, while Parseval's equality
  is proved under an exponential-integrability completeness hypothesis on `w`.
* In `oppq_hankelDet_pos` (Section 2.3, Eq. (19)), principal Hankel--Hadamard positivity ($i = 0$)
  holds unconditionally, while shifted positivity ($i = 1$) requires half-line support
  `s ⊆ Set.Ioi 0` (since even weights on `ℝ` have `m 1 = 0`).
-/

public section

open Finset Filter MeasureTheory
open scoped Polynomial Topology

namespace Papers.arxiv_1402_5868

/-! ### OPPQ reference basis and three-term recurrences -/

/-- The `j`-th orthonormal polynomial associated with a monic orthogonal polynomial sequence
`Ptilde` and squared-norm sequence `h`. -/
@[expose]
noncomputable def oppqPoly (Ptilde : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.orthonormalPoly Ptilde h j

/-- Definitional unfolding of `oppqPoly`. -/
theorem oppqPoly_def (Ptilde : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) :
    oppqPoly Ptilde h j = Polynomial.orthonormalPoly Ptilde h j :=
  rfl

/-- Application lemma for `oppqPoly`. -/
@[simp, grind =]
theorem oppqPoly_apply (Ptilde : ℕ → ℝ[X]) (h : ℕ → ℝ) (j : ℕ) :
    oppqPoly Ptilde h j = Polynomial.orthonormalPoly Ptilde h j :=
  rfl

/-- The leading coefficient of the `j`-th normalized orthogonal polynomial `oppqPoly Ptilde h j`. -/
@[expose]
noncomputable def oppqLead (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  Polynomial.orthonormalLeadingCoeff h j

/-- Definitional unfolding of `oppqLead`. -/
theorem oppqLead_def (h : ℕ → ℝ) (j : ℕ) :
    oppqLead h j = Polynomial.orthonormalLeadingCoeff h j :=
  rfl

/-- Application lemma for `oppqLead`. -/
@[simp, grind =]
theorem oppqLead_apply (h : ℕ → ℝ) (j : ℕ) :
    oppqLead h j = Polynomial.orthonormalLeadingCoeff h j :=
  rfl

/-- The consecutive leading-coefficient ratio `oppqLead h (j + 1) / oppqLead h j` of the
normalized orthogonal polynomial basis. -/
@[expose]
noncomputable def oppqRatio (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  Polynomial.orthonormalNormRatio h j

/-- Definitional unfolding of `oppqRatio`. -/
theorem oppqRatio_def (h : ℕ → ℝ) (j : ℕ) :
    oppqRatio h j = Polynomial.orthonormalNormRatio h j :=
  rfl

/-- Application lemma for `oppqRatio`. -/
@[simp, grind =]
theorem oppqRatio_apply (h : ℕ → ℝ) (j : ℕ) :
    oppqRatio h j = Polynomial.orthonormalNormRatio h j :=
  rfl

/-- The normalized basis `oppqPoly Ptilde h` forms an orthonormal polynomial system on `s` with
respect to the weight `w`. -/
theorem oppqPoly_orthonormal {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) :
    Polynomial.IsOrthonormalOn s w (oppqPoly Ptilde h) := by
  have hfun : oppqPoly Ptilde h = Polynomial.orthonormalPoly Ptilde h := by
    ext j
    rw [oppqPoly_def]
  rw [hfun]
  exact hO.isOrthonormalOn_orthonormalPoly

/-- Three-term recurrence relation for the monic orthogonal polynomials `Ptilde`. -/
theorem oppq_monic_recurrence {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) (j : ℕ) :
    (Polynomial.X - Polynomial.C (Polynomial.monicRecAlpha s w Ptilde h j)) * Ptilde j =
      Ptilde (j + 1) + Polynomial.C (Polynomial.monicRecBeta h j) * Ptilde (j - 1) := by
  have hrec := hO.three_term_recurrence j
  rw [sub_mul]
  linear_combination hrec

/-- The off-diagonal monic recurrence coefficient `monicRecBeta h (j + 1)` equals the squared
leading-coefficient ratio `(oppqLead h j / oppqLead h (j + 1)) ^ 2`. -/
theorem oppq_normRatio_sq {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) (j : ℕ) :
    Polynomial.monicRecBeta h (j + 1) = (oppqLead h j / oppqLead h (j + 1)) ^ 2 := by
  rw [Polynomial.monicRecBeta_succ, oppqLead_def, oppqLead_def,
    Polynomial.orthonormalLeadingCoeff_apply, Polynomial.orthonormalLeadingCoeff_apply]
  have hsj : Real.sqrt (h j) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos j)).ne'
  have hsj1 : Real.sqrt (h (j + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hO.normSq_pos (j + 1))).ne'
  have hdiv : (Real.sqrt (h j))⁻¹ / (Real.sqrt (h (j + 1)))⁻¹ =
      Real.sqrt (h (j + 1)) / Real.sqrt (h j) := by
    field_simp [hsj, hsj1]
  rw [hdiv, div_pow, Real.sq_sqrt (hO.normSq_pos (j + 1)).le,
    Real.sq_sqrt (hO.normSq_pos j).le]

/-- Three-term recurrence relation for the normalized orthonormal polynomials
`oppqPoly Ptilde h`. -/
theorem oppq_orthonormal_recurrence {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) (j : ℕ) :
    oppqPoly Ptilde h (j + 1) =
      (Polynomial.X - Polynomial.C (Polynomial.monicRecAlpha s w Ptilde h j)) *
          Polynomial.C (oppqRatio h j) * oppqPoly Ptilde h j -
        Polynomial.C (Polynomial.monicRecBeta h j * oppqRatio h j * oppqRatio h (j - 1)) *
          oppqPoly Ptilde h (j - 1) := by
  simp only [oppqPoly_def, oppqRatio_def]
  exact hO.orthonormal_three_term_recurrence j

/-! ### Hankel--Hadamard determinantal formulas -/

/-- Strict positivity of the principal Hankel--Hadamard determinants `hankelDet m 0 j`, and of the
shifted Hankel--Hadamard determinants `hankelDet m 1 j` when the support `s` lies in `(0, ∞)`. -/
theorem oppq_hankelDet_pos {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h m : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) (hw : ∀ x ∈ s, 0 < w x)
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) :
    (∀ j, 0 < Polynomial.hankelDet m 0 j) ∧
      (s ⊆ Set.Ioi 0 → ∀ j, 0 < Polynomial.hankelDet m 1 j) :=
  ⟨fun j ↦ hO.hankelDet_zero_pos hm j,
    fun hs j ↦ hO.hankelDet_one_pos hm hs (fun x hx ↦ (hw x hx).le) j⟩

/-- Heine's determinantal representations for the monic orthogonal polynomials `Ptilde j` and their
squared norms `h j` in terms of Hankel--Hadamard determinants. -/
theorem oppq_monicPoly_det {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h m : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h)
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (j : ℕ) :
    (∀ x : ℝ, (Ptilde j).eval x =
        (Polynomial.hankelPolyMatrix m j x).det / Polynomial.hankelDet m 0 j) ∧
      h j = Polynomial.hankelDet m 0 (j + 1) / Polynomial.hankelDet m 0 j :=
  ⟨fun x ↦ hO.eval_eq_hankelPolyMatrix_det_div hm j x, hO.normSq_eq_hankelDet_div hm j⟩

/-- Determinantal representation of the orthogonal projection coefficient
`orthoProjCoeff s (oppqPoly Ptilde h) Ψ j` in terms of the bordered Hankel projection matrix and
Hankel--Hadamard determinants. -/
theorem oppq_proj_det {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h m μ : ℕ → ℝ}
    {Ψ : ℝ → ℝ} (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h)
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) {j : ℕ}
    (hΨ : ∀ k ≤ j, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * Ψ x) s)
    (hμ : ∀ k ≤ j, μ k = ∫ x in s, x ^ k * Ψ x) :
    Polynomial.orthoProjCoeff s (oppqPoly Ptilde h) Ψ j =
      (Polynomial.hankelProjMatrix m μ j).det /
        Real.sqrt (Polynomial.hankelDet m 0 j * Polynomial.hankelDet m 0 (j + 1)) := by
  rw [Polynomial.orthoProjCoeff_def]
  have hfun : (fun x ↦ (oppqPoly Ptilde h j).eval x * Ψ x) =
      fun x ↦ (Real.sqrt (h j))⁻¹ * ((Ptilde j).eval x * Ψ x) := by
    ext x
    rw [oppqPoly_def, Polynomial.orthonormalPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      mul_assoc]
  rw [hfun, MeasureTheory.integral_const_mul]
  exact hO.orthonormal_integral_eq_hankelProjMatrix_det_div hm hΨ hμ

/-! ### OPPQ expansion, Bessel/Parseval decay, and moment quantization determinant -/

private lemma integrableOn_poly_mul_psi {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x) {Ψ : ℝ → ℝ}
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) (j : ℕ) :
    MeasureTheory.IntegrableOn (fun x ↦ (P j).eval x * Ψ x) s := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x ↦ (P j).eval x * Ψ x)
      (MeasureTheory.volume.restrict s) :=
    (P j).continuous.aestronglyMeasurable.mul hΨm
  have hdom : MeasureTheory.IntegrableOn
      (fun x ↦ ((P j).eval x * (P j).eval x * w x + Ψ x ^ 2 / w x) / 2) s :=
    ((hO.integrable j j).add hΨ2).div_const 2
  refine MeasureTheory.Integrable.mono' hdom hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
  have hwx : 0 < w x := hw x hx
  have hsq : 0 ≤ (|(P j).eval x| * Real.sqrt (w x) - |Ψ x| / Real.sqrt (w x)) ^ 2 :=
    sq_nonneg _
  have h1 : (|(P j).eval x| * Real.sqrt (w x)) ^ 2 = (P j).eval x * (P j).eval x * w x := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hwx.le]
    ring
  have h2 : (|Ψ x| / Real.sqrt (w x)) ^ 2 = Ψ x ^ 2 / w x := by
    rw [div_pow, sq_abs, Real.sq_sqrt hwx.le]
  have h3 : 2 * (|(P j).eval x| * Real.sqrt (w x)) * (|Ψ x| / Real.sqrt (w x)) =
      2 * |(P j).eval x * Ψ x| := by
    have hsne : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
    rw [abs_mul]
    field_simp [hsne]
  have hsub : (|(P j).eval x| * Real.sqrt (w x) - |Ψ x| / Real.sqrt (w x)) ^ 2 =
      (|(P j).eval x| * Real.sqrt (w x)) ^ 2 -
        2 * (|(P j).eval x| * Real.sqrt (w x)) * (|Ψ x| / Real.sqrt (w x)) +
        (|Ψ x| / Real.sqrt (w x)) ^ 2 := by
    ring
  rw [hsub, h1, h2, h3] at hsq
  rw [Real.norm_eq_abs]
  linarith

private lemma summable_orthoProjCoeff_sq {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x) {Ψ : ℝ → ℝ}
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    Summable (fun j ↦ Polynomial.orthoProjCoeff s P Ψ j ^ 2) := by
  let c : ℕ → ℝ := fun j ↦ Polynomial.orthoProjCoeff s P Ψ j
  have hInt : ∀ j, MeasureTheory.IntegrableOn (fun x ↦ (P j).eval x * Ψ x) s :=
    integrableOn_poly_mul_psi hO hs hw hΨm hΨ2
  have hbound : ∀ N : ℕ, ∑ j ∈ Finset.range N, c j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x := by
    intro N
    let S : ℝ[X] := ∑ j ∈ Finset.range N, Polynomial.C (c j) * P j
    have hS : ∀ x : ℝ, S.eval x = ∑ j ∈ Finset.range N, c j * (P j).eval x := fun x ↦ by
      simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hintSP : MeasureTheory.IntegrableOn (fun x ↦ 2 * (S.eval x * Ψ x)) s := by
      have hfun : (fun x ↦ 2 * (S.eval x * Ψ x)) =
          fun x ↦ ∑ j ∈ Finset.range N, (2 * c j) * ((P j).eval x * Ψ x) := by
        ext x
        rw [hS x, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hInt j).const_mul _
    have hintSS : MeasureTheory.IntegrableOn (fun x ↦ S.eval x * S.eval x * w x) s := by
      have hfun : (fun x ↦ S.eval x * S.eval x * w x) =
          fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (c j * c k) * ((P j).eval x * (P k).eval x * w x) := by
        ext x
        rw [hS x, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hO.integrable j k).const_mul _
    have hcross : ∫ x in s, 2 * (S.eval x * Ψ x) = 2 * ∑ j ∈ Finset.range N, c j ^ 2 := by
      have hfun : (fun x ↦ 2 * (S.eval x * Ψ x)) =
          fun x ↦ ∑ j ∈ Finset.range N, (2 * c j) * ((P j).eval x * Ψ x) := by
        ext x
        rw [hS x, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hfun, MeasureTheory.integral_finsetSum _ fun j _ ↦ (hInt j).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, ← Polynomial.orthoProjCoeff_def]
      ring
    have hdiag : ∫ x in s, S.eval x * S.eval x * w x = ∑ j ∈ Finset.range N, c j ^ 2 := by
      have hfun : (fun x ↦ S.eval x * S.eval x * w x) =
          fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (c j * c k) * ((P j).eval x * (P k).eval x * w x) := by
        ext x
        rw [hS x, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfun, MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hO.integrable j k).const_mul _]
        simp_rw [MeasureTheory.integral_const_mul, hO.ortho]
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro k _ hkj
          simp [Ne.symm hkj]
        · intro hnj
          exact absurd hj hnj
      · intro j _
        exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hO.integrable j k).const_mul _
    let g₁ : ℝ → ℝ := fun y ↦ Ψ y ^ 2 / w y
    let g₂ : ℝ → ℝ := fun y ↦ 2 * (S.eval y * Ψ y)
    let g₃ : ℝ → ℝ := fun y ↦ S.eval y * S.eval y * w y
    have hnonneg : 0 ≤ ∫ x in s, ((g₁ - g₂) + g₃) x := by
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hs] with x hx
      have hwx : 0 < w x := hw x hx
      have hsne : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hwx).ne'
      have hsq : 0 ≤ (Ψ x / Real.sqrt (w x) - S.eval x * Real.sqrt (w x)) ^ 2 := sq_nonneg _
      have heq : (Ψ x / Real.sqrt (w x) - S.eval x * Real.sqrt (w x)) ^ 2 =
          ((g₁ - g₂) + g₃) x := by
        dsimp only [g₁, g₂, g₃, Pi.add_apply, Pi.sub_apply]
        rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hwx.le]
        field_simp [hsne]
      exact heq ▸ hsq
    have hint12 : MeasureTheory.IntegrableOn (g₁ - g₂) s := hΨ2.sub hintSP
    have hadd : ∫ x in s, (g₁ - g₂ + g₃) x =
        (∫ x in s, (g₁ - g₂) x) + ∫ x in s, g₃ x :=
      MeasureTheory.integral_add hint12 hintSS
    have hsub : ∫ x in s, (g₁ - g₂) x = (∫ x in s, g₁ x) - ∫ x in s, g₂ x :=
      MeasureTheory.integral_sub hΨ2 hintSP
    rw [hadd, hsub, hcross, hdiag] at hnonneg
    linarith
  exact summable_of_sum_range_le (fun j ↦ sq_nonneg (c j)) hbound

/-- Square-summability, Bessel's inequality, asymptotic decay to zero, and Parseval's identity
(under an exponential moment condition on `w`) for the orthogonal projection coefficients of `Ψ`.
-/
theorem oppq_bessel_and_decay {s : Set ℝ} {w : ℝ → ℝ} {Ptilde : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w Ptilde h) (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 < w x) {Ψ : ℝ → ℝ}
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ2 : MeasureTheory.IntegrableOn (fun x ↦ Ψ x ^ 2 / w x) s) :
    Summable (fun j ↦ Polynomial.orthoProjCoeff s (oppqPoly Ptilde h) Ψ j ^ 2) ∧
      ∑' j, Polynomial.orthoProjCoeff s (oppqPoly Ptilde h) Ψ j ^ 2 ≤ ∫ x in s, Ψ x ^ 2 / w x ∧
      Filter.Tendsto (Polynomial.orthoProjCoeff s (oppqPoly Ptilde h) Ψ) Filter.atTop (𝓝 0) ∧
      ((∃ a : ℝ, 0 < a ∧ MeasureTheory.IntegrableOn (fun x ↦ Real.exp (a * |x|) * w x) s) →
        ∑' j, Polynomial.orthoProjCoeff s (oppqPoly Ptilde h) Ψ j ^ 2 =
          ∫ x in s, Ψ x ^ 2 / w x) := by
  have hfun : oppqPoly Ptilde h = Polynomial.orthonormalPoly Ptilde h := by
    ext j
    rw [oppqPoly_def]
  rw [hfun]
  have hOn : Polynomial.IsOrthonormalOn s w (Polynomial.orthonormalPoly Ptilde h) :=
    hO.isOrthonormalOn_orthonormalPoly
  have h1 : Summable (fun j ↦
      Polynomial.orthoProjCoeff s (Polynomial.orthonormalPoly Ptilde h) Ψ j ^ 2) :=
    summable_orthoProjCoeff_sq hOn hs hw hΨm hΨ2
  have h2 : ∑' j, Polynomial.orthoProjCoeff s (Polynomial.orthonormalPoly Ptilde h) Ψ j ^ 2 ≤
      ∫ x in s, Ψ x ^ 2 / w x :=
    hOn.tsum_orthoProjCoeff_sq_le hs hw hΨm hΨ2
  have h3 : Filter.Tendsto (Polynomial.orthoProjCoeff s (Polynomial.orthonormalPoly Ptilde h) Ψ)
      Filter.atTop (𝓝 0) :=
    hOn.tendsto_orthoProjCoeff_zero hs hw hΨm hΨ2
  have h4 : (∃ a : ℝ, 0 < a ∧ MeasureTheory.IntegrableOn (fun x ↦ Real.exp (a * |x|) * w x) s) →
      ∑' j, Polynomial.orthoProjCoeff s (Polynomial.orthonormalPoly Ptilde h) Ψ j ^ 2 =
        ∫ x in s, Ψ x ^ 2 / w x :=
    fun hexp ↦ hOn.tsum_orthoProjCoeff_sq_eq hs hw hΨm hΨ2 hexp
  exact ⟨h1, h2, h3, h4⟩

/-- Linear moment-equation expansion of the orthogonal projection coefficient
`orthoProjCoeff s P Ψ j` in terms of the missing moments `μ 0, ..., μ m_s`. -/
theorem oppq_moment_projection {s : Set ℝ} {P : ℕ → ℝ[X]} {Ψ : ℝ → ℝ}
    {M : ℕ → ℕ → ℝ} {μ : ℕ → ℝ} {j m_s : ℕ}
    (hdeg : (P j).natDegree ≤ j)
    (hInt : ∀ i ≤ j, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s)
    (hμ : ∀ i ≤ j, μ i = ∫ x in s, x ^ i * Ψ x)
    (hMom : ∀ p, μ p = ∑ ℓ ∈ Finset.range (m_s + 1), M p ℓ * μ ℓ) :
    Polynomial.orthoProjCoeff s P Ψ j =
      ∑ ℓ ∈ Finset.range (m_s + 1),
        (∑ i ∈ Finset.range (j + 1), (P j).coeff i * M i ℓ) * μ ℓ :=
  Polynomial.orthoProjCoeff_eq_sum_oppq (Ξ := fun j i ↦ (P j).coeff i)
    hdeg (fun _ _ ↦ rfl) hInt (fun i hi ↦ (hμ i hi).symm.trans (hMom i))

/-- Determinantal quantization condition: if the missing-moment vector `(μ 0, ..., μ m_s)` is
nonzero and `m_s + 1` consecutive orthogonal projections `orthoProjCoeff s P Ψ (N + η)` vanish,
then the OPPQ determinant `oppqDet (fun j i ↦ (P j).coeff i) M N m_s` vanishes. -/
theorem oppq_det_quantization {s : Set ℝ} {P : ℕ → ℝ[X]} {Ψ : ℝ → ℝ}
    {M : ℕ → ℕ → ℝ} {μ : ℕ → ℝ} {N m_s : ℕ}
    (hμ_ne : ∃ ℓ ≤ m_s, μ ℓ ≠ 0)
    (hdeg : ∀ η ≤ m_s, (P (N + η)).natDegree ≤ N + η)
    (hInt : ∀ i ≤ N + m_s, MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s)
    (hμ : ∀ i ≤ N + m_s, μ i = ∫ x in s, x ^ i * Ψ x)
    (hMom : ∀ p, μ p = ∑ ℓ ∈ Finset.range (m_s + 1), M p ℓ * μ ℓ)
    (hzero : ∀ η ≤ m_s, Polynomial.orthoProjCoeff s P Ψ (N + η) = 0) :
    Polynomial.oppqDet (fun j i ↦ (P j).coeff i) M N m_s = 0 :=
  Polynomial.oppqDet_eq_zero_of_orthoProjCoeff_eq_zero (Ξ := fun j i ↦ (P j).coeff i)
    hμ_ne hdeg (fun _ _ _ _ ↦ rfl) hInt (fun i hi ↦ (hμ i hi).symm.trans (hMom i)) hzero

/-! ### General QES truncation, exact quantization, and recursive moment identities -/

private lemma integrableOn_congr_set {s : Set ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ s, f x = g x)
    (hfm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict s))
    (hg : MeasureTheory.IntegrableOn g s) :
    MeasureTheory.IntegrableOn f s := by
  have hnull : MeasureTheory.NullMeasurableSet {x | f x ≠ g x}
      (MeasureTheory.volume.restrict s) :=
    (hfm.nullMeasurableSet_eq_fun hg.aestronglyMeasurable).compl
  have hae : g =ᵐ[MeasureTheory.volume.restrict s] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff,
      MeasureTheory.Measure.restrict_apply₀ (by simpa [ne_comm] using hnull)]
    have hempty : {x | g x ≠ f x} ∩ s = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hx hxs ↦ hx (hfg x hxs).symm
    rw [hempty, MeasureTheory.measure_empty]
  exact hg.congr hae

private lemma aestronglyMeasurable_of_pow_mul {s : Set ℝ} {Ψ : ℝ → ℝ} {i : ℕ}
    (hi : MeasureTheory.AEStronglyMeasurable (fun x ↦ x ^ i * Ψ x)
      (MeasureTheory.volume.restrict s)) :
    MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ (x ^ i)⁻¹ * (x ^ i * Ψ x)) (MeasureTheory.volume.restrict s) :=
    (measurable_id.pow_const i).inv.aestronglyMeasurable.mul hi
  refine hmeas.congr ?_
  have hzero : (MeasureTheory.volume.restrict s) ({0} : Set ℝ) = 0 :=
    nonpos_iff_eq_zero.mp ((MeasureTheory.Measure.restrict_apply_le s _).trans_eq (by simp))
  have hne : ∀ᵐ x ∂(MeasureTheory.volume.restrict s), x ≠ (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    simp [hzero]
  filter_upwards [hne] with x hx
  have hpow : x ^ i ≠ 0 := pow_ne_zero i hx
  field_simp [hpow]

private lemma exists_sum_repr_orthonormal {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) (Q : ℝ[X]) (d : ℕ) (hd : Q.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * P j := by
  induction d generalizing Q with
  | zero =>
    have hP0 : P 0 = Polynomial.C ((P 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hO.natDegree 0)
    have hQ0 : Q = Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd)
    refine ⟨fun _ ↦ Q.coeff 0 / (P 0).coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    dsimp only
    conv_rhs => arg 2; rw [hP0]
    rw [← map_mul, div_mul_cancel₀ _ (hO.coeff_self_ne_zero 0), ← hQ0]
  | succ d ih =>
    let a : ℝ := Q.coeff (d + 1) / (P (d + 1)).coeff (d + 1)
    let R : ℝ[X] := Q - Polynomial.C a * P (d + 1)
    have hR : R.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · simp [a, div_mul_cancel₀ _ (hO.coeff_self_ne_zero (d + 1))]
      · have hQk : Q.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hlt)
        have hPk : (P (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree (d + 1)]; exact hlt)
        simp [hQk, hPk]
    obtain ⟨c', hc'⟩ := ih R hR
    refine ⟨fun j ↦ if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (if j = d + 1 then a else c' j) * P j = R := by
      rw [hc']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hsum]
    simp [R]

private lemma integrableOn_pow_mul_qes {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} {Q : ℝ[X]}
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x)
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s)) (i : ℕ) :
    MeasureTheory.IntegrableOn (fun x ↦ x ^ i * Ψ x) s := by
  let R : ℝ[X] := Polynomial.X ^ i * Q
  obtain ⟨c, hc⟩ := exists_sum_repr_orthonormal hO R R.natDegree le_rfl
  have hP0 : P 0 = Polynomial.C ((P 0).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (hO.natDegree 0)
  have hP0_eval : ∀ y : ℝ, (P 0).eval y = (P 0).coeff 0 := fun y ↦ by
    conv_lhs => rw [hP0, Polynomial.eval_C]
  have hc0 : (P 0).coeff 0 ≠ 0 := hO.coeff_self_ne_zero 0
  have hRw : MeasureTheory.IntegrableOn (fun x ↦ R.eval x * w x) s := by
    have hfun : (fun x ↦ R.eval x * w x) =
        fun x ↦ ∑ j ∈ Finset.range (R.natDegree + 1),
          (c j * ((P 0).coeff 0)⁻¹) * ((P j).eval x * (P 0).eval x * w x) := by
      ext x
      conv_lhs => rw [hc]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hP0_eval x]
      field_simp [hc0]
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hO.integrable j 0).const_mul _
  have hfm : MeasureTheory.AEStronglyMeasurable (fun x ↦ x ^ i * Ψ x)
      (MeasureTheory.volume.restrict s) :=
    (continuous_pow i).aestronglyMeasurable.mul hΨm
  refine integrableOn_congr_set (fun x hx ↦ ?_) hfm hRw
  simp only [R, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hΨ x hx]
  ring

/-- Exact QES projection vanishing: if `Ψ x = Q.eval x * w x` on `s` where `Q = 0` or
`Q.natDegree ≤ d`, then `orthoProjCoeff s P Ψ j = 0` for all `j ≥ d + 1`. -/
theorem qes_projection_vanishes {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x) (hQ : Q = 0 ∨ Q.natDegree ≤ d) :
    ∀ j, d + 1 ≤ j → Polynomial.orthoProjCoeff s P Ψ j = 0 :=
  fun _ hj ↦ hO.orthoProjCoeff_eq_zero_of_mul_weight hΨ hQ (Nat.lt_of_succ_le hj)

/-- Exact QES determinantal quantization: for a QES state `Ψ x = Q.eval x * w x` with `Q = 0` or
`Q.natDegree ≤ d`, moment equation `μ p = ∑ ℓ ≤ m_s, M p ℓ * μ ℓ`, and nontrivial missing moments,
the OPPQ determinant vanishes for all orders `N ≥ d + 1`. -/
theorem qes_det_vanishes_for_all_ge {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    {M : ℕ → ℕ → ℝ} {μ : ℕ → ℝ} {m_s : ℕ}
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x) (hQ : Q = 0 ∨ Q.natDegree ≤ d)
    (hμ_ne : ∃ ℓ ≤ m_s, μ ℓ ≠ 0)
    (hμ : ∀ i, μ i = ∫ x in s, x ^ i * Ψ x)
    (hMom : ∀ p, μ p = ∑ ℓ ∈ Finset.range (m_s + 1), M p ℓ * μ ℓ) :
    ∀ N, d + 1 ≤ N → Polynomial.oppqDet (fun j i ↦ (P j).coeff i) M N m_s = 0 := by
  have hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s) := by
    by_contra hnot
    obtain ⟨ℓ, _, hℓ_ne⟩ := hμ_ne
    have hnot_int : ¬ MeasureTheory.IntegrableOn (fun x ↦ x ^ ℓ * Ψ x) s :=
      fun hint ↦ hnot (aestronglyMeasurable_of_pow_mul hint.aestronglyMeasurable)
    have hzero : μ ℓ = 0 := by
      rw [hμ ℓ]
      exact MeasureTheory.integral_undef hnot_int
    exact hℓ_ne hzero
  exact hO.qes_oppqDet_eq_zero_of_le hΨ hQ (fun _ _ _ ↦ rfl) hμ_ne
    (fun i ↦ ⟨integrableOn_pow_mul_qes hO hΨ hΨm i, (hμ i).symm.trans (hMom i)⟩)

/-- QES recursive moment identity: for any QES state `Ψ x = Q.eval x * w x` with `Q = 0` or
`Q.natDegree ≤ d`, every moment of order `j ≥ d + 1` is determined linearly by the lower-order
moments `0, ..., j - 1`. -/
theorem qes_moment_recurrence {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn s w P) {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    (hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict s))
    (hΨ : ∀ x ∈ s, Ψ x = Q.eval x * w x) (hQ : Q = 0 ∨ Q.natDegree ≤ d) :
    ∀ j, d + 1 ≤ j →
      ∫ x in s, x ^ j * Ψ x =
        -((P j).coeff j)⁻¹ *
          ∑ i ∈ Finset.range j, (P j).coeff i * ∫ x in s, x ^ i * Ψ x := by
  intro j hj
  exact Polynomial.moment_eq_neg_div_sum_of_orthoProjCoeff_eq_zero
    (qes_projection_vanishes hO hΨ hQ j hj)
    (hO.natDegree j).le
    (hO.coeff_self_ne_zero j)
    (fun i _ ↦ integrableOn_pow_mul_qes hO hΨ hΨm i)

private noncomputable def reflectedPoly (f : ℝ[X]) (d : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C ((-1 : ℝ) ^ i * f.coeff i) * Polynomial.X ^ i

private lemma reflectedPoly_eval {f : ℝ[X]} {d : ℕ} (hd : f.natDegree ≤ d) (x : ℝ) :
    (reflectedPoly f d).eval x = f.eval (-x) := by
  rw [reflectedPoly, Polynomial.eval_finsetSum, f.eval_eq_sum_range]
  have hsub :
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (-x) ^ i =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (-x) ^ i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) fun i _ hi_not ↦ ?_
    have hlt : f.natDegree < i := by
      rw [Finset.mem_range, not_lt] at hi_not
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, neg_pow]
  ring

private lemma reflectedPoly_natDegree_le (f : ℝ[X]) (d : ℕ) :
    (reflectedPoly f d).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [reflectedPoly, ← Polynomial.lcoeff_apply (R := ℝ), map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≠ k := by
    rw [Finset.mem_range] at hi
    omega
  simp [hik.symm]

private lemma reflectedPoly_coeff {f : ℝ[X]} {d : ℕ} (hd : f.natDegree ≤ d) (i : ℕ) :
    (reflectedPoly f d).coeff i = (-1 : ℝ) ^ i * f.coeff i := by
  rw [reflectedPoly, ← Polynomial.lcoeff_apply (R := ℝ), map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ∈ Finset.range (d + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hni
      exact absurd hi hni
  · have hlt : f.natDegree < i := by
      rw [Finset.mem_range, not_lt] at hi
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
    simp [hki.symm]

/-- Parity of orthonormal polynomials for an even weight on `ℝ`: if `w (-x) = w x` for all `x`,
then `(P j).coeff i = 0` whenever `i` and `j` have opposite parity (`i % 2 ≠ j % 2`). -/
theorem orthonormalPoly_coeff_eq_zero_of_even_weight {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn Set.univ w P) (hw_even : ∀ x : ℝ, w (-x) = w x)
    (j i : ℕ) (hij : i % 2 ≠ j % 2) :
    (P j).coeff i = 0 := by
  let Q : ℝ[X] := reflectedPoly (P j) j
  let R : ℝ[X] := P j - Polynomial.C ((-1 : ℝ) ^ j) * Q
  have hQ_eval : ∀ x, Q.eval x = (P j).eval (-x) := reflectedPoly_eval (hO.natDegree j).le
  have hQ_coeff : ∀ k, Q.coeff k = (-1 : ℝ) ^ k * (P j).coeff k :=
    reflectedPoly_coeff (hO.natDegree j).le
  have hR_ge : ∀ k, j ≤ k → R.coeff k = 0 := by
    intro k hk
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hQ_coeff k]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (P j).coeff j - (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * (P j).coeff j)
            = (P j).coeff j - ((-1 : ℝ) ^ j) ^ 2 * (P j).coeff j := by ring
        _ = 0 := by rw [hsq, one_mul, sub_self]
    · have hPk : (P j).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree j]; exact hlt)
      rw [hPk, mul_zero, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    cases j with
    | zero =>
      have hdeg0 : R.natDegree = 0 := Nat.le_zero.mp
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k _ ↦ hR_ge k (Nat.zero_le k))
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hR_ge 0 (le_refl 0), map_zero]
    | succ n =>
      have hdeg_le : R.natDegree ≤ n :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hR_ge k hk
      rw [hO.eq_sum_orthoProjCoeff R n hdeg_le]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m < n + 1 := Finset.mem_range.mp hm
      have hint : Polynomial.orthoProjCoeff Set.univ P (fun x ↦ R.eval x * w x) m = 0 := by
        rw [Polynomial.orthoProjCoeff_def, MeasureTheory.Measure.restrict_univ]
        have hsub : (fun x ↦ (P m).eval x * (R.eval x * w x)) =
            fun x ↦ (P m).eval x * (P (n + 1)).eval x * w x -
              (-1 : ℝ) ^ (n + 1) * ((P m).eval x * (P (n + 1)).eval (-x) * w x) := by
          ext x
          simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hQ_eval x]
          ring
        have hint1 : MeasureTheory.Integrable
            (fun x ↦ (P m).eval x * (P (n + 1)).eval x * w x) := by
          simpa using hO.integrable m (n + 1)
        have hint2 : MeasureTheory.Integrable
            (fun x ↦ (-1 : ℝ) ^ (n + 1) * ((P m).eval x * (P (n + 1)).eval (-x) * w x)) := by
          let Pm_ref : ℝ[X] := reflectedPoly (P m) m
          obtain ⟨c, hc⟩ := exists_sum_repr_orthonormal hO Pm_ref m (reflectedPoly_natDegree_le _ m)
          have hfun : ∀ x, (P m).eval x * (P (n + 1)).eval (-x) * w x =
              ∑ a ∈ Finset.range (m + 1),
                c a * ((P a).eval (-x) * (P (n + 1)).eval (-x) * w (-x)) := by
            intro x
            have href : (P m).eval x = Pm_ref.eval (-x) := by
              rw [reflectedPoly_eval (hO.natDegree m).le (-x), neg_neg]
            conv_lhs => rw [href, hc, ← hw_even x]
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
          simp_rw [hfun]
          refine MeasureTheory.Integrable.const_mul
            (MeasureTheory.integrable_finsetSum _ fun a _ ↦ ?_) _
          have ha_int : MeasureTheory.Integrable
              (fun y ↦ (P a).eval y * (P (n + 1)).eval y * w y) := by
            have ha := hO.integrable a (n + 1)
            rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_univ] at ha
            exact ha
          exact ha_int.comp_neg.const_mul (c a)
        rw [hsub, MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
        have hI1 : ∫ x : ℝ, (P m).eval x * (P (n + 1)).eval x * w x = 0 := by
          simpa using hO.integral_mul_eq_zero (Nat.ne_of_lt hmj)
        have hI2 : ∫ x : ℝ, (P m).eval x * (P (n + 1)).eval (-x) * w x = 0 := by
          let Pm_ref : ℝ[X] := reflectedPoly (P m) m
          obtain ⟨c, hc⟩ := exists_sum_repr_orthonormal hO Pm_ref m (reflectedPoly_natDegree_le _ m)
          have hneg : (∫ x : ℝ, (P m).eval x * (P (n + 1)).eval (-x) * w x) =
              ∫ x : ℝ, Pm_ref.eval x * (P (n + 1)).eval x * w x := by
            rw [← MeasureTheory.integral_neg_eq_self
              (fun x : ℝ ↦ (P m).eval x * (P (n + 1)).eval (-x) * w x) MeasureTheory.volume]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [neg_neg, hw_even x, reflectedPoly_eval (hO.natDegree m).le x]
          rw [hneg]
          have hfun : (fun x ↦ Pm_ref.eval x * (P (n + 1)).eval x * w x) =
              fun x ↦ ∑ a ∈ Finset.range (m + 1),
                c a * ((P a).eval x * (P (n + 1)).eval x * w x) := by
            ext x
            conv_lhs => rw [hc]
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
          have hint_a : ∀ a ∈ Finset.range (m + 1), MeasureTheory.Integrable
              (fun x ↦ c a * ((P a).eval x * (P (n + 1)).eval x * w x)) := fun a _ ↦ by
            have ha := hO.integrable a (n + 1)
            rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_univ] at ha
            exact ha.const_mul _
          rw [hfun, MeasureTheory.integral_finsetSum _ hint_a]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have han : a ≠ n + 1 := by
            have hlt : a < m + 1 := Finset.mem_range.mp ha
            omega
          have hortho : ∫ x : ℝ, (P a).eval x * (P (n + 1)).eval x * w x = 0 := by
            simpa using hO.integral_mul_eq_zero han
          rw [MeasureTheory.integral_const_mul, hortho, mul_zero]
        rw [hI1, hI2, mul_zero, sub_zero]
      rw [hint, map_zero, zero_mul]
  have hPj : P j = Polynomial.C ((-1 : ℝ) ^ j) * Q := sub_eq_zero.mp hR_zero
  have hcoeff_eq : (P j).coeff i = (-1 : ℝ) ^ (i + j) * (P j).coeff i := by
    calc
      (P j).coeff i
          = (Polynomial.C ((-1 : ℝ) ^ j) * Q).coeff i := by rw [← hPj]
      _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ i * (P j).coeff i) := by
            rw [Polynomial.coeff_C_mul, hQ_coeff i]
      _ = (-1 : ℝ) ^ (i + j) * (P j).coeff i := by
            rw [pow_add]
            ring
  obtain ⟨q, hq⟩ : ∃ q, i + j = 2 * q + 1 := ⟨(i + j) / 2, by omega⟩
  have hneg1 : (-1 : ℝ) ^ (i + j) = -1 := by
    rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hneg1] at hcoeff_eq
  linarith

/-- Parity-reduced QES moment recursion on `ℝ`: if `w` is even on `Set.univ` and `Ψ` has parity
`σ ∈ {0, 1}` and QES degree `d = 2 * n_star + σ`, then all moments `μ k = ∫ x, x ^ k * Ψ x` of
opposite parity (`k % 2 ≠ σ`) vanish, and for every `q : ℕ`, `μ (d + 2 * (q + 1))` is expressed
solely in terms of earlier moments `μ (2 * r + σ)` (`r ≤ n_star + q`) of the same parity `σ`. -/
theorem qes_parity_moment_recurrence {w : ℝ → ℝ} {P : ℕ → ℝ[X]}
    (hO : Polynomial.IsOrthonormalOn Set.univ w P)
    (hw_even : ∀ x : ℝ, w (-x) = w x)
    {Ψ : ℝ → ℝ} {Q : ℝ[X]} {d n_star σ : ℕ}
    (hσ : σ = 0 ∨ σ = 1) (hd : d = 2 * n_star + σ)
    (hΨ : ∀ x : ℝ, Ψ x = Q.eval x * w x) (hQ : Q = 0 ∨ Q.natDegree ≤ d)
    (hΨ_parity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x)
    {μ : ℕ → ℝ} (hμ : ∀ k, μ k = ∫ x, x ^ k * Ψ x) :
    (∀ k, k % 2 ≠ σ → μ k = 0) ∧
      (∀ q : ℕ, μ (d + 2 * (q + 1)) =
        -((P (d + 2 * (q + 1))).coeff (d + 2 * (q + 1)))⁻¹ *
          ∑ r ∈ Finset.range (n_star + q + 1),
            (P (d + 2 * (q + 1))).coeff (2 * r + σ) * μ (2 * r + σ)) := by
  have hvanish : ∀ k, k % 2 ≠ σ → μ k = 0 := by
    intro k hk
    rw [hμ k]
    have hsym : (∫ x : ℝ, x ^ k * Ψ x) = ∫ x : ℝ, (-x) ^ k * Ψ (-x) :=
      (MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x ^ k * Ψ x) MeasureTheory.volume).symm
    obtain ⟨m, hm⟩ : ∃ m, k + σ = 2 * m + 1 := ⟨(k + σ) / 2, by omega⟩
    have hneg1 : (-1 : ℝ) ^ (k + σ) = -1 := by
      rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hfun : (fun x : ℝ ↦ (-x) ^ k * Ψ (-x)) = fun x : ℝ ↦ -(x ^ k * Ψ x) := by
      ext x
      rw [neg_pow, hΨ_parity x]
      calc
        (-1 : ℝ) ^ k * x ^ k * ((-1 : ℝ) ^ σ * Ψ x)
            = (-1 : ℝ) ^ (k + σ) * (x ^ k * Ψ x) := by
              rw [pow_add]
              ring
        _ = -(x ^ k * Ψ x) := by rw [hneg1]; ring
    rw [hfun, MeasureTheory.integral_neg] at hsym
    linarith
  refine ⟨hvanish, fun q ↦ ?_⟩
  have hΨm : MeasureTheory.AEStronglyMeasurable Ψ (MeasureTheory.volume.restrict Set.univ) := by
    have hP0 : P 0 = Polynomial.C ((P 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hO.natDegree 0)
    have hc0 : (P 0).coeff 0 ≠ 0 := hO.coeff_self_ne_zero 0
    have hw_eq : w = fun x ↦ (((P 0).coeff 0) ^ 2)⁻¹ * ((P 0).eval x * (P 0).eval x * w x) := by
      ext x
      have hP0_eval : (P 0).eval x = (P 0).coeff 0 := by conv_lhs => rw [hP0, Polynomial.eval_C]
      rw [hP0_eval]
      field_simp [hc0]
    have hw_m : MeasureTheory.AEStronglyMeasurable w (MeasureTheory.volume.restrict Set.univ) := by
      rw [hw_eq]
      exact (hO.integrable 0 0).const_mul _ |>.aestronglyMeasurable
    have hfun : Ψ = fun x ↦ Q.eval x * w x := funext hΨ
    rw [hfun]
    exact Q.continuous.aestronglyMeasurable.mul hw_m
  let j : ℕ := d + 2 * (q + 1)
  have hj : d + 1 ≤ j := by omega
  have hrec := qes_moment_recurrence hO hΨm (fun x _ ↦ hΨ x) hQ j hj
  simp only [MeasureTheory.Measure.restrict_univ, ← hμ] at hrec
  rw [hrec]
  congr 1
  have hfilter :
      ∑ i ∈ Finset.range j, (P j).coeff i * μ i =
        ∑ i ∈ (Finset.range j).filter (fun i ↦ i % 2 = σ), (P j).coeff i * μ i := by
    refine (Finset.sum_filter_of_ne fun i _ hne ↦ ?_).symm
    by_contra hpar
    have hcoeff0 : (P j).coeff i = 0 := by
      refine orthonormalPoly_coeff_eq_zero_of_even_weight hO hw_even j i ?_
      have hjpar : j % 2 = σ := by omega
      rw [hjpar]
      exact hpar
    exact hne (by rw [hcoeff0, zero_mul])
  rw [hfilter]
  refine Finset.sum_bij' (fun i _ ↦ i / 2) (fun r _ ↦ 2 * r + σ) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    omega
  · intro r _
    omega
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hi_eq : i = 2 * (i / 2) + σ := by omega
    rw [← hi_eq]

end Papers.arxiv_1402_5868

end
