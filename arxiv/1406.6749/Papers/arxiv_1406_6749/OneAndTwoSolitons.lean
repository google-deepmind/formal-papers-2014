module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyi Zhu, Yonghui Kuang, "Cusp solitons to
   the long-short waves equation and the $\bar\partial$-dressing method", arXiv:1406.6749,
   https://arxiv.org/abs/1406.6749, DOI: https://doi.org/10.1016/S0034-4877(15)30003-3. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1406_6749.MatrixSplitting
public import Papers.arxiv_1406_6749.CauchyBinetMinors
public import Papers.arxiv_1406_6749.NSolitonLinearSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit One-Soliton and Two-Soliton Solutions and Source Discrepancy Counterexamples

This module specializes the $N$-soliton algebraic linear system and Cauchy–Binet minor formulas
from Section 4 of Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation
and the $\bar\partial$-dressing method* (`arXiv:1406.6749`), to the explicit one-soliton
($N = 1$) and two-soliton ($N = 2$) solutions, establishes global smooth (`ContDiff ℝ ⊤`)
regularity of the one-soliton solution across $\mathbb{R} \times \mathbb{R}$, and provides
concrete verified counterexamples for all six mathematical and typographical discrepancies in
the compiled source.

All declarations reside in `Papers.arxiv_1406_6749` and depend only on standard Lean axioms.

## Main declarations

- **Explicit one-soliton specialization ($N = 1$)**:
  - `oneSoliton_det_one_add_Mtilde_eq`, `oneSoliton_det_ne_zero`: closed-form evaluation and
    global nonvanishing of $\det(I + \tilde{M})$ for all $g_1 \in \mathbb{C}$ when
    $\mathrm{Re}\, k_1 \neq 0$, $\mathrm{Im}\, k_1 \neq 0$, and $\sigma = \pm 1$.
  - `oneSoliton_u_eq`, `oneSoliton_v_eq`: rational amplitude formulas for $u$ and $v$.
  - `oneSoliton_denom_pos`, `oneSoliton_hyperbolic_eq`: strict positivity
    $D \ge 2 - 2\,\mathrm{Re}\, k_1 / \|k_1\| > 0$ and hyperbolic $(\vartheta, D, \alpha)$
    representation for $\mathrm{Re}\, k_1 > 0$, $\mathrm{Im}\, k_1 \neq 0$, and
    $g_1 = e^{-z_1 + \mathrm{i}\varphi_1}$.
  - `contDiff_oneSoliton_u`, `contDiff_oneSoliton_v`: global `ContDiff ℝ ⊤` smoothness of the
    one-soliton fields $(x, t) \mapsto u(x, t)$ and $(x, t) \mapsto \mathrm{Re}\, v(x, t)$ on
    $\mathbb{R} \times \mathbb{R}$.
- **Explicit two-soliton specialization ($N = 2$)**:
  - `twoSolitonT`, `twoSolitonD`, `twoSolitonOmega`, `twoSolitonOmega1` (with repaired sign factor
    $k_1 + k_2 - \bar{k}_1 - \bar{k}_2$).
  - `twoSoliton_det_one_add_Mtilde_eq`, `twoSoliton_det_bordered_Mtilde_sub_eq`,
    `twoSoliton_det_bordered_M_sub_eq`, `twoSoliton_hermitian_dets_eq`,
    `twoSoliton_u_eq`, `twoSoliton_v_eq`.
- **Source discrepancy counterexamples**:
  - `erratum_d7_plus_sign_counterexample`
  - `erratum_line376_Htilde_notation_counterexample`
  - `erratum_d21_d25_prefactor_sign_counterexample`
  - `erratum_d27_printed_formula_counterexample`
  - `erratum_line470_twoSoliton_Omega1_sign_counterexample`
  - `erratum_line495_figure2_oneSoliton_smooth_no_singularity`

## Source correspondence

- Section 4 (`\label{d13}`, lines 335–341): `oneSoliton_det_one_add_Mtilde_eq`,
  `oneSoliton_det_ne_zero`, `oneSoliton_u_eq`, `oneSoliton_v_eq`.
- Section 4 (`\label{d14}`, lines 343–350): `oneSoliton_denom_pos`, `oneSoliton_hyperbolic_eq`,
  `contDiff_oneSoliton_u`, `contDiff_oneSoliton_v`.
- Section 4 (`\label{d15}`, lines 446–478): `twoSolitonT`, `twoSolitonD`,
  `twoSolitonOmega`, `twoSolitonOmega1`, `twoSoliton_det_one_add_Mtilde_eq`,
  `twoSoliton_det_bordered_Mtilde_sub_eq`, `twoSoliton_det_bordered_M_sub_eq`,
  `twoSoliton_hermitian_dets_eq`, `twoSoliton_u_eq`, `twoSoliton_v_eq`.

## Formalization Notes

1. `\label{d7}` (`cusp_LSW.tex`, line 270): `\phi(k_j) = 1 + \sum_{n,m} \dots` is printed with
   `+`, whereas substituting `\label{d6}` yields `-`, matching `\hat\phi = E - \hat\phi
   (\tilde{G} - G) H` in `\label{d8}` (`erratum_d7_plus_sign_counterexample`).
2. Line 376 (`cusp_LSW.tex`, after `\label{d19}`): `\tilde{H}` is written as `(\tilde{G} - G) H`,
   whereas `\tilde{M} = (\tilde{G} - G) H` and `\label{d19}` requires `\tilde{H} = \tilde{G} - G`
   (`erratum_line376_Htilde_notation_counterexample`).
3. `\label{d21}` (line 384) and `\label{d25}` (line 413): the printed prefactors `(-2)^\nu` and
   `(-2)^{\nu - 1}` have extra `(-1)^\nu` and `(-1)^{\nu - 1}` signs relative to the true
   Cauchy–Binet minor products `+2^\nu` and `+2^{\nu - 1}`
   (`erratum_d21_d25_prefactor_sign_counterexample`).
4. `\label{d27}` (lines 428–431): the printed expansion for `\tilde{\Omega}_1` repeats the
   `\label{d25}` Cauchy product with prefactor `(-1)^{\nu - 1} 2^\nu` instead of the bordered
   `(n_0, r_2, \dots, r_\nu)` minor product (`erratum_d27_printed_formula_counterexample`).
5. Line 470 (`N = 2` formula for `\Omega_1`): prints `(\bar{k}_1 + \bar{k}_2 - k_1 - k_2)` instead
   of `(k_1 + k_2 - \bar{k}_1 - \bar{k}_2)`
   (`erratum_line470_twoSoliton_Omega1_sign_counterexample`).
6. Line 495 (remark on Figure 2, `k_1 = 1.04 + 0.6\mathrm{i}, \sigma = 1, z_0 = 0,
   \varphi_0 = 0`): claims that the one-soliton has a singularity at its peak, whereas
   `D(x, t) \ge 1 / 4 > 0` everywhere and `(u, v)` is globally smooth (`ContDiff ℝ ⊤`) on
   `ℝ × ℝ` (`erratum_line495_figure2_oneSoliton_smooth_no_singularity`).
-/

public section

noncomputable section

namespace Papers.arxiv_1406_6749

open Matrix

/-! ### 1. Finite order-embedding summation helpers -/

private def fin0OrderEmb {N : ℕ} : Fin 0 ↪o Fin N :=
  OrderEmbedding.ofStrictMono Fin.elim0 fun a ↦ a.elim0

private lemma sum_fin0_orderEmb {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin 0 ↪o Fin N) → M) :
    (∑ e : Fin 0 ↪o Fin N, f e) = f fin0OrderEmb := by
  rw [Finset.sum_eq_single fin0OrderEmb]
  · intro e _ he; exact (he (RelEmbedding.ext fun a ↦ a.elim0)).elim
  · simp

private def finOrderEmbRefl (n : ℕ) : Fin n ↪o Fin n :=
  OrderEmbedding.ofStrictMono id fun _ _ h ↦ h

@[simp]
private lemma finOrderEmbRefl_apply (n : ℕ) (i : Fin n) : finOrderEmbRefl n i = i := rfl

private lemma sum_fin1_orderEmb_fin1 {M : Type*} [AddCommMonoid M]
    (f : (Fin 1 ↪o Fin 1) → M) :
    (∑ e : Fin 1 ↪o Fin 1, f e) = f (finOrderEmbRefl 1) := by
  rw [Finset.sum_eq_single (finOrderEmbRefl 1)]
  · intro e _ he
    refine (he (RelEmbedding.ext fun a ↦ ?_)).elim
    fin_cases a; exact Subsingleton.elim _ _
  · simp

private def fin1ToFin2Emb0 : Fin 1 ↪o Fin 2 :=
  OrderEmbedding.ofStrictMono (fun _ ↦ 0) fun a b hab ↦ by
    fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim

private def fin1ToFin2Emb1 : Fin 1 ↪o Fin 2 :=
  OrderEmbedding.ofStrictMono (fun _ ↦ 1) fun a b hab ↦ by
    fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim

@[simp]
private lemma fin1ToFin2Emb0_apply (i : Fin 1) : fin1ToFin2Emb0 i = 0 := rfl

@[simp]
private lemma fin1ToFin2Emb1_apply (i : Fin 1) : fin1ToFin2Emb1 i = 1 := rfl

private def fin2EquivOrderEmb : Fin 2 ≃ (Fin 1 ↪o Fin 2) where
  toFun i := if i = 0 then fin1ToFin2Emb0 else fin1ToFin2Emb1
  invFun e := e 0
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    refine RelEmbedding.ext fun a ↦ ?_
    fin_cases a
    rcases Fin.eq_zero_or_eq_succ (e 0) with h0 | ⟨j, hj⟩
    · simp [h0]
    · fin_cases j; simp [hj]

private lemma sum_fin1_orderEmb_fin2 {M : Type*} [AddCommMonoid M]
    (f : (Fin 1 ↪o Fin 2) → M) :
    (∑ e : Fin 1 ↪o Fin 2, f e) = f fin1ToFin2Emb0 + f fin1ToFin2Emb1 := by
  rw [← fin2EquivOrderEmb.sum_comp, Fin.sum_univ_two]; rfl

private lemma sum_fin2_orderEmb_fin2 {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 ↪o Fin 2) → M) :
    (∑ e : Fin 2 ↪o Fin 2, f e) = f (finOrderEmbRefl 2) := by
  rw [Finset.sum_eq_single (finOrderEmbRefl 2)]
  · intro e _ he
    refine (he (RelEmbedding.ext fun a ↦ ?_)).elim
    have hlt : (e 0 : ℕ) < (e 1 : ℕ) := e.strictMono (by decide : (0 : Fin 2) < 1)
    have h1 : (e 1 : ℕ) < 2 := (e 1).isLt
    fin_cases a
    · apply Fin.ext; change (e 0 : ℕ) = 0; omega
    · apply Fin.ext; change (e 1 : ℕ) = 1; omega
  · simp

/-! ### 2. Explicit one-soliton specialization ($N = 1$, `\label{d13}` and `\label{d14}`) -/

private lemma star_sub_self_eq (k₁ : ℂ) :
    starRingEnd ℂ k₁ - k₁ = -2 * Complex.I * (k₁.im : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma star_add_self_eq (k₁ : ℂ) :
    starRingEnd ℂ k₁ + k₁ = 2 * (k₁.re : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma oneSoliton_denom_cube_eq (k₁ : ℂ) :
    (starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁) =
      ((-8 * k₁.re * k₁.im ^ 2 : ℝ) : ℂ) := by
  rw [star_sub_self_eq, star_add_self_eq]
  push_cast
  rw [show (-2 * Complex.I * (k₁.im : ℂ)) ^ 2 = 4 * Complex.I ^ 2 * (k₁.im : ℂ) ^ 2 by ring,
    Complex.I_sq]
  ring

private lemma sub_star_ne_zero_of_im_ne_zero {k₁ : ℂ} (him : k₁.im ≠ 0) :
    k₁ - starRingEnd ℂ k₁ ≠ 0 := by
  intro h
  have him0 : (k₁ - starRingEnd ℂ k₁).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at him0
  exact him (by linarith)

private lemma add_star_ne_zero_of_re_ne_zero {k₁ : ℂ} (hre : k₁.re ≠ 0) :
    k₁ + starRingEnd ℂ k₁ ≠ 0 := by
  intro h
  have hre0 : (k₁ + starRingEnd ℂ k₁).re = 0 := by rw [h]; simp
  simp only [Complex.add_re, Complex.conj_re] at hre0
  exact hre (by linarith)

/-- Closed-form determinant of `1 + solitonMtilde` in the one-soliton specialization `N = 1`. -/
theorem oneSoliton_det_one_add_Mtilde_eq {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    (σ : ℝ) (g₁ : ℂ) :
    (1 + solitonMtilde ![k₁] ![starRingEnd ℂ k₁] ![g₁]
        ![(σ : ℂ) * starRingEnd ℂ g₁]).det =
      1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
        ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)) := by
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, solitonMtilde_apply,
    Fintype.sum_unique, Fin.default_eq_zero, Matrix.cons_val_zero]
  have hsub : starRingEnd ℂ k₁ - k₁ ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp (sub_star_ne_zero_of_im_ne_zero him)).symm
  have hsub' : k₁ - starRingEnd ℂ k₁ ≠ 0 := sub_star_ne_zero_of_im_ne_zero him
  have hadd : starRingEnd ℂ k₁ + k₁ ≠ 0 := by
    rw [add_comm]; exact add_star_ne_zero_of_re_ne_zero hre
  have hadd' : k₁ + starRingEnd ℂ k₁ ≠ 0 := add_star_ne_zero_of_re_ne_zero hre
  have hnorm : (‖g₁‖ : ℂ) ^ 2 = g₁ * starRingEnd ℂ g₁ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [hnorm]; field_simp; ring

/-- Global nonvanishing of `(1 + solitonMtilde).det` in the one-soliton specialization for all
`g₁ : ℂ` whenever `k₁.re ≠ 0`, `k₁.im ≠ 0`, and `σ = 1 ∨ σ = -1`. -/
theorem oneSoliton_det_ne_zero {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g₁ : ℂ) :
    (1 + solitonMtilde ![k₁] ![starRingEnd ℂ k₁] ![g₁]
        ![(σ : ℂ) * starRingEnd ℂ g₁]).det ≠ 0 ∧
      1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
        ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)) ≠ 0 := by
  have hrhs :
      1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
          ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)) ≠ 0 := by
    by_cases hg : g₁ = 0
    · simp [hg]
    · rw [oneSoliton_denom_cube_eq]
      have hden : (-8 * k₁.re * k₁.im ^ 2 : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hre) (pow_ne_zero 2 him)
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hgn : ‖g₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
      have hrew :
          1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
              ((-8 * k₁.re * k₁.im ^ 2 : ℝ) : ℂ) =
            1 + ((2 * σ * ‖g₁‖ ^ 2 / (-8 * k₁.re * k₁.im ^ 2) : ℝ) : ℂ) *
              starRingEnd ℂ k₁ := by push_cast; ring
      rw [hrew]
      intro hzero
      have him_eq :
          (1 + ((2 * σ * ‖g₁‖ ^ 2 / (-8 * k₁.re * k₁.im ^ 2) : ℝ) : ℂ) *
            starRingEnd ℂ k₁).im = 0 := by rw [hzero]; simp
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.conj_im, Complex.ofReal_im, Complex.conj_re, zero_mul, add_zero,
        mul_neg, neg_eq_zero] at him_eq
      have hcoef : 2 * σ * ‖g₁‖ ^ 2 / (-8 * k₁.re * k₁.im ^ 2) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ0) hgn) hden
      exact mul_ne_zero hcoef him him_eq
  rw [oneSoliton_det_one_add_Mtilde_eq hre him σ g₁]
  exact ⟨hrhs, hrhs⟩

/-- Explicit rational one-soliton short-wave amplitude formula for `solitonU`. -/
theorem oneSoliton_u_eq {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g₁ : ℂ) :
    solitonU ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] =
      -Complex.I * g₁ *
        (1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
          ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)))⁻¹ := by
  obtain ⟨hMt, _⟩ := oneSoliton_det_ne_zero hre him hσ g₁
  rw [(solitonU_eq_neg_I_mul_det_sub_div hMt).2]
  have hnum :
      (1 + solitonMtilde ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] +
          Matrix.vecMulVec ![g₁] (fun _ ↦ 1)).det -
        (1 + solitonMtilde ![k₁] ![starRingEnd ℂ k₁] ![g₁]
          ![(σ : ℂ) * starRingEnd ℂ g₁]).det = g₁ := by
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.cons_val_zero, mul_one]
    ring
  rw [hnum, oneSoliton_det_one_add_Mtilde_eq hre him σ g₁, div_eq_mul_inv, ← mul_assoc]

/-- Explicit rational one-soliton long-wave amplitude formula for `solitonV` and its real part. -/
theorem oneSoliton_v_eq {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g₁ : ℂ) :
    let Δ : ℂ := 1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
      ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁));
    solitonV ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] =
        -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (starRingEnd ℂ k₁ + k₁)) * ((‖Δ‖ : ℂ) ^ 2)⁻¹ ∧
      (solitonV ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁]).re =
        -(2 * σ * ‖g₁‖ ^ 2 / (2 * k₁.re)) * (‖Δ‖ ^ 2)⁻¹ := by
  dsimp only
  set Δ : ℂ := 1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
    ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  obtain ⟨hMt, hΔ⟩ := oneSoliton_det_ne_zero hre him hσ g₁
  have hM :
      (1 + solitonM ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁]).det ≠ 0 := by
    rwa [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
  have hl : ∀ j : Fin 1, (![starRingEnd ℂ k₁] : Fin 1 → ℂ) j = starRingEnd ℂ (![k₁] j) := by
    intro j; fin_cases j; rfl
  have hh : ∀ j : Fin 1,
      (![(σ : ℂ) * starRingEnd ℂ g₁] : Fin 1 → ℂ) j =
        (σ : ℂ) * starRingEnd ℂ (![g₁] j) := by
    intro j; fin_cases j; rfl
  have hsub : ∀ n j : Fin 1, (![k₁] : Fin 1 → ℂ) n - starRingEnd ℂ (![k₁] j) ≠ 0 := by
    intro n j; fin_cases n; fin_cases j; exact sub_star_ne_zero_of_im_ne_zero him
  have hadd : ∀ n j : Fin 1, (![k₁] : Fin 1 → ℂ) n + starRingEnd ℂ (![k₁] j) ≠ 0 := by
    intro n j; fin_cases n; fin_cases j; exact add_star_ne_zero_of_re_ne_zero hre
  obtain ⟨hv_eq, _⟩ := solitonV_eq_two_re hl hh hsub hadd hM
  have hdetM :
      (1 + solitonM ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁]).det = Δ := by
    rw [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
    exact oneSoliton_det_one_add_Mtilde_eq hre him σ g₁
  have hsub' : starRingEnd ℂ k₁ - k₁ ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp (sub_star_ne_zero_of_im_ne_zero him)).symm
  have hsub'' : k₁ - starRingEnd ℂ k₁ ≠ 0 := sub_star_ne_zero_of_im_ne_zero him
  have hadd' : starRingEnd ℂ k₁ + k₁ ≠ 0 := by
    rw [add_comm]; exact add_star_ne_zero_of_re_ne_zero hre
  have hadd'' : k₁ + starRingEnd ℂ k₁ ≠ 0 := add_star_ne_zero_of_re_ne_zero hre
  have hnorm_g : g₁ * starRingEnd ℂ g₁ = (‖g₁‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  set Ω₁ : ℂ := 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
    ((k₁ - starRingEnd ℂ k₁) * (k₁ + starRingEnd ℂ k₁))
  have hΩ₁ :
      (1 + solitonM ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] +
          Matrix.vecMulVec ![(σ : ℂ) * starRingEnd ℂ g₁]
            (solitonCalG ![k₁] ![starRingEnd ℂ k₁] ![g₁] -
              solitonCalGtilde ![k₁] ![starRingEnd ℂ k₁] ![g₁])).det -
        (1 + solitonM ![k₁] ![starRingEnd ℂ k₁] ![g₁]
          ![(σ : ℂ) * starRingEnd ℂ g₁]).det = Ω₁ := by
    dsimp only [Ω₁]
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.vecMulVec_apply,
      Pi.sub_apply, solitonCalG_apply, solitonCalGtilde_apply, Fintype.sum_unique,
      Fin.default_eq_zero, Matrix.cons_val_zero, add_sub_cancel_left, ← hnorm_g]
    field_simp; ring
  have hsum_conj : Ω₁ * starRingEnd ℂ Δ + Δ * starRingEnd ℂ Ω₁ =
      -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (starRingEnd ℂ k₁ + k₁)) := by
    dsimp only [Ω₁, Δ]
    simp only [map_add, map_one, map_div₀, map_mul, map_pow, map_sub, map_ofNat,
      Complex.conj_ofReal, starRingEnd_self_apply]
    field_simp; ring
  have hdiv_sum : Ω₁ / Δ + starRingEnd ℂ (Ω₁ / Δ) =
      -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (starRingEnd ℂ k₁ + k₁)) * ((‖Δ‖ : ℂ) ^ 2)⁻¹ := by
    have hΔc : starRingEnd ℂ Δ ≠ 0 := star_ne_zero.mpr hΔ
    have hnorm_Δ : Δ * starRingEnd ℂ Δ = (‖Δ‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc
      Ω₁ / Δ + starRingEnd ℂ (Ω₁ / Δ)
        = (Ω₁ * starRingEnd ℂ Δ + Δ * starRingEnd ℂ Ω₁) / (Δ * starRingEnd ℂ Δ) := by
          rw [map_div₀, div_add_div _ _ hΔ hΔc]
      _ = -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (starRingEnd ℂ k₁ + k₁)) * ((‖Δ‖ : ℂ) ^ 2)⁻¹ := by
          rw [hsum_conj, hnorm_Δ, div_eq_mul_inv]
  have htwo_re : ((2 * (Ω₁ / Δ).re : ℝ) : ℂ) = Ω₁ / Δ + starRingEnd ℂ (Ω₁ / Δ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hΩ₁, hdetM] at hv_eq
  have hv_complex :
      solitonV ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] =
        -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (starRingEnd ℂ k₁ + k₁)) * ((‖Δ‖ : ℂ) ^ 2)⁻¹ := by
    rw [hv_eq, htwo_re, hdiv_sum]
  refine ⟨hv_complex, ?_⟩
  have hv_re := congrArg Complex.re hv_complex
  rw [star_add_self_eq] at hv_re
  have hcast :
      -(2 * (σ : ℂ) * (‖g₁‖ : ℂ) ^ 2 / (2 * (k₁.re : ℂ))) * ((‖Δ‖ : ℂ) ^ 2)⁻¹ =
        ((-(2 * σ * ‖g₁‖ ^ 2 / (2 * k₁.re)) * (‖Δ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re] at hv_re
  exact hv_re

private lemma exp_add_exp_neg_ge_two (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- Strict lower bound `0 < 2 - 2 * k₁.re / ‖k₁‖ ≤ D` for the hyperbolic one-soliton denominator
whenever `0 < k₁.re`, `k₁.im ≠ 0`, and `σ = 1 ∨ σ = -1`. -/
theorem oneSoliton_denom_pos {k₁ : ℂ} (hre : 0 < k₁.re) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ϑ : ℝ) :
    0 < 2 - 2 * k₁.re / ‖k₁‖ ∧
      2 - 2 * k₁.re / ‖k₁‖ ≤
        Real.exp (2 * ϑ) + Real.exp (-2 * ϑ) - σ * (2 * k₁.re / ‖k₁‖) := by
  have hk_ne : k₁ ≠ 0 := fun h ↦ him (by rw [h]; simp)
  have hnorm_pos : 0 < ‖k₁‖ := norm_pos_iff.mpr hk_ne
  have hsq_lt : k₁.re ^ 2 < ‖k₁‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [mul_self_pos.mpr him]
  have hre_lt : k₁.re < ‖k₁‖ := by nlinarith [sq_nonneg (‖k₁‖ - k₁.re)]
  have hdiv2 : 2 * k₁.re / ‖k₁‖ < 2 := by
    rw [mul_div_assoc]; linarith [(div_lt_one hnorm_pos).mpr hre_lt]
  have hdiv_pos : 0 < 2 * k₁.re / ‖k₁‖ := by positivity
  have hσ_le : σ * (2 * k₁.re / ‖k₁‖) ≤ 2 * k₁.re / ‖k₁‖ := by
    rcases hσ with rfl | rfl <;> linarith
  have hexp : 2 ≤ Real.exp (2 * ϑ) + Real.exp (-2 * ϑ) := by
    simpa [neg_mul] using exp_add_exp_neg_ge_two (2 * ϑ)
  exact ⟨by linarith, by linarith⟩

/-- Hyperbolic `(ϑ, D, α)` representation of the one-soliton solution `(solitonU, solitonV)` for
`0 < k₁.re`, `k₁.im ≠ 0`, `σ = 1 ∨ σ = -1`, and `g₁ = Complex.exp (-z₁ + Complex.I * φ₁)`. -/
theorem oneSoliton_hyperbolic_eq {k₁ : ℂ} (hre : 0 < k₁.re) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z₁ φ₁ : ℝ) :
    let g₁ : ℂ := Complex.exp (-(z₁ : ℂ) + Complex.I * (φ₁ : ℂ));
    let ϑ : ℝ := -(1 / 2 : ℝ) *
      Real.log (2 * ‖g₁‖ ^ 2 * ‖k₁‖ / (4 * k₁.im ^ 2 * (2 * k₁.re)));
    let D : ℝ := Real.exp (2 * ϑ) + Real.exp (-2 * ϑ) - σ * (2 * k₁.re / ‖k₁‖);
    let α : ℝ := 4 * k₁.im ^ 2 / ‖k₁‖;
    -(2 * (‖g₁‖ : ℂ) ^ 2 * (‖k₁‖ : ℂ)) /
        ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)) = (Real.exp (-2 * ϑ) : ℂ) ∧
      0 < D ∧
      solitonU ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] =
        (-Complex.I / (D : ℂ)) *
          (Complex.exp ((2 * ϑ - z₁ : ℝ) + Complex.I * (φ₁ : ℂ)) -
            (σ : ℂ) * Complex.exp (-(z₁ : ℂ) + Complex.I * ((φ₁ + Complex.arg k₁ : ℝ) : ℂ))) ∧
      (solitonV ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁]).re =
        -σ * α / D := by
  dsimp only
  set g₁ : ℂ := Complex.exp (-(z₁ : ℂ) + Complex.I * (φ₁ : ℂ))
  set r₀ : ℝ := 2 * ‖g₁‖ ^ 2 * ‖k₁‖ / (4 * k₁.im ^ 2 * (2 * k₁.re))
  set ϑ : ℝ := -(1 / 2 : ℝ) * Real.log r₀
  set D : ℝ := Real.exp (2 * ϑ) + Real.exp (-2 * ϑ) - σ * (2 * k₁.re / ‖k₁‖)
  set α : ℝ := 4 * k₁.im ^ 2 / ‖k₁‖
  have hk_ne : k₁ ≠ 0 := fun h ↦ him (by rw [h]; simp)
  have hnorm_k : 0 < ‖k₁‖ := norm_pos_iff.mpr hk_ne
  have hnorm_g : 0 < ‖g₁‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have him2 : 0 < k₁.im ^ 2 := sq_pos_of_ne_zero him
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hexp_neg2ϑ : Real.exp (-2 * ϑ) = r₀ := by
    rw [show -2 * ϑ = Real.log r₀ by dsimp only [ϑ]; ring, Real.exp_log hr₀_pos]
  have hexp_2ϑ : Real.exp (2 * ϑ) = r₀⁻¹ := by
    rw [show 2 * ϑ = -(-2 * ϑ) by ring, Real.exp_neg, hexp_neg2ϑ]
  have htheta_eq :
      -(2 * (‖g₁‖ : ℂ) ^ 2 * (‖k₁‖ : ℂ)) /
          ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁)) =
        (Real.exp (-2 * ϑ) : ℂ) := by
    rw [oneSoliton_denom_cube_eq, hexp_neg2ϑ]; dsimp only [r₀]
    have hden : (k₁.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre.ne'
    have himC : (k₁.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him
    push_cast; field_simp; ring
  obtain ⟨hpos_base, hD_ge⟩ := oneSoliton_denom_pos hre him hσ ϑ
  have hD_pos : 0 < D := lt_of_lt_of_le hpos_base hD_ge
  have hσ2C : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set Δ : ℂ := 1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖g₁‖ : ℂ) ^ 2 /
    ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  obtain ⟨_, hΔ_ne⟩ := oneSoliton_det_ne_zero hre.ne' him hσ g₁
  have hΔ_simp : Δ = 1 - (σ : ℂ) * (r₀ : ℂ) * (starRingEnd ℂ k₁ / (‖k₁‖ : ℂ)) := by
    dsimp only [Δ, r₀]; rw [oneSoliton_denom_cube_eq]
    have hden : (k₁.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre.ne'
    have himC : (k₁.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him
    have hnkC : (‖k₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_k.ne'
    push_cast; field_simp; ring
  have hnorm_Δ_sq : ‖Δ‖ ^ 2 = r₀ * D := by
    have hC : ((‖Δ‖ ^ 2 : ℝ) : ℂ) = ((r₀ * D : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hΔ_simp]
      simp only [map_sub, map_one, map_mul, map_div₀, Complex.conj_ofReal,
        starRingEnd_self_apply]
      have hkk : k₁ * starRingEnd ℂ k₁ = (‖k₁‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hD_eq : D = r₀⁻¹ + r₀ - σ * (2 * k₁.re / ‖k₁‖) := by
        dsimp only [D]; rw [hexp_2ϑ, hexp_neg2ϑ]
      rw [hD_eq]
      have hnkC : (‖k₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_k.ne'
      have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      push_cast; field_simp
      calc
        ((‖k₁‖ : ℂ) - (σ : ℂ) * (r₀ : ℂ) * starRingEnd ℂ k₁) *
            ((‖k₁‖ : ℂ) - (σ : ℂ) * (r₀ : ℂ) * k₁)
          = (‖k₁‖ : ℂ) ^ 2 - (σ : ℂ) * (r₀ : ℂ) * (‖k₁‖ : ℂ) * (starRingEnd ℂ k₁ + k₁) +
              (σ : ℂ) ^ 2 * (r₀ : ℂ) ^ 2 * (k₁ * starRingEnd ℂ k₁) := by ring
        _ = (‖k₁‖ : ℂ) * ((‖k₁‖ : ℂ) * (1 + (r₀ : ℂ) ^ 2) -
              (σ : ℂ) * (r₀ : ℂ) * 2 * (k₁.re : ℂ)) := by
            rw [star_add_self_eq, hkk, hσ2C]; ring
    exact Complex.ofReal_inj.mp hC
  have hu_eq :
      solitonU ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁] =
        (-Complex.I / (D : ℂ)) *
          (Complex.exp ((2 * ϑ - z₁ : ℝ) + Complex.I * (φ₁ : ℂ)) -
            (σ : ℂ) * Complex.exp (-(z₁ : ℂ) + Complex.I * ((φ₁ + Complex.arg k₁ : ℝ) : ℂ))) := by
    rw [oneSoliton_u_eq hre.ne' him hσ g₁]
    change -Complex.I * g₁ * Δ⁻¹ = _
    have hinv_Δ : Δ⁻¹ = starRingEnd ℂ Δ / ((‖Δ‖ ^ 2 : ℝ) : ℂ) := by
      have hmul : Δ * starRingEnd ℂ Δ = ((‖Δ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsq_ne : ((‖Δ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← hmul]; exact mul_ne_zero hΔ_ne (star_ne_zero.mpr hΔ_ne)
      rw [eq_div_iff hsq_ne, ← hmul, inv_mul_cancel_left₀ hΔ_ne]
    have hconj_Δ : starRingEnd ℂ Δ = 1 - (σ : ℂ) * (r₀ : ℂ) * (k₁ / (‖k₁‖ : ℂ)) := by
      rw [hΔ_simp]; simp [Complex.conj_ofReal]
    have hk_polar : k₁ / (‖k₁‖ : ℂ) = Complex.exp (Complex.I * (Complex.arg k₁ : ℂ)) := by
      have hnkC : (‖k₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_k.ne'
      rw [div_eq_iff hnkC, mul_comm, mul_comm Complex.I]
      exact (Complex.norm_mul_exp_arg_mul_I k₁).symm
    have hexp1 :
        (r₀ : ℂ)⁻¹ * g₁ = Complex.exp ((2 * ϑ - z₁ : ℝ) + Complex.I * (φ₁ : ℂ)) := by
      have hr : (r₀ : ℂ)⁻¹ = Complex.exp ((2 * ϑ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← hexp_2ϑ, Complex.ofReal_exp]
      rw [hr]; dsimp only [g₁]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 :
        g₁ * (k₁ / (‖k₁‖ : ℂ)) =
          Complex.exp (-(z₁ : ℂ) + Complex.I * ((φ₁ + Complex.arg k₁ : ℝ) : ℂ)) := by
      rw [hk_polar]; dsimp only [g₁]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hinv_Δ, hnorm_Δ_sq, hconj_Δ]
    have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have halg :
        -Complex.I * g₁ *
            ((1 - (σ : ℂ) * (r₀ : ℂ) * (k₁ / (‖k₁‖ : ℂ))) / (((r₀ * D : ℝ) : ℂ))) =
          (-Complex.I / (D : ℂ)) * ((r₀ : ℂ)⁻¹ * g₁ - (σ : ℂ) * (g₁ * (k₁ / (‖k₁‖ : ℂ)))) := by
      push_cast; field_simp
    rw [halg, hexp1, hexp2]
  have hv_re :
      (solitonV ![k₁] ![starRingEnd ℂ k₁] ![g₁] ![(σ : ℂ) * starRingEnd ℂ g₁]).re =
        -σ * α / D := by
    rw [(oneSoliton_v_eq hre.ne' him hσ g₁).2]
    change -(2 * σ * ‖g₁‖ ^ 2 / (2 * k₁.re)) * (‖Δ‖ ^ 2)⁻¹ = -σ * α / D
    rw [hnorm_Δ_sq]; dsimp only [r₀, α]
    have hgn_ne : ‖g₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_g.ne'
    have hnk_ne : ‖k₁‖ ≠ 0 := hnorm_k.ne'
    have him2_ne : k₁.im ^ 2 ≠ 0 := him2.ne'
    have hre_ne : k₁.re ≠ 0 := hre.ne'
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp
  exact ⟨htheta_eq, hD_pos, hu_eq, hv_re⟩

private lemma contDiff_oneSoliton_components {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ₁ : ℂ) :
    let G : ℝ × ℝ → ℂ := fun p ↦ solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 0;
    let Δ : ℝ × ℝ → ℂ := fun p ↦
      1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖G p‖ : ℂ) ^ 2 /
        ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁));
    ContDiff ℝ ⊤ G ∧
      ContDiff ℝ ⊤ (fun p ↦ starRingEnd ℂ (Δ p)) ∧
      ContDiff ℝ ⊤ (fun p ↦ ‖G p‖ ^ 2) ∧
      ContDiff ℝ ⊤ (fun p ↦ (‖Δ p‖ ^ 2)⁻¹) := by
  dsimp only
  let G : ℝ × ℝ → ℂ := fun p ↦ solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 0
  let c : ℂ := 2 * (σ : ℂ) * starRingEnd ℂ k₁ /
    ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hG : ContDiff ℝ ⊤ G := by
    have harg : ContDiff ℝ ⊤
        (fun p : ℝ × ℝ ↦ Complex.I * (k₁ * (p.1 : ℂ) - k₁ ^ 2 * (p.2 : ℂ) + ξ₁)) :=
      contDiff_const.mul
        (((contDiff_const.mul h1).sub (contDiff_const.mul h2)).add contDiff_const)
    have hEq : G = fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (k₁ * p.1 - k₁ ^ 2 * p.2 + ξ₁)) := by
      ext p; simp [G, solitonPhaseG_apply]
    rw [hEq]; exact harg.cexp
  have hGconj : ContDiff ℝ ⊤ (fun p ↦ Complex.conjCLE (G p)) := Complex.conjCLE.contDiff.comp hG
  have hG_sq_eq : (fun p : ℝ × ℝ ↦ ‖G p‖ ^ 2) =
      fun p ↦ Complex.reCLM (G p * Complex.conjCLE (G p)) := by
    ext p; change ‖G p‖ ^ 2 = (G p * starRingEnd ℂ (G p)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hG_sq : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ‖G p‖ ^ 2) := by
    rw [hG_sq_eq]; exact Complex.reCLM.contDiff.comp (hG.mul hGconj)
  let Δ : ℝ × ℝ → ℂ := fun p ↦
    1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖G p‖ : ℂ) ^ 2 /
      ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  have hΔ_eq : Δ = fun p ↦ 1 + c * (G p * Complex.conjCLE (G p)) := by
    ext p; dsimp only [Δ, c]
    have hns : G p * Complex.conjCLE (G p) = (‖G p‖ : ℂ) ^ 2 := by
      change G p * starRingEnd ℂ (G p) = (‖G p‖ : ℂ) ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hns]; ring
  have hΔ : ContDiff ℝ ⊤ Δ := by
    rw [hΔ_eq]; exact contDiff_const.add (contDiff_const.mul (hG.mul hGconj))
  have hΔconj : ContDiff ℝ ⊤ (fun p ↦ starRingEnd ℂ (Δ p)) := Complex.conjCLE.contDiff.comp hΔ
  have hΔ_sq_eq : (fun p : ℝ × ℝ ↦ ‖Δ p‖ ^ 2) =
      fun p ↦ Complex.reCLM (Δ p * starRingEnd ℂ (Δ p)) := by
    ext p; change ‖Δ p‖ ^ 2 = (Δ p * starRingEnd ℂ (Δ p)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hΔ_sq : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ‖Δ p‖ ^ 2) := by
    rw [hΔ_sq_eq]; exact Complex.reCLM.contDiff.comp (hΔ.mul hΔconj)
  have hΔ_sq_ne : ∀ p : ℝ × ℝ, ‖Δ p‖ ^ 2 ≠ 0 := fun p ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (oneSoliton_det_ne_zero hre him hσ (G p)).2)
  have hΔ_inv : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (‖Δ p‖ ^ 2)⁻¹) := by
    have hdiv : ContDiff ℝ ⊤ ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) / fun p ↦ ‖Δ p‖ ^ 2) :=
      contDiff_const.div hΔ_sq hΔ_sq_ne
    simpa only [Pi.div_def, one_div] using hdiv
  exact ⟨hG, hΔconj, hG_sq, hΔ_inv⟩

/-- Global `ContDiff ℝ ⊤` smoothness on `ℝ × ℝ` of the one-soliton short-wave field `solitonU`
whenever `k₁.re ≠ 0`, `k₁.im ≠ 0`, and `σ = 1 ∨ σ = -1`. -/
theorem contDiff_oneSoliton_u {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ₁ : ℂ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      solitonU ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 j))) := by
  obtain ⟨hG, hΔconj, _, hΔ_inv⟩ := contDiff_oneSoliton_components hre him hσ ξ₁
  let G : ℝ × ℝ → ℂ := fun p ↦ solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 0
  let Δ : ℝ × ℝ → ℂ := fun p ↦
    1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖G p‖ : ℂ) ^ 2 /
      ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  have hsmooth : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ (-Complex.I * G p * starRingEnd ℂ (Δ p)) *
        (((‖Δ p‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
    ((contDiff_const.mul hG).mul hΔconj).mul (Complex.ofRealCLM.contDiff.comp hΔ_inv)
  have hfun :
      (fun p : ℝ × ℝ ↦
          solitonU ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2)
            (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 j))) =
        fun p : ℝ × ℝ ↦ (-Complex.I * G p * starRingEnd ℂ (Δ p)) *
          (((‖Δ p‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    ext p
    have hg_vec : solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 = ![G p] := by ext j; fin_cases j; rfl
    have hh_vec : (fun j : Fin 1 ↦ (σ : ℂ) * starRingEnd ℂ (![G p] j)) =
        ![(σ : ℂ) * starRingEnd ℂ (G p)] := by ext j; fin_cases j; rfl
    have hΔ_ne : Δ p ≠ 0 := (oneSoliton_det_ne_zero hre him hσ (G p)).2
    have hinv : (Δ p)⁻¹ = starRingEnd ℂ (Δ p) * (((‖Δ p‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      have hmul : Δ p * starRingEnd ℂ (Δ p) = ((‖Δ p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hΔc : starRingEnd ℂ (Δ p) ≠ 0 := star_ne_zero.mpr hΔ_ne
      calc
        (Δ p)⁻¹ = (Δ p)⁻¹ * (starRingEnd ℂ (Δ p) * (starRingEnd ℂ (Δ p))⁻¹) := by
          rw [mul_inv_cancel₀ hΔc, mul_one]
        _ = starRingEnd ℂ (Δ p) * (Δ p * starRingEnd ℂ (Δ p))⁻¹ := by
          rw [mul_inv]; ring
        _ = starRingEnd ℂ (Δ p) * (((‖Δ p‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [hmul, Complex.ofReal_inv]
    rw [hg_vec, hh_vec, oneSoliton_u_eq hre him hσ (G p)]
    change -Complex.I * G p * (Δ p)⁻¹ = _
    rw [hinv]; ring
  rwa [hfun]

/-- Global `ContDiff ℝ ⊤` smoothness on `ℝ × ℝ` of the real one-soliton long-wave field
`(solitonV ...).re` whenever `k₁.re ≠ 0`, `k₁.im ≠ 0`, and `σ = 1 ∨ σ = -1`. -/
theorem contDiff_oneSoliton_v {k₁ : ℂ} (hre : k₁.re ≠ 0) (him : k₁.im ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ξ₁ : ℂ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (solitonV ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2)
        (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 j))).re) := by
  obtain ⟨_, _, hG_sq, hΔ_inv⟩ := contDiff_oneSoliton_components hre him hσ ξ₁
  let G : ℝ × ℝ → ℂ := fun p ↦ solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 0
  let Δ : ℝ × ℝ → ℂ := fun p ↦
    1 + 2 * (σ : ℂ) * starRingEnd ℂ k₁ * (‖G p‖ : ℂ) ^ 2 /
      ((starRingEnd ℂ k₁ - k₁) ^ 2 * (starRingEnd ℂ k₁ + k₁))
  have hsmooth : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ -(2 * σ * ‖G p‖ ^ 2 / (2 * k₁.re)) * (‖Δ p‖ ^ 2)⁻¹) :=
    (((contDiff_const.mul hG_sq).div_const (2 * k₁.re)).neg).mul hΔ_inv
  have hfun :
      (fun p : ℝ × ℝ ↦
          (solitonV ![k₁] ![starRingEnd ℂ k₁] (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2)
            (fun j ↦ (σ : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 j))).re) =
        fun p : ℝ × ℝ ↦ -(2 * σ * ‖G p‖ ^ 2 / (2 * k₁.re)) * (‖Δ p‖ ^ 2)⁻¹ := by
    ext p
    have hg_vec : solitonPhaseG ![k₁] ![ξ₁] p.1 p.2 = ![G p] := by ext j; fin_cases j; rfl
    have hh_vec : (fun j : Fin 1 ↦ (σ : ℂ) * starRingEnd ℂ (![G p] j)) =
        ![(σ : ℂ) * starRingEnd ℂ (G p)] := by ext j; fin_cases j; rfl
    rw [hg_vec, hh_vec, (oneSoliton_v_eq hre him hσ (G p)).2]
  rwa [hfun]

/-! ### 3. Explicit two-soliton specialization ($N = 2$, `\label{d15}` and `\label{d17}`) -/

/-- Common Cauchy denominator product `\mathcal{T}` for the two-soliton solution (`N = 2`). -/
def twoSolitonT (k₁ k₂ : ℂ) : ℂ :=
  (starRingEnd ℂ k₁ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₁ - k₁) *
    ((starRingEnd ℂ k₁ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₁ - k₂)) *
    ((starRingEnd ℂ k₂ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₂ - k₁)) *
    ((starRingEnd ℂ k₂ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₂ - k₂))

/-- Definitional expansion of `twoSolitonT`. -/
theorem twoSolitonT_def :
    twoSolitonT = fun k₁ k₂ : ℂ ↦
      (starRingEnd ℂ k₁ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₁ - k₁) *
        ((starRingEnd ℂ k₁ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₁ - k₂)) *
        ((starRingEnd ℂ k₂ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₂ - k₁)) *
        ((starRingEnd ℂ k₂ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₂ - k₂)) := by rfl

/-- Evaluation of `twoSolitonT`. -/
@[simp, grind =]
theorem twoSolitonT_apply (k₁ k₂ : ℂ) :
    twoSolitonT k₁ k₂ =
      (starRingEnd ℂ k₁ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₁ - k₁) *
        ((starRingEnd ℂ k₁ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₁ - k₂)) *
        ((starRingEnd ℂ k₂ ^ 2 - k₁ ^ 2) * (starRingEnd ℂ k₂ - k₁)) *
        ((starRingEnd ℂ k₂ ^ 2 - k₂ ^ 2) * (starRingEnd ℂ k₂ - k₂)) := by rfl

/-- Product-over-`Fin 2` representation of `twoSolitonT`. -/
theorem twoSolitonT_eq_prod (k₁ k₂ : ℂ) :
    twoSolitonT k₁ k₂ =
      ∏ l : Fin 2, ∏ m : Fin 2,
        (starRingEnd ℂ (![k₁, k₂] l) ^ 2 - (![k₁, k₂] m) ^ 2) *
          (starRingEnd ℂ (![k₁, k₂] l) - ![k₁, k₂] m) := by
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, twoSolitonT_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Explicit two-soliton determinant `\mathcal{D} = \det(I + \tilde{M})`. -/
def twoSolitonD (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) : ℂ :=
  let k₁b := starRingEnd ℂ k₁
  let k₂b := starRingEnd ℂ k₂
  1 + 2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁)) +
    2 * (σ : ℂ) * k₁b * starRingEnd ℂ g₁ * g₂ / ((k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
    2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁)) +
    2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / ((k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂)) +
    4 * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 * k₁b * k₂b *
      ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂)) /
        twoSolitonT k₁ k₂

/-- Definitional expansion of `twoSolitonD`. -/
theorem twoSolitonD_def :
    twoSolitonD = fun (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) ↦
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      1 + 2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁)) +
        2 * (σ : ℂ) * k₁b * starRingEnd ℂ g₁ * g₂ / ((k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
        2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁)) +
        2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / ((k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂)) +
        4 * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 * k₁b * k₂b *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂)) /
            twoSolitonT k₁ k₂ := by rfl

/-- Evaluation of `twoSolitonD`. -/
@[simp, grind =]
theorem twoSolitonD_apply (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) :
    twoSolitonD σ k₁ k₂ g₁ g₂ =
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      1 + 2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁)) +
        2 * (σ : ℂ) * k₁b * starRingEnd ℂ g₁ * g₂ / ((k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
        2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁)) +
        2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / ((k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂)) +
        4 * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 * k₁b * k₂b *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂)) /
            twoSolitonT k₁ k₂ := by rfl

/-- Explicit two-soliton bordered numerator `\Omega = \det(I + \tilde{M} + g^T E) -
\det(I + \tilde{M})` for the short-wave envelope `u`. -/
def twoSolitonOmega (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) : ℂ :=
  let k₁b := starRingEnd ℂ k₁
  let k₂b := starRingEnd ℂ k₂
  g₁ + g₂ +
    2 * (σ : ℂ) * g₁ * g₂ * (k₂ ^ 2 - k₁ ^ 2) * (k₂ - k₁) *
      (k₁b * starRingEnd ℂ g₁ /
          ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁) * (k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
        k₂b * starRingEnd ℂ g₂ /
          ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁) * (k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂)))

/-- Definitional expansion of `twoSolitonOmega`. -/
theorem twoSolitonOmega_def :
    twoSolitonOmega = fun (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) ↦
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      g₁ + g₂ +
        2 * (σ : ℂ) * g₁ * g₂ * (k₂ ^ 2 - k₁ ^ 2) * (k₂ - k₁) *
          (k₁b * starRingEnd ℂ g₁ /
              ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁) * (k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
            k₂b * starRingEnd ℂ g₂ /
              ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁) * (k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂))) := by rfl

/-- Evaluation of `twoSolitonOmega`. -/
@[simp, grind =]
theorem twoSolitonOmega_apply (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) :
    twoSolitonOmega σ k₁ k₂ g₁ g₂ =
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      g₁ + g₂ +
        2 * (σ : ℂ) * g₁ * g₂ * (k₂ ^ 2 - k₁ ^ 2) * (k₂ - k₁) *
          (k₁b * starRingEnd ℂ g₁ /
              ((k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁) * (k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) +
            k₂b * starRingEnd ℂ g₂ /
              ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁) * (k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂))) := by rfl

/-- Explicit two-soliton bordered numerator `\Omega_1 = \det(I + M + h^T(\mathcal{G} -
\tilde{\mathcal{G}})) - \det(I + M)` for the long-wave amplitude `v`, incorporating the repaired
sign factor `(k₁ + k₂ - conj k₁ - conj k₂)`. -/
def twoSolitonOmega1 (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) : ℂ :=
  let k₁b := starRingEnd ℂ k₁
  let k₂b := starRingEnd ℂ k₂
  2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / (k₁ ^ 2 - k₁b ^ 2) +
    2 * (σ : ℂ) * k₁b * g₂ * starRingEnd ℂ g₁ / (k₂ ^ 2 - k₁b ^ 2) +
    2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / (k₁ ^ 2 - k₂b ^ 2) +
    2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / (k₂ ^ 2 - k₂b ^ 2) +
    4 * k₁b * k₂b * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 *
      ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂) *
        (k₁ + k₂ - k₁b - k₂b)) / twoSolitonT k₁ k₂

/-- Definitional expansion of `twoSolitonOmega1`. -/
theorem twoSolitonOmega1_def :
    twoSolitonOmega1 = fun (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) ↦
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / (k₁ ^ 2 - k₁b ^ 2) +
        2 * (σ : ℂ) * k₁b * g₂ * starRingEnd ℂ g₁ / (k₂ ^ 2 - k₁b ^ 2) +
        2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / (k₁ ^ 2 - k₂b ^ 2) +
        2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / (k₂ ^ 2 - k₂b ^ 2) +
        4 * k₁b * k₂b * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂) *
            (k₁ + k₂ - k₁b - k₂b)) / twoSolitonT k₁ k₂ := by rfl

/-- Evaluation of `twoSolitonOmega1`. -/
@[simp, grind =]
theorem twoSolitonOmega1_apply (σ : ℝ) (k₁ k₂ g₁ g₂ : ℂ) :
    twoSolitonOmega1 σ k₁ k₂ g₁ g₂ =
      let k₁b := starRingEnd ℂ k₁
      let k₂b := starRingEnd ℂ k₂
      2 * (σ : ℂ) * k₁b * (‖g₁‖ : ℂ) ^ 2 / (k₁ ^ 2 - k₁b ^ 2) +
        2 * (σ : ℂ) * k₁b * g₂ * starRingEnd ℂ g₁ / (k₂ ^ 2 - k₁b ^ 2) +
        2 * (σ : ℂ) * k₂b * g₁ * starRingEnd ℂ g₂ / (k₁ ^ 2 - k₂b ^ 2) +
        2 * (σ : ℂ) * k₂b * (‖g₂‖ : ℂ) ^ 2 / (k₂ ^ 2 - k₂b ^ 2) +
        4 * k₁b * k₂b * (‖g₁‖ : ℂ) ^ 2 * (‖g₂‖ : ℂ) ^ 2 *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂) *
            (k₁ + k₂ - k₁b - k₂b)) / twoSolitonT k₁ k₂ := by rfl

private lemma ioi_fin1_zero : Finset.Ioi (0 : Fin 1) = ∅ := by ext x; fin_cases x; simp

private lemma ioi_fin2_zero : Finset.Ioi (0 : Fin 2) = {1} := by ext x; fin_cases x <;> simp

private lemma ioi_fin2_one : Finset.Ioi (1 : Fin 2) = ∅ := by ext x; fin_cases x <;> simp

private lemma icc_one_two_eq : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

/-- Closed-form identity `(1 + solitonMtilde k l g h).det = twoSolitonD σ k₁ k₂ g₁ g₂` for
`N = 2`. -/
theorem twoSoliton_det_one_add_Mtilde_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0) :
    let k : Fin 2 → ℂ := ![k₁, k₂];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂];
    let g : Fin 2 → ℂ := ![g₁, g₂];
    let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂];
    (1 + solitonMtilde k l g h).det = twoSolitonD σ k₁ k₂ g₁ g₂ := by
  dsimp only
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hng1 : (‖g₁‖ : ℂ) ^ 2 = g₁ * starRingEnd ℂ g₁ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hng2 : (‖g₂‖ : ℂ) ^ 2 = g₂ * starRingEnd ℂ g₂ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [solitonMtilde_def,
    det_one_add_solitonHtilde_mul_solitonH_eq ![g₁, g₂]
      ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂] hsub hadd,
    icc_one_two_eq, Finset.sum_pair (by decide),
    sum_fin1_orderEmb_fin2, sum_fin1_orderEmb_fin2, sum_fin1_orderEmb_fin2,
    sum_fin2_orderEmb_fin2, sum_fin2_orderEmb_fin2]
  simp only [Fin.prod_univ_one, Fin.prod_univ_two, ioi_fin1_zero, ioi_fin2_zero, ioi_fin2_one,
    Finset.prod_empty, Finset.prod_singleton, finOrderEmbRefl_apply, fin1ToFin2Emb0_apply,
    fin1ToFin2Emb1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, twoSolitonD_apply,
    twoSolitonT_apply, hng1, hng2]
  have hfac (a b : ℂ) : (a ^ 2 - b ^ 2) * (a - b) = (b ^ 2 - a ^ 2) * (b - a) := by ring
  rw [hfac k₁ (starRingEnd ℂ k₁), hfac k₁ (starRingEnd ℂ k₂),
    hfac k₂ (starRingEnd ℂ k₁), hfac k₂ (starRingEnd ℂ k₂)]
  have hσ_term :
      (2 : ℂ) ^ 2 * (g₁ * g₂) *
          (starRingEnd ℂ k₁ * ((σ : ℂ) * starRingEnd ℂ g₁) *
            (starRingEnd ℂ k₂ * ((σ : ℂ) * starRingEnd ℂ g₂))) =
        4 * (g₁ * starRingEnd ℂ g₁) * (g₂ * starRingEnd ℂ g₂) *
          starRingEnd ℂ k₁ * starRingEnd ℂ k₂ := by
    linear_combination 4 * g₁ * g₂ * starRingEnd ℂ g₁ * starRingEnd ℂ g₂ *
      starRingEnd ℂ k₁ * starRingEnd ℂ k₂ * hσ2
  rw [hσ_term]; ring

/-- Closed-form identity for the bordered two-soliton numerator `twoSolitonOmega`. -/
theorem twoSoliton_det_bordered_Mtilde_sub_eq {σ : ℝ}
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0) :
    let k : Fin 2 → ℂ := ![k₁, k₂];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂];
    let g : Fin 2 → ℂ := ![g₁, g₂];
    let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂];
    (1 + solitonMtilde k l g h + Matrix.vecMulVec g (fun _ ↦ 1)).det -
        (1 + solitonMtilde k l g h).det =
      twoSolitonOmega σ k₁ k₂ g₁ g₂ := by
  dsimp only
  rw [solitonMtilde_def,
    det_one_add_solitonHtilde_mul_solitonH_add_vecMulVec_sub ![g₁, g₂]
      ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂] hsub hadd,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd]
  rw [sum_fin1_orderEmb_fin2, sum_fin0_orderEmb, sum_fin0_orderEmb,
    sum_fin2_orderEmb_fin2, sum_fin1_orderEmb_fin2]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, ioi_fin1_zero,
    ioi_fin2_zero, ioi_fin2_one, Finset.prod_empty, Finset.prod_singleton,
    finOrderEmbRefl_apply, fin1ToFin2Emb0_apply, fin1ToFin2Emb1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoSolitonOmega_apply]
  have hfac (a b : ℂ) : (a ^ 2 - b ^ 2) * (a - b) = (b ^ 2 - a ^ 2) * (b - a) := by ring
  rw [hfac k₁ k₂, hfac k₁ (starRingEnd ℂ k₁), hfac k₁ (starRingEnd ℂ k₂),
    hfac k₂ (starRingEnd ℂ k₁), hfac k₂ (starRingEnd ℂ k₂)]
  ring

/-- Closed-form identity for the bordered two-soliton numerator `twoSolitonOmega1` (with repaired
sign factor `(k₁ + k₂ - conj k₁ - conj k₂)`). -/
theorem twoSoliton_det_bordered_M_sub_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0) :
    let k : Fin 2 → ℂ := ![k₁, k₂];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂];
    let g : Fin 2 → ℂ := ![g₁, g₂];
    let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂];
    (1 + solitonM k l g h +
          Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
        (1 + solitonM k l g h).det =
      twoSolitonOmega1 σ k₁ k₂ g₁ g₂ := by
  dsimp only
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hng1 : (‖g₁‖ : ℂ) ^ 2 = g₁ * starRingEnd ℂ g₁ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hng2 : (‖g₂‖ : ℂ) ^ 2 = g₂ * starRingEnd ℂ g₂ := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [det_one_add_solitonM_add_vecMulVec_sub_eq ![g₁, g₂]
      ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂] hsub hadd,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd]
  rw [sum_fin1_orderEmb_fin2, Fin.sum_univ_two, Fin.sum_univ_two,
    sum_fin0_orderEmb, sum_fin0_orderEmb, sum_fin0_orderEmb, sum_fin0_orderEmb,
    sum_fin2_orderEmb_fin2, Fin.sum_univ_two,
    sum_fin1_orderEmb_fin2, sum_fin1_orderEmb_fin2]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, ioi_fin1_zero,
    ioi_fin2_zero, ioi_fin2_one, Finset.prod_empty, Finset.prod_singleton,
    finOrderEmbRefl_apply, fin1ToFin2Emb0_apply, fin1ToFin2Emb1_apply,
    Function.comp_apply, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_mul, zero_div, mul_zero, add_zero, zero_add,
    twoSolitonOmega1_apply, twoSolitonT_apply, hng1, hng2]
  set k₁b := starRingEnd ℂ k₁
  set k₂b := starRingEnd ℂ k₂
  have hs00 : k₁ - k₁b ≠ 0 := hsub 0 0
  have hs01 : k₁ - k₂b ≠ 0 := hsub 0 1
  have hs10 : k₂ - k₁b ≠ 0 := hsub 1 0
  have hs11 : k₂ - k₂b ≠ 0 := hsub 1 1
  have hs00' : k₁b - k₁ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs00).symm
  have hs01' : k₂b - k₁ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs01).symm
  have hs10' : k₁b - k₂ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs10).symm
  have hs11' : k₂b - k₂ ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hs11).symm
  have hlin_diff :
      1 / ((k₂ - k₁b) * (k₂ - k₂b)) - 1 / ((k₁ - k₁b) * (k₁ - k₂b)) =
        (k₁ - k₂) * (k₁ + k₂ - k₁b - k₂b) /
          ((k₁b - k₁) * (k₁b - k₂) * (k₂b - k₁) * (k₂b - k₂)) := by field_simp; ring
  have hden_sq :
      (k₁ ^ 2 - k₁b ^ 2) * (k₁ ^ 2 - k₂b ^ 2) * ((k₂ ^ 2 - k₁b ^ 2) * (k₂ ^ 2 - k₂b ^ 2)) =
        (k₁b ^ 2 - k₁ ^ 2) * (k₁b ^ 2 - k₂ ^ 2) * (k₂b ^ 2 - k₁ ^ 2) * (k₂b ^ 2 - k₂ ^ 2) := by
    ring
  have hden_sq' :
      (k₂ ^ 2 - k₁b ^ 2) * (k₂ ^ 2 - k₂b ^ 2) * ((k₁ ^ 2 - k₁b ^ 2) * (k₁ ^ 2 - k₂b ^ 2)) =
        (k₁b ^ 2 - k₁ ^ 2) * (k₁b ^ 2 - k₂ ^ 2) * (k₂b ^ 2 - k₁ ^ 2) * (k₂b ^ 2 - k₂ ^ 2) := by
    ring
  have hpref :
      (2 : ℂ) ^ 2 * ((σ : ℂ) * starRingEnd ℂ g₁ * k₁b * ((σ : ℂ) * starRingEnd ℂ g₂ * k₂b)) =
        4 * k₁b * k₂b * starRingEnd ℂ g₁ * starRingEnd ℂ g₂ := by
    linear_combination 4 * k₁b * k₂b * starRingEnd ℂ g₁ * starRingEnd ℂ g₂ * hσ2
  rw [hpref, hden_sq, hden_sq']
  set Ssq := (k₁b ^ 2 - k₁ ^ 2) * (k₁b ^ 2 - k₂ ^ 2) * (k₂b ^ 2 - k₁ ^ 2) * (k₂b ^ 2 - k₂ ^ 2)
  have hquad :
      4 * k₁b * k₂b * starRingEnd ℂ g₁ * starRingEnd ℂ g₂ * (g₁ * g₂) *
          ((k₁b - k₂b) * 1 * 1 / ((k₂ - k₁b) * (k₂ - k₂b))) *
          ((k₁ ^ 2 - k₂ ^ 2) * 1 * ((k₁b ^ 2 - k₂b ^ 2) * 1) / Ssq) +
        4 * k₁b * k₂b * starRingEnd ℂ g₁ * starRingEnd ℂ g₂ * (g₂ * g₁) *
          ((k₁b - k₂b) * 1 * 1 / ((k₁ - k₁b) * (k₁ - k₂b))) *
          ((k₂ ^ 2 - k₁ ^ 2) * 1 * ((k₁b ^ 2 - k₂b ^ 2) * 1) / Ssq) =
      4 * k₁b * k₂b * (g₁ * starRingEnd ℂ g₁) * (g₂ * starRingEnd ℂ g₂) *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2)) / Ssq *
          (1 / ((k₂ - k₁b) * (k₂ - k₂b)) - 1 / ((k₁ - k₁b) * (k₁ - k₂b))) := by ring
  have hT_eq :
      (k₁b ^ 2 - k₁ ^ 2) * (k₁b - k₁) * ((k₁b ^ 2 - k₂ ^ 2) * (k₁b - k₂)) *
          ((k₂b ^ 2 - k₁ ^ 2) * (k₂b - k₁)) * ((k₂b ^ 2 - k₂ ^ 2) * (k₂b - k₂)) =
        Ssq * ((k₁b - k₁) * (k₁b - k₂) * (k₂b - k₁) * (k₂b - k₂)) := by dsimp only [Ssq]; ring
  rw [hquad, hlin_diff, hT_eq, div_mul_div_comm]
  generalize Ssq * ((k₁b - k₁) * (k₁b - k₂) * (k₂b - k₁) * (k₂b - k₂)) = Tden
  simp only [mul_one, one_mul, pow_one, div_eq_mul_inv]
  ring

/-- Hermitian determinant relations for `N = 2`: `det(1 + M) = twoSolitonD`,
`det(1 - N) = conj twoSolitonD`, and the `1 - N` bordered difference equals
`-conj twoSolitonOmega1`. -/
theorem twoSoliton_hermitian_dets_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0) :
    let k : Fin 2 → ℂ := ![k₁, k₂];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂];
    let g : Fin 2 → ℂ := ![g₁, g₂];
    let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂];
    (1 + solitonM k l g h).det = twoSolitonD σ k₁ k₂ g₁ g₂ ∧
      (1 - solitonN k l g h).det = starRingEnd ℂ (twoSolitonD σ k₁ k₂ g₁ g₂) ∧
      (1 - solitonN k l g h +
            Matrix.vecMulVec h (solitonCalG k l g + solitonCalGtilde k l g)).det -
          (1 - solitonN k l g h).det =
        -starRingEnd ℂ (twoSolitonOmega1 σ k₁ k₂ g₁ g₂) := by
  dsimp only
  let k : Fin 2 → ℂ := ![k₁, k₂]
  let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂]
  let g : Fin 2 → ℂ := ![g₁, g₂]
  let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂]
  have hl : ∀ j : Fin 2, l j = starRingEnd ℂ (k j) := by intro j; fin_cases j <;> rfl
  have hh : ∀ j : Fin 2, h j = (σ : ℂ) * starRingEnd ℂ (g j) := by intro j; fin_cases j <;> rfl
  have hsub' : ∀ n j : Fin 2, k n - starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl j]; exact hsub n j
  have hadd' : ∀ n j : Fin 2, k n + starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl j]; exact hadd n j
  have hM : (1 + solitonM k l g h).det = twoSolitonD σ k₁ k₂ g₁ g₂ := by
    rw [← det_one_add_solitonMtilde_eq_det_one_add_solitonM]
    exact twoSoliton_det_one_add_Mtilde_eq hσ g₁ g₂ hsub hadd
  refine ⟨hM, ?_, ?_⟩
  · rw [det_one_sub_solitonN_eq_star_det_one_add_solitonM hl hh hsub' hadd', hM]
  · rw [det_one_sub_solitonN_add_vecMulVec_sub_eq_neg_star hl hh hsub' hadd',
      twoSoliton_det_bordered_M_sub_eq hσ g₁ g₂ hsub hadd]

/-- Explicit two-soliton short-wave envelope formula `u = -i * twoSolitonOmega / twoSolitonD`
whenever `twoSolitonD ≠ 0`. -/
theorem twoSoliton_u_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hD : twoSolitonD σ k₁ k₂ g₁ g₂ ≠ 0) :
    solitonU ![k₁, k₂] ![starRingEnd ℂ k₁, starRingEnd ℂ k₂] ![g₁, g₂]
        ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂] =
      -Complex.I * (twoSolitonOmega σ k₁ k₂ g₁ g₂ / twoSolitonD σ k₁ k₂ g₁ g₂) := by
  have hMt_eq := twoSoliton_det_one_add_Mtilde_eq hσ g₁ g₂ hsub hadd
  dsimp only at hMt_eq
  have hMt :
      (1 + solitonMtilde ![k₁, k₂] ![starRingEnd ℂ k₁, starRingEnd ℂ k₂] ![g₁, g₂]
        ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂]).det ≠ 0 := by
    rwa [hMt_eq]
  have hbord := twoSoliton_det_bordered_Mtilde_sub_eq (σ := σ) g₁ g₂ hsub hadd
  dsimp only at hbord
  rw [(solitonU_eq_neg_I_mul_det_sub_div hMt).2, hbord, hMt_eq]

/-- Explicit two-soliton long-wave amplitude formula `v = 2 * Re (twoSolitonOmega1 / twoSolitonD)`
whenever `twoSolitonD ≠ 0`. -/
theorem twoSoliton_v_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {k₁ k₂ : ℂ} (g₁ g₂ : ℂ)
    (hsub : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i - (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hadd : ∀ i j : Fin 2,
      (![k₁, k₂] : Fin 2 → ℂ) i + (![starRingEnd ℂ k₁, starRingEnd ℂ k₂] j) ≠ 0)
    (hD : twoSolitonD σ k₁ k₂ g₁ g₂ ≠ 0) :
    let v := solitonV ![k₁, k₂] ![starRingEnd ℂ k₁, starRingEnd ℂ k₂] ![g₁, g₂]
      ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂];
    v = ((2 * (twoSolitonOmega1 σ k₁ k₂ g₁ g₂ / twoSolitonD σ k₁ k₂ g₁ g₂).re : ℝ) : ℂ) ∧
      v.re = 2 * (twoSolitonOmega1 σ k₁ k₂ g₁ g₂ / twoSolitonD σ k₁ k₂ g₁ g₂).re ∧
      v.im = 0 := by
  dsimp only
  let k : Fin 2 → ℂ := ![k₁, k₂]
  let l : Fin 2 → ℂ := ![starRingEnd ℂ k₁, starRingEnd ℂ k₂]
  let g : Fin 2 → ℂ := ![g₁, g₂]
  let h : Fin 2 → ℂ := ![(σ : ℂ) * starRingEnd ℂ g₁, (σ : ℂ) * starRingEnd ℂ g₂]
  have hl : ∀ j : Fin 2, l j = starRingEnd ℂ (k j) := by intro j; fin_cases j <;> rfl
  have hh : ∀ j : Fin 2, h j = (σ : ℂ) * starRingEnd ℂ (g j) := by intro j; fin_cases j <;> rfl
  have hsub' : ∀ n j : Fin 2, k n - starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl j]; exact hsub n j
  have hadd' : ∀ n j : Fin 2, k n + starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl j]; exact hadd n j
  obtain ⟨hM_eq, _, _⟩ := twoSoliton_hermitian_dets_eq hσ g₁ g₂ hsub hadd
  have hM : (1 + solitonM k l g h).det ≠ 0 := by rwa [hM_eq]
  obtain ⟨hv, him⟩ := solitonV_eq_two_re hl hh hsub' hadd' hM
  have hbord := twoSoliton_det_bordered_M_sub_eq hσ g₁ g₂ hsub hadd
  dsimp only at hbord
  rw [hbord, hM_eq] at hv
  exact ⟨hv, by rw [hv, Complex.ofReal_re], him⟩

/-! ### 4. Concrete counterexamples for compiled source discrepancies -/

private lemma twoSoliton_witness_assumptions :
    let k : Fin 2 → ℂ := ![1 + Complex.I, 2 + Complex.I];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ (1 + Complex.I), starRingEnd ℂ (2 + Complex.I)];
    Function.Injective k ∧
      (∀ i j : Fin 2, k i - l j ≠ 0) ∧
      (∀ i j : Fin 2, k i + l j ≠ 0) := by
  let k : Fin 2 → ℂ := ![1 + Complex.I, 2 + Complex.I]
  let l : Fin 2 → ℂ := ![starRingEnd ℂ (1 + Complex.I), starRingEnd ℂ (2 + Complex.I)]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · have hre := congrArg Complex.re hij; norm_num [k] at hre
    · have hre := congrArg Complex.re hij; norm_num [k] at hre
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (intro h; have him := congrArg Complex.im h; norm_num [k, l] at him)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (intro h; have hre := congrArg Complex.re h; norm_num [k, l] at hre)

/-- Counterexample on genuine `N = 1` soliton data (`k₁ = 1 + I`, `σ = 1`, `g₁ = 1`) refuting
the printed `+` sign in the scalar equation for `\phi(k_j)` while confirming the `-` sign. -/
theorem erratum_d7_plus_sign_counterexample :
    let k : Fin 1 → ℂ := ![1 + Complex.I];
    let l : Fin 1 → ℂ := ![starRingEnd ℂ (1 + Complex.I)];
    let g : Fin 1 → ℂ := ![1];
    let h : Fin 1 → ℂ := ![1];
    let φ : Fin 1 → ℂ := solitonPhiHat k l g h;
    (∀ i j : Fin 1, k i - l j ≠ 0) ∧
      (∀ i j : Fin 1, k i + l j ≠ 0) ∧
      (1 + solitonMtilde k l g h).det ≠ 0 ∧
      φ 0 = solitonPsi k l g h (k 0) 0 0 - solitonPsi k l g h (-k 0) 0 2 ∧
      φ 0 = 1 - ∑ n : Fin 1, ∑ m : Fin 1,
        φ n * (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k 0)) ∧
      φ 0 ≠ 1 + ∑ n : Fin 1, ∑ m : Fin 1,
        φ n * (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k 0)) := by
  dsimp only
  let k₁ : ℂ := 1 + Complex.I
  let k : Fin 1 → ℂ := ![k₁]
  let l : Fin 1 → ℂ := ![starRingEnd ℂ k₁]
  let g : Fin 1 → ℂ := ![1]
  let h : Fin 1 → ℂ := ![1]
  have hre : k₁.re ≠ 0 := by norm_num [k₁]
  have him : k₁.im ≠ 0 := by norm_num [k₁]
  have hh_eq : h = ![(1 : ℂ) * starRingEnd ℂ (1 : ℂ)] := by ext j; fin_cases j; simp [h]
  have hMt : (1 + solitonMtilde k l g h).det ≠ 0 := by
    rw [hh_eq]; exact (oneSoliton_det_ne_zero hre him (Or.inl rfl) 1).1
  have hl_eq : ∀ j : Fin 1, l j = starRingEnd ℂ (k j) := by intro j; fin_cases j; rfl
  have hh_star : ∀ j : Fin 1, h j = ((1 : ℝ) : ℂ) * starRingEnd ℂ (g j) := by
    intro j; fin_cases j; simp [g, h]
  have hsub : ∀ i j : Fin 1, k i - l j ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; exact sub_star_ne_zero_of_im_ne_zero him
  have hadd : ∀ i j : Fin 1, k i + l j ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; exact add_star_ne_zero_of_re_ne_zero hre
  have hsub' : ∀ n j : Fin 1, k n - starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl_eq j]; exact hsub n j
  have hadd' : ∀ n j : Fin 1, k n + starRingEnd ℂ (k j) ≠ 0 := by
    intro n j; rw [← hl_eq j]; exact hadd n j
  obtain ⟨hN, _⟩ := solitonW_eq_sigma_star_solitonU hl_eq hh_star hsub' hadd' hMt
  have hphi_psi := (solitonPsi_eval_eq hMt hN).1 0
  have hphi_minus := (solitonPhiHat_vec_eq_iff k l g h (solitonPhiHat k l g h)).mpr
    (solitonPhiHat_eq_sub_vecMul hMt) 0
  refine ⟨hsub, hadd, hMt, hphi_psi.symm, hphi_minus, ?_⟩
  intro hplus
  set S : ℂ := ∑ n : Fin 1, ∑ m : Fin 1,
    solitonPhiHat k l g h n * (g n / (k n + l m) - g n / (k n - l m)) * (h m / (l m - k 0))
  have hplus' : solitonPhiHat k l g h 0 = 1 + S := hplus
  have hminus' : solitonPhiHat k l g h 0 = 1 - S := hphi_minus
  have hzero_term : S = 0 := by linear_combination (hminus' - hplus') / 2
  have hphi0_eq_one : solitonPhiHat k l g h 0 = 1 := by rw [hminus', hzero_term, sub_zero]
  dsimp only [S] at hzero_term
  simp only [Fintype.sum_unique, Fin.default_eq_zero] at hzero_term
  rw [hphi0_eq_one, one_mul] at hzero_term
  simp only [k, l, g, h, k₁, Matrix.cons_val_zero] at hzero_term
  have hre_zero := congrArg Complex.re hzero_term
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre_zero

/-- Counterexample on genuine `N = 1` soliton data (`k₁ = 1 + I`, `σ = 1`, `g₁ = 1`) showing
that `\tilde{H} = \tilde{G} - G` differs from the misprinted `(\tilde{G} - G) H` and that
substituting `(\tilde{G} - G) H` for `\tilde{H}` in the Cauchy–Binet minor product fails. -/
theorem erratum_line376_Htilde_notation_counterexample :
    let k : Fin 1 → ℂ := ![1 + Complex.I];
    let l : Fin 1 → ℂ := ![starRingEnd ℂ (1 + Complex.I)];
    let g : Fin 1 → ℂ := ![1];
    let h : Fin 1 → ℂ := ![1];
    (∀ i j : Fin 1, k i - l j ≠ 0) ∧
      (∀ i j : Fin 1, k i + l j ≠ 0) ∧
      solitonMtilde k l g h = solitonHtilde k l g * solitonH k l h ∧
      solitonHtilde k l g ≠ (solitonGtilde k l g - solitonG k l g) * solitonH k l h ∧
      (solitonMtilde k l g h).det ≠
        (((solitonGtilde k l g - solitonG k l g) * solitonH k l h) * solitonH k l h).det := by
  dsimp only
  set k₁ : ℂ := 1 + Complex.I
  set k : Fin 1 → ℂ := ![k₁]
  set l : Fin 1 → ℂ := ![starRingEnd ℂ k₁]
  set g : Fin 1 → ℂ := ![1]
  set h : Fin 1 → ℂ := ![1]
  have hre : k₁.re ≠ 0 := by norm_num [k₁]
  have him : k₁.im ≠ 0 := by norm_num [k₁]
  have hsub : ∀ i j : Fin 1, k i - l j ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; exact sub_star_ne_zero_of_im_ne_zero him
  have hadd : ∀ i j : Fin 1, k i + l j ≠ 0 := by
    intro i j; fin_cases i; fin_cases j; exact add_star_ne_zero_of_re_ne_zero hre
  have hHt00 : solitonHtilde k l g 0 0 = (1 + Complex.I) / 2 := by
    simp only [solitonHtilde_apply, k, l, g, k₁, Matrix.cons_val_zero]
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hH00 : solitonH k l h 0 0 = Complex.I / 2 := by
    simp only [solitonH_apply, k, l, h, k₁, Matrix.cons_val_zero]
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  refine ⟨hsub, hadd, solitonMtilde_def k l g h, ?_, ?_⟩
  · intro heq
    have h00 := congrArg (fun M ↦ M 0 0) heq
    rw [← solitonHtilde_def, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      hHt00, hH00] at h00
    have hre0 := congrArg Complex.re h00
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre0
  · intro hdet
    rw [solitonMtilde_def, ← solitonHtilde_def, Matrix.det_fin_one, Matrix.det_fin_one] at hdet
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero] at hdet
    rw [hHt00, hH00] at hdet
    have hre0 := congrArg Complex.re hdet
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre0

/-- Counterexample refuting the printed `(-2)^ν` and `(-2)^{ν-1}` prefactors in the general
Cauchy–Binet minor expansions at `N = 1` (`k₁ = 1 + I`) and `N = 2` (`k = ![1 + I, 2 + I]`). -/
theorem erratum_d21_d25_prefactor_sign_counterexample :
    let k₁ : Fin 1 → ℂ := ![1 + Complex.I];
    let l₁ : Fin 1 → ℂ := ![starRingEnd ℂ (1 + Complex.I)];
    let g₁ : Fin 1 → ℂ := ![1];
    let h₁ : Fin 1 → ℂ := ![1];
    let k₂ : Fin 2 → ℂ := ![1 + Complex.I, 2 + Complex.I];
    let l₂ : Fin 2 → ℂ := ![starRingEnd ℂ (1 + Complex.I), starRingEnd ℂ (2 + Complex.I)];
    let g₂ : Fin 2 → ℂ := ![1, 1];
    let h₂ : Fin 2 → ℂ := ![1, 1];
    Function.Injective k₂ ∧
      (∀ i j : Fin 2, k₂ i - l₂ j ≠ 0) ∧
      (∀ i j : Fin 2, k₂ i + l₂ j ≠ 0) ∧
      (1 + solitonMtilde k₁ l₁ g₁ h₁).det ≠
        1 + ∑ ν ∈ Finset.Icc 1 1, ∑ J : Fin ν ↪o Fin 1, ∑ R_emb : Fin ν ↪o Fin 1,
          (-2 : ℂ) ^ ν * (∏ a : Fin ν, g₁ (J a)) * (∏ b : Fin ν, l₁ (R_emb b) * h₁ (R_emb b)) *
            (∏ a : Fin ν, ∏ b ∈ Finset.Ioi a,
              (k₁ (J a) ^ 2 - k₁ (J b) ^ 2) * (k₁ (J a) - k₁ (J b)) *
                (l₁ (R_emb a) ^ 2 - l₁ (R_emb b) ^ 2) * (l₁ (R_emb a) - l₁ (R_emb b))) /
            (∏ a : Fin ν, ∏ b : Fin ν,
              (k₁ (J a) ^ 2 - l₁ (R_emb b) ^ 2) * (k₁ (J a) - l₁ (R_emb b))) ∧
      (1 + solitonMtilde k₂ l₂ g₂ h₂ + Matrix.vecMulVec g₂ (fun _ ↦ 1)).det -
          (1 + solitonMtilde k₂ l₂ g₂ h₂).det ≠
        ∑ μ ∈ Finset.range 2, ∑ J : Fin (μ + 1) ↪o Fin 2, ∑ R' : Fin μ ↪o Fin 2,
          (-2 : ℂ) ^ μ * (∏ a : Fin (μ + 1), g₂ (J a)) *
            (∏ b : Fin μ, l₂ (R' b) * h₂ (R' b)) *
            ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
                (k₂ (J a) ^ 2 - k₂ (J b) ^ 2) * (k₂ (J a) - k₂ (J b))) *
              (∏ a : Fin μ, ∏ b ∈ Finset.Ioi a,
                (l₂ (R' a) ^ 2 - l₂ (R' b) ^ 2) * (l₂ (R' a) - l₂ (R' b)))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin μ,
              (k₂ (J a) ^ 2 - l₂ (R' b) ^ 2) * (k₂ (J a) - l₂ (R' b))) := by
  dsimp only
  obtain ⟨hinj, hsub2, hadd2⟩ := twoSoliton_witness_assumptions
  refine ⟨hinj, hsub2, hadd2, ?_, ?_⟩
  · have hsub1 : ∀ i j : Fin 1,
        (![1 + Complex.I] : Fin 1 → ℂ) i - (![starRingEnd ℂ (1 + Complex.I)] j) ≠ 0 := by
      intro i j; fin_cases i; fin_cases j
      exact sub_star_ne_zero_of_im_ne_zero (by norm_num)
    have hadd1 : ∀ i j : Fin 1,
        (![1 + Complex.I] : Fin 1 → ℂ) i + (![starRingEnd ℂ (1 + Complex.I)] j) ≠ 0 := by
      intro i j; fin_cases i; fin_cases j
      exact add_star_ne_zero_of_re_ne_zero (by norm_num)
    rw [solitonMtilde_def, det_one_add_solitonHtilde_mul_solitonH_eq ![1] ![1] hsub1 hadd1]
    simp only [Finset.Icc_self, Finset.sum_singleton, sum_fin1_orderEmb_fin1,
      Fin.prod_univ_one, ioi_fin1_zero, Finset.prod_empty, finOrderEmbRefl_apply,
      Matrix.cons_val_zero]
    intro heq
    have hre_eq := congrArg Complex.re heq
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at hre_eq
  · have hh2_eq : (![1, 1] : Fin 2 → ℂ) =
        ![((1 : ℝ) : ℂ) * starRingEnd ℂ 1, ((1 : ℝ) : ℂ) * starRingEnd ℂ 1] := by
      ext j; fin_cases j <;> simp
    have hlhs := twoSoliton_det_bordered_Mtilde_sub_eq (σ := 1) 1 1 hsub2 hadd2
    dsimp only at hlhs
    rw [← hh2_eq] at hlhs
    rw [hlhs, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd]
    rw [sum_fin1_orderEmb_fin2, sum_fin0_orderEmb, sum_fin0_orderEmb,
      sum_fin2_orderEmb_fin2, sum_fin1_orderEmb_fin2]
    simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, ioi_fin1_zero,
      ioi_fin2_zero, ioi_fin2_one, Finset.prod_empty, Finset.prod_singleton,
      finOrderEmbRefl_apply, fin1ToFin2Emb0_apply, fin1ToFin2Emb1_apply,
      twoSolitonOmega_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by apply Complex.ext <;> norm_num
    have hc2 : starRingEnd ℂ (2 + Complex.I) = 2 - Complex.I := by apply Complex.ext <;> norm_num
    rw [hc1, hc2]
    intro heq
    have hre_eq := congrArg Complex.re heq
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at hre_eq

/-- Counterexample at `N = 2` (`k = ![1 + I, 2 + I]`, `σ = 1`, `g = ![1, 1]`) refuting the printed
formula for `\tilde{\Omega}_1` (`(-1)^{ν-1} 2^ν` with symmetric Cauchy product). -/
theorem erratum_d27_printed_formula_counterexample :
    let k : Fin 2 → ℂ := ![1 + Complex.I, 2 + Complex.I];
    let l : Fin 2 → ℂ := ![starRingEnd ℂ (1 + Complex.I), starRingEnd ℂ (2 + Complex.I)];
    let g : Fin 2 → ℂ := ![1, 1];
    let h : Fin 2 → ℂ := ![1, 1];
    Function.Injective k ∧
      (∀ i j : Fin 2, k i - l j ≠ 0) ∧
      (∀ i j : Fin 2, k i + l j ≠ 0) ∧
      (1 + solitonM k l g h).det ≠ 0 ∧
      (1 + solitonM k l g h +
            Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
          (1 + solitonM k l g h).det ≠
        ∑ μ ∈ Finset.range 2, ∑ J : Fin (μ + 1) ↪o Fin 2, ∑ n₀ : Fin 2, ∑ R' : Fin μ ↪o Fin 2,
          (-1 : ℂ) ^ μ * (2 : ℂ) ^ (μ + 1) * (∏ b : Fin (μ + 1), h (J b)) *
            (g n₀ * ∏ a : Fin μ, g (R' a)) * (∏ b : Fin (μ + 1), l (J b)) *
            ((∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
                ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 -
                  (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b ^ 2) *
                  ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a -
                    (Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) b)) *
              (∏ a : Fin (μ + 1), ∏ b ∈ Finset.Ioi a,
                (l (J a) ^ 2 - l (J b) ^ 2) * (l (J a) - l (J b)))) /
            (∏ a : Fin (μ + 1), ∏ b : Fin (μ + 1),
              ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a ^ 2 - l (J b) ^ 2) *
                ((Fin.cons (k n₀) (k ∘ R') : Fin (μ + 1) → ℂ) a - l (J b))) := by
  dsimp only
  obtain ⟨hinj, hsub, hadd⟩ := twoSoliton_witness_assumptions
  have hh_eq : (![1, 1] : Fin 2 → ℂ) =
      ![((1 : ℝ) : ℂ) * starRingEnd ℂ 1, ((1 : ℝ) : ℂ) * starRingEnd ℂ 1] := by
    ext j; fin_cases j <;> simp
  have hc1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by apply Complex.ext <;> norm_num
  have hc2 : starRingEnd ℂ (2 + Complex.I) = 2 - Complex.I := by apply Complex.ext <;> norm_num
  have hM_eq := (twoSoliton_hermitian_dets_eq (Or.inl rfl) 1 1 hsub hadd).1
  rw [← hh_eq] at hM_eq
  have hM_ne :
      (1 + solitonM ![1 + Complex.I, 2 + Complex.I]
        ![starRingEnd ℂ (1 + Complex.I), starRingEnd ℂ (2 + Complex.I)]
        ![1, 1] ![1, 1]).det ≠ 0 := by
    rw [hM_eq, twoSolitonD_apply, twoSolitonT_apply, hc1, hc2]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at hre
  refine ⟨hinj, hsub, hadd, hM_ne, ?_⟩
  have hlhs := twoSoliton_det_bordered_M_sub_eq (Or.inl rfl) 1 1 hsub hadd
  dsimp only at hlhs
  rw [← hh_eq] at hlhs
  rw [hlhs, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd]
  rw [sum_fin1_orderEmb_fin2, Fin.sum_univ_two, Fin.sum_univ_two,
    sum_fin0_orderEmb, sum_fin0_orderEmb, sum_fin0_orderEmb, sum_fin0_orderEmb,
    sum_fin2_orderEmb_fin2, Fin.sum_univ_two,
    sum_fin1_orderEmb_fin2, sum_fin1_orderEmb_fin2]
  simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, ioi_fin1_zero,
    ioi_fin2_zero, ioi_fin2_one, Finset.prod_empty, Finset.prod_singleton,
    finOrderEmbRefl_apply, fin1ToFin2Emb0_apply, fin1ToFin2Emb1_apply,
    Function.comp_apply, Fin.cons_zero, Fin.cons_one, twoSolitonOmega1_apply, twoSolitonT_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2]
  intro heq
  have hre := congrArg Complex.re heq
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at hre

/-- Counterexample at `N = 2` (`k₁ = 1 + I`, `k₂ = 2 + I`, `σ = 1`, `g₁ = 1`, `g₂ = 1`) refuting
the printed factor `(conj k₁ + conj k₂ - k₁ - k₂)` in the two-soliton `\Omega_1` formula. -/
theorem erratum_line470_twoSoliton_Omega1_sign_counterexample :
    let k₁ : ℂ := 1 + Complex.I;
    let k₂ : ℂ := 2 + Complex.I;
    let k₁b : ℂ := starRingEnd ℂ k₁;
    let k₂b : ℂ := starRingEnd ℂ k₂;
    let k : Fin 2 → ℂ := ![k₁, k₂];
    let l : Fin 2 → ℂ := ![k₁b, k₂b];
    let g : Fin 2 → ℂ := ![1, 1];
    let h : Fin 2 → ℂ := ![1, 1];
    let printedOmega1 : ℂ :=
      2 * k₁b / (k₁ ^ 2 - k₁b ^ 2) + 2 * k₁b / (k₂ ^ 2 - k₁b ^ 2) +
        2 * k₂b / (k₁ ^ 2 - k₂b ^ 2) + 2 * k₂b / (k₂ ^ 2 - k₂b ^ 2) +
        4 * k₁b * k₂b *
          ((k₁b ^ 2 - k₂b ^ 2) * (k₁b - k₂b) * (k₁ ^ 2 - k₂ ^ 2) * (k₁ - k₂) *
            (k₁b + k₂b - k₁ - k₂)) / twoSolitonT k₁ k₂;
    Function.Injective k ∧
      (∀ i j : Fin 2, k i - l j ≠ 0) ∧
      (∀ i j : Fin 2, k i + l j ≠ 0) ∧
      (1 + solitonM k l g h).det ≠ 0 ∧
      (1 + solitonM k l g h +
            Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
          (1 + solitonM k l g h).det =
        twoSolitonOmega1 1 k₁ k₂ 1 1 ∧
      (1 + solitonM k l g h +
            Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
          (1 + solitonM k l g h).det ≠
        printedOmega1 := by
  obtain ⟨hinj, hsub, hadd⟩ := twoSoliton_witness_assumptions
  let k₁ : ℂ := 1 + Complex.I
  let k₂ : ℂ := 2 + Complex.I
  let k₁b : ℂ := starRingEnd ℂ k₁
  let k₂b : ℂ := starRingEnd ℂ k₂
  let k : Fin 2 → ℂ := ![k₁, k₂]
  let l : Fin 2 → ℂ := ![k₁b, k₂b]
  let g : Fin 2 → ℂ := ![1, 1]
  let h : Fin 2 → ℂ := ![1, 1]
  have hh_eq : h = ![((1 : ℝ) : ℂ) * starRingEnd ℂ 1, ((1 : ℝ) : ℂ) * starRingEnd ℂ 1] := by
    ext j; fin_cases j <;> simp [h]
  have hc1 : k₁b = 1 - Complex.I := by apply Complex.ext <;> norm_num [k₁b, k₁]
  have hc2 : k₂b = 2 - Complex.I := by apply Complex.ext <;> norm_num [k₂b, k₂]
  have hM_ne : (1 + solitonM k l g h).det ≠ 0 := by
    rw [hh_eq, (twoSoliton_hermitian_dets_eq (Or.inl rfl) 1 1 hsub hadd).1,
      twoSolitonD_apply, twoSolitonT_apply, show starRingEnd ℂ k₁ = k₁b from rfl,
      show starRingEnd ℂ k₂ = k₂b from rfl, hc1, hc2]
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [k₁, k₂, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at hre
  have htrue :
      (1 + solitonM k l g h +
            Matrix.vecMulVec h (solitonCalG k l g - solitonCalGtilde k l g)).det -
          (1 + solitonM k l g h).det =
        twoSolitonOmega1 1 k₁ k₂ 1 1 := by
    rw [hh_eq]
    exact twoSoliton_det_bordered_M_sub_eq (Or.inl rfl) 1 1 hsub hadd
  refine ⟨hinj, hsub, hadd, hM_ne, htrue, ?_⟩
  rw [htrue, twoSolitonOmega1_apply, twoSolitonT_apply,
    show starRingEnd ℂ k₁ = k₁b from rfl, show starRingEnd ℂ k₂ = k₂b from rfl, hc1, hc2]
  intro heq
  have him := congrArg Complex.im heq
  norm_num [k₁, k₂, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] at him

/-- Verification at the plotted benchmark parameters (`k₁ = 1.04 + 0.6 * I`, `σ = 1`, `z₀ = 0`,
`φ₀ = 0`) that `1 / 4 ≤ D(x, t)` everywhere and both `(x, t) ↦ u(x, t)` and `(x, t) ↦ v(x, t)`
are globally `ContDiff ℝ ⊤` on `ℝ × ℝ`, refuting the peak-singularity claim in the source remark.
-/
theorem erratum_line495_figure2_oneSoliton_smooth_no_singularity :
    let k₁ : ℂ := (104 / 100 : ℂ) + (6 / 10 : ℂ) * Complex.I;
    let g (x t : ℝ) : Fin 1 → ℂ := solitonPhaseG ![k₁] ![0] x t;
    let h (x t : ℝ) : Fin 1 → ℂ := fun j ↦ (1 : ℂ) * starRingEnd ℂ (g x t j);
    let ϑ (x t : ℝ) : ℝ := -(1 / 2 : ℝ) *
      Real.log (2 * ‖g x t 0‖ ^ 2 * ‖k₁‖ / (4 * k₁.im ^ 2 * (2 * k₁.re)));
    let D (x t : ℝ) : ℝ := Real.exp (2 * ϑ x t) + Real.exp (-2 * ϑ x t) - 2 * k₁.re / ‖k₁‖;
    (∀ x t : ℝ, (1 / 4 : ℝ) ≤ D x t ∧ D x t ≠ 0) ∧
      (∀ x t : ℝ, (1 + solitonMtilde ![k₁] ![starRingEnd ℂ k₁] (g x t) (h x t)).det ≠ 0) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        solitonU ![k₁] ![starRingEnd ℂ k₁] (g p.1 p.2) (h p.1 p.2)) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
        (solitonV ![k₁] ![starRingEnd ℂ k₁] (g p.1 p.2) (h p.1 p.2)).re) := by
  dsimp only
  set k₁ : ℂ := (104 / 100 : ℂ) + (6 / 10 : ℂ) * Complex.I
  have hre_val : k₁.re = 26 / 25 := by norm_num [k₁]
  have him_val : k₁.im = 3 / 5 := by norm_num [k₁]
  have hre : k₁.re ≠ 0 := by rw [hre_val]; norm_num
  have him : k₁.im ≠ 0 := by rw [him_val]; norm_num
  have hnorm_sq : ‖k₁‖ ^ 2 = 901 / 625 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_val, him_val]; norm_num
  have hnorm_gt : (6 / 5 : ℝ) < ‖k₁‖ := by
    have hpos : 0 ≤ ‖k₁‖ := norm_nonneg k₁
    nlinarith [sq_nonneg (‖k₁‖ - 6 / 5)]
  have hquo_lt : 2 * k₁.re / ‖k₁‖ < 26 / 15 := by
    rw [hre_val, div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · set ϑ₀ : ℝ := -(1 / 2 : ℝ) *
      Real.log (2 * ‖solitonPhaseG ![k₁] ![0] x t 0‖ ^ 2 * ‖k₁‖ / (4 * k₁.im ^ 2 * (2 * k₁.re)))
    have hexp : 2 ≤ Real.exp (2 * ϑ₀) + Real.exp (-2 * ϑ₀) := by
      simpa [neg_mul] using exp_add_exp_neg_ge_two (2 * ϑ₀)
    exact ⟨by linarith, by linarith⟩
  · have hg_eq : solitonPhaseG ![k₁] ![0] x t = ![solitonPhaseG ![k₁] ![0] x t 0] := by
      ext j; fin_cases j; rfl
    have hh_eq : (fun j : Fin 1 ↦ (1 : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![0] x t j)) =
        ![((1 : ℝ) : ℂ) * starRingEnd ℂ (solitonPhaseG ![k₁] ![0] x t 0)] := by
      ext j; fin_cases j; simp
    rw [hh_eq, hg_eq]
    exact (oneSoliton_det_ne_zero hre him (Or.inl rfl) _).1
  · have hu := contDiff_oneSoliton_u hre him (Or.inl rfl) 0
    simpa only [Complex.ofReal_one] using hu
  · have hv := contDiff_oneSoliton_v hre him (Or.inl rfl) 0
    simpa only [Complex.ofReal_one] using hv

end Papers.arxiv_1406_6749

end
