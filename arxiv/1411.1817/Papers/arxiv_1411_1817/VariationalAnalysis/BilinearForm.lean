module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1411_1817.Kolmogorov
public import Papers.arxiv_1411_1817.VariationalAnalysis.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Bilinear Form, Dirichlet Bridge, and Weak Kolmogorov Duality

This module formalizes the volume-constrained nonlocal bilinear form $a(u, v)$ from Section 9
("Analysis and approximation of nonlocal diffusion equation") of Nathanial Burch, Marta D'Elia,
and R. B. Lehoucq, *The exit-time problem for a Markov jump process* (`arXiv:1411.1817v1`,
Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard Lean axioms, connecting
`VariationalAnalysis.Basic` (`NonlocalEnergySpace`) to `ConvectionDiffusion` and `Kolmogorov`.

## Main declarations

* **Continuity and bilinear form**: `integral_norm_mul_le_norm_Lp`,
  `memLp_drift_and_row_of_ae_bound`, `nonlocalBilinDiffusionTerm`, `nonlocalBilinDriftTerm`,
  `nonlocalBilinForm`, `nonlocalBilinForm_apply`, and `nonlocalBilinForm_eq_setIntegral_Omega`.
* **Dirichlet symmetry and weak PDE duality**: `nonlocalBilinForm_eq_nonlocalDirichletForm`,
  `nonlocalBilinForm_symm`, `integral_mul_forwardKolmogorovOp_eq_neg_nonlocalBilinForm`, and
  `integral_mul_backwardKolmogorovOp_eq_neg_nonlocalBilinForm`.

## Source correspondence

* Section 9, bilinear form Eqs. (19)–(20) and symmetric Dirichlet reduction:
  `nonlocalBilinForm`, `nonlocalBilinForm_eq_setIntegral_Omega`,
  `nonlocalBilinForm_eq_nonlocalDirichletForm`, `nonlocalBilinForm_symm`, and
  `integral_mul_forwardKolmogorovOp_eq_neg_nonlocalBilinForm`.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

/-! ### Part 1: Nonlocal bilinear form, Dirichlet bridge, and weak PDE duality -/

section BilinearForm

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz inequality for `MemLp _ 2` functions on any measure space. -/
theorem integral_norm_mul_le_norm_Lp {Y F G : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Y → F} {g : Y → G} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ y, ‖f y‖ * ‖g y‖ ∂ν ≤
      (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf' : MemLp (fun y ↦ ‖f y‖) (ENNReal.ofReal 2) ν := by simpa [h2] using hf.norm
  have hg' : MemLp (fun y ↦ ‖g y‖) (ENNReal.ofReal 2) ν := by simpa [h2] using hg.norm
  have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hnorm_f : (∫ y, ‖f y‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = (eLpNorm f 2 ν).toReal := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hf.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
    have hint : Integrable (fun y ↦ ‖f y‖ ^ (2 : ℝ)) ν := by
      simpa using hf.integrable_norm_rpow h2ne h2top
    have hl : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ y, ‖f y‖ ^ (2 : ℝ) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun y ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hnorm_g : (∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = (eLpNorm g 2 ν).toReal := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hg.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
    have hint : Integrable (fun y ↦ ‖g y‖ ^ (2 : ℝ)) ν := by
      simpa using hg.integrable_norm_rpow h2ne h2top
    have hl : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun y ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hL : ∫ y, ‖‖f y‖‖ * ‖‖g y‖‖ ∂ν = ∫ y, ‖f y‖ * ‖g y‖ ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  have hRf : ∫ y, ‖‖f y‖‖ ^ (2 : ℝ) ∂ν = ∫ y, ‖f y‖ ^ (2 : ℝ) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hRg : ∫ y, ‖‖g y‖‖ ^ (2 : ℝ) ∂ν = ∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ∫ y, ‖f y‖ * ‖g y‖ ∂ν
      = ∫ y, ‖‖f y‖‖ * ‖‖g y‖‖ ∂ν := hL.symm
    _ ≤ (∫ y, ‖‖f y‖‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫ y, ‖‖g y‖‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_two] using hholder
    _ = (∫ y, ‖f y‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫ y, ‖g y‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by rw [hRf, hRg]
    _ = (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by rw [hnorm_f, hnorm_g]

/-- Continuity and row-integrability hypotheses for the scalar drift kernel
$d(x, y) = \langle \boldsymbol{\mu}(x, y), \boldsymbol{\alpha}(x, y) \rangle_H$ derived from a
uniform a.e. bound `‖⟪μ_field x y, α x y⟫‖ ≤ M_d` on finite-measure `S = Ω ∪ Ω_I`. -/
theorem memLp_drift_and_row_of_ae_bound {Ω Ω_I : Set X} {μ : Measure X}
    (hS_lt : μ (Ω ∪ Ω_I) < ⊤) {μ_field α : X → X → H}
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d : ℝ} (hM_d : 0 ≤ M_d)
    (hd_bound : ∀ᵐ z ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ‖ ≤ M_d) :
    MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
        ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))) ∧
      (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
          ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))).toReal ≤
        M_d * μ.real (Ω ∪ Ω_I) ∧
      ∀ᵐ x ∂μ.restrict Ω,
        ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤
          ENNReal.ofReal (M_d * μ.real (Ω ∪ Ω_I)) := by
  let S := Ω ∪ Ω_I
  let ν := μ.restrict S
  let ν2 := ν.prod ν
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
  have hmem : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2 ν2 :=
    MemLp.of_bound hd_meas M_d hd_bound
  have hS_real_nn : 0 ≤ μ.real S := by rw [Measure.real_def]; exact ENNReal.toReal_nonneg
  have hnorm_bd : eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2 ν2 ≤
      ENNReal.ofReal (M_d * μ.real S) := by
    have h1 := eLpNorm_le_of_ae_bound (p := 2) hd_meas hd_bound
    have hmeas : ν2 Set.univ = (μ S) * (μ S) := by
      dsimp only [ν2, ν]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    have hpow : (ν2 Set.univ) ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (μ.real S) := by
      rw [hmeas, ← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (2 : ℕ) * (2 : ℝ)⁻¹ = 1 by norm_num, ENNReal.rpow_one,
        Measure.real_def, ENNReal.ofReal_toReal hS_lt.ne]
    rw [ENNReal.toReal_ofNat] at h1
    exact h1.trans_eq (by rw [hpow, mul_comm M_d, ENNReal.ofReal_mul hS_real_nn, mul_comm])
  have hnorm_real : (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2 ν2).toReal ≤
      M_d * μ.real S :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_bd).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hM_d hS_real_nn))
  have hrow : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in S, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal (M_d * μ.real S) := by
    have hprod_ae : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ‖⟪μ_field x y, α x y⟫_ℝ‖ ≤ M_d :=
      Measure.ae_ae_of_ae_prod hd_bound
    have hmono : μ.restrict Ω ≤ ν := Measure.restrict_mono subset_union_left le_rfl
    refine ae_mono hmono ?_
    filter_upwards [hprod_ae] with x hx
    calc ∫⁻ y in S, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ
        ≤ ∫⁻ _ in S, ENNReal.ofReal M_d ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hx] with y hy
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hy
      _ = ENNReal.ofReal M_d * μ S := by simp [Measure.restrict_apply]
      _ = ENNReal.ofReal (M_d * μ.real S) := by
          rw [Measure.real_def, ENNReal.ofReal_mul hM_d, ← ENNReal.ofReal_toReal hS_lt.ne,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ⟨hmem, hnorm_real, hrow⟩

/-- Diffusion part of the nonlocal bilinear form:
$\int_S \int_S \langle (\mathcal{D}^\ast_\alpha u)(x, y),\,
\boldsymbol{\Theta}(x, y)(\mathcal{D}^\ast_\alpha v)(x, y) \rangle_H\, d\mu(y)\,d\mu(x)$. -/
def nonlocalBilinDiffusionTerm {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (θ : X → X → H →L[ℝ] H) (p q : NonlocalEnergySpace Ω Ω_I μ α) : ℝ :=
  ∫ z : X × X, ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ
    ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))

/-- Drift part of the nonlocal bilinear form:
$\int_S \int_S v(x)\,\langle u(x)\boldsymbol{\mu}(x, y) + u(y)\boldsymbol{\mu}(y, x),\,
\boldsymbol{\alpha}(x, y) \rangle_H\, d\mu(y)\,d\mu(x)$. -/
def nonlocalBilinDriftTerm {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (p q : NonlocalEnergySpace Ω Ω_I μ α) : ℝ :=
  let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
  ∫ z : X × X, v z.1 * ⟪u z.1 • μ_field z.1 z.2 + u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ
    ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))

private lemma integrable_diffusion_term {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    {θ : X → X → H →L[ℝ] H} {M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ z ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))), ‖θ z.1 z.2‖ ≤ M_θ)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    Integrable (fun z : X × X ↦ ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))) := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hθq_meas : AEStronglyMeasurable (fun z : X × X ↦ θ z.1 z.2 (q.1.snd z)) ν2 :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hθ_meas (Lp.aestronglyMeasurable q.1.snd)
  have hθq_mem : MemLp (fun z : X × X ↦ θ z.1 z.2 (q.1.snd z)) 2 ν2 := by
    refine ((Lp.memLp q.1.snd).norm.const_mul |M_θ|).mono' hθq_meas ?_
    filter_upwards [hθ_bound] with z hz
    calc ‖θ z.1 z.2 (q.1.snd z)‖
        ≤ ‖θ z.1 z.2‖ * ‖q.1.snd z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_θ * ‖q.1.snd z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ ≤ |M_θ| * ‖q.1.snd z‖ := mul_le_mul_of_nonneg_right (le_abs_self M_θ) (norm_nonneg _)
  have hp_mem : MemLp (p.1.snd : X × X → H) 2 ν2 := Lp.memLp p.1.snd
  have hprod_int : Integrable (fun z : X × X ↦ ‖p.1.snd z‖ * ‖θ z.1 z.2 (q.1.snd z)‖) ν2 :=
    hp_mem.norm.integrable_mul hθq_mem.norm
  refine hprod_int.mono (continuous_inner.comp_aestronglyMeasurable₂
    (Lp.aestronglyMeasurable p.1.snd) hθq_meas) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

private lemma norm_diffusion_term_le {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    {θ : X → X → H →L[ℝ] H} {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_bound : ∀ᵐ z ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))), ‖θ z.1 z.2‖ ≤ M_θ)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    ‖nonlocalBilinDiffusionTerm θ p q‖ ≤ M_θ * ‖p‖ * ‖q‖ := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hp_mem : MemLp (p.1.snd : X × X → H) 2 ν2 := Lp.memLp p.1.snd
  have hq_mem : MemLp (q.1.snd : X × X → H) 2 ν2 := Lp.memLp q.1.snd
  have hsnd_le : ∀ r : NonlocalEnergySpace Ω Ω_I μ α, ‖r.1.snd‖ ≤ ‖r‖ := fun r ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖r.1.snd‖ ^ 2 ≤ ‖(r : NonlocalEnergyAmbient Ω Ω_I μ H)‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖r.1.fst‖]
  calc ‖nonlocalBilinDiffusionTerm θ p q‖
      ≤ ∫ z : X × X, ‖⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ‖ ∂ν2 :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : X × X, M_θ * (‖p.1.snd z‖ * ‖q.1.snd z‖) ∂ν2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hp_mem.norm.integrable_mul hq_mem.norm).const_mul M_θ) ?_
        filter_upwards [hθ_bound] with z hz
        rw [Real.norm_eq_abs]
        calc |⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ|
            ≤ ‖p.1.snd z‖ * ‖θ z.1 z.2 (q.1.snd z)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖p.1.snd z‖ * (M_θ * ‖q.1.snd z‖) := by
              gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
          _ = M_θ * (‖p.1.snd z‖ * ‖q.1.snd z‖) := by ring
    _ = M_θ * ∫ z : X × X, ‖p.1.snd z‖ * ‖q.1.snd z‖ ∂ν2 := integral_const_mul _ _
    _ ≤ M_θ * ((eLpNorm (p.1.snd : X × X → H) 2 ν2).toReal *
          (eLpNorm (q.1.snd : X × X → H) 2 ν2).toReal) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_le_norm_Lp hp_mem hq_mem) hM_θ
    _ = M_θ * (‖p.1.snd‖ * ‖q.1.snd‖) := by simp only [Lp.norm_def, ν2]
    _ ≤ M_θ * (‖p‖ * ‖q‖) := by
        have hp_le := hsnd_le p
        have hq_le := hsnd_le q
        gcongr
    _ = M_θ * ‖p‖ * ‖q‖ := by ring

private lemma integrable_and_norm_drift_term_le
    {Ω Ω_I : Set X} {μ : Measure X} (hdisj : Disjoint Ω Ω_I)
    (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {μ_field α : X → X → H} (hα : IsAntisymKernel α)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    Integrable (fun z : X × X ↦
        (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1) *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))) ∧
    ‖nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q‖ ≤
      (μ.real (Ω ∪ Ω_I))⁻¹ * (M_d1 +
        (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
          ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))).toReal) * ‖p‖ * ‖q‖ := by
  let S := Ω ∪ Ω_I
  let ν := μ.restrict S
  let ν2 := ν.prod ν
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
  let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
  let d : X → X → ℝ := fun x y ↦ ⟪μ_field x y, α x y⟫_ℝ
  have hu_mem : MemLp (u : X → ℝ) 2 ν := Lp.memLp u
  have hv_mem : MemLp (v : X → ℝ) 2 ν := Lp.memLp v
  have hd_swap_meas : AEStronglyMeasurable (fun z : X × X ↦ d z.2 z.1) ν2 :=
    hd_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving
  have hd_swap_mem : MemLp (fun z : X × X ↦ d z.2 z.1) 2 ν2 :=
    hd_l2.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  have hd_swap_norm : (eLpNorm (fun z : X × X ↦ d z.2 z.1) 2 ν2).toReal =
      (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal :=
    congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving hd_meas (Measure.measurePreserving_swap (μ := ν) (ν := ν)))
  have hv1_mem : MemLp (fun z : X × X ↦ v z.1) 2 ν2 := hv_mem.comp_fst ν
  have hu2_mem : MemLp (fun z : X × X ↦ u z.2) 2 ν2 := hu_mem.comp_snd ν
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hvu_norm_enorm : ∫⁻ z : X × X, ‖v z.1 * u z.2‖ₑ ^ (2 : ℝ) ∂ν2 =
      (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂ν) * ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν := by
    have hm : AEMeasurable (fun z : X × X ↦ ‖v z.1‖ₑ ^ (2 : ℝ) * ‖u z.2‖ₑ ^ (2 : ℝ)) ν2 :=
      (hv1_mem.aestronglyMeasurable.eNorm.pow_const 2).mul
        (hu2_mem.aestronglyMeasurable.eNorm.pow_const 2)
    have heq : (fun z : X × X ↦ ‖v z.1 * u z.2‖ₑ ^ (2 : ℝ)) =
        fun z : X × X ↦ ‖v z.1‖ₑ ^ (2 : ℝ) * ‖u z.2‖ₑ ^ (2 : ℝ) := by
      ext z; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [heq, lintegral_prod _ hm]
    have hlinner : ∀ x : X, ∫⁻ y, ‖v x‖ₑ ^ (2 : ℝ) * ‖u y‖ₑ ^ (2 : ℝ) ∂ν =
        (‖v x‖ₑ ^ (2 : ℝ)) * ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν := fun x ↦
      lintegral_const_mul'' _ (hu_mem.aestronglyMeasurable.eNorm.pow_const 2)
    simp_rw [hlinner]
    exact lintegral_mul_const'' _ (hv_mem.aestronglyMeasurable.eNorm.pow_const 2)
  have hvu_mem : MemLp (fun z : X × X ↦ v z.1 * u z.2) 2 ν2 := by
    have hmeas : AEStronglyMeasurable (fun z : X × X ↦ v z.1 * u z.2) ν2 :=
      hv1_mem.aestronglyMeasurable.mul hu2_mem.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hmeas, ENNReal.toReal_ofNat,
      hvu_norm_enorm]
    have hfv : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have h := hv_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hv_mem.aestronglyMeasurable,
        ENNReal.toReal_ofNat] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
    have hfu : ∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      have h := hu_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hu_mem.aestronglyMeasurable,
        ENNReal.toReal_ofNat] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hfv hfu).ne
  have hvu_norm : (eLpNorm (fun z : X × X ↦ v z.1 * u z.2) 2 ν2).toReal = ‖v‖ * ‖u‖ := by
    have hv_enorm : (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = eLpNorm (v : X → ℝ) 2 ν := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hv_mem.aestronglyMeasurable,
        ENNReal.toReal_ofNat]
    have hu_enorm : (∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = eLpNorm (u : X → ℝ) 2 ν := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hu_mem.aestronglyMeasurable,
        ENNReal.toReal_ofNat]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hvu_mem.aestronglyMeasurable,
      ENNReal.toReal_ofNat, hvu_norm_enorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hv_enorm, hu_enorm, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def]
  have hterm2_int : Integrable (fun z : X × X ↦ (v z.1 * u z.2) * d z.2 z.1) ν2 :=
    hvu_mem.integrable_mul hd_swap_mem
  have hv1_u1_mem : AEStronglyMeasurable (fun z : X × X ↦ (v z.1 * u z.1) * d z.1 z.2) ν2 :=
    ((hv1_mem.aestronglyMeasurable).mul
      (hu_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)))).mul hd_meas
  have hterm1_lint : ∫⁻ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ₑ ∂ν2 ≤
      ENNReal.ofReal M_d1 * ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ ∂ν := by
    have heq : (fun z : X × X ↦ ‖(v z.1 * u z.1) * d z.1 z.2‖ₑ) =
        fun z : X × X ↦ ‖v z.1‖ₑ * ‖u z.1‖ₑ * ‖d z.1 z.2‖ₑ := by
      ext z; rw [eNorm_mul, eNorm_mul]
    rw [heq, lintegral_prod _ (by simpa [heq] using hv1_u1_mem.eNorm)]
    have hsplit : ν = μ.restrict Ω + μ.restrict Ω_I := by
      simpa [ν, S] using Measure.restrict_union hdisj hΩI
    have hinner : ∀ x : X,
        ∫⁻ y, ‖v x‖ₑ * ‖u x‖ₑ * ‖d x y‖ₑ ∂ν =
          (‖v x‖ₑ * ‖u x‖ₑ) * ∫⁻ y, ‖d x y‖ₑ ∂ν := fun x ↦
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_lt_top.ne eNorm_lt_top.ne)
    simp_rw [hinner]
    have hadd : ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν ∂ν =
        (∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν ∂(μ.restrict Ω)) +
          ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν ∂(μ.restrict Ω_I) := by
      nth_rw 1 [hsplit]
      exact lintegral_add_measure _ _ _
    rw [hadd]
    have hI_zero : ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν ∂(μ.restrict Ω_I) = 0 := by
      have hv0 := nonlocalEnergySpaceToLpS_ae_zero_interaction hS_pos hS_lt q
      have hz : (fun x ↦ ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν) =ᵐ[μ.restrict Ω_I] 0 := by
        filter_upwards [hv0] with x hx
        simp [v, hx]
      simpa using lintegral_congr_ae hz
    rw [hI_zero, add_zero]
    calc ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ∫⁻ y, ‖d x y‖ₑ ∂ν ∂(μ.restrict Ω)
        ≤ ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ * ENNReal.ofReal M_d1 ∂(μ.restrict Ω) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hd_row] with x hx
          gcongr
      _ = ENNReal.ofReal M_d1 * ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ ∂(μ.restrict Ω) := by
          have hmeas_vu : AEMeasurable (fun x : X ↦ ‖v x‖ₑ * ‖u x‖ₑ) (μ.restrict Ω) :=
            (hv_mem.aestronglyMeasurable.eNorm.mul hu_mem.aestronglyMeasurable.eNorm).mono_measure
              (Measure.restrict_mono subset_union_left le_rfl)
          rw [mul_comm]
          exact lintegral_mul_const'' _ hmeas_vu
      _ ≤ ENNReal.ofReal M_d1 * ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ ∂ν := by
          gcongr
          exact Measure.restrict_mono subset_union_left le_rfl
  have hvu_S_int : Integrable (fun x : X ↦ ‖v x‖ * ‖u x‖) ν :=
    hv_mem.norm.integrable_mul hu_mem.norm
  have hvu_S_enorm : ∫⁻ x, ‖v x‖ₑ * ‖u x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖v x‖ * ‖u x‖ ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvu_S_int
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
  have hterm1_int : Integrable (fun z : X × X ↦ (v z.1 * u z.1) * d z.1 z.2) ν2 := by
    refine ⟨hv1_u1_mem, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ₑ ∂ν2
        ≤ ENNReal.ofReal M_d1 * ENNReal.ofReal (∫ x, ‖v x‖ * ‖u x‖ ∂ν) := by
          rwa [← hvu_S_enorm]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hid : (fun z : X × X ↦
      v z.1 * ⟪u z.1 • μ_field z.1 z.2 + u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ) =
      fun z : X × X ↦ (v z.1 * u z.1) * d z.1 z.2 - (v z.1 * u z.2) * d z.2 z.1 := by
    ext z
    dsimp only [d]
    rw [hα.symm_neg z.1 z.2, inner_add_left, inner_smul_left, inner_smul_left, inner_neg_right,
      conj_trivial, conj_trivial]
    ring
  have hint_full : Integrable (fun z : X × X ↦
      v z.1 * ⟪u z.1 • μ_field z.1 z.2 + u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ) ν2 := by
    rw [hid]
    exact hterm1_int.sub hterm2_int
  refine ⟨hint_full, ?_⟩
  have hbound1 : ∫ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ ∂ν2 ≤ M_d1 * (‖v‖ * ‖u‖) := by
    have hfin : ENNReal.ofReal M_d1 * ENNReal.ofReal (∫ x, ‖v x‖ * ‖u x‖ ∂ν) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_lt_top.ne
    have hl1 : ∫⁻ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ₑ ∂ν2 =
        ENNReal.ofReal (∫ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ ∂ν2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hterm1_int.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm]
    have hreal := ENNReal.toReal_mono hfin (hterm1_lint.trans_eq (by rw [hvu_S_enorm]))
    rw [hl1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hM_d1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      at hreal
    have hcs := integral_norm_mul_le_norm_Lp hv_mem hu_mem
    rw [← Lp.norm_def, ← Lp.norm_def] at hcs
    exact hreal.trans (mul_le_mul_of_nonneg_left hcs hM_d1)
  have hbound2 : ∫ z : X × X, ‖(v z.1 * u z.2) * d z.2 z.1‖ ∂ν2 ≤
      (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal * (‖v‖ * ‖u‖) := by
    calc ∫ z : X × X, ‖(v z.1 * u z.2) * d z.2 z.1‖ ∂ν2
        = ∫ z : X × X, ‖v z.1 * u z.2‖ * ‖d z.2 z.1‖ ∂ν2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [norm_mul]
      _ ≤ (eLpNorm (fun z : X × X ↦ v z.1 * u z.2) 2 ν2).toReal *
            (eLpNorm (fun z : X × X ↦ d z.2 z.1) 2 ν2).toReal :=
          integral_norm_mul_le_norm_Lp hvu_mem hd_swap_mem
      _ = (‖v‖ * ‖u‖) * (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal := by
          rw [hvu_norm, hd_swap_norm]
      _ = (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal * (‖v‖ * ‖u‖) := by ring
  have h_prod_norm : ‖v‖ * ‖u‖ ≤ (μ.real S)⁻¹ * ‖p‖ * ‖q‖ := by
    have hp_le := norm_nonlocalEnergySpaceToLpS_le hS_pos hS_lt p
    have hq_le := norm_nonlocalEnergySpaceToLpS_le hS_pos hS_lt q
    have ha_pos : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
    have hrpow : (μ.real S) ^ (-1 / 2 : ℝ) * (μ.real S) ^ (-1 / 2 : ℝ) = (μ.real S)⁻¹ := by
      rw [← Real.rpow_add ha_pos, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc ‖v‖ * ‖u‖
        ≤ ((μ.real S) ^ (-1 / 2 : ℝ) * ‖q‖) * ((μ.real S) ^ (-1 / 2 : ℝ) * ‖p‖) :=
          mul_le_mul hq_le hp_le (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (norm_nonneg _))
      _ = ((μ.real S) ^ (-1 / 2 : ℝ) * (μ.real S) ^ (-1 / 2 : ℝ)) * ‖p‖ * ‖q‖ := by ring
      _ = (μ.real S)⁻¹ * ‖p‖ * ‖q‖ := by rw [hrpow]
  calc ‖nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q‖
      = ‖∫ z : X × X, ((v z.1 * u z.1) * d z.1 z.2 - (v z.1 * u z.2) * d z.2 z.1) ∂ν2‖ := by
        dsimp only [nonlocalBilinDriftTerm, u, v]; rw [hid]
    _ = ‖(∫ z : X × X, (v z.1 * u z.1) * d z.1 z.2 ∂ν2) -
          ∫ z : X × X, (v z.1 * u z.2) * d z.2 z.1 ∂ν2‖ := by
        rw [integral_sub hterm1_int hterm2_int]
    _ ≤ ‖∫ z : X × X, (v z.1 * u z.1) * d z.1 z.2 ∂ν2‖ +
          ‖∫ z : X × X, (v z.1 * u z.2) * d z.2 z.1 ∂ν2‖ := norm_sub_le _ _
    _ ≤ (∫ z : X × X, ‖(v z.1 * u z.1) * d z.1 z.2‖ ∂ν2) +
          ∫ z : X × X, ‖(v z.1 * u z.2) * d z.2 z.1‖ ∂ν2 :=
        add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ ≤ M_d1 * (‖v‖ * ‖u‖) +
          (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal * (‖v‖ * ‖u‖) :=
        add_le_add hbound1 hbound2
    _ = (M_d1 + (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal) * (‖v‖ * ‖u‖) := by ring
    _ ≤ (M_d1 + (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal) *
          ((μ.real S)⁻¹ * ‖p‖ * ‖q‖) :=
        mul_le_mul_of_nonneg_left h_prod_norm (add_nonneg hM_d1 ENNReal.toReal_nonneg)
    _ = (μ.real S)⁻¹ * (M_d1 + (eLpNorm (fun z : X × X ↦ d z.1 z.2) 2 ν2).toReal) *
          ‖p‖ * ‖q‖ := by ring

private lemma nonlocalBilin_add_right {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {μ_field : X → X → H} {θ : X → X → H →L[ℝ] H} {α : X → X → H}
    (hα : IsAntisymKernel α) {M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ z ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))), ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q₁ q₂ : NonlocalEnergySpace Ω Ω_I μ α) :
    (nonlocalBilinDiffusionTerm θ p (q₁ + q₂) -
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field p (q₁ + q₂)) =
      (nonlocalBilinDiffusionTerm θ p q₁ - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q₁) +
      (nonlocalBilinDiffusionTerm θ p q₂ - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q₂) := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hdiff_add : nonlocalBilinDiffusionTerm θ p (q₁ + q₂) =
      nonlocalBilinDiffusionTerm θ p q₁ + nonlocalBilinDiffusionTerm θ p q₂ := by
    have hq_ae : ((q₁ + q₂).1.snd : X × X → H) =ᵐ[ν2]
        fun z ↦ q₁.1.snd z + q₂.1.snd z := Lp.coeFn_add q₁.1.snd q₂.1.snd
    have heq : (fun z : X × X ↦ ⟪p.1.snd z, θ z.1 z.2 ((q₁ + q₂).1.snd z)⟫_ℝ) =ᵐ[ν2]
        fun z ↦ ⟪p.1.snd z, θ z.1 z.2 (q₁.1.snd z)⟫_ℝ +
          ⟪p.1.snd z, θ z.1 z.2 (q₂.1.snd z)⟫_ℝ := by
      filter_upwards [hq_ae] with z hz
      rw [hz, map_add, inner_add_right]
    rw [nonlocalBilinDiffusionTerm, integral_congr_ae heq,
      integral_add (integrable_diffusion_term hθ_meas hθ_bound p q₁)
        (integrable_diffusion_term hθ_meas hθ_bound p q₂)]
    rfl
  have hdrift_add : nonlocalBilinDriftTerm hS_pos hS_lt μ_field p (q₁ + q₂) =
      nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q₁ +
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q₂ := by
    have hv_ae : (nonlocalEnergySpaceToLpS hS_pos hS_lt (q₁ + q₂) : X → ℝ) =ᵐ[
        μ.restrict (Ω ∪ Ω_I)]
        fun x ↦ nonlocalEnergySpaceToLpS hS_pos hS_lt q₁ x +
          nonlocalEnergySpaceToLpS hS_pos hS_lt q₂ x := by
      rw [map_add]; exact Lp.coeFn_add _ _
    have hv_fst := (Measure.quasiMeasurePreserving_fst
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hv_ae
    have heq : (fun z : X × X ↦
        (nonlocalEnergySpaceToLpS hS_pos hS_lt (q₁ + q₂) z.1) *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) =ᵐ[ν2]
        fun z ↦ (nonlocalEnergySpaceToLpS hS_pos hS_lt q₁ z.1 *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) +
          (nonlocalEnergySpaceToLpS hS_pos hS_lt q₂ z.1 *
            ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
              nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
              α z.1 z.2⟫_ℝ) := by
      filter_upwards [hv_fst] with z hz
      rw [hz, add_mul]
    have hint1 := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
      hd_meas hd_l2 hM_d1 hd_row p q₁).1
    have hint2 := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
      hd_meas hd_l2 hM_d1 hd_row p q₂).1
    rw [nonlocalBilinDriftTerm, integral_congr_ae heq, integral_add hint1 hint2]
    rfl
  rw [hdiff_add, hdrift_add]
  ring

private lemma nonlocalBilin_smul_right {Ω Ω_I : Set X} {μ : Measure X}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (c : ℝ) (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    (nonlocalBilinDiffusionTerm θ p (c • q) -
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field p (c • q)) =
      c * (nonlocalBilinDiffusionTerm θ p q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q) := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hdiff_smul : nonlocalBilinDiffusionTerm θ p (c • q) =
      c * nonlocalBilinDiffusionTerm θ p q := by
    have hq_ae : ((c • q).1.snd : X × X → H) =ᵐ[ν2] fun z ↦ c • q.1.snd z :=
      Lp.coeFn_smul c q.1.snd
    have heq : (fun z : X × X ↦ ⟪p.1.snd z, θ z.1 z.2 ((c • q).1.snd z)⟫_ℝ) =ᵐ[ν2]
        fun z ↦ c * ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ := by
      filter_upwards [hq_ae] with z hz
      rw [hz, map_smul, inner_smul_right]
    rw [nonlocalBilinDiffusionTerm, integral_congr_ae heq, integral_const_mul]
    rfl
  have hdrift_smul : nonlocalBilinDriftTerm hS_pos hS_lt μ_field p (c • q) =
      c * nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q := by
    have hv_ae : (nonlocalEnergySpaceToLpS hS_pos hS_lt (c • q) : X → ℝ) =ᵐ[
        μ.restrict (Ω ∪ Ω_I)]
        fun x ↦ c * nonlocalEnergySpaceToLpS hS_pos hS_lt q x := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (nonlocalEnergySpaceToLpS hS_pos hS_lt q)] with x hx
      simpa [smul_eq_mul] using hx
    have hv_fst := (Measure.quasiMeasurePreserving_fst
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hv_ae
    have heq : (fun z : X × X ↦
        (nonlocalEnergySpaceToLpS hS_pos hS_lt (c • q) z.1) *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) =ᵐ[ν2]
        fun z ↦ c * (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1 *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) := by
      filter_upwards [hv_fst] with z hz
      rw [hz, mul_assoc]
    rw [nonlocalBilinDriftTerm, integral_congr_ae heq, integral_const_mul]
    rfl
  rw [hdiff_smul, hdrift_smul]
  ring

private lemma nonlocalBilin_add_left {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {μ_field : X → X → H} {θ : X → X → H →L[ℝ] H} {α : X → X → H}
    (hα : IsAntisymKernel α) {M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ z ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))), ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p₁ p₂ q : NonlocalEnergySpace Ω Ω_I μ α) :
    (nonlocalBilinDiffusionTerm θ (p₁ + p₂) q -
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field (p₁ + p₂) q) =
      (nonlocalBilinDiffusionTerm θ p₁ q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p₁ q) +
      (nonlocalBilinDiffusionTerm θ p₂ q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p₂ q) := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hdiff_add : nonlocalBilinDiffusionTerm θ (p₁ + p₂) q =
      nonlocalBilinDiffusionTerm θ p₁ q + nonlocalBilinDiffusionTerm θ p₂ q := by
    have hp_ae : ((p₁ + p₂).1.snd : X × X → H) =ᵐ[ν2]
        fun z ↦ p₁.1.snd z + p₂.1.snd z := Lp.coeFn_add p₁.1.snd p₂.1.snd
    have heq : (fun z : X × X ↦ ⟪(p₁ + p₂).1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ) =ᵐ[ν2]
        fun z ↦ ⟪p₁.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ +
          ⟪p₂.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ := by
      filter_upwards [hp_ae] with z hz
      rw [hz, inner_add_left]
    rw [nonlocalBilinDiffusionTerm, integral_congr_ae heq,
      integral_add (integrable_diffusion_term hθ_meas hθ_bound p₁ q)
        (integrable_diffusion_term hθ_meas hθ_bound p₂ q)]
    rfl
  have hdrift_add : nonlocalBilinDriftTerm hS_pos hS_lt μ_field (p₁ + p₂) q =
      nonlocalBilinDriftTerm hS_pos hS_lt μ_field p₁ q +
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field p₂ q := by
    have hu_ae : (nonlocalEnergySpaceToLpS hS_pos hS_lt (p₁ + p₂) : X → ℝ) =ᵐ[
        μ.restrict (Ω ∪ Ω_I)]
        fun x ↦ nonlocalEnergySpaceToLpS hS_pos hS_lt p₁ x +
          nonlocalEnergySpaceToLpS hS_pos hS_lt p₂ x := by
      rw [map_add]; exact Lp.coeFn_add _ _
    have hu_fst := (Measure.quasiMeasurePreserving_fst
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hu_ae
    have hu_snd := (Measure.quasiMeasurePreserving_snd
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hu_ae
    have heq : (fun z : X × X ↦
        (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1) *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt (p₁ + p₂) z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt (p₁ + p₂) z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) =ᵐ[ν2]
        fun z ↦ (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1 *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p₁ z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p₁ z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) +
          (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1 *
            ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p₂ z.1 • μ_field z.1 z.2 +
              nonlocalEnergySpaceToLpS hS_pos hS_lt p₂ z.2 • μ_field z.2 z.1,
              α z.1 z.2⟫_ℝ) := by
      filter_upwards [hu_fst, hu_snd] with z h1 h2
      rw [h1, h2, add_smul, add_smul, add_add_add_comm, inner_add_left, mul_add]
    have hint1 := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
      hd_meas hd_l2 hM_d1 hd_row p₁ q).1
    have hint2 := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
      hd_meas hd_l2 hM_d1 hd_row p₂ q).1
    rw [nonlocalBilinDriftTerm, integral_congr_ae heq, integral_add hint1 hint2]
    rfl
  rw [hdiff_add, hdrift_add]
  ring

private lemma nonlocalBilin_smul_left {Ω Ω_I : Set X} {μ : Measure X}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (c : ℝ) (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    (nonlocalBilinDiffusionTerm θ (c • p) q -
        nonlocalBilinDriftTerm hS_pos hS_lt μ_field (c • p) q) =
      c * (nonlocalBilinDiffusionTerm θ p q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q) := by
  let ν2 := (μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))
  have hdiff_smul : nonlocalBilinDiffusionTerm θ (c • p) q =
      c * nonlocalBilinDiffusionTerm θ p q := by
    have hp_ae : ((c • p).1.snd : X × X → H) =ᵐ[ν2] fun z ↦ c • p.1.snd z :=
      Lp.coeFn_smul c p.1.snd
    have heq : (fun z : X × X ↦ ⟪(c • p).1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ) =ᵐ[ν2]
        fun z ↦ c * ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ := by
      filter_upwards [hp_ae] with z hz
      rw [hz, inner_smul_left, conj_trivial]
    rw [nonlocalBilinDiffusionTerm, integral_congr_ae heq, integral_const_mul]
    rfl
  have hdrift_smul : nonlocalBilinDriftTerm hS_pos hS_lt μ_field (c • p) q =
      c * nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q := by
    have hu_ae : (nonlocalEnergySpaceToLpS hS_pos hS_lt (c • p) : X → ℝ) =ᵐ[
        μ.restrict (Ω ∪ Ω_I)]
        fun x ↦ c * nonlocalEnergySpaceToLpS hS_pos hS_lt p x := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (nonlocalEnergySpaceToLpS hS_pos hS_lt p)] with x hx
      simpa [smul_eq_mul] using hx
    have hu_fst := (Measure.quasiMeasurePreserving_fst
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hu_ae
    have hu_snd := (Measure.quasiMeasurePreserving_snd
      (μ := μ.restrict (Ω ∪ Ω_I)) (ν := μ.restrict (Ω ∪ Ω_I))).ae hu_ae
    have heq : (fun z : X × X ↦
        (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1) *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt (c • p) z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt (c • p) z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) =ᵐ[ν2]
        fun z ↦ c * (nonlocalEnergySpaceToLpS hS_pos hS_lt q z.1 *
          ⟪nonlocalEnergySpaceToLpS hS_pos hS_lt p z.1 • μ_field z.1 z.2 +
            nonlocalEnergySpaceToLpS hS_pos hS_lt p z.2 • μ_field z.2 z.1,
            α z.1 z.2⟫_ℝ) := by
      filter_upwards [hu_fst, hu_snd] with z h1 h2
      rw [h1, h2, mul_smul, mul_smul, ← smul_add, inner_smul_left, conj_trivial]
      ring
    rw [nonlocalBilinDriftTerm, integral_congr_ae heq, integral_const_mul]
    rfl
  rw [hdiff_smul, hdrift_smul]
  ring

/-- The **nonlocal bilinear form** $a : V \times V \to \mathbb{R}$ as a continuous bilinear form
$V \to_L V \to_L \mathbb{R}$ on `NonlocalEnergySpace Ω Ω_I μ α`:
$$a(u, v) = \int_S \int_S \langle \mathcal{D}^\ast_\alpha u,\,
\boldsymbol{\Theta}\mathcal{D}^\ast_\alpha v \rangle_H\,d\mu\,d\mu
- \int_S \int_S v(x)\,\langle u(x)\boldsymbol{\mu}(x,y) + u(y)\boldsymbol{\mu}(y,x),\,
\boldsymbol{\alpha}(x,y)\rangle_H\,d\mu\,d\mu.$$ -/
def nonlocalBilinForm {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α)
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1) :
    NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun q ↦
            nonlocalBilinDiffusionTerm θ p q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q
          map_add' := fun q₁ q₂ ↦ nonlocalBilin_add_right hdisj hΩI hS_pos hS_lt hα
            hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row p q₁ q₂
          map_smul' := fun c q ↦ by
            simpa [smul_eq_mul] using nonlocalBilin_smul_right hS_pos hS_lt μ_field θ α c p q }
      map_add' := fun p₁ p₂ ↦ by
        ext q
        simpa using nonlocalBilin_add_left hdisj hΩI hS_pos hS_lt hα hθ_meas hθ_bound
          hd_meas hd_l2 hM_d1 hd_row p₁ p₂ q
      map_smul' := fun c p ↦ by
        ext q
        simpa [smul_eq_mul] using nonlocalBilin_smul_left hS_pos hS_lt μ_field θ α c p q }
    (M_θ + (μ.real (Ω ∪ Ω_I))⁻¹ * (M_d1 +
      (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
        ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))).toReal))
    (fun p q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := norm_diffusion_term_le hM_θ hθ_bound p q
      have h2 := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα hd_meas hd_l2
        hM_d1 hd_row p q).2
      calc ‖nonlocalBilinDiffusionTerm θ p q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q‖
          ≤ ‖nonlocalBilinDiffusionTerm θ p q‖ +
              ‖nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q‖ := norm_sub_le _ _
        _ ≤ M_θ * ‖p‖ * ‖q‖ + (μ.real (Ω ∪ Ω_I))⁻¹ * (M_d1 +
              (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
                ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))).toReal) *
              ‖p‖ * ‖q‖ :=
            add_le_add h1 h2
        _ = (M_θ + (μ.real (Ω ∪ Ω_I))⁻¹ * (M_d1 +
              (eLpNorm (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
                ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))).toReal)) *
              ‖p‖ * ‖q‖ := by ring)

/-- Evaluation formula for `nonlocalBilinForm`. -/
theorem nonlocalBilinForm_apply {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row p q =
      nonlocalBilinDiffusionTerm θ p q - nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q := by
  unfold nonlocalBilinForm
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Explicit iterated-integral expansion of `nonlocalBilinForm` matching the paper display with
the outer drift integral restricted to $\Omega$. -/
theorem nonlocalBilinForm_eq_setIntegral_Omega {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
    let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
    nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row p q =
      (∫ x in Ω ∪ Ω_I, ∫ y in Ω ∪ Ω_I,
          ⟪nonlocalGrad α u x y, θ x y (nonlocalGrad α v x y)⟫_ℝ ∂μ ∂μ) -
        ∫ x in Ω, ∫ y in Ω ∪ Ω_I,
          v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ ∂μ := by
  dsimp only
  rw [nonlocalBilinForm_apply]
  let S := Ω ∪ Ω_I
  let ν := μ.restrict S
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
  let ν2 := ν.prod ν
  let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
  have hp_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p
  have hq_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt q
  have hdiff_ae : (fun z : X × X ↦ ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ) =ᵐ[ν2]
      fun z ↦ ⟪nonlocalGrad α u z.1 z.2, θ z.1 z.2 (nonlocalGrad α v z.1 z.2)⟫_ℝ := by
    filter_upwards [hp_snd, hq_snd] with z h1 h2
    rw [h1, h2]
  have hdiff_int := (integrable_diffusion_term hθ_meas hθ_bound p q).congr hdiff_ae
  have hdiff_eq : nonlocalBilinDiffusionTerm θ p q =
      ∫ x in S, ∫ y in S, ⟪nonlocalGrad α u x y, θ x y (nonlocalGrad α v x y)⟫_ℝ ∂μ ∂μ := by
    rw [nonlocalBilinDiffusionTerm, integral_congr_ae hdiff_ae, integral_prod _ hdiff_int]
  have hdrift_int := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
    hd_meas hd_l2 hM_d1 hd_row p q).1
  have hdrift_prod : nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q =
      ∫ x in S, ∫ y in S, v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ ∂μ := by
    rw [nonlocalBilinDriftTerm, integral_prod _ hdrift_int]
  have hdrift_Ω :
      (∫ x in S, ∫ y in S, v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ ∂μ) =
        ∫ x in Ω, ∫ y in S, v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ ∂μ := by
    rw [show S = Ω ∪ Ω_I from rfl, setIntegral_union hdisj hΩI
      (hdrift_int.integral_prod_left.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
      (hdrift_int.integral_prod_left.mono_measure
        (Measure.restrict_mono subset_union_right le_rfl))]
    have hI : ∫ x in Ω_I, ∫ y in Ω ∪ Ω_I,
        v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ ∂μ = 0 := by
      have hv0 := nonlocalEnergySpaceToLpS_ae_zero_interaction hS_pos hS_lt q
      have hz : (fun x ↦ ∫ y in Ω ∪ Ω_I,
          v x * ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ ∂μ) =ᵐ[μ.restrict Ω_I] 0 := by
        filter_upwards [hv0] with x hx
        simp [v, hx]
      simpa using integral_congr_ae hz
    rw [hI, add_zero]
  rw [hdiff_eq, hdrift_prod, hdrift_Ω]

/-- **Dirichlet-form bridge for symmetric effective kernels**: whenever $\alpha$ is antisymmetric,
$\boldsymbol{\Theta}(x, y) = \boldsymbol{\Theta}(y, x)$ is pointwise self-adjoint, and the
effective jump-rate kernel `effectiveKernel θ μ_field α` is symmetric, the bilinear form
`nonlocalBilinForm` equals `TauCeti.PDE.nonlocalDirichletForm (μ.restrict S)
(effectiveKernel θ μ_field α)`. -/
theorem nonlocalBilinForm_eq_nonlocalDirichletForm {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_symm : ∀ a b, θ a b = θ b a)
    (heff_symm : ∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x)
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
    let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
    nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row p q =
      nonlocalDirichletForm (μ.restrict (Ω ∪ Ω_I)) (effectiveKernel θ μ_field α) u v := by
  dsimp only
  let S := Ω ∪ Ω_I
  let ν := μ.restrict S
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt⟩
  let ν2 := ν.prod ν
  let u := nonlocalEnergySpaceToLpS hS_pos hS_lt p
  let v := nonlocalEnergySpaceToLpS hS_pos hS_lt q
  let d : X → X → ℝ := fun x y ↦ ⟪μ_field x y, α x y⟫_ℝ
  have hp_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p
  have hq_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt q
  have hd_symm : ∀ x y : X, d x y = d y x := fun x y ↦ by
    have hs := heff_symm x y
    rw [effectiveKernel_eq_of_symm hθ_symm μ_field α x y,
      effectiveKernel_eq_of_symm hθ_symm μ_field α y x, hθ_symm y x,
      hα.symm_neg x y, inner_neg_left, map_neg, inner_neg_right, inner_neg_right, neg_neg] at hs
    have hα2 : ⟪μ_field y x, α x y⟫_ℝ = -⟪μ_field y x, α y x⟫_ℝ := by
      rw [hα.symm_neg x y, inner_neg_right, neg_neg]
    dsimp only [d]
    linarith
  have hdiff_ae : (fun z : X × X ↦ ⟪p.1.snd z, θ z.1 z.2 (q.1.snd z)⟫_ℝ) =ᵐ[ν2]
      fun z ↦ (u z.1 - u z.2) * (v z.1 - v z.2) * ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ := by
    filter_upwards [hp_snd, hq_snd] with z h1 h2
    rw [h1, h2, IsAntisymKernel.inner_nonlocalGrad_clm_eq α θ v u z.1 z.2]
    ring
  have hdiff_int := (integrable_diffusion_term hθ_meas hθ_bound p q).congr hdiff_ae
  have hdiff_val : nonlocalBilinDiffusionTerm θ p q =
      ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ
        ∂ν2 :=
    integral_congr_ae hdiff_ae
  have hdrift_int := (integrable_and_norm_drift_term_le hdisj hΩI hS_pos hS_lt hα
    hd_meas hd_l2 hM_d1 hd_row p q).1
  have hdrift_rewrite : (fun z : X × X ↦
      v z.1 * ⟪u z.1 • μ_field z.1 z.2 + u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ) =
      fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * d z.1 z.2 := by
    ext ⟨x, y⟩
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    have hα_yx : ⟪μ_field y x, α x y⟫_ℝ = -⟪μ_field y x, α y x⟫_ℝ := by
      rw [hα.symm_neg x y, inner_neg_right, neg_neg]
    rw [hα_yx]
    have hs : d y x = d x y := (hd_symm x y).symm
    dsimp only [d] at hs ⊢
    rw [hs]
    simp only [conj_trivial]
    ring
  have hdrift_swap :
      (∫ z : X × X, (u z.1 - u z.2) * v z.1 * d z.1 z.2 ∂ν2) =
        ∫ z : X × X, (u z.2 - u z.1) * v z.2 * d z.1 z.2 ∂ν2 := by
    have hswap : (∫ z : X × X, (u z.2 - u z.1) * v z.2 * d z.2 z.1 ∂ν2) =
        ∫ z : X × X, (u z.1 - u z.2) * v z.1 * d z.1 z.2 ∂ν2 :=
      (Measure.measurePreserving_swap (μ := ν) (ν := ν)).integral_comp
        (MeasurableEquiv.prodComm (α := X) (β := X)).measurableEmbedding
        (fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * d z.1 z.2)
    rw [← hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change (u z.2 - u z.1) * v z.2 * d z.2 z.1 = (u z.2 - u z.1) * v z.2 * d z.1 z.2
    rw [hd_symm z.2 z.1]
  have hdrift_int' : Integrable (fun z : X × X ↦ (u z.1 - u z.2) * v z.1 * d z.1 z.2) ν2 := by
    rwa [← hdrift_rewrite]
  have hdrift_int_swap : Integrable (fun z : X × X ↦ (u z.2 - u z.1) * v z.2 * d z.1 z.2) ν2 := by
    have hs := hdrift_int'.swap
    refine hs.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def, Prod.swap]
    rw [hd_symm z.2 z.1]
  have hdrift_half : nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q =
      (1 / 2 : ℝ) * ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * d z.1 z.2 ∂ν2 := by
    rw [nonlocalBilinDriftTerm]
    change ∫ z : X × X, v z.1 * ⟪u z.1 • μ_field z.1 z.2 + u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ
      ∂ν2 = _
    rw [hdrift_rewrite]
    have hsum : 2 * ∫ z : X × X, (u z.1 - u z.2) * v z.1 * d z.1 z.2 ∂ν2 =
        ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * d z.1 z.2 ∂ν2 := by
      calc 2 * ∫ z : X × X, (u z.1 - u z.2) * v z.1 * d z.1 z.2 ∂ν2
          = (∫ z : X × X, (u z.1 - u z.2) * v z.1 * d z.1 z.2 ∂ν2) +
              ∫ z : X × X, (u z.2 - u z.1) * v z.2 * d z.1 z.2 ∂ν2 := by
            rw [two_mul, hdrift_swap, add_comm]
        _ = ∫ z : X × X, ((u z.1 - u z.2) * v z.1 * d z.1 z.2 +
              (u z.2 - u z.1) * v z.2 * d z.1 z.2) ∂ν2 :=
            (integral_add hdrift_int' hdrift_int_swap).symm
        _ = ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * d z.1 z.2 ∂ν2 := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
              dsimp only [Pi.add_apply]
              ring)
    linarith
  have hdir_int : Integrable (fun z : X × X ↦
      (u z.1 - u z.2) * (v z.1 - v z.2) * d z.1 z.2) ν2 := by
    have hadd := hdrift_int'.add hdrift_int_swap
    refine hadd.congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Pi.add_apply]
      ring)
  rw [nonlocalBilinForm_apply, hdiff_val, hdrift_half, nonlocalDirichletForm_apply]
  have hcomb :
      (∫ z : X × X,
          (u z.1 - u z.2) * (v z.1 - v z.2) * ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ ∂ν2) -
        (1 / 2 : ℝ) * ∫ z : X × X, (u z.1 - u z.2) * (v z.1 - v z.2) * d z.1 z.2 ∂ν2 =
        (1 / 2 : ℝ) * ∫ z : X × X,
          (u z.1 - u z.2) * (v z.1 - v z.2) * effectiveKernel θ μ_field α z.1 z.2 ∂ν2 := by
    have hmul1 : (1 / 2 : ℝ) * ∫ z : X × X,
        (2 * ((u z.1 - u z.2) * (v z.1 - v z.2) *
          ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ)) ∂ν2 =
        ∫ z : X × X,
          (u z.1 - u z.2) * (v z.1 - v z.2) * ⟪α z.1 z.2, θ z.1 z.2 (α z.1 z.2)⟫_ℝ ∂ν2 := by
      rw [integral_const_mul]; ring
    rw [← hmul1, ← mul_sub, ← integral_sub (hdiff_int.const_mul 2) hdir_int]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [effectiveKernel_eq_of_symm hθ_symm μ_field α z.1 z.2]
    dsimp only [d]
    ring
  exact hcomb

/-- Symmetry of `nonlocalBilinForm` whenever `effectiveKernel θ μ_field α` is symmetric and
$\boldsymbol{\Theta}(a, b) = \boldsymbol{\Theta}(b, a)$. -/
theorem nonlocalBilinForm_symm {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_symm : ∀ a b, θ a b = θ b a)
    (heff_symm : ∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x)
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (p q : NonlocalEnergySpace Ω Ω_I μ α) :
    let B := nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
      hd_meas hd_l2 hM_d1 hd_row
    B p q = B q p := by
  dsimp only
  rw [nonlocalBilinForm_eq_nonlocalDirichletForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hθ_symm
      heff_symm hM_θ hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row p q,
    nonlocalBilinForm_eq_nonlocalDirichletForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hθ_symm
      heff_symm hM_θ hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row q p,
    nonlocalDirichletForm_comm]

/-- **Weak PDE duality between `forwardKolmogorovOp` and `nonlocalBilinForm`**: for sufficiently
regular representatives `u, v` of `p, q : NonlocalEnergySpace Ω Ω_I μ α` (vanishing on `Ω_I`),
$\int_\Omega v(x)\,(\mathcal{A}^\ast u)(x)\,d\mu(x) = -a(p, q)$. -/
theorem integral_mul_forwardKolmogorovOp_eq_neg_nonlocalBilinForm [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} [SFinite μ]
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_sa : ∀ x y, IsSelfAdjoint (θ x y))
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    {u v : X → ℝ} (p q : NonlocalEnergySpace Ω Ω_I μ α)
    (hu_rep : u =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt p)
    (hv_rep : v =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt q)
    (hv_I : ∀ᵐ x ∂μ.restrict Ω_I, v x = 0)
    (hF₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hF₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.1 z.2 (nonlocalGrad α u z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.2 z.1 (nonlocalGrad α u z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    ∫ x in Ω, v x * forwardKolmogorovOp μ (Ω ∪ Ω_I) μ_field θ α u x ∂μ =
      -nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row p q := by
  let S := Ω ∪ Ω_I
  let ν := μ.restrict S
  let ν2 := ν.prod ν
  have hint1 : Integrable
      (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x) ν := by
    have heq : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x) =
        fun x ↦ ∫ y in S, (v x * ⟪u x • μ_field x y, α x y⟫_ℝ +
          v x * ⟪u y • μ_field y x, α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    rw [heq]
    exact (hF₁.add hG₁).integral_prod_left
  have hint2 : Integrable (fun x ↦
      v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x) ν := by
    have heq : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x) =
        fun x ↦ ∫ y in S, (v x * ⟪θ x y (nonlocalGrad α u x y), α x y⟫_ℝ +
          v x * ⟪θ y x (nonlocalGrad α u y x), α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    rw [heq]
    exact (hF₂.add hG₂).integral_prod_left
  have hS_eq : ∫ x in Ω, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ := by
    have hsplit : ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
        (∫ x in Ω, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ) +
          ∫ x in Ω_I, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ := by
      have hcongr : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =
          fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
            v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x :=
        funext fun x ↦ by rw [forwardKolmogorovOp_apply, mul_sub]
      have hintS : Integrable (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) ν := by
        rw [hcongr]; exact hint1.sub hint2
      exact setIntegral_union hdisj hΩI
        (hintS.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
        (hintS.mono_measure (Measure.restrict_mono subset_union_right le_rfl))
    have hI : ∫ x in Ω_I, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ = 0 := by
      have hz : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =ᵐ[μ.restrict Ω_I] 0 := by
        filter_upwards [hv_I] with x hx
        simp [hx]
      simpa using integral_congr_ae hz
    linarith
  rw [hS_eq]
  have hsplit_op : ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      (∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x ∂μ) -
        ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x ∂μ := by
    have hcongr : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =
        fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
          v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x :=
      funext fun x ↦ by rw [forwardKolmogorovOp_apply, mul_sub]
    rw [hcongr, integral_sub hint1 hint2]
  have hadj1 : ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x ∂μ =
      nonlocalBilinDriftTerm hS_pos hS_lt μ_field p q := by
    have h1 : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x) =
        fun x ↦ ∫ y in S, (v x * ⟪u x • μ_field x y, α x y⟫_ℝ +
          v x * ⟪u y • μ_field y x, α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    have hFG1 : Integrable (fun z : X × X ↦
        v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ +
          v z.1 * ⟪u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ) ν2 := hF₁.add hG₁
    rw [h1, ← integral_prod _ hFG1]
    have hu1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hu_rep
    have hu2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hu_rep
    have hv1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hv_rep
    rw [nonlocalBilinDriftTerm]
    refine integral_congr_ae ?_
    filter_upwards [hu1, hu2, hv1] with z h1' h2' h3'
    rw [h1', h2', h3', inner_add_left, mul_add]
  have hadj2 : ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x ∂μ =
      nonlocalBilinDiffusionTerm θ p q := by
    have hdiv := hα.setIntegral_mul_nonlocalDivOn_eq (μ := μ) (S := S)
      (f := fun a b ↦ θ a b (nonlocalGrad α u a b)) (v := v) hF₂ hG₂
    have hgrad_int : Integrable
        (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, θ z.1 z.2 (nonlocalGrad α u z.1 z.2)⟫_ℝ)
        ν2 := by
      have hgrad_eq : (fun z : X × X ↦
          ⟪nonlocalGrad α v z.1 z.2, θ z.1 z.2 (nonlocalGrad α u z.1 z.2)⟫_ℝ) =
          fun z ↦ (v z.1 * ⟪θ z.1 z.2 (nonlocalGrad α u z.1 z.2), α z.1 z.2⟫_ℝ) +
            (fun w : X × X ↦
              v w.1 * ⟪θ w.2 w.1 (nonlocalGrad α u w.2 w.1), α w.1 w.2⟫_ℝ) z.swap := by
        ext ⟨x, y⟩
        dsimp only [Prod.fst_swap, Prod.snd_swap]
        rw [hα.symm_neg x y, inner_neg_right, mul_neg, nonlocalGrad_apply, inner_neg_left,
          inner_smul_left, real_inner_comm (α x y)]
        simp only [conj_trivial]
        ring
      exact hgrad_eq ▸ hF₂.add hG₂.swap
    rw [hdiv, ← integral_prod _ hgrad_int]
    have hu1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hu_rep
    have hu2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hu_rep
    have hv1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hv_rep
    have hv2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hv_rep
    have hp_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt p
    have hq_snd := nonlocalEnergySpaceToLpS_snd_ae hS_pos hS_lt q
    rw [nonlocalBilinDiffusionTerm]
    refine integral_congr_ae ?_
    filter_upwards [hu1, hu2, hv1, hv2, hp_snd, hq_snd] with z hu1' hu2' hv1' hv2' hp' hq'
    have hgu : nonlocalGrad α u z.1 z.2 = p.1.snd z := by
      rw [hp', nonlocalGrad_apply, nonlocalGrad_apply, hu1', hu2']
    have hgv : nonlocalGrad α v z.1 z.2 = q.1.snd z := by
      rw [hq', nonlocalGrad_apply, nonlocalGrad_apply, hv1', hv2']
    rw [hgu, hgv]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hθ_sa z.1 z.2)
      (q.1.snd z) (p.1.snd z)).symm.trans (real_inner_comm _ _)
  rw [hsplit_op, hadj1, hadj2, nonlocalBilinForm_apply]
  ring

/-- Dual weak PDE identity for `backwardKolmogorovOp`:
$\int_\Omega u(x)\,(\mathcal{A} v)(x)\,d\mu(x) = -a(p, q)$ under the integrability hypotheses
of `integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp`. -/
theorem integral_mul_backwardKolmogorovOp_eq_neg_nonlocalBilinForm [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} [SFinite μ]
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_sa : ∀ x y, IsSelfAdjoint (θ x y))
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    {u v : X → ℝ} (p q : NonlocalEnergySpace Ω Ω_I μ α)
    (hu_rep : u =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt p)
    (hv_rep : v =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt q)
    (hu_I : ∀ᵐ x ∂μ.restrict Ω_I, u x = 0)
    (hv_I : ∀ᵐ x ∂μ.restrict Ω_I, v x = 0)
    (hF₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hF₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.1 z.2 (nonlocalGrad α u z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.2 z.1 (nonlocalGrad α u z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hF₃ : Integrable
      (fun z : X × X ↦ u z.1 * ⟪θ z.1 z.2 (nonlocalGrad α v z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₃ : Integrable
      (fun z : X × X ↦ u z.1 * ⟪θ z.2 z.1 (nonlocalGrad α v z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    ∫ x in Ω, u x * backwardKolmogorovOp μ (Ω ∪ Ω_I) μ_field θ α v x ∂μ =
      -nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row p q := by
  let S := Ω ∪ Ω_I
  have hdual := integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp
    hα hθ_sa hF₁ hG₁ hF₂ hG₂ hF₃ hG₃
  have hfwd := integral_mul_forwardKolmogorovOp_eq_neg_nonlocalBilinForm hdisj hΩI hS_pos hS_lt
    μ_field θ α hα hθ_sa hM_θ hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row p q hu_rep hv_rep
    hv_I hF₁ hG₁ hF₂ hG₂
  have hv_S : ∫ x in Ω, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ := by
    have hcongr : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =
        fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
          v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x :=
      funext fun x ↦ by rw [forwardKolmogorovOp_apply, mul_sub]
    have h1 : Integrable (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x)
        (μ.restrict S) := by
      have heq : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x) =
          fun x ↦ ∫ y in S, (v x * ⟪u x • μ_field x y, α x y⟫_ℝ +
            v x * ⟪u y • μ_field y x, α x y⟫_ℝ) ∂μ := by
        ext x; rw [nonlocalDivOn_apply, ← integral_const_mul]
        congr 1 with y; rw [inner_add_left, mul_add]
      rw [heq]; exact (hF₁.add hG₁).integral_prod_left
    have h2 : Integrable
        (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x)
        (μ.restrict S) := by
      have heq : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x) =
          fun x ↦ ∫ y in S, (v x * ⟪θ x y (nonlocalGrad α u x y), α x y⟫_ℝ +
            v x * ⟪θ y x (nonlocalGrad α u y x), α x y⟫_ℝ) ∂μ := by
        ext x; rw [nonlocalDivOn_apply, ← integral_const_mul]
        congr 1 with y; rw [inner_add_left, mul_add]
      rw [heq]; exact (hF₂.add hG₂).integral_prod_left
    have hintS : Integrable (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x)
        (μ.restrict S) := by rw [hcongr]; exact h1.sub h2
    have hsplit := setIntegral_union hdisj hΩI
      (hintS.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
      (hintS.mono_measure (Measure.restrict_mono subset_union_right le_rfl))
    have hI : ∫ x in Ω_I, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ = 0 := by
      have hz : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =ᵐ[μ.restrict Ω_I] 0 := by
        filter_upwards [hv_I] with x hx; simp [hx]
      simpa using integral_congr_ae hz
    linarith
  have hu_S : ∫ x in Ω, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ =
      ∫ x in S, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ := by
    have hcongr : (fun x ↦ u x * backwardKolmogorovOp μ S μ_field θ α v x) =
        fun x ↦ u x * (∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) -
          u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x :=
      funext fun x ↦ by rw [backwardKolmogorovOp_apply, mul_sub]
    have hprod_rhs1 : Integrable (fun z : X × X ↦
        ⟪nonlocalGrad α v z.1 z.2, u z.1 • μ_field z.1 z.2⟫_ℝ)
        ((μ.restrict S).prod (μ.restrict S)) := by
      have hgrad_eq : (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, u z.1 • μ_field z.1 z.2⟫_ℝ) =
          fun z ↦ v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ +
            (fun w : X × X ↦ v w.1 * ⟪u w.2 • μ_field w.2 w.1, α w.1 w.2⟫_ℝ) z.swap := by
        ext ⟨x, y⟩
        dsimp only [Prod.fst_swap, Prod.snd_swap]
        rw [hα.symm_neg x y, inner_neg_right, mul_neg, nonlocalGrad_apply, inner_neg_left,
          inner_smul_left, real_inner_comm (α x y)]
        simp only [conj_trivial]
        ring
      exact hgrad_eq ▸ hF₁.add hG₁.swap
    have h1 : Integrable (fun x ↦ u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ)
        (μ.restrict S) := by
      have heq : (fun x ↦ u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) =
          fun x ↦ ∫ y in S, ⟪nonlocalGrad α v x y, u x • μ_field x y⟫_ℝ ∂μ := by
        ext x; rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [inner_smul_right, real_inner_comm]
      rw [heq]; exact hprod_rhs1.integral_prod_left
    have h2 : Integrable
        (fun x ↦ u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x)
        (μ.restrict S) := by
      have heq : (fun x ↦ u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x) =
          fun x ↦ ∫ y in S, (u x * ⟪θ x y (nonlocalGrad α v x y), α x y⟫_ℝ +
            u x * ⟪θ y x (nonlocalGrad α v y x), α x y⟫_ℝ) ∂μ := by
        ext x; rw [nonlocalDivOn_apply, ← integral_const_mul]
        congr 1 with y; rw [inner_add_left, mul_add]
      rw [heq]; exact (hF₃.add hG₃).integral_prod_left
    have hintS : Integrable (fun x ↦ u x * backwardKolmogorovOp μ S μ_field θ α v x)
        (μ.restrict S) := by rw [hcongr]; exact h1.sub h2
    have hsplit := setIntegral_union hdisj hΩI
      (hintS.mono_measure (Measure.restrict_mono subset_union_left le_rfl))
      (hintS.mono_measure (Measure.restrict_mono subset_union_right le_rfl))
    have hI : ∫ x in Ω_I, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ = 0 := by
      have hz : (fun x ↦ u x * backwardKolmogorovOp μ S μ_field θ α v x) =ᵐ[μ.restrict Ω_I] 0 := by
        filter_upwards [hu_I] with x hx; simp [hx]
      simpa using integral_congr_ae hz
    linarith
  rw [hu_S, ← hdual, ← hv_S, hfwd]

end BilinearForm


end Papers.arxiv_1411_1817

end
