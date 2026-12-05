/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ALzaki Fadlallah, "Linear elliptic system
   with nonlinear boundary conditions without Landesman-Lazer conditions", arXiv:1411.3184 (v1),
   https://arxiv.org/abs/1411.3184. Original paper copyright (c) 2014 ALzaki Fadlallah, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_3184.Defs

import PaperLib.Analysis.EllipticBoundarySystems.NeumannBoundedness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coercive Matrix and Diagonal Potential Existence Theory

This module formalizes, under standard Lean axioms, the coercive potential regime (`(A1)` and
`(A2)`) from Sections 1--2 of ALzaki Fadlallah (`arXiv:1411.3184v1`, Section 1, lines 68--72;
Section 2, line 206):

* `Papers.«arxiv-1411.3184».exists_norm_sq_mul_integral_le_of_memLp`: subcritical Sobolev--Hölder
  trilinear bound $\left|\int_\Omega f u v\,dx\right| \le C \|u\|_{W^{1,2}} \|v\|_{W^{1,2}}$.
* `Papers.«arxiv-1411.3184».potentialEnergyForm`,
  `Papers.«arxiv-1411.3184».isCoercive_potentialEnergyForm_of_const_pos`,
  `Papers.«arxiv-1411.3184».isCoercive_potentialEnergyForm_of_coerciveMatrixPotential`,
  `Papers.«arxiv-1411.3184».isCoercive_potentialEnergyForm_of_diagonalPotential`: continuity and
  coercivity of $B_A$ on $H^1(\Omega; \mathbb{R}^k)$ via Rellich--Kondrachov compactness.
* `Papers.«arxiv-1411.3184».exists_weakSolution_of_coercivePotential`,
  `Papers.«arxiv-1411.3184».exists_weakSolution_of_coerciveMatrixPotential`,
  `Papers.«arxiv-1411.3184».exists_weakSolution_of_coerciveMatrixPotential_and_satisfiesG1`,
  `Papers.«arxiv-1411.3184».exists_weakSolution_of_diagonalPotential`,
  `Papers.«arxiv-1411.3184».exists_weakSolution_of_diagonalPotential_and_satisfiesG1`: weak-solution
  existence via Lax--Milgram invertibility, compact boundary trace, Nemytskii continuity, and
  Schauder's fixed point theorem (see `Papers/arxiv-1411.3184/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal

private abbrev EN (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev domMeas {N : ℕ} (Ω : Opens (EN N)) : Measure (EN N) :=
  volume.restrict (Ω : Set (EN N))
private abbrev surfMeas {N : ℕ} (Ω : Opens (EN N)) : Measure (EN N) :=
  euclideanSurfaceMeasure (Ω : Set (EN N))

section FinsetHelpers

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons ha]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons ha, Finset.sum_cons ha,
      integral_add (hf a (Finset.mem_cons_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))),
      ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | cons a s ha ih =>
    rw [show (fun n ↦ ∑ i ∈ Finset.cons a s ha, f i n) = fun n ↦ f a n + ∑ i ∈ s, f i n from
      funext fun _ ↦ Finset.sum_cons ha, ← add_zero (0 : ℝ)]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

end FinsetHelpers

section SobolevTrilinear

private def splitOpensEuclid {N : ℕ} (hd : 0 < N) (Ω : Opens (EN N)) :
    Opens (WithLp 2 (ℝ × EN (N - 1))) :=
  ⟨euclideanSplitEquiv hd '' (Ω : Set (EN N)),
    (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma exists_eLpNorm_value_le_of_subcritical_euclid {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EN N)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))
    {s : ℝ} (hs2 : 2 ≤ s) (hgap : (2 : ℝ)⁻¹ < s⁻¹ + (N : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2,
      MemLp (W1p.value u) (ENNReal.ofReal s) (domMeas Ω) ∧
      eLpNorm (W1p.value u) (ENNReal.ofReal s) (domMeas Ω) ≤ C * ‖u‖ₑ := by
  have hd : 0 < N := by omega
  have hs_pos : 0 < s := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hd
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hfin : finrank ℝ (WithLp 2 (ℝ × EN (N - 1))) = N :=
    (euclideanSplitEquiv hd).toLinearEquiv.finrank_eq.symm.trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))
  have hps : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal s)⁻¹ +
      (finrank ℝ (WithLp 2 (ℝ × EN (N - 1))) : ℝ≥0∞)⁻¹ := by
    rw [hfin, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
      (ENNReal.ofReal_inv_of_pos hs_pos).symm, show (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_add (inv_nonneg.mpr hs_pos.le) (inv_nonneg.mpr hN_pos.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgap
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
    (Ω := splitOpensEuclid hd Ω) (p := 2) ENNReal.ofReal_ne_top hps
    hLD.choose_spec.1 hLD.choose_spec.2
  refine ⟨C, fun u ↦ ?_⟩
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hpre : (splitOpensEuclid hd Ω : Set _) = e.symm ⁻¹' (Ω : Set (EN N)) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hpre_symm : (Ω : Set (EN N)) = e ⁻¹' (splitOpensEuclid hd Ω : Set _) :=
    ((euclideanSplitEquiv hd).toEquiv.preimage_image _).symm
  let w := W1p.compAffineIsometryEquivL (p := 2) e.symm hpre u
  have hmp : MeasurePreserving e (domMeas Ω)
      (volume.restrict (splitOpensEuclid hd Ω : Set _)) := by
    have h1 := e.measurePreserving.restrict_preimage (splitOpensEuclid hd Ω).isOpen.measurableSet
    rwa [← hpre_symm] at h1
  have hval_ae : (W1p.value u : EN N → ℝ) =ᵐ[domMeas Ω] (W1p.value w : _ → ℝ) ∘ e := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae (p := 2) e.symm hpre u)] with x hx
    dsimp only [Function.comp_apply] at hx ⊢; rw [hx, e.symm_apply_apply]
  have hest : eLpNorm (W1p.value u) (ENNReal.ofReal s) (domMeas Ω) ≤ C * ‖u‖ₑ :=
    (eLpNorm_congr_ae hval_ae).trans_le <|
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value w)) hmp).trans_le <|
        (hC w).trans (mul_le_mul_of_nonneg_left
          (eNorm_le_iff_norm_le.mpr (W1p.norm_compAffineIsometryEquivL_le _ _ u)) zero_le)
  exact ⟨lt_of_le_of_lt hest (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top), hest⟩

private lemma dim_exponent_bounds {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p) : 1 < p ∧ (N : ℝ) / 2 < p := by
  by_cases h3 : 3 ≤ N
  · simp only [h3, ↓reduceIte] at hp
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
    exact ⟨by linarith, hp⟩
  · simp only [h3, ↓reduceIte] at hp; obtain rfl : N = 2 := by omega
    exact ⟨hp, by norm_num; exact hp⟩

/-- **Trilinear Sobolev--Hölder estimate (`(A2)` exponent range)**: if $N \ge 2$, $\Omega \subseteq
\mathbb{R}^N$ is a bounded Lipschitz domain, and $f \in L^p(\Omega)$ with $p > N/2$ ($N \ge 3$) or
$p > 1$ ($N = 2$), then there exists $C \ge 0$ such that for all $u, v \in W^{1,2}(\Omega)$,
$x \mapsto f(x)\,u(x)\,v(x)$ is integrable on $\Omega$ and
$\left|\int_\Omega f(x)\,u(x)\,v(x)\,dx\right| \le C \|u\|_{W^{1,2}} \|v\|_{W^{1,2}}$. -/
theorem exists_norm_sq_mul_integral_le_of_memLp {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : W1p volume Ω 2,
      Integrable (fun x ↦ f x * W1p.value u x * W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), f x * W1p.value u x * W1p.value v x| ≤
        C * ‖u‖ * ‖v‖ := by
  obtain ⟨hp1, hpN⟩ := dim_exponent_bounds hN hp
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hq1 : 1 < q := by rw [lt_div_iff₀ hp1_pos]; linarith
  have hpq_inv : p⁻¹ + q⁻¹ = 1 := by dsimp only [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
  let s : ℝ := 2 * q
  have hs2 : 2 ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hgap : (2 : ℝ)⁻¹ < s⁻¹ + (N : ℝ)⁻¹ := by
    have hinv_lt : (2 * p)⁻¹ < (N : ℝ)⁻¹ := (inv_lt_inv₀ (by positivity) hN_pos).mpr (by linarith)
    have hs_eq : (2 : ℝ)⁻¹ - s⁻¹ = (2 * p)⁻¹ := by
      dsimp only [s, q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
    linarith
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_value_le_of_subcritical_euclid hN hΩ hs2 hgap
  have htri_uv : ENNReal.HolderTriple
      (ENNReal.ofReal s) (ENNReal.ofReal s) (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hs_pos.le) (inv_nonneg.mpr hs_pos.le)]
    congr 1; dsimp only [s]; field_simp [hq_pos.ne']; ring⟩
  have htri_fq : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
      hpq_inv, ENNReal.ofReal_one, inv_one]⟩
  let C : ℝ := (eLpNorm f (ENNReal.ofReal p) (domMeas Ω)).toReal * (C₀ : ℝ) * (C₀ : ℝ)
  refine ⟨C, by positivity, fun u v ↦ ?_⟩
  obtain ⟨hu_mem, hu_bd⟩ := hC₀ u; obtain ⟨hv_mem, hv_bd⟩ := hC₀ v
  have huv_mem : MemLp (fun x ↦ W1p.value u x * W1p.value v x) (ENNReal.ofReal q) (domMeas Ω) :=
    hu_mem.fun_mul hv_mem
  have hfuv_mem : MemLp (fun x ↦ f x * (W1p.value u x * W1p.value v x)) 1 (domMeas Ω) :=
    hf.fun_mul huv_mem
  have hfuv_eq : (fun x ↦ f x * W1p.value u x * W1p.value v x) =
      fun x ↦ f x * (W1p.value u x * W1p.value v x) := funext fun x ↦ mul_assoc (f x) _ _
  refine ⟨hfuv_eq ▸ memLp_one_iff_integrable.mp hfuv_mem, ?_⟩
  have he_uv : eLpNorm (fun x ↦ W1p.value u x * W1p.value v x) (ENNReal.ofReal q) (domMeas Ω) ≤
      (C₀ * ‖u‖ₑ) * (C₀ * ‖v‖ₑ) :=
    (eLpNorm_smul_le_mul_eLpNorm hu_mem.aestronglyMeasurable hv_mem.aestronglyMeasurable).trans
      (mul_le_mul' hu_bd hv_bd)
  have he_fuv : eLpNorm (fun x ↦ f x * (W1p.value u x * W1p.value v x)) 1 (domMeas Ω) ≤
      (eLpNorm f (ENNReal.ofReal p) (domMeas Ω) * C₀ * C₀) * ‖u‖ₑ * ‖v‖ₑ :=
    ((eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable huv_mem.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_left he_uv zero_le)).trans_eq (by ring)
  have htop : (eLpNorm f (ENNReal.ofReal p) (domMeas Ω) * C₀ * C₀) * ‖u‖ₑ * ‖v‖ₑ ≠ ∞ := by
    have hf_ne : eLpNorm f (ENNReal.ofReal p) (domMeas Ω) ≠ ∞ := hf.eLpNorm_lt_top.ne
    finiteness
  have hrhs : ((eLpNorm f (ENNReal.ofReal p) (domMeas Ω) * C₀ * C₀) * ‖u‖ₑ * ‖v‖ₑ).toReal =
      C * ‖u‖ * ‖v‖ := by simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, C]
  have hlhs : |∫ x, f x * W1p.value u x * W1p.value v x ∂domMeas Ω| ≤
      (eLpNorm (fun x ↦ f x * (W1p.value u x * W1p.value v x)) 1 (domMeas Ω)).toReal := by
    rw [hfuv_eq, ← Real.norm_eq_abs, eLpNorm_one_eq_lintegral_eNorm hfuv_mem.aestronglyMeasurable]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_norm_eq_lintegral_eNorm hfuv_mem.aestronglyMeasurable)
  exact hlhs.trans ((ENNReal.toReal_mono htop he_fuv).trans_eq hrhs)

end SobolevTrilinear

section PotentialCoercivity

private lemma value_add_ae {N : ℕ} {Ω : Opens (EN N)} (u₁ u₂ : W1p volume Ω 2) :
    (W1p.value (u₁ + u₂) : EN N → ℝ) =ᵐ[domMeas Ω] fun x ↦ W1p.value u₁ x + W1p.value u₂ x := by
  rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]; exact Lp.coeFn_add _ _

private lemma value_smul_ae {N : ℕ} {Ω : Opens (EN N)} (c : ℝ) (u : W1p volume Ω 2) :
    (W1p.value (c • u) : EN N → ℝ) =ᵐ[domMeas Ω] fun x ↦ c * W1p.value u x := by
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]; exact Lp.coeFn_smul _ _

private def scalarPotentialForm {N : ℕ} (hN : 2 ≤ N) {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    {f : EN N → ℝ} (hf : MemLp f (ENNReal.ofReal p) (domMeas Ω)) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  let hbd := exists_norm_sq_mul_integral_le_of_memLp hN hΩ hp hf
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ ∫ x in (Ω : Set (EN N)), f x * W1p.value u x * W1p.value v x)
      (fun u₁ u₂ v ↦ (integral_congr_ae ((value_add_ae u₁ u₂).mono fun _ hx ↦ by rw [hx]; ring)
        ).trans (integral_add (hbd.choose_spec.2 u₁ v).1 (hbd.choose_spec.2 u₂ v).1))
      (fun c u v ↦ by
        calc ∫ x in (Ω : Set (EN N)), f x * W1p.value (c • u) x * W1p.value v x
            = ∫ x in (Ω : Set (EN N)), c * (f x * W1p.value u x * W1p.value v x) :=
              integral_congr_ae ((value_smul_ae c u).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
          _ = c • ∫ x in (Ω : Set (EN N)), f x * W1p.value u x * W1p.value v x := by
              rw [integral_const_mul, smul_eq_mul])
      (fun u v₁ v₂ ↦ (integral_congr_ae ((value_add_ae v₁ v₂).mono fun _ hx ↦ by rw [hx]; ring)
        ).trans (integral_add (hbd.choose_spec.2 u v₁).1 (hbd.choose_spec.2 u v₂).1))
      (fun c u v ↦ by
        calc ∫ x in (Ω : Set (EN N)), f x * W1p.value u x * W1p.value (c • v) x
            = ∫ x in (Ω : Set (EN N)), c * (f x * W1p.value u x * W1p.value v x) :=
              integral_congr_ae ((value_smul_ae c v).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
          _ = c • ∫ x in (Ω : Set (EN N)), f x * W1p.value u x * W1p.value v x := by
              rw [integral_const_mul, smul_eq_mul]))
    hbd.choose fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]; exact (hbd.choose_spec.2 u v).2

/-- Continuous bilinear energy form
$B_A(u, v) = \sum_i \langle \nabla u_i, \nabla v_i \rangle_{L^2(\Omega)} +
\int_\Omega \sum_{i,j} A_{ij}(x) u_j(x) v_i(x)\,dx$ on $H^1(\Omega; \mathbb{R}^k)$. -/
def potentialEnergyForm {N k : ℕ} (hN : 2 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (hA_mem : ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    SystemH1 Ω k →L[ℝ] SystemH1 Ω k →L[ℝ] ℝ :=
  let π := fun i : Fin k ↦ PiLp.proj 2 (fun _ : Fin k ↦ W1p volume Ω 2) i
  (∑ i : Fin k, (dirichletEnergyForm Ω).bilinearComp (π i) (π i)) +
    ∑ i : Fin k, ∑ j : Fin k,
      (scalarPotentialForm hN hΩ hp (hA_mem i j)).bilinearComp (π j) (π i)

/-- Evaluation formula for `potentialEnergyForm`. -/
@[simp]
theorem potentialEnergyForm_apply {N k : ℕ} (hN : 2 ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (hA_mem : ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) (u v : SystemH1 Ω k) :
    potentialEnergyForm hN hΩ hp hA_mem u v =
      (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ∑ i : Fin k, ∑ j : Fin k, A x i j * W1p.value (u j) x * W1p.value (v i) x := by
  dsimp only [potentialEnergyForm]
  simp only [add_apply, sum_apply, ContinuousLinearMap.bilinearComp_apply, PiLp.proj_apply,
    dirichletEnergyForm_apply]
  congr 1
  have hint : ∀ i j : Fin k,
      Integrable (fun x ↦ A x i j * W1p.value (u j) x * W1p.value (v i) x) (domMeas Ω) := fun i j ↦
    ((exists_norm_sq_mul_integral_le_of_memLp hN hΩ hp (hA_mem i j)).choose_spec.2 (u j) (v i)).1
  rw [integral_finset_sum' Finset.univ fun i _ ↦
    integrable_finset_sum' Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum' Finset.univ fun j _ ↦ hint i j]; rfl

private def toPiLpL {k : ℕ} (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (Fin k → G) →L[ℝ] PiLp 2 (fun _ : Fin k ↦ G) :=
  LinearMap.mkContinuous
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl,
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }
    (Real.sqrt k) fun g ↦ le_of_sq_le_sq (by
      change ‖WithLp.toLp 2 g‖ ^ 2 ≤ (Real.sqrt k * ‖g‖) ^ 2
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm g i) 2).trans_eq (by simp)) (by positivity)

private def piLpMapL {k : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G) :
    PiLp 2 (fun _ : Fin k ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin k ↦ G) :=
  (toPiLpL G).comp (ContinuousLinearMap.pi fun i : Fin k ↦ T.comp (PiLp.proj 2 _ i))

private lemma piLpMapL_apply {k : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G)
    (u : PiLp 2 (fun _ : Fin k ↦ E)) (i : Fin k) : piLpMapL T u i = T (u i) := by rfl

private lemma isCompactOperator_piLpMapL {k : ℕ} {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G)
    (hT : IsCompactOperator T) : IsCompactOperator (piLpMapL (k := k) T) := by
  have hM : IsCompactOperator
      (ContinuousLinearMap.pi fun i : Fin k ↦ T.comp (PiLp.proj 2 (fun _ : Fin k ↦ E) i)) := by
    rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    refine ⟨ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
      univ.pi (fun _ : Fin k ↦ closure (T '' closedBall 0 1)),
      isCompact_univ_pi (fun _ ↦ hT.isCompact_closure_image_closedBall 1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ i -; rw [mem_ball_zero_iff] at hu
    exact subset_closure
      ⟨u i, mem_closedBall_zero_iff.mpr ((PiLp.norm_apply_le u i).trans hu.le), rfl⟩
  exact hM.clm_comp (toPiLpL G)

private def systemGradL {N : ℕ} (Ω : Opens (EN N)) (k : ℕ) :
    SystemH1 Ω k →L[ℝ] PiLp 2 (fun _ : Fin k ↦ Lp (EN N) 2 (domMeas Ω)) :=
  piLpMapL (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))

private def systemValL {N : ℕ} (Ω : Opens (EN N)) (k : ℕ) :
    SystemH1 Ω k →L[ℝ] PiLp 2 (fun _ : Fin k ↦ Lp ℝ 2 (domMeas Ω)) :=
  piLpMapL (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

private lemma quadForm_eq_dotProduct_mulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) : (∑ i : Fin k, ∑ j : Fin k, M i j * v j * v i) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_unit_seq_of_not_isCoercive {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hnot : ¬ IsCoercive B) :
    ∀ n : ℕ, ∃ u : V, ‖u‖ = 1 ∧ B u u < 1 / ((n : ℝ) + 1) := fun n ↦ by
  have hnot' : ∃ w : V, B w w < 1 / ((n : ℝ) + 1) * ‖w‖ * ‖w‖ := by
    by_contra hall; push Not at hall; exact hnot ⟨1 / ((n : ℝ) + 1), by positivity, hall⟩
  obtain ⟨w, hw⟩ := hnot'
  have hw0 : w ≠ 0 := by rintro rfl; simp [map_zero] at hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'], ?_⟩
  rw [B.map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw (inv_pos.mpr hwn))
    (inv_pos.mpr hwn)
  have hrhs : ‖w‖⁻¹ * (‖w‖⁻¹ * (1 / ((n : ℝ) + 1) * ‖w‖ * ‖w‖)) = 1 / ((n : ℝ) + 1) := by
    field_simp [hwn.ne']
  linarith

/-- General coercivity criterion for `potentialEnergyForm` on preconnected bounded Lipschitz
domains: if $A(x)$ is positive semidefinite a.e. on $\Omega$, has $L^p(\Omega)$ entries, and its
quadratic form is strictly positive on every nonzero constant vector $c \in \mathbb{R}^k$, then
`potentialEnergyForm` is coercive on $H^1(\Omega; \mathbb{R}^k)$. -/
theorem isCoercive_potentialEnergyForm_of_const_pos {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    (hpsd : HasPosSemidefPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (hA_mem : ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hconst_pos : ∀ c : EuclideanSpace ℝ (Fin k), c ≠ 0 →
      0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i : Fin k, ∑ j : Fin k, A x i j * c j * c i) :
    IsCoercive (potentialEnergyForm hN hΩ hp hA_mem) := by
  have hd : 0 < N := by omega
  obtain ⟨B, hB_def⟩ : ∃ B, B = potentialEnergyForm hN hΩ hp hA_mem := ⟨_, rfl⟩
  rw [← hB_def]; by_contra hnot
  choose u hu_norm hu_B using exists_unit_seq_of_not_isCoercive hnot
  have hpot_nonneg : ∀ w : SystemH1 Ω k, 0 ≤ ∫ x in (Ω : Set (EN N)),
      ∑ i : Fin k, ∑ j : Fin k, A x i j * W1p.value (w j) x * W1p.value (w i) x := fun w ↦ by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hasPosSemidefPotential_iff.mp hpsd] with x hx
    rw [quadForm_eq_dotProduct_mulVec (A x) (fun l ↦ W1p.value (w l) x)]
    exact hx.dotProduct_mulVec_nonneg _
  have hK : IsCompactOperator (systemValL Ω k) :=
    isCompactOperator_piLpMapL _ (isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ)
  have hTw_sq : ∀ w : SystemH1 Ω k,
      ‖systemGradL Ω k w‖ ^ 2 = ∑ i : Fin k, ‖W1p.gradient (w i)‖ ^ 2 := fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [systemGradL]; rw [piLpMapL_apply, W1p.gradientL_apply]
  have hbound : ∀ w : SystemH1 Ω k, ‖w‖ ≤ 1 * ‖systemGradL Ω k w‖ + ‖systemValL Ω k w‖ :=
    fun w ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hKw_sq : ‖systemValL Ω k w‖ ^ 2 = ∑ i : Fin k, ‖W1p.value (w i)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [systemValL]; rw [piLpMapL_apply, W1p.valueL_apply]
      have hw_sq : ‖w‖ ^ 2 = ‖systemGradL Ω k w‖ ^ 2 + ‖systemValL Ω k w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, hTw_sq, hKw_sq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm]
      rw [hw_sq, add_sq]
      have h2nn : 0 ≤ 2 * ‖systemGradL Ω k w‖ * ‖systemValL Ω k w‖ := by positivity
      linarith [h2nn]
  have hB_eq : ∀ w : SystemH1 Ω k, B w w = ‖systemGradL Ω k w‖ ^ 2 +
      ∫ x in (Ω : Set (EN N)),
        ∑ i : Fin k, ∑ j : Fin k, A x i j * W1p.value (w j) x * W1p.value (w i) x := fun w ↦ by
    rw [hB_def, potentialEnergyForm_apply, hTw_sq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Real.sqrt_zero] at h1
  have hTu_tendsto : Tendsto (fun n ↦ systemGradL Ω k (u n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqrt_lim
    rw [sub_zero, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt
      ((le_add_of_nonneg_right (hpot_nonneg (u n))).trans ((hB_eq (u n)).symm.le.trans (hu_B n).le))
  obtain ⟨u₀, ψ, hψ, hu₀_lim, hTu₀⟩ := (systemGradL Ω k).exists_subseq_tendsto_of_compact_estimate
    hK hbound (fun n ↦ (hu_norm n).le) hTu_tendsto
  have hu₀_norm : ‖u₀‖ = 1 :=
    tendsto_nhds_unique hu₀_lim.norm (tendsto_const_nhds.congr fun n ↦ (hu_norm (ψ n)).symm)
  have hB_lim0 : Tendsto (fun n ↦ B (u (ψ n)) (u (ψ n))) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ by rw [hB_eq]; exact add_nonneg (sq_nonneg _) (hpot_nonneg _))
      (fun n ↦ (hu_B (ψ n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
  have hBu₀_zero : B u₀ u₀ = 0 := tendsto_nhds_unique
    ((B.continuous₂.tendsto (u₀, u₀)).comp (hu₀_lim.prodMk_nhds hu₀_lim)) hB_lim0
  have hgrad0 : ∀ i : Fin k, W1p.gradient (u₀ i) = 0 := fun i ↦ by
    have h1 := congrArg (fun g ↦ g i) hTu₀
    dsimp only [systemGradL] at h1; rwa [piLpMapL_apply, W1p.gradientL_apply] at h1
  choose c hc using fun i : Fin k ↦
    W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn (hgrad0 i)
  let c_vec : EN k := WithLp.toLp 2 c
  have hfin : volume (Ω : Set (EN N)) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hu₀_eq : u₀ = constSystemH1 hΩ c_vec := by
    ext1 i; rw [constSystemH1_apply]; refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [hc i, value_constW1p_ae hfin (c_vec i)] with _ hx1 hx2; exact hx1.trans hx2.symm
  have hc_ne : c_vec ≠ 0 := fun hc0 ↦ by
    have hu0 : u₀ = 0 := by
      rw [hu₀_eq, hc0]; ext1 i; rw [constSystemH1_apply, PiLp.zero_apply, PiLp.zero_apply]
      refine W1p.ext_value (Lp.ext ?_)
      have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
      filter_upwards [value_constW1p_ae hfin 0, Lp.coeFn_zero ℝ 2 (domMeas Ω)] with _ hx1 hx2
      rw [hx1, hv0]; exact hx2.symm
    rw [hu0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hBu₀_eval : B u₀ u₀ =
      ∫ x in (Ω : Set (EN N)), ∑ i : Fin k, ∑ j : Fin k, A x i j * c_vec j * c_vec i := by
    rw [hB_def, potentialEnergyForm_apply, hu₀_eq]
    have hg0 : (∑ i : Fin k,
        ⟪W1p.gradient (constSystemH1 hΩ c_vec i), W1p.gradient (constSystemH1 hΩ c_vec i)⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [constSystemH1_apply, gradient_constW1p, inner_zero_left]
    rw [hg0, zero_add]
    have hae_all : ∀ᵐ x ∂domMeas Ω, ∀ l : Fin k, W1p.value (constSystemH1 hΩ c_vec l) x = c_vec l :=
      eventually_all.mpr fun l ↦ by rw [constSystemH1_apply]; exact value_constW1p_ae hfin (c_vec l)
    refine integral_congr_ae (hae_all.mono fun x hx ↦ ?_); dsimp only
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx j, hx i]
  exact absurd (hBu₀_zero.symm.trans hBu₀_eval) (hconst_pos c_vec hc_ne).ne

private lemma setIntegral_pos_of_pos_on_subset {N : ℕ} {s E : Set (EN N)} (hE_sub : E ⊆ s)
    (hE_pos : 0 < volume E) {F : EN N → ℝ} (hF_int : Integrable F (volume.restrict s))
    (hF_nn : 0 ≤ᵐ[volume.restrict s] F) (hF_pos_E : ∀ x ∈ E, 0 < F x) : 0 < ∫ x in s, F x := by
  have hpos_E : 0 < ∫ x in E, F x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae_restrict_of_subset hE_sub hF_nn) (IntegrableOn.mono_set hF_int hE_sub)]
    exact lt_of_lt_of_le hE_pos (measure_mono fun x hx ↦ ⟨(hF_pos_E x hx).ne', hx⟩)
  exact lt_of_lt_of_le hpos_E (setIntegral_mono_set hF_int hF_nn hE_sub.eventuallySubset)

/-- **Coercivity under `(A2)` (`HasCoerciveMatrixPotential`)**: on any preconnected bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), if $A$ satisfies `(A2)`, then
`potentialEnergyForm` is coercive on $H^1(\Omega; \mathbb{R}^k)$. -/
theorem isCoercive_potentialEnergyForm_of_coerciveMatrixPotential {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    (hpsd : HasPosSemidefPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hpd : ∃ E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))),
      MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, (A x).PosDef)
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (hA_mem : ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    IsCoercive (potentialEnergyForm hN hΩ hp hA_mem) := by
  obtain ⟨E, hE_sub, _, hE_pos, hE_pd⟩ := hpd
  obtain ⟨hp1, _⟩ := dim_exponent_bounds hN hp
  have hfin_inst : IsFiniteMeasure (domMeas Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  refine isCoercive_potentialEnergyForm_of_const_pos hN hΩ hconn hpsd hp hA_mem fun c hc ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hF_int : Integrable (fun x ↦ ∑ i : Fin k, ∑ j : Fin k, A x i j * c j * c i) (domMeas Ω) :=
    integrable_finset_sum' Finset.univ fun i _ ↦ integrable_finset_sum' Finset.univ fun j _ ↦
      (((hA_mem i j).integrable h1).mul_const (c j)).mul_const (c i)
  have hF_nn : 0 ≤ᵐ[domMeas Ω] fun x ↦ ∑ i : Fin k, ∑ j : Fin k, A x i j * c j * c i := by
    filter_upwards [hasPosSemidefPotential_iff.mp hpsd] with x hx
    rw [quadForm_eq_dotProduct_mulVec (A x) (fun l ↦ c l)]; exact hx.dotProduct_mulVec_nonneg _
  have hc_fun_ne : (fun l : Fin k ↦ c l) ≠ 0 := fun h0 ↦
    hc (PiLp.ext fun l ↦ congrArg (fun f ↦ f l) h0)
  exact setIntegral_pos_of_pos_on_subset hE_sub hE_pos hF_int hF_nn fun x hx ↦ by
    rw [quadForm_eq_dotProduct_mulVec (A x) (fun l ↦ c l)]
    exact (hE_pd x hx).dotProduct_mulVec_pos hc_fun_ne

/-- Diagonal matrix potential entries inherit $L^q(\Omega)$ membership from the diagonal vector. -/
theorem memLp_diagonal_of_memLp {N k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ} {q : ℝ≥0∞}
    (ha : ∀ i : Fin k, MemLp (fun x ↦ a x i) q (volume.restrict Ω)) (i j : Fin k) :
    MemLp (fun x ↦ Matrix.diagonal (a x) i j) q (volume.restrict Ω) := by
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using ha i
  · rw [show (fun x ↦ Matrix.diagonal (a x) i j) = 0 from
      funext fun _ ↦ Matrix.diagonal_apply_ne _ hij]
    exact MeasureTheory.MemLp.zero

/-- **Coercivity under `(A1)` (`HasDiagonalPotential` + $L^p$ entries)**: on any preconnected
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), if $a : \Omega \to
\mathbb{R}^k$ satisfies `(A1)` and $a_i \in L^p(\Omega)$, then `potentialEnergyForm` for
$A(x) = \mathrm{diag}(a(x))$ is coercive on $H^1(\Omega; \mathbb{R}^k)$. -/
theorem isCoercive_potentialEnergyForm_of_diagonalPotential {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ}
    (ha : HasDiagonalPotential a (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (ha_mem : ∀ i : Fin k, MemLp (fun x ↦ a x i) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    IsCoercive (potentialEnergyForm hN hΩ hp (memLp_diagonal_of_memLp ha_mem)) := by
  have ha' := hasDiagonalPotential_iff.mp ha
  obtain ⟨hp1, _⟩ := dim_exponent_bounds hN hp
  have hfin_inst : IsFiniteMeasure (domMeas Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hpsd : HasPosSemidefPotential (fun x ↦ Matrix.diagonal (a x)) (Ω : Set (EN N)) :=
    hasPosSemidefPotential_iff.mpr <| (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
      Matrix.PosSemidef.diagonal fun i ↦ (ha' i).1 x hx
  refine isCoercive_potentialEnergyForm_of_const_pos hN hΩ hconn hpsd hp
    (memLp_diagonal_of_memLp ha_mem) fun c hc ↦ ?_
  have hex : ∃ i₀ : Fin k, c i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex; obtain ⟨E, hE_sub, _, hE_pos, hE_a⟩ := (ha' i₀).2
  have hF_eq : ∀ x, (∑ i : Fin k, ∑ j : Fin k, Matrix.diagonal (a x) i j * c j * c i) =
      ∑ i : Fin k, a x i * (c i) ^ 2 := fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [Matrix.diagonal_apply_ne _ hj.symm, zero_mul, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq, mul_assoc, ← sq]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hF_int : Integrable
      (fun x ↦ ∑ i : Fin k, ∑ j : Fin k, Matrix.diagonal (a x) i j * c j * c i) (domMeas Ω) :=
    integrable_finset_sum' Finset.univ fun i _ ↦ integrable_finset_sum' Finset.univ fun j _ ↦
      (((memLp_diagonal_of_memLp ha_mem i j).integrable h1).mul_const (c j)).mul_const (c i)
  have hF_nn : 0 ≤ᵐ[domMeas Ω]
      fun x ↦ ∑ i : Fin k, ∑ j : Fin k, Matrix.diagonal (a x) i j * c j * c i := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [hF_eq x]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg ((ha' i).1 x hx) (sq_nonneg _)
  exact setIntegral_pos_of_pos_on_subset hE_sub hE_pos hF_int hF_nn fun x hx ↦ by
    rw [hF_eq x]
    exact lt_of_lt_of_le (mul_pos (hE_a x hx) (sq_pos_of_ne_zero hi₀))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg ((ha' i).1 x (hE_sub hx)) (sq_nonneg _))
        (Finset.mem_univ i₀))

end PotentialCoercivity

section CoerciveSolvability

private lemma isCompactOperator_systemTraceL {N k : ℕ} (hd : 0 < N) {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N))) :
    IsCompactOperator (systemTraceL (k := k) hd hΩ) := by
  have heq : systemTraceL (k := k) hd hΩ = piLpMapL (frontierTraceEuclidL hd hΩ) := by
    ext1 u; ext1 i; rw [systemTraceL_apply, piLpMapL_apply]
  exact heq ▸ isCompactOperator_piLpMapL _
    (EllipticBoundarySystems.isCompactOperator_frontierTraceEuclidL hd hΩ)

private lemma aestronglyMeasurable_systemTraceEval {N k : ℕ} {Ω : Opens (EN N)}
    (w : SystemBoundaryL2 Ω k) : AEStronglyMeasurable (systemTraceEval w) (surfMeas Ω) := by
  have heq : systemTraceEval w =
      ∑ i : Fin k, fun x ↦ (w i : EN N → ℝ) x • EuclideanSpace.single i (1 : ℝ) := by
    funext x; rw [Finset.sum_apply]; ext j; rw [systemTraceEval_apply]
    have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → EN k),
        (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons ha, PiLp.add_apply, ih, Finset.sum_cons ha]
    rw [hsum, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  exact heq ▸ Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (Lp.aestronglyMeasurable (w i)).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma abs_proj_le_norm {m : ℕ} (v : EN m) (i : Fin m) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

private lemma exists_boundaryNemytskii {N k : ℕ} {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N))) {g : EN k → EN k}
    (hg_cont : Continuous g) {Mg : ℝ} (hMg : ∀ y, ‖g y‖ ≤ Mg) {h : EN N → EN k}
    (hh_meas : AEStronglyMeasurable h (surfMeas Ω)) {Mh : ℝ}
    (hh_bd : ∀ᵐ x ∂surfMeas Ω, ‖h x‖ ≤ Mh) :
    ∃ (N_op : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k) (R₀ : ℝ), 0 ≤ R₀ ∧ Continuous N_op ∧
      (∀ w, ‖N_op w‖ ≤ R₀) ∧ ∀ w (i : Fin k), (N_op w i : EN N → ℝ) =ᵐ[surfMeas Ω]
        fun x ↦ h x i - g (systemTraceEval w x) i := by
  have hfin : IsFiniteMeasure (surfMeas Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let B : ℝ := max Mh 0 + max Mg 0
  have hg_comp : ∀ (w : SystemBoundaryL2 Ω k) x (i : Fin k),
      |g (systemTraceEval w x) i| ≤ max Mg 0 := fun w x i ↦
    (abs_proj_le_norm _ i).trans ((hMg _).trans (le_max_left _ _))
  have hmem : ∀ (w : SystemBoundaryL2 Ω k) (i : Fin k),
      MemLp (fun x ↦ h x i - g (systemTraceEval w x) i) 2 (surfMeas Ω) := fun w i ↦ by
    refine MemLp.of_bound
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hh_meas).sub
        (((EuclideanSpace.proj i).continuous.comp hg_cont).comp_aestronglyMeasurable
          (aestronglyMeasurable_systemTraceEval w))) B (hh_bd.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans
      (add_le_add ((abs_proj_le_norm (h x) i).trans (hx.trans (le_max_left _ _))) (hg_comp w x i))
  let N_op : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k :=
    fun w ↦ WithLp.toLp 2 (fun i ↦ (hmem w i).toLp _)
  have hae : ∀ w i, (N_op w i : EN N → ℝ) =ᵐ[surfMeas Ω]
      fun x ↦ h x i - g (systemTraceEval w x) i := fun w i ↦ (hmem w i).coeFn_toLp
  let S := (surfMeas Ω univ).toReal
  let R₀ : ℝ := Real.sqrt (k : ℝ) * B * Real.sqrt S
  have hbd_all : ∀ w, ‖N_op w‖ ≤ R₀ := fun w ↦ by
    refine le_of_sq_le_sq ?_ (by positivity); rw [PiLp.norm_sq_eq_of_L2]
    have hcomp_sq : ∀ i : Fin k, ‖N_op w i‖ ^ 2 ≤ B ^ 2 * S := fun i ↦ by
      have hsq := L2.inner_def (𝕜 := ℝ) (N_op w i) (N_op w i)
      rw [real_inner_self_eq_norm_sq] at hsq; rw [hsq]
      have hint_f : Integrable (fun x ↦ ⟪(N_op w i : EN N → ℝ) x, (N_op w i : EN N → ℝ) x⟫_ℝ)
          (surfMeas Ω) := by
        simpa only [real_inner_self_eq_norm_sq] using (Lp.memLp (N_op w i)).norm.integrable_sq
      refine (integral_mono_ae hint_f (integrable_const (B ^ 2)) ?_).trans_eq ?_
      · filter_upwards [hae w i, hh_bd] with x hx1 hx2
        rw [real_inner_self_eq_norm_sq, hx1, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
          ((abs_proj_le_norm (h x) i).trans (hx2.trans (le_max_left _ _))) (hg_comp w x i))) 2
      · rw [integral_const, Measure.real_def, smul_eq_mul, mul_comm]
    refine (Finset.sum_le_sum fun i _ ↦ hcomp_sq i).trans_eq ?_
    dsimp only [R₀]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt ENNReal.toReal_nonneg,
      mul_assoc]
  have hcont : Continuous N_op := by
    rw [continuous_iff_seqContinuous]; intro w w₀ hw
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hw_sub : Tendsto (fun m ↦ w (ns m)) atTop (𝓝 w₀) := hw.comp hns
    have hsq_int : ∀ (u : SystemBoundaryL2 Ω k) (j : Fin k),
        Integrable (fun x ↦ ((u j : EN N → ℝ) x - (w₀ j : EN N → ℝ) x) ^ 2) (surfMeas Ω) :=
      fun u j ↦ by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
          ((Lp.memLp (u j)).sub (Lp.memLp (w₀ j))).norm.integrable_sq
    have hdiff_mem : ∀ u : SystemBoundaryL2 Ω k,
        MemLp (fun x ↦ ‖systemTraceEval u x - systemTraceEval w₀ x‖ ^ 2) 1 (surfMeas Ω) :=
      fun u ↦ by
        rw [show (fun x ↦ ‖systemTraceEval u x - systemTraceEval w₀ x‖ ^ 2) =
            fun x ↦ ∑ j : Fin k, ((u j : EN N → ℝ) x - (w₀ j : EN N → ℝ) x) ^ 2 from
          funext fun x ↦ by
            rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [PiLp.sub_apply, systemTraceEval_apply, systemTraceEval_apply, Real.norm_eq_abs,
                sq_abs]]
        exact memLp_one_iff_integrable.mpr
          (integrable_finset_sum' Finset.univ fun j _ ↦ hsq_int u j)
    let dLp : SystemBoundaryL2 Ω k → Lp ℝ 1 (surfMeas Ω) := fun u ↦ (hdiff_mem u).toLp _
    have hdLp_zero : Tendsto (fun m ↦ dLp (w (ns m))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ u : SystemBoundaryL2 Ω k, ‖dLp u - 0‖ = ‖u - w₀‖ ^ 2 := fun u ↦ by
        rw [sub_zero, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (dLp u)),
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (dLp u))]
        have hint_eq : ∫ x, ‖(dLp u : EN N → ℝ) x‖ ∂surfMeas Ω =
            ∫ x, ∑ j : Fin k, ((u j : EN N → ℝ) x - (w₀ j : EN N → ℝ) x) ^ 2 ∂surfMeas Ω := by
          refine integral_congr_ae (((hdiff_mem u).coeFn_toLp).mono fun x hx ↦ ?_)
          dsimp only; rw [hx, Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [PiLp.sub_apply, systemTraceEval_apply, systemTraceEval_apply,
              Real.norm_eq_abs, sq_abs]
        rw [hint_eq, integral_finset_sum' Finset.univ fun j _ ↦ hsq_int u j, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PiLp.sub_apply]
        have hsq := L2.inner_def (𝕜 := ℝ) (u j - w₀ j) (u j - w₀ j)
        rw [real_inner_self_eq_norm_sq] at hsq; rw [hsq]
        refine integral_congr_ae ((Lp.coeFn_sub (u j) (w₀ j)).mono fun x hx ↦ ?_)
        dsimp only; rw [hx, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
      simpa only [hnorm_eq, zero_pow two_ne_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hw_sub).pow 2
    obtain ⟨ms, _, hae_d⟩ := (tendstoInMeasure_of_tendsto_Lp hdLp_zero).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hae_eval : ∀ᵐ x ∂surfMeas Ω,
        Tendsto (fun l ↦ systemTraceEval (w (ns (ms l))) x) atTop (𝓝 (systemTraceEval w₀ x)) := by
      have hae_all : ∀ᵐ x ∂surfMeas Ω, ∀ l : ℕ, (dLp (w (ns (ms l))) : EN N → ℝ) x =
          ‖systemTraceEval (w (ns (ms l))) x - systemTraceEval w₀ x‖ ^ 2 :=
        eventually_countable_forall.mpr fun l ↦ (hdiff_mem (w (ns (ms l)))).coeFn_toLp
      filter_upwards [hae_d, hae_all, Lp.coeFn_zero ℝ 1 (surfMeas Ω)] with x hx_lim hx_eq hx0
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hc := (Real.continuous_sqrt.tendsto 0).comp
        (by simpa only [hx_eq, hx0, Pi.zero_apply] using hx_lim)
      rw [Real.sqrt_zero] at hc; exact hc.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcomp_lim : ∀ i : Fin k,
        Tendsto (fun l ↦ ‖N_op (w (ns (ms l))) i - N_op w₀ i‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
      have hnorm_sq : ∀ l : ℕ, ‖N_op (w (ns (ms l))) i - N_op w₀ i‖ ^ 2 =
          ∫ x, (g (systemTraceEval w₀ x) i - g (systemTraceEval (w (ns (ms l))) x) i) ^ 2
            ∂surfMeas Ω := fun l ↦ by
        have h1 := L2.inner_def (𝕜 := ℝ)
          (N_op (w (ns (ms l))) i - N_op w₀ i) (N_op (w (ns (ms l))) i - N_op w₀ i)
        rw [real_inner_self_eq_norm_sq] at h1; rw [h1]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (N_op (w (ns (ms l))) i) (N_op w₀ i),
          hae (w (ns (ms l))) i, hae w₀ i] with x hx_s hx_l hx_0
        rw [hx_s, Pi.sub_apply, hx_l, hx_0, RCLike.inner_apply, conj_trivial]; ring
      simp_rw [hnorm_sq]
      rw [show (0 : ℝ) = ∫ _x : EN N, (0 : ℝ) ∂surfMeas Ω from (integral_zero _ _).symm]
      let Cg : ℝ := (2 * max Mg 0) ^ 2
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cg) (fun l ↦ ?_)
        (integrable_const Cg) (fun _ ↦ Eventually.of_forall fun x ↦ ?_)
        (hae_eval.mono fun x hx ↦ ?_)
      · exact ((((EuclideanSpace.proj i).continuous.comp hg_cont).comp_aestronglyMeasurable
          (aestronglyMeasurable_systemTraceEval w₀)).sub
          (((EuclideanSpace.proj i).continuous.comp hg_cont).comp_aestronglyMeasurable
            (aestronglyMeasurable_systemTraceEval (w (ns (ms l)))))).pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
          (by rw [two_mul]; exact add_le_add (hg_comp w₀ x i) (hg_comp _ x i))) 2
      · have hg_lim : Tendsto (fun l ↦ g (systemTraceEval (w (ns (ms l))) x) i)
            atTop (𝓝 (g (systemTraceEval w₀ x) i)) :=
          (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i).continuous.tendsto _).comp
            ((hg_cont.tendsto _).comp hx)).congr fun _ ↦ rfl
        simpa only [sub_self, zero_pow two_ne_zero] using
          ((tendsto_const_nhds (x := g (systemTraceEval w₀ x) i)).sub hg_lim).pow 2
    have hc := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_finset_sum' Finset.univ fun i _ ↦ hcomp_lim i)
    rw [Real.sqrt_zero] at hc
    exact hc.congr fun l ↦ by
      dsimp only [Function.comp_apply]; simp_rw [← PiLp.sub_apply]
      rw [← Real.sqrt_sq (norm_nonneg (N_op (w (ns (ms l))) - N_op w₀)), PiLp.norm_sq_eq_of_L2]
  exact ⟨N_op, R₀, by positivity, hcont, hbd_all, hae⟩

/-- **Existence of weak solutions for coercive potentials (Section 2, line 206)**: if
`potentialEnergyForm` is coercive on $H^1(\Omega; \mathbb{R}^k)$, $g : \mathbb{R}^k \to
\mathbb{R}^k$ is continuous and globally bounded, and $h : \mathbb{R}^N \to \mathbb{R}^k$ is
$\sigma_\partial$-a.e. strongly measurable and $\sigma_\partial$-a.e. bounded, then the nonlinear
Neumann system $-\Delta u + A(x) u = 0$ in $\Omega$, $\partial_\nu u + g(u) = h$ on
$\partial\Omega$ admits a weak solution $u \in H^1(\Omega; \mathbb{R}^k)$ (without requiring
$\bar{h} = 0$ or `(G3)`--`(G4)`). -/
theorem exists_weakSolution_of_coercivePotential {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (hA_mem : ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hcoerc : IsCoercive (potentialEnergyForm hN hΩ hp hA_mem))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg_cont : Continuous g) (hg_bdd : ∃ Mg : ℝ, ∀ y, ‖g y‖ ≤ Mg)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh_meas : AEStronglyMeasurable h
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_bdd : ∃ Mh : ℝ,
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖h x‖ ≤ Mh) :
    ∃ u : SystemH1 Ω k, IsWeakEllipticNeumannSolution (by omega) hΩ A g h u := by
  have hd : 0 < N := by omega
  obtain ⟨Mg, hMg⟩ := hg_bdd; obtain ⟨Mh, hMh⟩ := hh_bdd
  obtain ⟨N_op, R₀, _, hN_cont, hN_bd, hN_ae⟩ :=
    exists_boundaryNemytskii hΩ hg_cont hMg hh_meas hMh
  obtain ⟨boundaryForcingL, hbf_def⟩ :
      ∃ boundaryForcingL : SystemBoundaryL2 Ω k →L[ℝ] StrongDual ℝ (SystemH1 Ω k),
        boundaryForcingL = (innerSL ℝ).bilinearComp
          (ContinuousLinearMap.id ℝ (SystemBoundaryL2 Ω k)) (systemTraceL hd hΩ) := ⟨_, rfl⟩
  obtain ⟨S_lin, hS_def⟩ : ∃ S_lin : SystemBoundaryL2 Ω k →L[ℝ] SystemH1 Ω k,
      S_lin = hcoerc.solutionOfFunctional.comp boundaryForcingL := ⟨_, rfl⟩
  obtain ⟨K_bd, hK_def⟩ : ∃ K_bd : SystemBoundaryL2 Ω k →L[ℝ] SystemBoundaryL2 Ω k,
      K_bd = (systemTraceL hd hΩ).comp S_lin := ⟨_, rfl⟩
  have hK_bd : IsCompactOperator K_bd := hK_def ▸
    (isCompactOperator_systemTraceL hd hΩ).comp_clm S_lin
  let F : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k := fun w ↦ K_bd (N_op w)
  let R : ℝ := ‖K_bd‖ * R₀ + 1
  have hR_pos : 0 < R := by positivity
  let C_ball := closedBall (0 : SystemBoundaryL2 Ω k) R
  have hmaps : MapsTo F C_ball C_ball := fun w _ ↦ mem_closedBall_zero_iff.mpr <|
    (K_bd.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hN_bd w) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hcomp_img : IsCompact (closure (F '' C_ball)) :=
    (hK_bd.isCompact_closure_image_closedBall R₀).of_isClosed_subset isClosed_closure
      (closure_mono fun _ ⟨w, _, hw⟩ ↦ hw ▸ ⟨N_op w, mem_closedBall_zero_iff.mpr (hN_bd w), rfl⟩)
  obtain ⟨w₀, _, hw₀_fix⟩ := schauderFixedPoint_closedConvex_continuousOn isClosed_closedBall
    (convex_closedBall 0 R) (nonempty_closedBall.mpr hR_pos.le)
    (K_bd.continuous.comp hN_cont).continuousOn hmaps hcomp_img
  let u : SystemH1 Ω k := S_lin (N_op w₀)
  have htr_u : systemTraceL hd hΩ u = w₀ := by
    change ((systemTraceL hd hΩ).comp S_lin) (N_op w₀) = w₀; rwa [← hK_def]
  refine ⟨u, (isWeakEllipticNeumannSolution_iff hd hΩ A g h u).mpr fun v ↦ ?_⟩
  have hsol : potentialEnergyForm hN hΩ hp hA_mem u v = boundaryForcingL (N_op w₀) v := by
    dsimp only [u]; rw [hS_def, ContinuousLinearMap.comp_apply]
    exact hcoerc.apply_solutionOfFunctional_eq (boundaryForcingL (N_op w₀)) v
  rw [potentialEnergyForm_apply] at hsol; refine hsol.trans ?_; rw [hbf_def]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, PiLp.inner_apply]
  have hint_prod : ∀ i : Fin k, Integrable
      (fun x ↦ (N_op w₀ i : EN N → ℝ) x * (frontierTraceEuclidL hd hΩ (v i) : EN N → ℝ) x)
      (surfMeas Ω) := fun i ↦
    (Lp.memLp (N_op w₀ i)).integrable_mul (Lp.memLp (frontierTraceEuclidL hd hΩ (v i)))
  have hsum_int : (∑ i : Fin k, ⟪N_op w₀ i, systemTraceL hd hΩ v i⟫_ℝ) =
      ∫ x, ∑ i : Fin k, (N_op w₀ i : EN N → ℝ) x *
        (frontierTraceEuclidL hd hΩ (v i) : EN N → ℝ) x ∂surfMeas Ω := by
    rw [integral_finset_sum' Finset.univ fun i _ ↦ hint_prod i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [systemTraceL_apply, L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsum_int]
  refine integral_congr_ae ((eventually_all.mpr fun i ↦ hN_ae w₀ i).mono fun x hx ↦ ?_); dsimp only
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i, ← htr_u]

private lemma ae_meas_and_bdd_of_continuousOn_frontier {N k : ℕ} {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N))) {h : EN N → EN k}
    (hh : ContinuousOn h (frontier (Ω : Set (EN N)))) :
    AEStronglyMeasurable h (surfMeas Ω) ∧ ∃ Mh : ℝ, ∀ᵐ x ∂surfMeas Ω, ‖h x‖ ≤ Mh := by
  have hfr_meas : MeasurableSet (frontier (Ω : Set (EN N))) := isClosed_frontier.measurableSet
  have hσ_eq : (surfMeas Ω).restrict (frontier (Ω : Set (EN N))) = surfMeas Ω := by
    dsimp only [surfMeas]; rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hfr_meas,
      inter_self]
  have hmeas : AEStronglyMeasurable h (surfMeas Ω) := by
    have h1 := hh.aestronglyMeasurable (μ := surfMeas Ω) hfr_meas; rwa [hσ_eq] at h1
  have hfr_comp : IsCompact (frontier (Ω : Set (EN N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  obtain ⟨Mh, hMh⟩ := (hfr_comp.image_of_continuousOn hh.norm).isBounded.subset_closedBall (0 : ℝ)
  have hae_fr : ∀ᵐ x ∂surfMeas Ω, x ∈ frontier (Ω : Set (EN N)) := by
    rw [← hσ_eq]; exact ae_restrict_mem hfr_meas
  refine ⟨hmeas, Mh, hae_fr.mono fun x hx ↦ ?_⟩
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
    mem_closedBall_zero_iff.mp (hMh ⟨x, hx, rfl⟩)

/-- **Existence under `(A2)` (`HasCoerciveMatrixPotential`)**: on any preconnected bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), if $A$ satisfies `(A2)`, $g$ is
continuous and globally bounded, and $h$ is continuous on $\partial\Omega$, then the nonlinear
Neumann system admits at least one weak solution $u \in H^1(\Omega; \mathbb{R}^k)$. -/
theorem exists_weakSolution_of_coerciveMatrixPotential {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    (hA : HasCoerciveMatrixPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg_cont : Continuous g) (hg_bdd : ∃ Mg : ℝ, ∀ y, ‖g y‖ ≤ Mg)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω k, IsWeakEllipticNeumannSolution (by omega) hΩ A g h u := by
  obtain ⟨hpsd, hpd, p, hp, hA_mem⟩ := hasCoerciveMatrixPotential_iff.mp hA
  obtain ⟨hh_meas, hh_bdd⟩ := ae_meas_and_bdd_of_continuousOn_frontier hΩ hh
  exact exists_weakSolution_of_coercivePotential hN hΩ hp hA_mem
    (isCoercive_potentialEnergyForm_of_coerciveMatrixPotential hN hΩ hconn hpsd hpd hp hA_mem)
    hg_cont hg_bdd hh_meas hh_bdd

/-- **Existence under `(A2)` and `(G1)`**: direct corollary of
`exists_weakSolution_of_coerciveMatrixPotential` under hypothesis `(G1)` (`SatisfiesG1 g`). -/
theorem exists_weakSolution_of_coerciveMatrixPotential_and_satisfiesG1 {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    (hA : HasCoerciveMatrixPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hg : SatisfiesG1 g)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω k, IsWeakEllipticNeumannSolution (by omega) hΩ A g h u := by
  obtain ⟨hg_cd, hg_bdd, _⟩ := satisfiesG1_iff.mp hg
  exact exists_weakSolution_of_coerciveMatrixPotential hN hΩ hconn hA hg_cd.continuous hg_bdd hh

/-- **Existence under `(A1)` (`HasDiagonalPotential` + $L^p$ entries)**: on any preconnected
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), if $a$ satisfies `(A1)` with
$a_i \in L^p(\Omega)$ ($p > N/2$ for $N \ge 3$, $p > 1$ for $N = 2$), $g$ is continuous and
globally bounded, and $h$ is continuous on $\partial\Omega$, then the diagonal-potential Neumann
system admits at least one weak solution $u \in H^1(\Omega; \mathbb{R}^k)$. -/
theorem exists_weakSolution_of_diagonalPotential {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ}
    (ha : HasDiagonalPotential a (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (ha_mem : ∀ i : Fin k, MemLp (fun x ↦ a x i) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg_cont : Continuous g) (hg_bdd : ∃ Mg : ℝ, ∀ y, ‖g y‖ ≤ Mg)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω k,
      IsWeakEllipticNeumannSolution (by omega) hΩ (fun x ↦ Matrix.diagonal (a x)) g h u := by
  obtain ⟨hh_meas, hh_bdd⟩ := ae_meas_and_bdd_of_continuousOn_frontier hΩ hh
  exact exists_weakSolution_of_coercivePotential hN hΩ hp (memLp_diagonal_of_memLp ha_mem)
    (isCoercive_potentialEnergyForm_of_diagonalPotential hN hΩ hconn ha hp ha_mem)
    hg_cont hg_bdd hh_meas hh_bdd

/-- **Existence under `(A1)` and `(G1)`**: direct corollary of
`exists_weakSolution_of_diagonalPotential` under hypothesis `(G1)` (`SatisfiesG1 g`). -/
theorem exists_weakSolution_of_diagonalPotential_and_satisfiesG1 {N k : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ}
    (ha : HasDiagonalPotential a (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} (hp : if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p)
    (ha_mem : ∀ i : Fin k, MemLp (fun x ↦ a x i) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hg : SatisfiesG1 g)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω k,
      IsWeakEllipticNeumannSolution (by omega) hΩ (fun x ↦ Matrix.diagonal (a x)) g h u := by
  obtain ⟨hg_cd, hg_bdd, _⟩ := satisfiesG1_iff.mp hg
  exact exists_weakSolution_of_diagonalPotential hN hΩ hconn ha hp ha_mem hg_cd.continuous hg_bdd hh

end CoerciveSolvability

end Papers.arxiv_1411_3184

end
