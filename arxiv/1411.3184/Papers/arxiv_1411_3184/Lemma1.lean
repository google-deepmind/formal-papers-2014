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

/-!
# Large-Ball Degree and Mean-Integral Nonvanishing (Lemma 1.1)

Under standard Lean axioms, this module formalizes the large-ball Brouwer degree remark from
Section 1.2 (lines 162--163) and Lemma 1.1 (lines 165--197) of ALzaki Fadlallah, *Linear elliptic
system with nonlinear boundary conditions without Landesman-Lazer conditions* (`arXiv:1411.3184v1`).

## Main declarations

* `Papers.«arxiv-1411.3184».brouwerDegree_largeBall_ne_zero`: under `(G1)`, `(G3)`, and `(G4)`,
  `TauCeti.brouwerDegree g (Metric.ball 0 R) 0 ≠ 0` for all sufficiently large `R`.
* `Papers.«arxiv-1411.3184».integral_comp_ne_zero_of_ae_bound`: measurable / $\sigma_\partial$-a.e.
  bounded version of Lemma 1.1 for $u = c + \tilde{u}$ with $|c|_E \ge R$ and
  $|\tilde{u}(x)|_E \le C$ $\sigma_\partial$-a.e.
* `Papers.«arxiv-1411.3184».lemma_one`: continuous boundary function statement of Lemma 1.1:
  under `(G1)` and `(G3)` with $C > 0$, there exists $R > 0$ such that
  $\int_{\partial\Omega} g(u(x))\,d\sigma_\partial \neq 0$ whenever $u \in C(\partial\Omega,
  \mathbb{R}^k)$ satisfies $|\bar{u}|_E \ge R$ and $\|u - \bar{u}\|_{L^\infty(\partial\Omega)}
  \le C$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.3184v1`, Section 1.2,
lines 162--197).

## Formalization notes

The parenthetical remark in Lemma 1.1 (line 168) writes
$\bar{u} = \int_{\partial\Omega} u(x)\,dx = 0$; using the true normalized boundary mean
$\bar{u} = |\partial\Omega|^{-1} \int_{\partial\Omega} u\,d\sigma_\partial$ from line 225 reconciles
$u = \bar{u} + \tilde{u}$ with $|\bar{u}|_E \ge R$ (line 169); see
`Papers/arxiv-1411.3184/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

section LargeBallDegree

variable {k : ℕ}

/-- Under `(G1)`, `(G3)`, and `(G4)`, the Euclidean Brouwer degree `deg(g, B(0, R), 0)` is
nonzero for all sufficiently large `R > 0`. -/
theorem brouwerDegree_largeBall_ne_zero
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) (hg4 : SatisfiesG4 φ) :
    ∀ᶠ R in atTop, brouwerDegree g (ball (0 : EuclideanSpace ℝ (Fin k)) R) 0 ≠ 0 := by
  obtain ⟨hk, hφ_cont, hφ_map, hdeg⟩ := satisfiesG4_iff.mp hg4
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk)
  obtain ⟨hg_cd, _, R₁, hR₁⟩ := satisfiesG1_iff.mp hg1
  have hlarge : ∀ᶠ R in atTop,
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) R, g x ≠ 0 := by
    filter_upwards [eventually_ge_atTop R₁] with R hR x hx
    exact hR₁ x (hR.trans_eq (mem_sphere_zero_iff_norm.mp hx).symm)
  exact BrouwerDegree.brouwerDegree_largeBall_ne_zero_of_sphereDegree hg_cd.continuous hlarge
    hφ_cont hφ_map hdeg (satisfiesG3_iff.mp hg3)

end LargeBallDegree

section LemmaOne

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u c : E} (hu : u ≠ 0) (hc : c ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖c‖⁻¹ • c‖ ≤ 2 * ‖u - c‖ / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcoeff : ‖u‖⁻¹ * (‖c‖ - ‖u‖) * ‖c‖⁻¹ = ‖u‖⁻¹ - ‖c‖⁻¹ := by
    field_simp [hu_pos.ne', hc_pos.ne']
  have hdecomp : ‖u‖⁻¹ • u - ‖c‖⁻¹ • c =
      ‖u‖⁻¹ • (u - c) + (‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c) := by
    rw [smul_sub, smul_smul, hcoeff, sub_smul]
    abel
  have h1 : ‖‖u‖⁻¹ • (u - c)‖ = ‖u - c‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c)‖ ≤ ‖u - c‖ / ‖u‖ := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hc_pos.ne', mul_one, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hu_pos, inv_mul_eq_div, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u c) hu_pos.le
  calc ‖‖u‖⁻¹ • u - ‖c‖⁻¹ • c‖
      = ‖‖u‖⁻¹ • (u - c) + (‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c)‖ := by rw [hdecomp]
    _ ≤ ‖‖u‖⁻¹ • (u - c)‖ + ‖(‖u‖⁻¹ * (‖c‖ - ‖u‖)) • (‖c‖⁻¹ • c)‖ := norm_add_le _ _
    _ ≤ ‖u - c‖ / ‖u‖ + ‖u - c‖ / ‖u‖ := add_le_add h1.le h2
    _ = 2 * ‖u - c‖ / ‖u‖ := by ring

/-- Measurable / $\sigma_\partial$-a.e. bounded generalization of Lemma 1.1:
if $g$ satisfies `(G1)` and `(G3)` and $C \ge 0$, then there exists $R > 0$ such that for every
$c \in \mathbb{R}^k$ with $\|c\| \ge R$ and every measurable perturbation
$w : \mathbb{R}^N \to \mathbb{R}^k$ with $\|w(x)\| \le C$ $\sigma_\partial$-a.e.,
$\int_{\partial\Omega} g(c + w(x))\,d\sigma_\partial(x) \neq 0$. -/
theorem integral_comp_ne_zero_of_ae_bound {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (c : EuclideanSpace ℝ (Fin k)), R ≤ ‖c‖ →
        ∀ (w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)),
          AEStronglyMeasurable w
            (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
          (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖w x‖ ≤ C) →
          ∫ x, g (c + w x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ 0 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hsurf_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hσ_pos : 0 < σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  have hσ_univ_pos : 0 < σ univ := by
    have h1 : σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ σ univ :=
      measure_mono (subset_univ _)
    exact lt_of_lt_of_le hσ_pos h1
  obtain ⟨hφ_cont, hφ_map⟩ := continuousOn_and_mapsTo_of_satisfiesG1_G3 hg1 hg3
  obtain ⟨hg_cd, ⟨M, hM⟩, R₁, hR₁⟩ := satisfiesG1_iff.mp hg1
  obtain ⟨R₂, hR₂⟩ := satisfiesG3_iff.mp hg3 (1 / 2) (by norm_num)
  have huc : UniformContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).uniformContinuousOn_of_continuous hφ_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4) (by norm_num)
  let R : ℝ := max (max (max R₁ R₂) (2 * C / δ)) 0 + C + 1
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ max (max (max R₁ R₂) (2 * C / δ)) 0 := le_max_right _ _
    dsimp only [R]; linarith
  refine ⟨R, hR_pos, fun c hc w hw_meas hw_bd ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le hR_pos hc
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp hc_pos.ne'
  let z : EuclideanSpace ℝ (Fin k) := ‖c‖⁻¹ • c
  have hzS : z ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc_pos.ne']
  have hφz_norm : ‖φ z‖ = 1 := mem_sphere_zero_iff_norm.mp (hφ_map hzS)
  let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k) := fun x ↦ g (c + w x)
  have hF_meas : AEStronglyMeasurable F σ :=
    hg_cd.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hw_meas)
  have hF_bd : ∀ x, ‖F x‖ ≤ M := fun x ↦ hM (c + w x)
  have hF_int : Integrable F σ :=
    Integrable.of_bound hF_meas M (Eventually.of_forall hF_bd)
  have hdot_int : Integrable (fun x ↦ ⟪F x, φ z⟫_ℝ) σ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ (φ z)).integrable_comp hF_int
  have hdot_pos : ∀ᵐ x ∂σ, 0 < ⟪F x, φ z⟫_ℝ := by
    filter_upwards [hw_bd] with x hx
    have hnorm_u : R - C ≤ ‖c + w x‖ := by
      have htri := norm_sub_le (c + w x) (w x)
      rw [add_sub_cancel_right] at htri
      linarith
    have hR1_le : max R₁ 1 ≤ R - C := by
      dsimp only [R]
      have hR1_m : R₁ ≤ max (max (max R₁ R₂) (2 * C / δ)) 0 :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      have h0_m : 0 ≤ max (max (max R₁ R₂) (2 * C / δ)) 0 := le_max_right _ _
      exact max_le (by linarith) (by linarith)
    have hR2_le : R₂ ≤ R - C := by
      dsimp only [R]
      have : R₂ ≤ max (max (max R₁ R₂) (2 * C / δ)) 0 :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      linarith
    have hδ_le : 2 * C / δ + 1 ≤ R - C := by
      dsimp only [R]
      have : 2 * C / δ ≤ max (max (max R₁ R₂) (2 * C / δ)) 0 :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hu_pos : 0 < ‖c + w x‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1))
      (hR1_le.trans hnorm_u)
    have hu_ne : c + w x ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
    have hFx_ne : F x ≠ 0 := hR₁ (c + w x) ((le_max_left R₁ 1).trans (hR1_le.trans hnorm_u))
    have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx_ne
    let zx : EuclideanSpace ℝ (Fin k) := ‖c + w x‖⁻¹ • (c + w x)
    have hzxS : zx ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
    have hzx_dist : dist zx z < δ := by
      rw [dist_eq_norm]
      have h1 := norm_unit_sub_unit_le hu_ne hc_ne
      rw [add_sub_cancel_left] at h1
      have h2 : 2 * ‖w x‖ / ‖c + w x‖ ≤ 2 * C / (2 * C / δ + 1) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (hδ_le.trans hnorm_u)
      have h3 : 2 * C / (2 * C / δ + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul : (2 * C / δ + 1) * δ = 2 * C + δ := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hδ_pos.ne']
        linarith
      exact h1.trans_lt (h2.trans_lt h3)
    have hφ_close : ‖φ zx - φ z‖ < 1 / 4 := by
      simpa only [dist_eq_norm] using hδ zx hzxS z hzS hzx_dist
    have hsmul_eq : ‖c + w x‖ • zx = c + w x := by
      dsimp only [zx]
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hg_close : ‖‖F x‖⁻¹ • F x - φ zx‖ < 1 / 2 := by
      have h := hR₂ ‖c + w x‖ (hR2_le.trans hnorm_u) zx hzxS
      simpa only [F, hsmul_eq] using h
    have htot : ‖‖F x‖⁻¹ • F x - φ z‖ < 3 / 4 := by
      calc ‖‖F x‖⁻¹ • F x - φ z‖
          = ‖(‖F x‖⁻¹ • F x - φ zx) + (φ zx - φ z)‖ := by congr 1; abel
        _ ≤ ‖‖F x‖⁻¹ • F x - φ zx‖ + ‖φ zx - φ z‖ := norm_add_le _ _
        _ < 1 / 2 + 1 / 4 := add_lt_add hg_close hφ_close
        _ = 3 / 4 := by norm_num
    have hinner_diff : |⟪‖F x‖⁻¹ • F x - φ z, φ z⟫_ℝ| ≤ ‖‖F x‖⁻¹ • F x - φ z‖ := by
      simpa only [hφz_norm, mul_one] using abs_real_inner_le_norm (‖F x‖⁻¹ • F x - φ z) (φ z)
    have hinner_unit : 1 / 4 < ⟪‖F x‖⁻¹ • F x, φ z⟫_ℝ := by
      have h1 : ⟪‖F x‖⁻¹ • F x, φ z⟫_ℝ = ⟪‖F x‖⁻¹ • F x - φ z, φ z⟫_ℝ + 1 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hφz_norm, one_pow, sub_add_cancel]
      have h2 := (abs_le.mp hinner_diff).1
      linarith
    have hinner_F : (1 / 4) * ‖F x‖ < ⟪F x, φ z⟫_ℝ := by
      have h1 := mul_lt_mul_of_pos_left hinner_unit hFx_pos
      rw [← real_inner_smul_left, smul_smul, mul_inv_cancel₀ hFx_pos.ne', one_smul] at h1
      linarith
    exact lt_trans (by positivity) hinner_F
  have hint_pos : 0 < ∫ x, ⟪F x, φ z⟫_ℝ ∂σ :=
    (integral_pos_iff_support_of_nonneg_ae (hdot_pos.mono fun _ hx ↦ hx.le) hdot_int).mpr <| by
      have hfull : (Function.support fun x ↦ ⟪F x, φ z⟫_ℝ) =ᵐ[σ] univ :=
        hdot_pos.mono fun x hx ↦ by simp [hx.ne']
      rw [measure_congr hfull]
      exact hσ_univ_pos
  have hswap : ⟪∫ x, F x ∂σ, φ z⟫_ℝ = ∫ x, ⟪F x, φ z⟫_ℝ ∂σ := by
    have h := (innerSL ℝ (φ z)).integral_comp_comm hF_int
    simpa only [innerSL_apply_apply, real_inner_comm] using h.symm
  intro hzero
  rw [hzero, inner_zero_left] at hswap
  linarith

/-- **Lemma 1.1**: assume `(G1)` and `(G3)` hold and $C > 0$. Then there exists
$R > 0$ such that $\int_{\partial\Omega} g(u(x))\,d\sigma_\partial(x) \neq 0$ for every
continuous boundary function $u \in C(\partial\Omega, \mathbb{R}^k)$ with boundary mean
$\bar{u} = |\partial\Omega|^{-1}\int_{\partial\Omega} u\,d\sigma_\partial$ satisfying
$|\bar{u}|_E \ge R$ and $\sup_{x \in \partial\Omega} |u(x) - \bar{u}|_E \le C$. -/
theorem lemma_one {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) {C : ℝ} (hC : 0 < C) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)),
        ContinuousOn u (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
        let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        let ubar : EuclideanSpace ℝ (Fin k) :=
          (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹ • ∫ x, u x ∂σ
        R ≤ ‖ubar‖ →
        (∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖u x - ubar‖ ≤ C) →
        ∫ x, g (u x) ∂σ ≠ 0 := by
  obtain ⟨R, hR, hbd⟩ := integral_comp_ne_zero_of_ae_bound hΩ hne hg1 hg3 hC.le
  refine ⟨R, hR, fun u hu hubar hosc ↦ ?_⟩
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let ubar : EuclideanSpace ℝ (Fin k) :=
    (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹ • ∫ x, u x ∂σ
  let w : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k) := fun x ↦ u x - ubar
  have hmeas_w : AEStronglyMeasurable w σ := by
    have hfr : MeasurableSet (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      isClosed_frontier.measurableSet
    have hu_meas : AEStronglyMeasurable u σ := by
      have h1 :
          AEStronglyMeasurable u (σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :=
        hu.aestronglyMeasurable hfr
      have hσ_eq : σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) = σ := by
        dsimp only [σ]
        rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hfr, inter_self]
      rwa [hσ_eq] at h1
    exact hu_meas.sub aestronglyMeasurable_const
  have hae_w : ∀ᵐ x ∂σ, ‖w x‖ ≤ C := by
    have hfr_ae : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
      have hσ_eq : σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) = σ := by
        dsimp only [σ]
        rw [euclideanSurfaceMeasure_def,
          Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
      rw [← hσ_eq]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    exact hfr_ae.mono fun x hx ↦ hosc x hx
  have hne0 := hbd ubar hubar w hmeas_w hae_w
  simpa only [w, add_sub_cancel] using hne0

end LemmaOne

end Papers.arxiv_1411_3184

end
