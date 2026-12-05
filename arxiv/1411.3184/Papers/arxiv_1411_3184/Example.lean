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

public import Papers.arxiv_1411_3184.CoerciveExistence
public import Papers.arxiv_1411_3184.ResonanceExistence

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Vanishing Boundary Nonlinearity Examples and Unit-Disk Witnesses (Example 2.1)

Under standard Lean axioms, this module formalizes Example 2.1 (lines 279--299) of
ALzaki Fadlallah, *Linear elliptic system with nonlinear boundary conditions without
Landesman-Lazer conditions* (`arXiv:1411.3184v1`), covering both the cubic-denominator boundary
nonlinearity $g(u) = u / (1 + |u|_E^3)$ displayed in Eq. (2.3) (line 285) and the
quadratic-denominator nonlinearity $g(u) = u / (1 + |u|_E^2)$ analyzed in the text (lines
291--298), together with concrete non-constant solution witnesses on the planar unit disk.

## Main declarations

* `Papers.«arxiv-1411.3184».exampleNonlinearityCubic`,
  `Papers.«arxiv-1411.3184».exampleNonlinearityQuad`: boundary nonlinearities
  $u \mapsto (1 + \|u\|^3)^{-1} u$ and $u \mapsto (1 + \|u\|^2)^{-1} u$.
* `Papers.«arxiv-1411.3184».tendsto_exampleNonlinearityCubic_cobounded_zero`,
  `Papers.«arxiv-1411.3184».tendsto_exampleNonlinearityQuad_cobounded_zero`: decay
  $\lim_{\|u\| \to \infty} g(u) = 0$ showing that classical Landesman--Lazer conditions fail.
* `Papers.«arxiv-1411.3184».satisfiesG1_exampleNonlinearityCubic`,
  `Papers.«arxiv-1411.3184».satisfiesG3_exampleNonlinearityCubic`,
  `Papers.«arxiv-1411.3184».satisfiesG1_exampleNonlinearityQuad`,
  `Papers.«arxiv-1411.3184».satisfiesG3_exampleNonlinearityQuad`,
  `Papers.«arxiv-1411.3184».satisfiesG4_id`: verification of `(G1)`, `(G3)` with $\varphi =
  \mathrm{id}$, and `(G4)`.
* `Papers.«arxiv-1411.3184».example_cubic_zeroPotential_exists`,
  `Papers.«arxiv-1411.3184».example_quad_zeroPotential_exists`: resonance existence ($A = 0$) in
  $\mathbb{R}^N$ ($N \ge 2$, $k = 2$) for every zero-mean $h \in C(\partial\Omega, \mathbb{R}^2)$.
* `Papers.«arxiv-1411.3184».unitDiskOpens`,
  `Papers.«arxiv-1411.3184».example_cubic_unitDisk_nonzeroForcing_witness`,
  `Papers.«arxiv-1411.3184».example_quad_unitDisk_nonzeroForcing_witness`: concrete non-vacuity
  witnesses on $B(0, 1) \subset \mathbb{R}^2$ with nonzero zero-mean boundary forcing $h(x) = x$,
  producing genuinely non-constant, nonzero weak solutions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.3184v1`, Example 2.1,
lines 279--299).

## Formalization notes

Eq. (2.3) (line 285) writes $\frac{u}{1 + |u|_E^3}$ whereas the verification on lines
291--297 writes $g(u) = \frac{u}{1 + |u|_E^2}$; both nonlinearities satisfy `(G1)`, `(G3)`, and
`(G4)` and vanish at infinity, and both are formalized below. For the potential-matrix restriction
$A = 0$ in the resonance theorem, see `Papers/arxiv-1411.3184/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix NNReal

/-! ### Section 1: Cubic and Quadratic Vanishing Boundary Nonlinearities -/

section Nonlinearities

variable {k : ℕ}

/-- Cubic-denominator boundary nonlinearity $g(u) = (1 + \|u\|^3)^{-1} u$ from Eq. (2.3)
(line 285). -/
def exampleNonlinearityCubic (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (1 + ‖u‖ ^ 3)⁻¹ • u

@[simp, grind =]
theorem exampleNonlinearityCubic_apply (u : EuclideanSpace ℝ (Fin k)) :
    exampleNonlinearityCubic u = (1 + ‖u‖ ^ 3)⁻¹ • u := by rfl

/-- Quadratic-denominator boundary nonlinearity $g(u) = (1 + \|u\|^2)^{-1} u$ analyzed in the
prose of Example 2.1 (lines 291--297). -/
def exampleNonlinearityQuad (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (1 + ‖u‖ ^ 2)⁻¹ • u

@[simp, grind =]
theorem exampleNonlinearityQuad_apply (u : EuclideanSpace ℝ (Fin k)) :
    exampleNonlinearityQuad u = (1 + ‖u‖ ^ 2)⁻¹ • u := by rfl

private lemma one_add_norm_pow_pos (p : ℕ) (u : EuclideanSpace ℝ (Fin k)) :
    0 < 1 + ‖u‖ ^ p :=
  add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg u) p)

/-- `exampleNonlinearityQuad` is of class $C^1$ on $\mathbb{R}^k$. -/
theorem contDiff_exampleNonlinearityQuad :
    ContDiff ℝ 1 (exampleNonlinearityQuad (k := k)) := by
  have hden : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k) ↦ 1 + ‖u‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).of_le le_top
  exact (hden.inv fun u ↦ (one_add_norm_pow_pos 2 u).ne').smul contDiff_id

/-- `exampleNonlinearityCubic` is of class $C^1$ on $\mathbb{R}^k$. -/
theorem contDiff_exampleNonlinearityCubic :
    ContDiff ℝ 1 (exampleNonlinearityCubic (k := k)) := by
  have hpow : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖ ^ 3) := by
    have hrpow : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖ ^ (3 : ℝ)) :=
      contDiff_norm_rpow (by norm_num : (1 : ℝ) < 3)
    have hfun : (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖ ^ 3) =
        fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖ ^ (3 : ℝ) :=
      funext fun u ↦ (Real.rpow_natCast ‖u‖ 3).symm
    rwa [hfun]
  have hden : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k) ↦ 1 + ‖u‖ ^ 3) :=
    contDiff_const.add hpow
  exact (hden.inv fun u ↦ (one_add_norm_pow_pos 3 u).ne').smul contDiff_id

/-- Global uniform bound $\|g(u)\| \le 1$ for `exampleNonlinearityQuad`. -/
theorem norm_exampleNonlinearityQuad_le_one (u : EuclideanSpace ℝ (Fin k)) :
    ‖exampleNonlinearityQuad u‖ ≤ 1 := by
  have hpos := one_add_norm_pow_pos 2 u
  rw [exampleNonlinearityQuad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one]
  nlinarith [sq_nonneg (‖u‖ - 1)]

/-- Global uniform bound $\|g(u)\| \le 1$ for `exampleNonlinearityCubic`. -/
theorem norm_exampleNonlinearityCubic_le_one (u : EuclideanSpace ℝ (Fin k)) :
    ‖exampleNonlinearityCubic u‖ ≤ 1 := by
  have hpos := one_add_norm_pow_pos 3 u
  rw [exampleNonlinearityCubic_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_le_iff₀ hpos, mul_one]
  rcases le_or_gt ‖u‖ 1 with hle | hgt
  · linarith [pow_nonneg (norm_nonneg u) 3]
  · nlinarith [sq_nonneg ‖u‖]

/-- `exampleNonlinearityQuad` vanishes at infinity ($\lim_{\|u\| \to \infty} g(u) = 0$, line 292),
demonstrating that classical Landesman--Lazer conditions do not apply. -/
theorem tendsto_exampleNonlinearityQuad_cobounded_zero :
    Tendsto (exampleNonlinearityQuad (k := k)) (cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (norm : EuclideanSpace ℝ (Fin k) → ℝ)
      (cobounded (EuclideanSpace ℝ (Fin k))) atTop := tendsto_norm_cobounded_atTop
  have hinv : Tendsto (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with u hu
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
  have hden_pos := one_add_norm_pow_pos 2 u
  rw [Real.norm_of_nonneg (norm_nonneg _), exampleNonlinearityQuad_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div, div_le_iff₀ hden_pos]
  calc ‖u‖ = ‖u‖⁻¹ * ‖u‖ ^ 2 := by field_simp [hu_pos.ne']
    _ ≤ ‖u‖⁻¹ * (1 + ‖u‖ ^ 2) := by
        nlinarith [inv_pos.mpr hu_pos]

/-- `exampleNonlinearityCubic` vanishes at infinity ($\lim_{\|u\| \to \infty} g(u) = 0$). -/
theorem tendsto_exampleNonlinearityCubic_cobounded_zero :
    Tendsto (exampleNonlinearityCubic (k := k)) (cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (norm : EuclideanSpace ℝ (Fin k) → ℝ)
      (cobounded (EuclideanSpace ℝ (Fin k))) atTop := tendsto_norm_cobounded_atTop
  have hinv : Tendsto (fun u : EuclideanSpace ℝ (Fin k) ↦ ‖u‖⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin k))) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with u hu
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
  have hden_pos := one_add_norm_pow_pos 3 u
  rw [Real.norm_of_nonneg (norm_nonneg _), exampleNonlinearityCubic_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div, div_le_iff₀ hden_pos]
  have hle : ‖u‖ ^ 2 ≤ 1 + ‖u‖ ^ 3 := by nlinarith [sq_nonneg ‖u‖]
  calc ‖u‖ = ‖u‖⁻¹ * ‖u‖ ^ 2 := by field_simp [hu_pos.ne']
    _ ≤ ‖u‖⁻¹ * (1 + ‖u‖ ^ 3) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hu_pos.le)

/-- `exampleNonlinearityQuad` satisfies hypothesis `(G1)` (lines 293--294). -/
theorem satisfiesG1_exampleNonlinearityQuad :
    SatisfiesG1 (exampleNonlinearityQuad (k := k)) := by
  refine satisfiesG1_iff.mpr ⟨contDiff_exampleNonlinearityQuad,
    ⟨1, norm_exampleNonlinearityQuad_le_one⟩, 1, fun u hu ↦ ?_⟩
  rw [exampleNonlinearityQuad_apply, smul_ne_zero_iff]
  exact ⟨inv_ne_zero (one_add_norm_pow_pos 2 u).ne',
    norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hu).ne'⟩

/-- `exampleNonlinearityCubic` satisfies hypothesis `(G1)`. -/
theorem satisfiesG1_exampleNonlinearityCubic :
    SatisfiesG1 (exampleNonlinearityCubic (k := k)) := by
  refine satisfiesG1_iff.mpr ⟨contDiff_exampleNonlinearityCubic,
    ⟨1, norm_exampleNonlinearityCubic_le_one⟩, 1, fun u hu ↦ ?_⟩
  rw [exampleNonlinearityCubic_apply, smul_ne_zero_iff]
  exact ⟨inv_ne_zero (one_add_norm_pow_pos 3 u).ne',
    norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hu).ne'⟩

/-- Exact radial normalization identity $g(r z) / \|g(r z)\| = z$ on $S^{k-1}$ for
`exampleNonlinearityQuad` and every $r > 0$ (lines 295--297). -/
theorem normalized_exampleNonlinearityQuad_eq {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ‖exampleNonlinearityQuad (r • z)‖⁻¹ • exampleNonlinearityQuad (r • z) = z := by
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let c : ℝ := (1 + ‖r • z‖ ^ 2)⁻¹ * r
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr (one_add_norm_pow_pos 2 (r • z))) hr
  have heq : exampleNonlinearityQuad (r • z) = c • z := by
    rw [exampleNonlinearityQuad_apply, smul_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg hc_pos.le, hz_norm, mul_one, smul_smul,
    inv_mul_cancel₀ hc_pos.ne', one_smul]

/-- Exact radial normalization identity $g(r z) / \|g(r z)\| = z$ on $S^{k-1}$ for
`exampleNonlinearityCubic` and every $r > 0$. -/
theorem normalized_exampleNonlinearityCubic_eq {r : ℝ} (hr : 0 < r)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ‖exampleNonlinearityCubic (r • z)‖⁻¹ • exampleNonlinearityCubic (r • z) = z := by
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let c : ℝ := (1 + ‖r • z‖ ^ 3)⁻¹ * r
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr (one_add_norm_pow_pos 3 (r • z))) hr
  have heq : exampleNonlinearityCubic (r • z) = c • z := by
    rw [exampleNonlinearityCubic_apply, smul_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg hc_pos.le, hz_norm, mul_one, smul_smul,
    inv_mul_cancel₀ hc_pos.ne', one_smul]

/-- `exampleNonlinearityQuad` satisfies `(G3)` with asymptotic spherical map $\varphi = \mathrm{id}$
(lines 295--297). -/
theorem satisfiesG3_exampleNonlinearityQuad :
    SatisfiesG3 (exampleNonlinearityQuad (k := k)) id := by
  rw [satisfiesG3_iff]
  intro ε hε
  refine ⟨1, fun r hr z hz ↦ ?_⟩
  rw [normalized_exampleNonlinearityQuad_eq (lt_of_lt_of_le zero_lt_one hr) hz, id, sub_self,
    norm_zero]
  exact hε

/-- `exampleNonlinearityCubic` satisfies `(G3)` with asymptotic spherical map $\varphi =
\mathrm{id}$. -/
theorem satisfiesG3_exampleNonlinearityCubic :
    SatisfiesG3 (exampleNonlinearityCubic (k := k)) id := by
  rw [satisfiesG3_iff]
  intro ε hε
  refine ⟨1, fun r hr z hz ↦ ?_⟩
  rw [normalized_exampleNonlinearityCubic_eq (lt_of_lt_of_le zero_lt_one hr) hz, id, sub_self,
    norm_zero]
  exact hε

/-- For $k \ge 1$, the identity map $\varphi = \mathrm{id}$ on $\mathbb{R}^k$ satisfies `(G4)` since
$\deg(\mathrm{id}_{S^{k-1}}) = 1 \neq 0$ (line 298). -/
theorem satisfiesG4_id (hk : 0 < k) :
    SatisfiesG4 (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk)
  refine (satisfiesG4_iff_sphereDegree continuousOn_id (mapsTo_id _)).mpr ?_
  have hid : BrouwerDegree.sphereMapOfMapsTo
      (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      continuousOn_id (mapsTo_id _) = ContinuousMap.id (sphere 0 1) := by
    ext x
    rfl
  rw [hid, ContinuousMap.sphereDegree_id]
  exact one_ne_zero

end Nonlinearities

/-! ### Section 2: Example 2.1 Solvability and Planar Unit-Disk Witnesses -/

section ExampleExistenceAndWitnesses

/-- **Example 2.1 (Eq. (2.3), cubic nonlinearity, $A = 0$ resonance case)**: on any preconnected
bounded $C^{m,\gamma}$ domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), for every continuous
boundary forcing $h \in C(\partial\Omega, \mathbb{R}^2)$ with
$\int_{\partial\Omega} h\,d\sigma_\partial = 0$, the system $-\Delta u = 0$ in $\Omega$,
$\partial_\nu u + \frac{u}{1 + |u|_E^3} = h$ on $\partial\Omega$ admits at least one weak solution
$u \in H^1(\Omega; \mathbb{R}^2)$. -/
theorem example_cubic_zeroPotential_exists {N m : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedCkHolderDomain m γ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)}
    (hh_cont : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_mean : ∫ x, h x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0) :
    ∃ u : SystemH1 Ω 2,
      IsWeakEllipticNeumannSolution (zero_lt_two.trans_le hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        exampleNonlinearityCubic h u :=
  theorem_main_zeroPotential hΩ hconn satisfiesG1_exampleNonlinearityCubic
    satisfiesG3_exampleNonlinearityCubic (satisfiesG4_id zero_lt_two) hh_cont hh_mean

/-- **Example 2.1 (quadratic nonlinearity, $A = 0$ resonance case)**: on any
preconnected bounded $C^{m,\gamma}$ domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$), for every
continuous boundary forcing $h \in C(\partial\Omega, \mathbb{R}^2)$ with
$\int_{\partial\Omega} h\,d\sigma_\partial = 0$, the system $-\Delta u = 0$ in $\Omega$,
$\partial_\nu u + \frac{u}{1 + |u|_E^2} = h$ on $\partial\Omega$ admits at least one weak solution
$u \in H^1(\Omega; \mathbb{R}^2)$. -/
theorem example_quad_zeroPotential_exists {N m : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedCkHolderDomain m γ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)}
    (hh_cont : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_mean : ∫ x, h x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0) :
    ∃ u : SystemH1 Ω 2,
      IsWeakEllipticNeumannSolution (zero_lt_two.trans_le hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        exampleNonlinearityQuad h u :=
  theorem_main_zeroPotential hΩ hconn satisfiesG1_exampleNonlinearityQuad
    satisfiesG3_exampleNonlinearityQuad (satisfiesG4_id zero_lt_two) hh_cont hh_mean

/-- The open planar unit disk $B(0, 1) \subset \mathbb{R}^2$ packaged as an `Opens`. -/
def unitDiskOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

@[simp]
theorem coe_unitDiskOpens :
    (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by rfl

/-- The planar unit disk is a bounded $C^{1,1}$ domain. -/
theorem isBoundedCkHolderDomain_unitDiskOpens :
    IsBoundedCkHolderDomain 1 1 (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBoundedCkHolderDomain_ball le_rfl le_rfl zero_le_one le_rfl zero_lt_one 0

/-- The planar unit disk is preconnected. -/
theorem isPreconnected_unitDiskOpens :
    IsPreconnected (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected

private lemma measurePreserving_neg_euclideanSurfaceMeasure_unitDisk :
    MeasurePreserving (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)))
      (euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))
      (euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))
  refine ⟨negE.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply negE.continuous.measurable hs, coe_unitDiskOpens,
    euclideanSurfaceMeasure_apply _ (negE.continuous.measurable hs),
    euclideanSurfaceMeasure_apply _ hs]
  have himg : negE ⁻¹' s ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      negE '' (s ∩ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    ext x
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_inter_iff, mem_preimage,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hxs, hxnorm⟩
      refine ⟨negE x, ⟨hxs, ?_⟩, by simp [negE]⟩
      rw [mem_sphere_zero_iff_norm, negE.norm_map]
      exact hxnorm
    · rintro ⟨y, ⟨hys, hyfr⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hyfr
      exact ⟨by simpa [negE] using hys, (negE.norm_map y).trans hyfr⟩
  rw [himg, negE.isometry.euclideanHausdorffMeasure_image]

/-- By antipodal symmetry, the identity vector field $h(x) = x$ on $\partial B(0, 1) \subset
\mathbb{R}^2$ has zero surface integral. -/
theorem integral_id_euclideanSurfaceMeasure_unitDisk :
    ∫ x, x ∂euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  let σ := euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
  let negE := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))
  have hmp := measurePreserving_neg_euclideanSurfaceMeasure_unitDisk
  have heq : ∫ x, (-x) ∂σ = ∫ x, x ∂σ :=
    hmp.integral_comp negE.toHomeomorph.measurableEmbedding fun x ↦ x
  rw [integral_neg] at heq
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
  rw [PiLp.neg_apply] at hi
  rw [PiLp.zero_apply]
  linarith

private lemma not_isWeakEllipticNeumannSolution_constSystemH1_unitDisk_id
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsWeakEllipticNeumannSolution zero_lt_two
        isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
        (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) g id
        (constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain c) := by
  intro hsol
  let hLip := isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
  let σ := euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
  have hsurf : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hLip
  have hσ_pos : 0 < σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
      isBoundedCkHolderDomain_unitDiskOpens.nonempty
  have hS_pos : 0 < (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal :=
    ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  have hσ_univ : σ univ = σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  let v : SystemH1 unitDiskOpens 2 := WithLp.toLp 2 fun i : Fin 2 ↦ coordW1pBall 1 i
  have htest := (isWeakEllipticNeumannSolution_zeroPotential zero_lt_two hLip g id
    (constSystemH1 hLip c)).mp hsol v
  have hlhs : (∑ i : Fin 2,
      ⟪W1p.gradient (constSystemH1 hLip c i), W1p.gradient (v i)⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [constSystemH1_apply, gradient_constW1p, inner_zero_left]
  have htr_c : ∀ᵐ x ∂σ,
      systemTraceEval (systemTraceL zero_lt_two hLip (constSystemH1 hLip c)) x = c := by
    rw [← constSystemBoundaryL2_eq_systemTraceL]
    exact systemTraceEval_constSystemBoundaryL2_ae zero_lt_two hLip c
  have htr_coord : ∀ i : Fin 2, ∀ᵐ x ∂σ,
      (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x = x i :=
    fun i ↦ (frontierTraceEuclidL_coord_ball_witness (d := 2) (R := 1) le_rfl zero_lt_one i).1
  rw [← eventually_all] at htr_coord
  have hfr_ae : ∀ᵐ x ∂σ, x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hrestr : σ.restrict (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = σ := by
      dsimp only [σ]
      rw [coe_unitDiskOpens, euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
    rw [← hrestr]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hae_rhs : (fun x ↦ ∑ i : Fin 2,
      ((id x : EuclideanSpace ℝ (Fin 2)) i -
          g (systemTraceEval (systemTraceL zero_lt_two hLip (constSystemH1 hLip c)) x) i) *
        (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x) =ᵐ[σ]
      fun x ↦ 1 - ⟪g c, x⟫_ℝ := by
    filter_upwards [htr_c, htr_coord, hfr_ae] with x hxc hxv hxfr
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hxfr
    have hnorm_sq : ∑ i : Fin 2, x i * x i = 1 := by
      have h1 := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ) x
      rw [hxfr, one_pow] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      simp_rw [← sq]
      exact h1.symm
    have hdot : ∑ i : Fin 2, g c i * x i = ⟪g c, x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (g c i) (x i)
    have hterm : (∑ i : Fin 2, (x i - g c i) * x i) =
        (∑ i : Fin 2, x i * x i) - ∑ i : Fin 2, g c i * x i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul (x i) (g c i) (x i)
    have hcongr : (∑ i : Fin 2,
        ((id x : EuclideanSpace ℝ (Fin 2)) i -
            g (systemTraceEval (systemTraceL zero_lt_two hLip (constSystemH1 hLip c)) x) i) *
          (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
        ∑ i : Fin 2, (x i - g c i) * x i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hxc, hxv i]; rfl
    rw [hcongr, hterm, hnorm_sq, hdot]
  have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) σ := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    exact hfr_ae.mono fun x hx ↦ by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
      exact hx.le
  have hint_dot : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪g c, x⟫_ℝ) σ :=
    (innerSL ℝ (g c)).integrable_comp hint_id
  have hdot_zero : ∫ x, ⟪g c, x⟫_ℝ ∂σ = 0 := by
    have hcomm := (innerSL ℝ (g c)).integral_comp_comm hint_id
    change ∫ x, ⟪g c, x⟫_ℝ ∂σ = ⟪g c, ∫ x, x ∂σ⟫_ℝ at hcomm
    rw [hcomm, integral_id_euclideanSurfaceMeasure_unitDisk, inner_zero_right]
  have hrhs : ∫ x, (1 - ⟪g c, x⟫_ℝ) ∂σ =
      (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
    rw [integral_sub (integrable_const 1) hint_dot, hdot_zero, sub_zero, integral_const,
      Measure.real_def, hσ_univ, smul_eq_mul, mul_one]
  have h0eq : (0 : ℝ) = (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal :=
    hlhs.symm.trans (htest.trans ((integral_congr_ae hae_rhs).trans hrhs))
  linarith

private lemma zero_eq_constSystemH1_zero :
    (0 : SystemH1 unitDiskOpens 2) =
      constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain 0 := by
  ext1 i
  rw [PiLp.zero_apply, constSystemH1_apply, PiLp.zero_apply]
  refine W1p.ext_value (Lp.ext ?_)
  have h0 : (W1p.value (0 : W1p volume unitDiskOpens 2) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    have hv0 : W1p.value (0 : W1p volume unitDiskOpens 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    rw [hv0]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))
  filter_upwards [h0, value_constW1p_ae _ (0 : ℝ)] with x hx1 hx2
  exact hx1.trans hx2.symm

/-- **Concrete non-vacuity witness on the planar unit disk (cubic nonlinearity)**: for the nonzero
zero-mean boundary forcing $h(x) = x$ on $\partial B(0, 1) \subset \mathbb{R}^2$, there exists a
weak solution $u \in H^1(B(0, 1); \mathbb{R}^2)$ to $-\Delta u = 0$,
$\partial_\nu u + \frac{u}{1 + |u|_E^3} = x$, and $u$ is genuinely non-constant (in particular
$u \neq 0$). -/
theorem example_cubic_unitDisk_nonzeroForcing_witness :
    ∃ u : SystemH1 unitDiskOpens 2,
      IsWeakEllipticNeumannSolution zero_lt_two
        isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
        (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) exampleNonlinearityCubic id u ∧
      (∀ c : EuclideanSpace ℝ (Fin 2),
        u ≠ constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain c) ∧
      u ≠ 0 := by
  obtain ⟨u, hu⟩ := example_cubic_zeroPotential_exists isBoundedCkHolderDomain_unitDiskOpens
    isPreconnected_unitDiskOpens continuousOn_id integral_id_euclideanSurfaceMeasure_unitDisk
  have hnc : ∀ c,
      u ≠ constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain c := by
    intro c huc
    rw [huc] at hu
    exact not_isWeakEllipticNeumannSolution_constSystemH1_unitDisk_id exampleNonlinearityCubic c hu
  exact ⟨u, hu, hnc, fun hu0 ↦ hnc 0 (hu0.trans zero_eq_constSystemH1_zero)⟩

/-- **Concrete non-vacuity witness on the planar unit disk (quadratic nonlinearity)**: for the
nonzero zero-mean boundary forcing $h(x) = x$ on $\partial B(0, 1) \subset \mathbb{R}^2$, there
exists a weak solution $u \in H^1(B(0, 1); \mathbb{R}^2)$ to $-\Delta u = 0$,
$\partial_\nu u + \frac{u}{1 + |u|_E^2} = x$, and $u$ is genuinely non-constant (in particular
$u \neq 0$). -/
theorem example_quad_unitDisk_nonzeroForcing_witness :
    ∃ u : SystemH1 unitDiskOpens 2,
      IsWeakEllipticNeumannSolution zero_lt_two
        isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
        (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) exampleNonlinearityQuad id u ∧
      (∀ c : EuclideanSpace ℝ (Fin 2),
        u ≠ constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain c) ∧
      u ≠ 0 := by
  obtain ⟨u, hu⟩ := example_quad_zeroPotential_exists isBoundedCkHolderDomain_unitDiskOpens
    isPreconnected_unitDiskOpens continuousOn_id integral_id_euclideanSurfaceMeasure_unitDisk
  have hnc : ∀ c,
      u ≠ constSystemH1 isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain c := by
    intro c huc
    rw [huc] at hu
    exact not_isWeakEllipticNeumannSolution_constSystemH1_unitDisk_id exampleNonlinearityQuad c hu
  exact ⟨u, hu, hnc, fun hu0 ↦ hnc 0 (hu0.trans zero_eq_constSystemH1_zero)⟩

/-- **Example 2.1 (Eq. (2.3) with coercive matrix potential `(A2)`)**: on any
preconnected bounded $C^{m,\gamma}$ domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$) and matrix
potential $A : \mathbb{R}^N \to M_2(\mathbb{R})$ satisfying `(A2)` (`HasCoerciveMatrixPotential`),
for every continuous boundary forcing $h \in C(\partial\Omega, \mathbb{R}^2)$ (even without
$\bar{h} = 0$), the coupled system $-\Delta u + A(x) u = 0$ in $\Omega$,
$\partial_\nu u + \frac{u}{1 + |u|_E^3} = h$ on $\partial\Omega$ admits at least one weak solution
$u \in H^1(\Omega; \mathbb{R}^2)$. -/
theorem example_cubic_coerciveMatrixPotential_exists {N m : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedCkHolderDomain m γ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : HasCoerciveMatrixPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)}
    (hh_cont : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω 2,
      IsWeakEllipticNeumannSolution (zero_lt_two.trans_le hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain A exampleNonlinearityCubic h u :=
  exists_weakSolution_of_coerciveMatrixPotential_and_satisfiesG1 hΩ.two_le_dim
    hΩ.isBoundedLipschitzDomain hconn hA satisfiesG1_exampleNonlinearityCubic hh_cont

/-- **Example 2.1 (quadratic nonlinearity with coercive matrix potential `(A2)`)**:
on any preconnected bounded $C^{m,\gamma}$ domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 2$) and
matrix potential $A : \mathbb{R}^N \to M_2(\mathbb{R})$ satisfying `(A2)`, for every continuous
boundary forcing $h \in C(\partial\Omega, \mathbb{R}^2)$, the coupled system $-\Delta u + A(x) u =
0$ in $\Omega$, $\partial_\nu u + \frac{u}{1 + |u|_E^2} = h$ on $\partial\Omega$ admits at least
one weak solution $u \in H^1(\Omega; \mathbb{R}^2)$. -/
theorem example_quad_coerciveMatrixPotential_exists {N m : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedCkHolderDomain m γ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : HasCoerciveMatrixPotential A (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin 2)}
    (hh_cont : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ∃ u : SystemH1 Ω 2,
      IsWeakEllipticNeumannSolution (zero_lt_two.trans_le hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain A exampleNonlinearityQuad h u :=
  exists_weakSolution_of_coerciveMatrixPotential_and_satisfiesG1 hΩ.two_le_dim
    hΩ.isBoundedLipschitzDomain hconn hA satisfiesG1_exampleNonlinearityQuad hh_cont

/-- **Concrete non-vacuity witness for equation `(2.3)` with coercive potential $A(x) = I_2$ on the
planar unit disk**: verifies `HasCoerciveMatrixPotential` for $A(x) = I_2$ on $B(0, 1) \subset
\mathbb{R}^2$ and produces a nonzero weak solution $u \in H^1(B(0, 1); \mathbb{R}^2)$ for
$h(x) = x$. -/
theorem example_cubic_coercive_unitDisk_witness :
    HasCoerciveMatrixPotential (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ u : SystemH1 unitDiskOpens 2,
      IsWeakEllipticNeumannSolution zero_lt_two
        isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) exampleNonlinearityCubic id u ∧
      u ≠ 0 := by
  have hLip := isBoundedCkHolderDomain_unitDiskOpens.isBoundedLipschitzDomain
  have hfin_vol : IsFiniteMeasure
      (volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top⟩
  have hvol_pos : 0 < volume (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
    measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hA : HasCoerciveMatrixPotential (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
    hasCoerciveMatrixPotential_iff.mpr
      ⟨hasPosSemidefPotential_iff.mpr (Eventually.of_forall fun _ ↦ Matrix.PosSemidef.one),
        ⟨(unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))), subset_rfl,
          unitDiskOpens.isOpen.measurableSet, hvol_pos, fun _ _ ↦ Matrix.PosDef.one⟩,
        2, by norm_num, fun i j ↦ by
          rw [ENNReal.ofReal_ofNat]
          exact memLp_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)⟩
  obtain ⟨u, hu⟩ := example_cubic_coerciveMatrixPotential_exists
    isBoundedCkHolderDomain_unitDiskOpens isPreconnected_unitDiskOpens hA continuousOn_id
  refine ⟨hA, u, hu, ?_⟩
  rintro rfl
  let σ := euclideanSurfaceMeasure (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))
  have hsurf : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hLip
  have hσ_pos : 0 < σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
      isBoundedCkHolderDomain_unitDiskOpens.nonempty
  have hS_pos : 0 < (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal :=
    ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  have hσ_univ : σ univ = σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  let v : SystemH1 unitDiskOpens 2 := WithLp.toLp 2 fun i : Fin 2 ↦ coordW1pBall 1 i
  have htest := (isWeakEllipticNeumannSolution_iff zero_lt_two hLip
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) exampleNonlinearityCubic id 0).mp hu v
  have hlhs : (∑ i : Fin 2, ⟪W1p.gradient ((0 : SystemH1 unitDiskOpens 2) i),
      W1p.gradient (v i)⟫_ℝ) +
      (∫ x in (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
        ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
          W1p.value ((0 : SystemH1 unitDiskOpens 2) j) x * W1p.value (v i) x) = 0 := by
    have hg0 : (∑ i : Fin 2, ⟪W1p.gradient ((0 : SystemH1 unitDiskOpens 2) i),
        W1p.gradient (v i)⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [PiLp.zero_apply, ← W1p.gradientL_apply, map_zero, inner_zero_left]
    have hv0_ae : ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
        W1p.value (0 : W1p volume unitDiskOpens 2) x = 0 := by
      have hv0 : W1p.value (0 : W1p volume unitDiskOpens 2) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      rw [hv0]
      exact Lp.coeFn_zero ℝ 2 _
    have hv0_int : (∫ x in (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))),
        ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
          W1p.value ((0 : SystemH1 unitDiskOpens 2) j) x * W1p.value (v i) x) = 0 := by
      refine (integral_congr_ae (hv0_ae.mono fun x hx ↦ ?_)).trans (integral_zero _ _)
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PiLp.zero_apply, hx, mul_zero, zero_mul]
    rw [hg0, hv0_int, add_zero]
  have htr0 : ∀ᵐ x ∂σ,
      systemTraceEval (systemTraceL zero_lt_two hLip (0 : SystemH1 unitDiskOpens 2)) x = 0 := by
    rw [map_zero]
    have hall : ∀ i : Fin 2, ∀ᵐ x ∂σ,
        ((0 : SystemBoundaryL2 unitDiskOpens 2) i : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
      fun i ↦ by
        rw [PiLp.zero_apply]
        exact Lp.coeFn_zero ℝ 2 σ
    filter_upwards [eventually_all.mpr hall] with x hx
    ext i
    rw [systemTraceEval_apply, hx i, PiLp.zero_apply]
  have htr_coord : ∀ i : Fin 2, ∀ᵐ x ∂σ,
      (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x = x i :=
    fun i ↦ (frontierTraceEuclidL_coord_ball_witness (d := 2) (R := 1) le_rfl zero_lt_one i).1
  have hfr_ae : ∀ᵐ x ∂σ, x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hrestr : σ.restrict (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) = σ := by
      dsimp only [σ]
      rw [coe_unitDiskOpens, euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
    rw [← hrestr]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hae_rhs : (fun x ↦ ∑ i : Fin 2,
      ((id x : EuclideanSpace ℝ (Fin 2)) i -
          exampleNonlinearityCubic
            (systemTraceEval (systemTraceL zero_lt_two hLip (0 : SystemH1 unitDiskOpens 2)) x) i) *
        (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x) =ᵐ[σ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [htr0, eventually_all.mpr htr_coord, hfr_ae] with x hx0 hxv hxfr
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hxfr
    have hg0 : exampleNonlinearityCubic (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [exampleNonlinearityCubic_apply, smul_zero]
    have h1 := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ) x
    rw [hxfr, one_pow] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    calc (∑ i : Fin 2, ((id x : EuclideanSpace ℝ (Fin 2)) i -
          exampleNonlinearityCubic
            (systemTraceEval (systemTraceL zero_lt_two hLip (0 : SystemH1 unitDiskOpens 2)) x) i) *
          (frontierTraceEuclidL zero_lt_two hLip (v i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        = ∑ i : Fin 2, x i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [hx0, hg0, PiLp.zero_apply, sub_zero, hxv i, id, sq]
      _ = 1 := h1.symm
  have hrhs : ∫ x, (1 : ℝ) ∂σ =
      (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
    rw [integral_const, Measure.real_def, hσ_univ, smul_eq_mul, mul_one]
  have h0eq : (0 : ℝ) = (σ (frontier (unitDiskOpens : Set (EuclideanSpace ℝ (Fin 2))))).toReal :=
    hlhs.symm.trans (htest.trans ((integral_congr_ae hae_rhs).trans hrhs))
  linarith

end ExampleExistenceAndWitnesses

end Papers.arxiv_1411_3184

end
